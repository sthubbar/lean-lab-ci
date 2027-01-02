/-
Kumchev and Liu 2007, P0088. The low theta2 major arc LEAF
Task768c.leaf_major_arc_block_low_theta, page 7 display 28 on blocks of the
low slice, split as Task628.major_arc_block splits it: the four term identity
of display 28, proved here for every positive block length, and the bounds of
displays 27, 20, 24 and 26 for the four terms on the low slice blocks.
The private measurability helpers of BlockMajorModels628 are copied, since
that file keeps them private.

No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.LowThetaModelTail
import LeanLab.KumchevLiu2007.SPLIT_P13_termB
import LeanLab.KumchevLiu2007.TermDLowThetaUpstream

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-! ### Page 2 display 5, exact endpoints of the square root window -/

/-- Page 2 display 5: exact integer endpoints of the square root window. -/
private theorem kC_sq_window_eq_Ico (Y : ℝ) :
    squareWindow Y = Finset.Ico ⌈Real.sqrt Y / 2⌉₊ ⌈Real.sqrt Y⌉₊ := by
  ext m
  simp only [squareWindow, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
    Nat.ceil_le, Nat.lt_ceil]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.le), h⟩

/-- Page 4 display 15: each closed major arc is measurable. -/
private theorem kC_t2_measurableSet_arc (R : ℝ) (v : ℕ × ℕ) : MeasurableSet (arc R v) := by
  unfold arc
  exact measurableSet_le (by fun_prop) measurable_const

/-! ### Page 6 display 22 for T2 -/

private theorem kC_windowY_ge_one {X ε : ℝ} (hX : 1 ≤ X) (hε : 0 < ε) : 1 ≤ windowY X ε :=
  Real.one_le_rpow hX (by linarith)

/-- PROVED. The split at Y |beta| = 1 behind display 22: a bound a Y^s in the
range Y |beta| at most one and b Y^s / (Y |beta|) beyond it give
(2a + 2b) Y^s / (1 + Y |beta|). -/
private theorem kC_split_bound {N W Y β a b : ℝ} (hY : 0 < Y) (hW : 0 ≤ W) (ha : 0 ≤ a)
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
private theorem kC_trig_norm_le (S : Finset ℕ) (w : ℕ → ℂ) (k : ℕ → ℤ) (x : AddCircle (1 : ℝ)) :
    ‖∑ m ∈ S, w m * fourier (k m) x‖ ≤ ∑ m ∈ S, ‖w m‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  have h1 : ‖fourier (k m) x‖ = 1 := Circle.norm_coe _
  rw [norm_mul, h1, mul_one]

/-- Helper for display 54, page 16, proved 2026-11-12 PROVE PASS: the integral
term of f2 on page 15 is nonnegative and at most log of sqrt u over z0 divided by
log z0 times log sqrt u, since log t is at least log z0 and log of u over t is at
least log sqrt u on the range of integration. AI wrote the Lean code. -/
private theorem kC_f2_integral_bound {a u : ℝ} (ha : 1 < a) (hab : a ≤ Real.sqrt u) :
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
private lemma kC_norm_e_sub_le (x y : ℝ) :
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
private lemma kC_t2_dist0_ge {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℤ) :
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
private lemma kC_two_mul_le_norm_e_sub_one {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 2 / 3) :
    2 * t ≤ ‖LeanLab.PNTPort.LargeSieve.e t - 1‖ := by
  have hdist : t / 2 ≤ LeanLab.PNTPort.LargeSieve.dist0 t := by
    have hmin := kC_t2_dist0_ge (x := t) (y := 0) (t := 0) h0.le
      (by linarith)
    simp only [abs_zero, sub_zero, add_zero, Int.cast_zero] at hmin
    rcases le_or_gt t (1 - t) with h | h
    · rw [min_eq_left h] at hmin; linarith
    · rw [min_eq_right h.le] at hmin; linarith
  have h4 := LeanLab.PNTPort.LargeSieve.four_dist0_le t
  linarith

private lemma kC_inv_sub_inv_eq (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    y⁻¹ - x⁻¹ = (x - y) / (x * y) := by
  field_simp

/-- Kusmin-Landau: a sum `∑_{j<N} e(θ j)` whose first differences are increasing and
lie in `[δ, 4δ] ⊂ (0, 2/3]` is at most `6/δ`. -/
private theorem kC_sum_e_le_of_mono_steps {θ : ℕ → ℝ} {N : ℕ} {δ : ℝ} (hδ : 0 < δ)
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
    have h1 := kC_two_mul_le_norm_e_sub_one (hΔpos j hj) (hΔup j hj)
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
      rw [kC_inv_sub_inv_eq _ _ (hxne j (by omega)) (hxne (j + 1) hj)]
      ring_nf
    rw [halg, norm_div, norm_mul]
    have hn : ‖LeanLab.PNTPort.LargeSieve.e (Δ j) - LeanLab.PNTPort.LargeSieve.e (Δ (j + 1))‖
        ≤ 2 * π * (Δ (j + 1) - Δ j) := by
      have h := kC_norm_e_sub_le (Δ j) (Δ (j + 1))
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
private theorem kC_norm_sum_mono_weight_le {f : ℕ → ℂ} {w : ℕ → ℝ} {B : ℝ} {N : ℕ}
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

private lemma kC_sqrt_lt_self' {u : ℝ} (h1 : 1 < u) : Real.sqrt u < u := by
  have hpos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (by linarith)
  nlinarith

private lemma kC_hasDerivAt_f2antideriv {z0 u t : ℝ} (hz0 : 1 < z0) (hz0u : z0 ^ 2 ≤ u)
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
    exact lt_of_le_of_lt ht2 (kC_sqrt_lt_self' hu1)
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

private theorem kC_f2_integral_closed {z0 u : ℝ} (hz0 : 1 < z0) (hz0u : z0 ^ 2 ≤ u) :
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
          Real.log_lt_log htpos (lt_of_le_of_lt htI.2 (kC_sqrt_lt_self' hu1))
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
    (fun t ht => kC_hasDerivAt_f2antideriv hz0 hz0u ht) hint]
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
private theorem kC_f2Weight_eq {z0 u : ℝ} (hz0 : 1 < z0) (hz0u : z0 ^ 2 ≤ u) :
    f2Weight z0 u =
      (1 + Real.log ((Real.log u - Real.log z0) / Real.log z0)) / Real.log u := by
  have hu1 : 1 < u := by nlinarith
  have hLu : Real.log u ≠ 0 := ne_of_gt (Real.log_pos hu1)
  unfold f2Weight
  rw [kC_f2_integral_closed hz0 hz0u]
  field_simp

/-- `(1 + log r)/(1 + r)` is increasing on `[1, 3/2]`. -/
private lemma kC_mono_ratio_log :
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
private theorem kC_f2Weight_mono {z0 u v : ℝ} (hz0 : 1 < z0) (hu : z0 ^ 2 ≤ u) (huv : u ≤ v)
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
  rw [kC_f2Weight_eq hz0 hu, kC_f2Weight_eq hz0 hz0v]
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
  have hmain := kC_mono_ratio_log hmem1 hmem2 hrr
  have hpos : (0:ℝ) < 1 / Real.log z0 := by positivity
  exact mul_le_mul_of_nonneg_left hmain hpos.le

/-! ## T2_bound -/

/-- PROVED helper. P0088 page 6 display 22 for j = 2, the trivial bound. The weight f2 of
page 15 is bounded on the window of m between Y^(1/2)/2 and Y^(1/2), since its
integral term is at most log(log u^(1/2) / log z0) / log u, and the window holds at
most Y^(1/2) + 1 integers. -/
private theorem kC_t2_trivial :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧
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
    obtain ⟨hJ0, hJ1⟩ := kC_f2_integral_bound (u := m) hz1 hzle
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
  refine (kC_trig_norm_le (squareWindow Y) _ (fun m => ((m ^ 2 : ℕ) : ℤ)) _).trans ?_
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
private theorem kC_t2_decay :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧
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
    rw [kC_f2Weight_eq hz0gt1 (hz0le _ hm1)]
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
    exact kC_f2Weight_mono hz0gt1 hz0m hle1 (hlogup _ (by omega) hle2)
  have hw_two : w (N - 1) ≤ 2 := by
    simp only [hwdef]
    have hz0m := hz0le (L0 + (N - 1)) (Nat.le_add_right L0 (N - 1))
    have hle2 : ((L0 + (N - 1) : ℕ) : ℝ) ≤ (U0 : ℝ) := by
      have h2 : L0 + (N - 1) ≤ U0 := by omega
      exact_mod_cast h2
    rw [kC_f2Weight_eq hz0gt1 hz0m]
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
    rw [kC_sq_window_eq_Ico, Finset.sum_Ico_eq_sum_range]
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
    refine kC_sum_e_le_of_mono_steps (θ := fun j => (((L0 + j : ℕ) : ℝ))^2 * |β|)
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
  have hAbel := kC_norm_sum_mono_weight_le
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
private theorem kC_t2_bound_prop : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ β : ℝ, |β| ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
      ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤
        C * Real.sqrt (windowY X ε) / (1 + windowY X ε * |β|) := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, k1⟩ := kC_t2_trivial B hB ε hε hε'
  obtain ⟨C2, X2, hC2, k2⟩ := kC_t2_decay B hB ε hε hε'
  refine ⟨2 * C1 + 2 * C2, max (max X1 X2) 1, by positivity, fun X hX β hβ => ?_⟩
  have hXa : X1 ≤ X := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hX
  have hXb : X2 ≤ X := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hX
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hY1 := kC_windowY_ge_one hX1 hε
  have hY : 0 < windowY X ε := by linarith
  have hs : 0 < Real.sqrt (windowY X ε) := Real.sqrt_pos.mpr hY
  refine kC_split_bound hY hs.le hC1.le hC2.le (fun _ => k1 X hXa β) (fun hc => ?_)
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
private theorem kC_t2_bound : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ β : ℝ, |β| ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
      ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤
        C * Real.sqrt (windowY X ε) / (1 + windowY X ε * |β|) := by
  intro B hB ε hε hε7
  exact kC_t2_bound_prop B hB ε hε (by linarith)



/-! ## bound24: auxiliary material

The routine proof of display 24 already exists downstream, in `S2starMinorSplit1122.lean`
(which reduces the leaf to proved pieces and the already proved `T2BoundProp`) and in the
twin file `Prep1121DKLMajorCut.lean`, but neither may be imported here: both import this
file, so the import would be a cycle. The lemmas below are copied from those two files
with a `b24_` prefix to avoid clashes. The only other change is that the auxiliary numeral
function of the Gauss sum mean square is written out inline, since this file may not
declare a new def. -/

/-- For X at least one and eps at most 7/18 the window Y is at most X. -/
private theorem kC_b24_windowY_le {X ε : ℝ} (hX : 1 ≤ X) (hε' : ε ≤ 7 / 18) : windowY X ε ≤ X := by
  unfold windowY
  calc X ^ (7 / 12 + ε / 2) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by linarith)
    _ = X := Real.rpow_one X

/-- A trigonometric polynomial in the real variable is continuous. -/
private theorem kC_b24_trig_continuous (S : Finset ℕ) (w : ℕ → ℂ) (k : ℕ → ℤ) :
    Continuous (fun α : ℝ => ∑ m ∈ S, w m * fourier (k m) (α : AddCircle (1 : ℝ))) :=
  continuous_finsetSum _ fun _ _ =>
    continuous_const.mul ((fourier _).continuous.comp (AddCircle.continuous_mk' 1))

/-- A finite sum of indicators of measurable sets times continuous bounded functions is
measurable and bounded. -/
private theorem kC_b24_indicator_sum_props {ι : Type*} (s : Finset ι) (A : ι → Set ℝ)
    (hA : ∀ v, MeasurableSet (A v)) (g : ι → ℝ → ℂ) (hg : ∀ v, Continuous (g v))
    (K : ι → ℝ) (hK : ∀ v x, ‖g v x‖ ≤ K v) :
    Measurable (fun α => ∑ v ∈ s, (A v).indicator (g v) α) ∧
      ∀ α, ‖∑ v ∈ s, (A v).indicator (g v) α‖ ≤ ∑ v ∈ s, K v := by
  refine ⟨Finset.measurable_sum s fun v _ => (hg v).measurable.indicator (hA v), fun α => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  exact (norm_indicator_le_norm_self _ _).trans (hK v α)

/-- The prime sum is continuous. -/
private theorem kC_b24_cont_S1 (X Y : ℝ) : Continuous (fun α : ℝ => primeSum X Y α) := by
  unfold primeSum
  exact continuous_finsetSum _ fun m _ => (fourier _).continuous.comp (AddCircle.continuous_mk' 1)

/-- S2* is measurable and bounded. -/
private theorem kC_b24_S2star_props (Y H P : ℝ) :
    Measurable (S2star Y H P) ∧ ∃ c : ℝ, ∀ α, ‖S2star Y H P α‖ ≤ c := by
  have h := kC_b24_indicator_sum_props (arcPairs P) (arc (H / P)) (kC_t2_measurableSet_arc _)
    (fun v α => U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) * T2 Y P (α - v.2 / v.1))
    (fun v => continuous_const.mul ((kC_b24_trig_continuous _ _ _).comp (continuous_sub_right _)))
    (fun v => ‖U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)‖ *
      ∑ m ∈ squareWindow Y,
        ‖(((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ))‖)
    (fun v x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (kC_trig_norm_le _ _ _ _) (norm_nonneg _))
  exact ⟨h.1, _, h.2⟩

/-- P0088 page 6 display 17 for j = 1: the mean square of the prime sum over one period
is at most 2Y, from the Parseval bound of Task556d. -/
private theorem kC_b24_S1_mean_square {X Y : ℝ} (hXY : 0 ≤ X - Y) (hY : 1 ≤ Y) :
    (∫ α in Set.Ioc (0 : ℝ) 1, ‖primeSum X Y α‖ ^ 2) ≤ 2 * Y := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  exact primeSum_parseval_le hXY hY

/-- P0088 page 6 display 24, first step: Cauchy's inequality on m0, with the mean square
of S1 enlarged to the whole period. -/
private theorem kC_b24_termC_cauchy (X Y H P : ℝ) (n : ℕ) :
    ‖termC X Y H P n‖ ≤
      Real.sqrt (∫ α in Set.Ioc (0 : ℝ) 1, ‖primeSum X Y α‖ ^ 2) *
        Real.sqrt (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P),
          ‖S2star Y H P α‖ ^ 2) := by
  set S : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P)
  have hSm : MeasurableSet S := measurableSet_Ioc.inter
    ((measurableSet_majorArcs H P).diff (measurableSet_majorArcs _ P))
  have hSI : S ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hSI).trans_lt measure_Ioc_lt_top).ne
  obtain ⟨m2, c2, b2⟩ := kC_b24_S2star_props Y H P
  have hS1c := kC_b24_cont_S1 X Y
  obtain ⟨c1, b1⟩ : ∃ c : ℝ, ∀ α, ‖primeSum X Y α‖ ≤ c :=
    ⟨_, fun α => (kC_trig_norm_le ((primeWindow X Y).filter Nat.Prime) (fun _ => 1)
      (fun m => (m : ℤ)) α).trans_eq' (by simp [primeSum])⟩
  have hf : MemLp (fun α => ‖primeSum X Y α‖) (ENNReal.ofReal 2) (volume.restrict S) :=
    MemLp.of_bound hS1c.norm.aestronglyMeasurable c1
      (Filter.Eventually.of_forall fun α => by rw [norm_norm]; exact b1 α)
  have hg : MemLp (fun α => ‖S2star Y H P α‖) (ENNReal.ofReal 2) (volume.restrict S) :=
    MemLp.of_bound m2.norm.aestronglyMeasurable c2
      (Filter.Eventually.of_forall fun α => by rw [norm_norm]; exact b2 α)
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun α => norm_nonneg (primeSum X Y α))
    (Filter.Eventually.of_forall fun α => norm_nonneg (S2star Y H P α)) hf hg
  have hnorm : ‖termC X Y H P n‖ ≤
      ∫ α in S, ‖primeSum X Y α‖ * ‖S2star Y H P α‖ := by
    rw [termC]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1
    ext α
    have h1 : ‖fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))‖ = 1 := Circle.norm_coe _
    rw [norm_mul, norm_mul, h1, one_mul]
  have hmono : (∫ α in S, ‖primeSum X Y α‖ ^ 2) ≤
      ∫ α in Set.Ioc (0 : ℝ) 1, ‖primeSum X Y α‖ ^ 2 :=
    setIntegral_mono_set (hS1c.norm.pow 2).integrableOn_Ioc
      (Filter.Eventually.of_forall fun α => by positivity)
      (Filter.Eventually.of_forall hSI)
  simp only [Real.rpow_two] at hH
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hH
  refine hnorm.trans (hH.trans ?_)
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmono) (Real.sqrt_nonneg _)

/-! ### The pieces of display 24, copied from S2starMinorSplit1122.lean -/


private lemma kC_b24_gms_sq_le (j : ℕ) : (j + 2) ^ 2 ≤ 5 * 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; norm_num
    · have : (j + 3) ^ 2 ≤ 2 * (j + 2) ^ 2 := by nlinarith
      calc (j + 1 + 2) ^ 2 = (j + 3) ^ 2 := by ring
        _ ≤ 2 * (j + 2) ^ 2 := this
        _ ≤ 2 * (5 * 2 ^ j) := by omega
        _ = 5 * 2 ^ (j + 1) := by ring


private lemma kC_b24_gms_pp (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) :
    (k + 1) ^ 2 * p ^ k ≤ (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1) * (p ^ (k - 1) * (p - 1)) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h2 := hp.two_le
  have hpj : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left h2 j
  have hA : (j + 1 + 1) ^ 2 * p ^ (j + 1) ≤ 5 * p * (p ^ j) ^ 2 := by
    have := kC_b24_gms_sq_le j
    have h3 : (j + 2) ^ 2 ≤ 5 * p ^ j := le_trans this (by omega)
    calc (j + 1 + 1) ^ 2 * p ^ (j + 1) = (j + 2) ^ 2 * (p ^ j * p) := by ring
      _ ≤ (5 * p ^ j) * (p ^ j * p) := Nat.mul_le_mul_right _ h3
      _ = 5 * p * (p ^ j) ^ 2 := by ring
  have hB : 5 * p ≤ (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1) * (p - 1) ^ 2 := by
    by_cases e2 : p = 2
    · subst e2; norm_num
    by_cases e3 : p = 3
    · subst e3; norm_num
    by_cases e5 : p = 5
    · subst e5; norm_num
    simp only [e2, e3, e5, ite_false, one_mul]
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    have h6 : p ≠ 6 := by rintro rfl; exact absurd hp (by decide)
    have h7 : 7 ≤ p := by omega
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  calc (j + 1 + 1) ^ 2 * p ^ (j + 1) ≤ 5 * p * (p ^ j) ^ 2 := hA
    _ ≤ (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1) * (p - 1) ^ 2 * (p ^ j) ^ 2 := Nat.mul_le_mul_right _ hB
    _ = (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1) * (p ^ j * (p - 1)) ^ 2 := by ring

private lemma kC_b24_gms_c_prod (s : Finset ℕ) : ∏ p ∈ s, (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1) ≤ 80 := by
  have h1 : ∏ p ∈ s, (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1) = ∏ p ∈ s ∩ {2, 3, 5}, (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1) := by
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hn
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, not_and] at hn
    have := hn hp
    simp only [not_or] at this
    simp [this.1, this.2.1, this.2.2]
  have h2 : ∏ p ∈ s ∩ {2, 3, 5}, (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1) ∣ ∏ p ∈ ({2, 3, 5} : Finset ℕ), (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1) :=
    Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right
  have h3 : ∏ p ∈ ({2, 3, 5} : Finset ℕ), (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1) = 80 := by
    simp
  rw [h1]; rw [h3] at h2; exact Nat.le_of_dvd (by norm_num) h2

private lemma kC_b24_gms_tau_phi (n : ℕ) (hn : n ≠ 0) :
    n.divisors.card ^ 2 * n ≤ 80 * (Nat.totient n) ^ 2 := by
  rw [Nat.card_divisors hn, Nat.totient_eq_prod_factorization hn, Finsupp.prod,
    Nat.support_factorization]
  have e : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
    have := Nat.prod_factorization_pow_eq_self hn
    rwa [Finsupp.prod, Nat.support_factorization] at this
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  calc (∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ 2) * n
      = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ 2 * p ^ n.factorization p := by
        rw [Finset.prod_mul_distrib, e]
    _ ≤ _ := ?_
  clear e
  calc ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ 2 * p ^ n.factorization p
      ≤ ∏ p ∈ n.primeFactors, (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1) * (p ^ (n.factorization p - 1) * (p - 1)) ^ 2 := by
        apply Finset.prod_le_prod' 
        intro p hp
        exact kC_b24_gms_pp p _ (Nat.prime_of_mem_primeFactors hp)
          (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])))
    _ = (∏ p ∈ n.primeFactors, (if p = 2 then 10 else if p = 3 then 4 else if p = 5 then 2 else 1)) * ∏ p ∈ n.primeFactors, (p ^ (n.factorization p - 1) * (p - 1)) ^ 2 := Finset.prod_mul_distrib
    _ ≤ 80 * ∏ p ∈ n.primeFactors, (p ^ (n.factorization p - 1) * (p - 1)) ^ 2 :=
        Nat.mul_le_mul_right _ (kC_b24_gms_c_prod _)

private lemma kC_b24_gms_key (q x y : ℤ) (hq : 0 < q) (h : q ∣ x ^ 2 - y ^ 2) :
    q / (Int.gcd (y - x) q : ℤ) ∣ y + x := by
  have hd : 0 < Int.gcd (y - x) q := Int.gcd_pos_of_ne_zero_right _ hq.ne'
  have hcop := Int.gcd_div_gcd_div_gcd hd
  set d : ℤ := (Int.gcd (y - x) q : ℤ) with hd_def
  have hdpos : 0 < d := by rw [hd_def]; exact_mod_cast hd
  have h1 : (y - x) / d * d = y - x := Int.ediv_mul_cancel (Int.gcd_dvd_left _ _)
  have h2 : q / d * d = q := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have h3 : q / d * d ∣ (y - x) / d * (y + x) * d := by
    rw [h2, mul_right_comm, h1]
    have : x ^ 2 - y ^ 2 = -((y - x) * (y + x)) := by ring
    rw [this] at h; exact (dvd_neg).mp h
  have h4 : q / d ∣ (y - x) / d * (y + x) := (mul_dvd_mul_iff_right hdpos.ne').mp h3
  have hc : IsCoprime (q / d) ((y - x) / d) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hcop
  exact hc.dvd_of_dvd_mul_left h4

private lemma kC_b24_gms_inj (q x y y' : ℤ) (hq : 0 < q) (hx : IsCoprime q x)
    (hy : 0 ≤ y ∧ y < q) (hy' : 0 ≤ y' ∧ y' < q)
    (h : q ∣ x ^ 2 - y ^ 2) (h' : q ∣ x ^ 2 - y' ^ 2)
    (hg : Int.gcd (y - x) q = Int.gcd (y' - x) q) (hb : 2 * y < q ↔ 2 * y' < q) : y = y' := by
  have e1 := kC_b24_gms_key q x y hq h
  have e2 := kC_b24_gms_key q x y' hq h'
  rw [← hg] at e2
  set d : ℤ := (Int.gcd (y - x) q : ℤ) with hd_def
  have d1 : d ∣ y - x := Int.gcd_dvd_left _ _
  have d2 : d ∣ y' - x := by rw [hd_def, hg]; exact Int.gcd_dvd_left _ _
  have h2 : q / d * d = q := Int.ediv_mul_cancel (Int.gcd_dvd_right _ _)
  have dz : d ∣ y - y' := by have := dvd_sub d1 d2; rwa [sub_sub_sub_cancel_right] at this
  have ez : q / d ∣ y - y' := by have := dvd_sub e1 e2; rwa [add_sub_add_right_eq_sub] at this
  have k1 : q / d * d ∣ (y + x) * (y - y') := mul_dvd_mul e1 dz
  have k2 : q / d * d ∣ (y - y') * (y - x) := mul_dvd_mul ez d1
  rw [h2] at k1 k2
  have k3 : q ∣ (2 * (y - y')) * x := by
    have := dvd_sub k1 k2
    have e : (y + x) * (y - y') - (y - y') * (y - x) = (2 * (y - y')) * x := by ring
    rwa [e] at this
  have k4 : q ∣ 2 * (y - y') := hx.dvd_of_dvd_mul_right k3
  obtain ⟨k, hk⟩ := k4
  have kl : -2 < k := by
    by_contra hc; have hc := not_lt.mp hc; nlinarith
  have ku : k < 2 := by
    by_contra hc; have hc := not_lt.mp hc; nlinarith
  interval_cases k <;> omega

private lemma kC_b24_gms_fiber (q x : ℕ) (hq : 1 ≤ q) (hx : Nat.Coprime x q) :
    (((Finset.range q).filter (fun y => Nat.Coprime y q)).filter
      (fun y : ℕ => (q : ℤ) ∣ (x : ℤ) ^ 2 - (y : ℤ) ^ 2)).card ≤ 2 * q.divisors.card := by
  have hc : (((Finset.range q).filter (fun y => Nat.Coprime y q)).filter
      (fun y : ℕ => (q : ℤ) ∣ (x : ℤ) ^ 2 - (y : ℤ) ^ 2)).card ≤
      (q.divisors ×ˢ (Finset.univ : Finset Bool)).card := by
    apply Finset.card_le_card_of_injOn (fun y : ℕ => (Int.gcd ((y : ℤ) - x) q, decide (2 * y < q)))
    · intro y _
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ, and_true,
        Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      exact Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
    · intro y hy y' hy' he
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hy hy'
      simp only [Prod.mk.injEq, decide_eq_decide] at he
      have hqz : (0 : ℤ) < q := by exact_mod_cast hq
      have hxc : IsCoprime (q : ℤ) (x : ℤ) := Nat.isCoprime_iff_coprime.mpr hx.symm
      have := kC_b24_gms_inj q x y y' hqz hxc ⟨by positivity, by exact_mod_cast hy.1.1⟩
        ⟨by positivity, by exact_mod_cast hy'.1.1⟩ hy.2 hy'.2 he.1
        (by constructor <;> intro h <;> [exact_mod_cast he.2.mp (by exact_mod_cast h);
          exact_mod_cast he.2.mpr (by exact_mod_cast h)])
      exact_mod_cast this
  simpa [Finset.card_product, mul_comm] using hc

private lemma kC_b24_gms_ee_add (s t : ℝ) : U1534.ee (s + t) = U1534.ee s * U1534.ee t := by
  unfold U1534.ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma kC_b24_gms_conj (t : ℝ) : (starRingEnd ℂ) (U1534.ee t) = U1534.ee (-t) := by
  unfold U1534.ee; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal, map_ofNat]

private lemma kC_b24_gms_ee_nat_mul (n : ℕ) (t : ℝ) : U1534.ee (n * t) = U1534.ee t ^ n := by
  unfold U1534.ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma kC_b24_gms_ee_int (m : ℤ) : U1534.ee m = 1 := by
  unfold U1534.ee
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

private lemma kC_b24_gms_geom (q : ℕ) (hq : 1 ≤ q) (m : ℤ) :
    ∑ a ∈ Finset.Icc 1 q, U1534.ee ((m : ℝ) / q) ^ a = if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  set ζ := U1534.ee ((m : ℝ) / q) with hζ
  have hq0 : (q : ℝ) ≠ 0 := by have : (0:ℝ) < q := by exact_mod_cast hq
                               exact this.ne'
  have hζq : ζ ^ q = 1 := by
    rw [hζ, ← kC_b24_gms_ee_nat_mul, mul_div_cancel₀ _ hq0, kC_b24_gms_ee_int]
  have hI : Finset.Icc 1 q = Finset.Ico 1 (q + 1) := by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hI, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp_rw [pow_add, pow_one, ← Finset.mul_sum]
  split_ifs with hd
  · obtain ⟨n, hn⟩ := hd
    have : ζ = 1 := by
      rw [hζ, hn]; push_cast; rw [mul_div_cancel_left₀ _ hq0]; exact kC_b24_gms_ee_int n
    simp [this]
  · have hne : ζ ≠ 1 := by
      intro h1
      rw [hζ] at h1; unfold U1534.ee at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      apply hd
      refine ⟨n, ?_⟩
      have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : (((m : ℝ) / q : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hpi; rw [hn]; ring
      have h3 : ((m : ℝ) / q) = (n : ℝ) := by exact_mod_cast h2
      have h4 : (m : ℝ) = (q : ℝ) * n := by field_simp at h3; linarith
      exact_mod_cast h4
    rw [geom_sum_eq hne, hζq]; simp

private lemma kC_b24_gms_term (q a x y : ℕ) :
    U1534.ee (((a * x ^ 2 : ℕ) : ℝ) / q) * (starRingEnd ℂ) (U1534.ee (((a * y ^ 2 : ℕ) : ℝ) / q)) =
      U1534.ee ((((x : ℤ) ^ 2 - (y : ℤ) ^ 2 : ℤ) : ℝ) / q) ^ a := by
  rw [kC_b24_gms_conj, ← kC_b24_gms_ee_add, ← kC_b24_gms_ee_nat_mul]
  congr 1; push_cast; ring

private lemma kC_b24_gms_parseval (q : ℕ) (hq : 1 ≤ q) :
    ∑ a ∈ Finset.Icc 1 q, ‖U1534.gaussS q a‖ ^ 2 =
      ∑ x ∈ (Finset.range q).filter (fun x => Nat.Coprime x q),
        (q : ℝ) * ((((Finset.range q).filter (fun y => Nat.Coprime y q)).filter
          (fun y : ℕ => (q : ℤ) ∣ (x : ℤ) ^ 2 - (y : ℤ) ^ 2)).card : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  have hS : ∀ a, ((‖U1534.gaussS q a‖ : ℂ)) ^ 2 = U1534.gaussS q a * (starRingEnd ℂ) (U1534.gaussS q a) := by
    intro a
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  simp_rw [hS]
  unfold U1534.gaussS
  simp_rw [map_sum, Finset.sum_mul_sum, kC_b24_gms_term]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  simp_rw [kC_b24_gms_geom q hq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- PROVED. P0088 page 6 display 24 second line, the mean of the reduced quadratic
Gauss sums S(q, a) of page 3 display 8: the sum over 1 <= a <= q, (a, q) = 1, of
|S(q, a)|^2 / phi(q)^2 is << q^eta; here eta = 1/2. Split class HARD: needs
multiplicativity of S(q, a) in q and the prime power evaluation, or the
Parseval identity over a mod q with a count of square roots of unity. -/
private theorem kC_b24_gms : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q →
    ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      ‖U1534.gaussS q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) := by
  refine ⟨18, by norm_num, ?_⟩
  intro q hq
  have hφpos : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  set τ : ℝ := (q.divisors.card : ℝ) with hτ
  have h1 : ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
      ‖U1534.gaussS q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 ≤
      ∑ a ∈ Finset.Icc 1 q, ‖U1534.gaussS q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)
  have hU : ((Finset.range q).filter (fun x => Nat.Coprime x q)).card = Nat.totient q := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    apply Finset.filter_congr
    intro x _
    exact Nat.coprime_comm
  have h2 : ∑ a ∈ Finset.Icc 1 q, ‖U1534.gaussS q a‖ ^ 2 ≤
      (Nat.totient q : ℝ) * ((q : ℝ) * (2 * τ)) := by
    rw [kC_b24_gms_parseval q hq]
    calc _ ≤ ∑ x ∈ (Finset.range q).filter (fun x => Nat.Coprime x q), (q : ℝ) * (2 * τ) := by
          apply Finset.sum_le_sum
          intro x hx
          have hx' : Nat.Coprime x q := (Finset.mem_filter.mp hx).2
          have := kC_b24_gms_fiber q x hq hx'
          have : ((((Finset.range q).filter (fun y => Nat.Coprime y q)).filter
              (fun y : ℕ => (q : ℤ) ∣ (x : ℤ) ^ 2 - (y : ℤ) ^ 2)).card : ℝ) ≤ 2 * τ := by
            rw [hτ]; exact_mod_cast this
          exact mul_le_mul_of_nonneg_left this hqpos.le
      _ = _ := by rw [Finset.sum_const, hU, nsmul_eq_mul]
  have h3 : ∑ a ∈ Finset.Icc 1 q, ‖U1534.gaussS q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 ≤
      2 * q * τ / (Nat.totient q : ℝ) := by
    rw [← Finset.sum_div, div_le_div_iff₀ (by positivity) hφpos]
    calc _ ≤ (Nat.totient q : ℝ) * ((q : ℝ) * (2 * τ)) * (Nat.totient q : ℝ) :=
          mul_le_mul_of_nonneg_right h2 hφpos.le
      _ = _ := by ring
  have hτφ : τ ^ 2 * q ≤ 80 * (Nat.totient q : ℝ) ^ 2 := by
    rw [hτ]; exact_mod_cast kC_b24_gms_tau_phi q (by omega)
  have hτ0 : 0 ≤ τ := by positivity
  have h4 : 2 * q * τ / (Nat.totient q : ℝ) ≤ 18 * (q : ℝ) ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hφpos, ← Real.sqrt_eq_rpow]
    have hs := Real.sq_sqrt hqpos.le
    have hs0 := Real.sqrt_nonneg (q : ℝ)
    have hlhs : 0 ≤ 2 * q * τ := by positivity
    have hrhs : 0 ≤ 18 * Real.sqrt q * (Nat.totient q : ℝ) := by positivity
    have hk := mul_le_mul_of_nonneg_left hτφ (by positivity : (0:ℝ) ≤ 4 * q)
    have hφ2 : 0 ≤ (q : ℝ) * (Nat.totient q : ℝ) ^ 2 := by positivity
    refine (pow_le_pow_iff_left₀ hlhs hrhs two_ne_zero).mp ?_
    have e1 : (2 * q * τ) ^ 2 = 4 * q * (τ ^ 2 * q) := by ring
    have e2 : (18 * Real.sqrt q * (Nat.totient q : ℝ)) ^ 2 =
        324 * (Real.sqrt q) ^ 2 * (Nat.totient q : ℝ) ^ 2 := by ring
    rw [e1, e2, hs]
    nlinarith [hk, hφ2]
  linarith [h1, h3, h4]

/-- PROVED. P0088 page 4 display 15, the arcs M(q, a) with q <= P are pairwise
disjoint when the width parameter R = Q = H/P exceeds 2P, used in the first sum
of page 6 display 24. Split class EASY: |a q' - a' q| <= (q + q')/R < 1 and coprimality. -/
private theorem kC_b24_arcs_disjoint {P R : ℝ} (hR : 2 * P < R) {v w : ℕ × ℕ}
    (hv : v ∈ arcPairs P) (hw : w ∈ arcPairs P) {α : ℝ}
    (h1 : α ∈ arc R v) (h2 : α ∈ arc R w) : v = w := by
  obtain ⟨q, a⟩ := v
  obtain ⟨q2, a2⟩ := w
  simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hv hw
  simp only [arc, Set.mem_ofPred_eq] at h1 h2
  obtain ⟨⟨⟨hq1, hqP⟩, _⟩, _, hcop⟩ := hv
  obtain ⟨⟨⟨hq21, hq2P⟩, _⟩, _, hcop2⟩ := hw
  have hP0 : (0 : ℝ) ≤ P := by
    by_contra h
    push Not at h
    have : ⌊P⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    omega
  have hqle : (q : ℝ) ≤ P := le_trans (by exact_mod_cast hqP) (Nat.floor_le hP0)
  have hq2le : (q2 : ℝ) ≤ P := le_trans (by exact_mod_cast hq2P) (Nat.floor_le hP0)
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hRpos : 0 < R := by linarith
  have hkey : |((a2 : ℝ) * q - a * q2)| < 1 := by
    have e : ((a2 : ℝ) * q - a * q2) = q2 * (q * α - a) - q * (q2 * α - a2) := by ring
    rw [e]
    have hq0 : (0:ℝ) ≤ q := by positivity
    have hq20 : (0:ℝ) ≤ q2 := by positivity
    calc |(q2:ℝ) * (q * α - a) - q * (q2 * α - a2)|
        ≤ |(q2:ℝ) * (q * α - a)| + |(q:ℝ) * (q2 * α - a2)| := abs_sub _ _
      _ = q2 * |(q:ℝ) * α - a| + q * |(q2:ℝ) * α - a2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hq0, abs_of_nonneg hq20]
      _ ≤ q2 * R⁻¹ + q * R⁻¹ := by gcongr
      _ = (q2 + q) / R := by ring
      _ < 1 := by rw [div_lt_one hRpos]; linarith
  have hint : ((a2 * q : ℕ) : ℤ) - ((a * q2 : ℕ) : ℤ) = 0 := by
    have : |(((a2 * q : ℕ) : ℤ) - ((a * q2 : ℕ) : ℤ) : ℝ)| < 1 := by
      push_cast; exact hkey
    have h' : |((a2 * q : ℕ) : ℤ) - ((a * q2 : ℕ) : ℤ)| < 1 := by exact_mod_cast this
    rw [abs_lt] at h'
    omega
  have heq : a2 * q = a * q2 := by omega
  have hd1 : q ∣ q2 := by
    have : q ∣ a * q2 := ⟨a2, by rw [← heq]; ring⟩
    exact (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left this
  have hd2 : q2 ∣ q := by
    have : q2 ∣ a2 * q := ⟨a, by rw [heq]; ring⟩
    exact (Nat.Coprime.symm hcop2).dvd_of_dvd_mul_left this
  have hqq : q = q2 := Nat.dvd_antisymm hd1 hd2
  subst hqq
  have : a = a2 := by
    have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) heq
    omega
  subst this
  rfl

/-- PROVED. P0088 page 6 display 23: a point of M(q, a) with q <= P outside M0 has
|q alpha - a| > 1/Q0 = P^3/Y, Q0 = Y P^(-3) of display 14. M0 is written as
majorArcs (Y P^(-2)) P. Split class EASY. -/
private theorem kC_b24_off_M0 {Y P : ℝ} (hY : 0 < Y) (hP : 0 < P) {v : ℕ × ℕ} (hv : v ∈ arcPairs P)
    {α : ℝ} (hα : α ∉ majorArcs (Y * P ^ (-2 : ℤ)) P) :
    P ^ 3 / Y < |(v.1 : ℝ) * α - v.2| := by
  by_contra h
  push Not at h
  apply hα
  simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hv
  obtain ⟨⟨⟨h1, h2⟩, _⟩, _, hcop⟩ := hv
  have hinv : ((Y * P ^ (-2 : ℤ)) / P)⁻¹ = P ^ 3 / Y := by
    rw [zpow_neg, zpow_two]
    field_simp
  refine ⟨v.1, h1, ?_, (v.2 : ℤ), ?_, ?_⟩
  · exact le_trans (by exact_mod_cast h2) (Nat.floor_le hP.le)
  · exact Nat.isCoprime_iff_coprime.mpr hcop
  · rw [hinv]; push_cast; exact h

/-- PROVED. P0088 page 6 display 23 and the block range of display 24: for large X,
P = (log X)^B and Y = X^(7/12 + eps/2), one has 8 P^6 Y^(1/2) <= X^(7/18 + eps),
so H/P > 2P and P/H <= Y^(-1/2)/4 for H >= X^(7/18 + eps) P^(-4). Split class MEDIUM:
a power of log X against a power of X. -/
private theorem kC_b24_ev_large {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → 3 ≤ X ∧
      8 * (Real.log X ^ B) ^ 6 * Real.sqrt (windowY X ε) ≤ X ^ (7 / 18 + ε) := by
  have hlo := isLittleO_log_rpow_rpow_atTop (6 * B) (show (0:ℝ) < 7 / 72 by norm_num)
  have hb := hlo.bound (show (0:ℝ) < 1 / 8 by norm_num)
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 hb
  refine ⟨max X1 3, fun X hX => ?_⟩
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hX1' : 1 ≤ X := by linarith
  have hlog : 0 ≤ Real.log X := Real.log_nonneg hX1'
  refine ⟨hX3, ?_⟩
  have h := hX1 X ((le_max_left _ _).trans hX)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _)] at h
  have hpow : (Real.log X ^ B) ^ 6 = Real.log X ^ (6 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlog]; norm_num [mul_comm]
  have hsq : Real.sqrt (windowY X ε) = X ^ (7 / 24 + ε / 4) := by
    unfold windowY
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hXpos.le]; congr 1; ring
  have hmono : X ^ ((7:ℝ) / 72) ≤ X ^ (7 / 72 + 3 * ε / 4) :=
    Real.rpow_le_rpow_of_exponent_le hX1' (by linarith)
  have hsplit : X ^ (7 / 18 + ε) = X ^ (7 / 72 + 3 * ε / 4) * X ^ (7 / 24 + ε / 4) := by
    rw [← Real.rpow_add hXpos]; congr 1; ring
  rw [hpow, hsq, hsplit]
  have hpos : 0 ≤ X ^ (7 / 24 + ε / 4) := Real.rpow_nonneg hXpos.le _
  have : 8 * Real.log X ^ (6 * B) ≤ X ^ (7 / 72 + 3 * ε / 4) := by linarith
  exact mul_le_mul_of_nonneg_right this hpos

private theorem kC_b24_pw_T2sq {Y C β : ℝ} {T : ℂ} (hY : 0 < Y) (hC : 0 < C)
    (hβ : 0 < |β|) (h : ‖T‖ ≤ C * Real.sqrt Y / (1 + Y * |β|)) :
    ‖T‖ ^ 2 ≤ C ^ 2 / Y / β ^ 2 := by
  have h1 : ‖T‖ ≤ C * Real.sqrt Y / (Y * |β|) :=
    h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith))
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine h2.trans (le_of_eq ?_)
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hY.le, sq_abs]
  field_simp

/-- PROVED. P0088 page 6 display 24 first line, pointwise form. Off M0, with the arcs
disjoint and display 22 for T2 on every arc, |S2*(alpha)|^2 is at most the sum over
q, a of |S(q, a)|^2/phi(q)^2 C^2/(Y beta^2) on |beta| > P^3/(q Y), beta = alpha - a/q.
Class MEDIUM. -/
private theorem kC_b24_pw {Y H P C : ℝ} (hY : 0 < Y) (hP : 0 < P) (hC : 0 < C)
    (hRP : 2 * P < H / P)
    (hT2 : ∀ β : ℝ, |β| ≤ P / H → ‖T2 Y P β‖ ≤ C * Real.sqrt Y / (1 + Y * |β|))
    (α : ℝ) (hα : α ∉ majorArcs (Y * P ^ (-2 : ℤ)) P) :
    ‖S2star Y H P α‖ ^ 2 ≤
      ∑ v ∈ arcPairs P, Set.indicator
        {x : ℝ | P ^ 3 / ((v.1 : ℝ) * Y) < |x - (v.2 : ℝ) / v.1|}
        (fun x => ‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2 * (C ^ 2 / Y) /
          (x - (v.2 : ℝ) / v.1) ^ 2) α := by
  have hnn : ∀ v ∈ arcPairs P, 0 ≤ Set.indicator
        {x : ℝ | P ^ 3 / ((v.1 : ℝ) * Y) < |x - (v.2 : ℝ) / v.1|}
        (fun x => ‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2 * (C ^ 2 / Y) /
          (x - (v.2 : ℝ) / v.1) ^ 2) α := fun v _ =>
    Set.indicator_nonneg (fun x _ => by positivity) α
  by_cases hex : ∃ v0 ∈ arcPairs P, α ∈ arc (H / P) v0
  · obtain ⟨v0, hv0, hαv0⟩ := hex
    have hS : S2star Y H P α = U1534.gaussS v0.1 v0.2 / (Nat.totient v0.1 : ℂ) *
        T2 Y P (α - v0.2 / v0.1) := by
      unfold S2star
      rw [Finset.sum_eq_single v0]
      · exact Set.indicator_of_mem hαv0 _
      · intro v hv hne
        apply Set.indicator_of_notMem
        intro hαv
        exact hne (kC_b24_arcs_disjoint hRP hv hv0 hαv hαv0)
      · intro h; exact absurd hv0 h
    refine le_trans ?_ (Finset.single_le_sum hnn hv0)
    have hq1 : (1 : ℝ) ≤ v0.1 := by
      have h := hv0
      simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h
      exact_mod_cast h.1.1.1
    have hq0 : (0 : ℝ) < v0.1 := by linarith
    set q : ℝ := (v0.1 : ℝ) with hqdef
    set a : ℝ := (v0.2 : ℝ) with hadef
    set β : ℝ := α - a / q with hβdef
    have hqβ : q * α - a = q * β := by rw [hβdef]; field_simp
    have habsβ : |q * α - a| = q * |β| := by rw [hqβ, abs_mul, abs_of_pos hq0]
    have hHpos : 0 < H / P := by linarith
    have hβle : |β| ≤ P / H := by
      have h := hαv0
      simp only [arc, Set.mem_ofPred_eq] at h
      rw [← hqdef, ← hadef, habsβ, inv_div] at h
      have hPH : 0 ≤ P / H := by
        rw [← inv_div]; exact inv_nonneg.mpr hHpos.le
      nlinarith [abs_nonneg β]
    have hoff := kC_b24_off_M0 hY hP hv0 hα
    rw [← hqdef, ← hadef, habsβ] at hoff
    have hmem : P ^ 3 / (q * Y) < |β| := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hY] at hoff
      nlinarith
    have hβpos : 0 < |β| := lt_trans (by positivity) hmem
    rw [Set.indicator_of_mem (show α ∈ {x : ℝ | P ^ 3 / ((v0.1 : ℝ) * Y) <
        |x - (v0.2 : ℝ) / v0.1|} from hmem)]
    rw [hS]
    have hT := kC_b24_pw_T2sq hY hC hβpos (hT2 β hβle)
    have hφ : (0 : ℝ) < Nat.totient v0.1 := by
      exact_mod_cast Nat.totient_pos.mpr (by rw [hqdef] at hq0; exact_mod_cast hq0)
    rw [norm_mul, norm_div, Complex.norm_natCast, mul_pow, div_pow]
    calc ‖U1534.gaussS v0.1 v0.2‖ ^ 2 / (Nat.totient v0.1 : ℝ) ^ 2 * ‖T2 Y P β‖ ^ 2
        ≤ ‖U1534.gaussS v0.1 v0.2‖ ^ 2 / (Nat.totient v0.1 : ℝ) ^ 2 * (C ^ 2 / Y / β ^ 2) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = _ := by ring
  · push Not at hex
    have hS : S2star Y H P α = 0 := by
      unfold S2star
      exact Finset.sum_eq_zero fun v hv => Set.indicator_of_notMem (hex v hv) _
    rw [hS, norm_zero, sq, mul_zero]
    exact Finset.sum_nonneg hnn

private lemma kC_b24_tail_int_G {r K : ℝ} (hr : 0 < r) :
    Integrable (Set.indicator (Set.Ioi r) fun y : ℝ => K / y ^ 2) ∧
      ∫ y, Set.indicator (Set.Ioi r) (fun y : ℝ => K / y ^ 2) y = K / r := by
  have hI : IntegrableOn (fun y : ℝ => K * y ^ (-2 : ℝ)) (Set.Ioi r) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hr).const_mul K
  have heq : Set.EqOn (fun y : ℝ => K * y ^ (-2 : ℝ)) (fun y : ℝ => K / y ^ 2) (Set.Ioi r) := by
    intro y hy
    have hy0 : 0 < y := lt_trans hr hy
    simp only
    rw [Real.rpow_neg hy0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    ring
  refine ⟨(integrable_indicator_iff measurableSet_Ioi).2 (hI.congr_fun heq measurableSet_Ioi), ?_⟩
  rw [integral_indicator measurableSet_Ioi, ← setIntegral_congr_fun measurableSet_Ioi heq,
    integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hr]
  have : (-2:ℝ) + 1 = -1 := by norm_num
  rw [this, Real.rpow_neg_one]
  field_simp

/-- PROVED. P0088 page 6 display 24, the last integral: for r > 0 the function
K/(x - c)^2 on |x - c| > r is integrable with integral 2K/r. Split class MEDIUM. -/
private theorem kC_b24_tail_int {r K : ℝ} (hr : 0 < r) (c : ℝ) :
    Integrable (Set.indicator {x : ℝ | r < |x - c|} fun x => K / (x - c) ^ 2) ∧
      ∫ x, Set.indicator {x : ℝ | r < |x - c|} (fun x => K / (x - c) ^ 2) x = 2 * K / r := by
  obtain ⟨hGi, hGv⟩ := kC_b24_tail_int_G (K := K) hr
  set G := Set.indicator (Set.Ioi r) fun y : ℝ => K / y ^ 2 with hG
  have hF : ∀ y : ℝ, Set.indicator {y : ℝ | r < |y|} (fun y => K / y ^ 2) y = G y + G (-y) := by
    intro y
    simp only [hG, Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioi, neg_sq]
    rcases lt_or_ge r y with h | h
    · have : ¬ r < -y := by linarith
      rw [if_pos (lt_abs.2 (Or.inl h)), if_pos h, if_neg this]; ring
    · rcases lt_or_ge r (-y) with h' | h'
      · rw [if_pos (lt_abs.2 (Or.inr h')), if_neg (not_lt.2 h), if_pos h']; ring
      · have : ¬ r < |y| := not_lt.2 (abs_le.2 ⟨by linarith, h⟩)
        rw [if_neg this, if_neg (not_lt.2 h), if_neg (not_lt.2 h')]; ring
  have hfun : (Set.indicator {x : ℝ | r < |x - c|} fun x => K / (x - c) ^ 2) =
      fun x => (fun y => G y + G (-y)) (x - c) := by
    funext x
    show _ = G (x - c) + G (-(x - c))
    rw [← hF (x - c)]
    simp only [Set.indicator, Set.mem_ofPred_eq]
  have hHi : Integrable (fun y => G y + G (-y)) := hGi.add hGi.comp_neg
  rw [hfun]
  refine ⟨hHi.comp_sub_right c, ?_⟩
  rw [integral_sub_right_eq_self (fun y => G y + G (-y)) c, integral_add hGi hGi.comp_neg,
    integral_neg_eq_self, hGv]
  ring

private lemma kC_b24_asb_g10 :
    ‖U1534.gaussS 1 0‖ ^ 2 / (Nat.totient 1 : ℝ) ^ 2 = 1 := by
  simp [U1534.gaussS, U1534.ee]

private lemma kC_b24_asb_inner {P Cg : ℝ} (q : ℕ) (hq : 1 ≤ q) (hqN : q ≤ ⌊P⌋₊)
    (hG : ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ‖U1534.gaussS q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 ≤ Cg * (q : ℝ) ^ (1 / 2 : ℝ)) :
    ∑ a ∈ (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q),
      ‖U1534.gaussS q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 ≤
      Cg * (q : ℝ) ^ (1 / 2 : ℝ) + (if q = 1 then 1 else 0) := by
  set g : ℕ → ℝ := fun a => ‖U1534.gaussS q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 with hg
  set X := (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)
  have h1 : ∑ a ∈ (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q), g a
      = ∑ a ∈ (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q),
          (if Nat.Coprime a q then g a else 0) := by
    apply Finset.sum_congr rfl
    intro a ha
    simp only [Finset.mem_filter] at ha
    simp [ha.2.2]
  have h2 : ∑ a ∈ (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q),
          (if Nat.Coprime a q then g a else 0) ≤
        ∑ a ∈ insert 0 X, (if Nat.Coprime a q then g a else 0) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      rcases Nat.eq_zero_or_pos a with h | h
      · simp [h]
      · apply Finset.mem_insert_of_mem
        simp only [X, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨h, ha.2.1⟩, ha.2.2⟩
    · intro a _ _
      split_ifs <;> positivity
  have h0X : (0 : ℕ) ∉ X := by simp [X]
  rw [Finset.sum_insert h0X] at h2
  have h3 : ∑ a ∈ X, (if Nat.Coprime a q then g a else 0) = ∑ a ∈ X, g a := by
    apply Finset.sum_congr rfl
    intro a ha
    simp only [X, Finset.mem_filter] at ha
    simp [ha.2]
  have h4 : (if Nat.Coprime 0 q then g 0 else 0) = (if q = 1 then 1 else 0) := by
    simp only [Nat.coprime_zero_left]
    split_ifs with h
    · subst h; exact kC_b24_asb_g10
    · rfl
  rw [h3, h4] at h2
  rw [h1]
  linarith

/-- PROVED. P0088 page 6 display 24 last step: with the Gauss mean bound Cg q^(1/2)
over 1 <= a <= q, the sum over the arc pairs q <= P, 0 <= a <= q, of
q |S(q, a)|^2/phi(q)^2 is at most (Cg + 1) P^(5/2); the pair q = 1, a = 0 adds
at most 1. Split class EASY. -/
private theorem kC_b24_asb {P Cg : ℝ} (hP : 1 ≤ P) (hCg : 0 ≤ Cg)
    (hG : ∀ q : ℕ, 1 ≤ q →
      ∑ a ∈ (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q),
        ‖U1534.gaussS q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 ≤ Cg * (q : ℝ) ^ (1 / 2 : ℝ)) :
    ∑ v ∈ arcPairs P, (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) ≤
      (Cg + 1) * P ^ (5 / 2 : ℝ) := by
  set N := ⌊P⌋₊ with hN
  have hNP : (N : ℝ) ≤ P := Nat.floor_le (by linarith)
  have hP0 : 0 ≤ P := by linarith
  rw [arcPairs, Finset.sum_filter, Finset.sum_product]
  have step : ∀ q ∈ Finset.Icc 1 N,
      (∑ a ∈ Finset.range (N + 1), if a ≤ q ∧ Nat.Coprime a q then
        (q : ℝ) * (‖U1534.gaussS q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2) else 0) ≤
      Cg * P * P ^ (1 / 2 : ℝ) + (if q = 1 then 1 else 0) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hi := kC_b24_asb_inner (P := P) q hq.1 hq.2 (hG q hq.1)
    have hqP : (q : ℝ) ≤ P := le_trans (by exact_mod_cast hq.2) hNP
    have hq0 : (0 : ℝ) ≤ q := by positivity
    have hqs : (q : ℝ) ^ (1 / 2 : ℝ) ≤ P ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hq0 hqP (by norm_num)
    have hs0 : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by positivity
    calc (q : ℝ) * ∑ a ∈ (Finset.range (N + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q),
          ‖U1534.gaussS q a‖ ^ 2 / (Nat.totient q : ℝ) ^ 2
        ≤ (q : ℝ) * (Cg * (q : ℝ) ^ (1 / 2 : ℝ) + (if q = 1 then 1 else 0)) :=
          mul_le_mul_of_nonneg_left hi hq0
      _ ≤ Cg * P * P ^ (1 / 2 : ℝ) + (if q = 1 then 1 else 0) := by
          split_ifs with h
          · subst h
            simp only [Nat.cast_one, one_mul]
            have : Cg * (1 : ℝ) ^ (1 / 2 : ℝ) ≤ Cg * P * P ^ (1 / 2 : ℝ) := by
              rw [Real.one_rpow, mul_one]
              have h1 : (1 : ℝ) ≤ P ^ (1 / 2 : ℝ) := Real.one_le_rpow hP (by norm_num)
              have hCP : Cg ≤ Cg * P := by nlinarith
              nlinarith [mul_le_mul hCP h1 zero_le_one (by positivity)]
            linarith
          · simp only [add_zero]
            have := mul_le_mul hqs (le_refl Cg) hCg (by positivity)
            nlinarith [mul_le_mul hqP this (by positivity) hP0]
  refine (Finset.sum_le_sum step).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Finset.sum_ite_eq']
  have hP52 : P ^ (5 / 2 : ℝ) = P * P * P ^ (1 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
      Real.rpow_two, sq]
  have h1 : (1 : ℝ) ≤ P ^ (5 / 2 : ℝ) := Real.one_le_rpow hP (by norm_num)
  have hs : 0 ≤ P ^ (1 / 2 : ℝ) := by positivity
  simp only [nsmul_eq_mul, Nat.add_sub_cancel]
  have hA : (N : ℝ) * (Cg * P * P ^ (1 / 2 : ℝ)) ≤ P * (Cg * P * P ^ (1 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right hNP (by positivity)
  have hB : (if (1 : ℕ) ∈ Finset.Icc 1 N then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
  rw [hP52] at h1 ⊢
  nlinarith

/-- The first coordinate of an arc pair is at least one. -/
private theorem kC_b24_one_le {P : ℝ} {v : ℕ × ℕ} (hv : v ∈ arcPairs P) : 1 ≤ v.1 := by
  simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv
  exact hv.1.1.1

/-- The exact statement of the leaf S2star_minor_mean_square, P0088 page 6
display 24, from kC_b24_gms, kC_b24_ev_large, kC_b24_pw, kC_b24_tail_int
and kC_b24_asb, with display 22 for T2 as the hypothesis T2BoundProp, as in the
parent. No sorry of its own. -/
private theorem kC_b24_S2MS (h2 : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 → ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ β : ℝ, |β| ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
      ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤
        C * Real.sqrt (windowY X ε) / (1 + windowY X ε * |β|)) :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H (Real.log X ^ B) \
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B)),
          ‖S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
            C * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) := by
  intro B hB ε hε hε'
  obtain ⟨C, X1, hC, hT⟩ := h2 B hB ε hε hε'
  obtain ⟨Cg, hCg, hG⟩ := kC_b24_gms
  obtain ⟨X2, hL⟩ := kC_b24_ev_large hB hε
  refine ⟨2 * C ^ 2 * (Cg + 1), max X1 X2, by positivity, ?_⟩
  intro X H hX hlo _hhi
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : X2 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨hX3, hbig⟩ := hL X hX2
  have hXpos : 0 < X := by linarith
  have hlog1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  set P := Real.log X ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
  have hP : 0 < P := by linarith
  have hY1 : 1 ≤ Y := kC_windowY_ge_one (by linarith) hε
  have hY : 0 < Y := by linarith
  have hsY1 : 1 ≤ Real.sqrt Y := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hY1
  have hsY : 0 < Real.sqrt Y := by linarith
  -- H is at least 8 P^2 Y^(1/2)
  have hz : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have hH8 : 8 * P ^ 2 * Real.sqrt Y ≤ H := by
    refine le_trans ?_ hlo
    rw [hz]
    have h4 : 0 < P ^ 4 := by positivity
    rw [← div_eq_mul_inv, le_div_iff₀ h4]
    calc 8 * P ^ 2 * Real.sqrt Y * P ^ 4 = 8 * P ^ 6 * Real.sqrt Y := by ring
      _ ≤ _ := hbig
  have hHpos : 0 < H := lt_of_lt_of_le (by positivity) hH8
  have hRP : 2 * P < H / P := by
    rw [lt_div_iff₀ hP]
    nlinarith [mul_le_mul_of_nonneg_left hsY1 (by positivity : (0 : ℝ) ≤ 8 * P ^ 2)]
  have hPH : P / H ≤ 1 / (4 * Real.sqrt Y) := by
    rw [div_le_div_iff₀ hHpos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 4 * P * Real.sqrt Y)]
  have hT2 : ∀ β : ℝ, |β| ≤ P / H → ‖T2 Y P β‖ ≤ C * Real.sqrt Y / (1 + Y * |β|) :=
    fun β hβ => hT X hX1 β (hβ.trans hPH)
  -- the majorant
  set g : ℕ × ℕ → ℝ → ℝ := fun v => Set.indicator
    {x : ℝ | P ^ 3 / ((v.1 : ℝ) * Y) < |x - (v.2 : ℝ) / v.1|}
    (fun x => ‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2 * (C ^ 2 / Y) /
      (x - (v.2 : ℝ) / v.1) ^ 2) with hgdef
  have hr : ∀ v ∈ arcPairs P, 0 < P ^ 3 / ((v.1 : ℝ) * Y) := fun v hv => by
    have : (1 : ℝ) ≤ v.1 := by exact_mod_cast kC_b24_one_le hv
    positivity
  have hgi : ∀ v ∈ arcPairs P, Integrable (g v) := fun v hv =>
    (kC_b24_tail_int (hr v hv) _).1
  have hGi : Integrable (fun x => ∑ v ∈ arcPairs P, g v x) := integrable_finsetSum _ hgi
  have hg0 : ∀ v x, 0 ≤ g v x := fun v x =>
    Set.indicator_nonneg (fun x _ => by positivity) x
  set S : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P)
  have hSm : MeasurableSet S := measurableSet_Ioc.inter
    ((measurableSet_majorArcs H P).diff (measurableSet_majorArcs _ P))
  have hSI : S ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hSI).trans_lt measure_Ioc_lt_top).ne
  obtain ⟨m2, c2, b2⟩ := kC_b24_S2star_props Y H P
  have hfi : IntegrableOn (fun α => ‖S2star Y H P α‖ ^ 2) S := by
    refine (MemLp.of_bound (m2.norm.pow_const 2).aestronglyMeasurable (c2 ^ 2)
      (Filter.Eventually.of_forall fun α => ?_)).integrable le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (b2 α) 2
  -- step 1: pointwise majorant on S
  have step1 : (∫ α in S, ‖S2star Y H P α‖ ^ 2) ≤ ∫ α in S, ∑ v ∈ arcPairs P, g v α :=
    setIntegral_mono_on hfi hGi.integrableOn hSm fun α hα =>
      kC_b24_pw hY hP hC hRP hT2 α hα.2.2
  -- step 2: enlarge to the whole line
  have step2 : (∫ α in S, ∑ v ∈ arcPairs P, g v α) ≤ ∫ α, ∑ v ∈ arcPairs P, g v α :=
    setIntegral_le_integral hGi
      (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun v _ => hg0 v x)
  -- step 3: the tail integrals
  have step3 : (∫ α, ∑ v ∈ arcPairs P, g v α) =
      2 * C ^ 2 / P ^ 3 * ∑ v ∈ arcPairs P,
        (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) := by
    rw [integral_finsetSum _ hgi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(kC_b24_tail_int (hr v hv) _).2]
    have hq : (0 : ℝ) < v.1 := by
      have : (1 : ℝ) ≤ v.1 := by exact_mod_cast kC_b24_one_le hv
      linarith
    field_simp
  -- step 4: the arithmetic of display 24
  have step4 := kC_b24_asb hP1 hCg.le hG
  have hP3 : P ^ (5 / 2 : ℝ) / P ^ 3 = P ^ (-(1 / 2 : ℝ)) := by
    rw [show (P ^ 3 : ℝ) = P ^ (3 : ℝ) by norm_cast, ← Real.rpow_sub hP]
    norm_num
  calc (∫ α in S, ‖S2star Y H P α‖ ^ 2)
      ≤ 2 * C ^ 2 / P ^ 3 * ∑ v ∈ arcPairs P,
        (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) :=
        step1.trans (step2.trans step3.le)
    _ ≤ 2 * C ^ 2 / P ^ 3 * ((Cg + 1) * P ^ (5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left step4 (by positivity)
    _ = 2 * C ^ 2 * (Cg + 1) * (P ^ (5 / 2 : ℝ) / P ^ 3) := by ring
    _ = 2 * C ^ 2 * (Cg + 1) * P ^ (-(1 / 2 : ℝ)) := by rw [hP3]

/-! ### The leaf -/

/-- P0088 page 6 display 24, the mean square of the square model on the major arcs
outside the inner arcs, with display 22 for T2 supplied by `kC_t2_bound`. -/
private theorem kC_block_outer_model_mean_square :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 7 / 18 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            (majorArcs H (Real.log X ^ B) \
              majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B)),
          ‖S2star (windowY X ε) H (Real.log X ^ B) α‖ ^ 2) ≤
          C * (Real.log X ^ B) ^ (-(1 / 2 : ℝ)) :=
  kC_b24_S2MS kC_t2_bound



private theorem kC_widths_small {P H Y K : ℝ} (hP1 : 1 ≤ P) (hK : 4 * P ^ 6 ≤ K) (hKY : K ≤ Y)
    (hHlo : K * P ^ (-4 : ℤ) ≤ H) (hHhi : H ≤ Y * P ^ (-4 : ℤ)) :
    (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹ ∧
      P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1 ∧
      0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ := by
  have hP : 0 < P := by linarith
  have hP4 : 0 < P ^ 4 := by positivity
  have hP6 : 0 < P ^ 6 := by positivity
  have hKpos : 0 < K := by linarith
  have hY : 0 < Y := by linarith
  have e4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have e2 : P ^ (-2 : ℤ) = (P ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e4] at hHlo hHhi
  have hKH : K ≤ H * P ^ 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hP4] at hHlo; exact hHlo
  have hHY : H * P ^ 4 ≤ Y := by
    rw [← div_eq_mul_inv, le_div_iff₀ hP4] at hHhi; exact hHhi
  have hH : 0 < H := by
    by_contra h; push Not at h; nlinarith
  have hδe : (Y * P ^ (-2 : ℤ) / P)⁻¹ = P ^ 3 / Y := by
    rw [e2]; field_simp
  have hηe : (H / P)⁻¹ = P / H := inv_div H P
  rw [hδe, hηe]
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hp42 : P ^ 4 = P ^ 2 * P ^ 2 := by ring
  have hp6 : P ^ 6 = P ^ 2 * P ^ 4 := by ring
  refine ⟨?_, ?_, by positivity⟩
  · rw [div_le_div_iff₀ hY hH]
    have : P ^ 3 * H * P ^ 2 ≤ P * Y := by nlinarith
    nlinarith
  · have a1 : P * (P ^ 3 / Y) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hY]
      have : P * P ^ 3 = P ^ 4 := by ring
      rw [this]; nlinarith
    have a2 : P * (P / H) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hH]
      have : 4 * P ^ 2 * P ^ 4 ≤ H * P ^ 4 := by nlinarith
      have h4 : 4 * P ^ 2 ≤ H := le_of_mul_le_mul_right this hP4
      nlinarith
    rw [mul_add]; linarith


private theorem kC_low_theta_log_slack (B ε η r D K : ℝ)
    (hε : 0 < ε) (hr : r < 2 / 3 + η) (hK : 0 < K) :
    ∀ᶠ X : ℝ in Filter.atTop, 3 ≤ X ∧
      K * windowY X ε ^ r * Real.log X ^ D ≤
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) := by
  let s : ℝ := 7 / 12 + ε / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hgap : 0 < s * (2 / 3 + η - r) := mul_pos hs (sub_pos.mpr hr)
  have hsmall := (isLittleO_log_rpow_rpow_atTop (D + 4 * B) hgap).bound (inv_pos.mpr hK)
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), hsmall] with X hX hbound
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hL _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0.le _)] at hbound
  have hpow : (Real.log X ^ B) ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  refine ⟨hX, ?_⟩
  rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP 4), hpow]
  change K * (X ^ s) ^ r * Real.log X ^ D * Real.log X ^ (4 * B) ≤
    (X ^ s) ^ (2 / 3 + η)
  rw [← Real.rpow_mul hX0.le, ← Real.rpow_mul hX0.le]
  calc
    _ = X ^ (s * r) * (K * Real.log X ^ (D + 4 * B)) := by
      rw [Real.rpow_add hL]
      ring
    _ ≤ X ^ (s * r) * X ^ (s * (2 / 3 + η - r)) := by
      have h := mul_le_mul_of_nonneg_left hbound hK.le
      rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul] at h
      exact mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hX0.le _)
    _ = _ := by
      rw [← Real.rpow_add hX0]
      congr 1
      ring


private theorem kC_low_theta_major_widths (B ε η : ℝ) (hB : 0 ≤ B) (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ X : ℝ in Filter.atTop, 3 ≤ X ∧ ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      let Y := windowY X ε
      let P := Real.log X ^ B
      (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹ ∧
        P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1 ∧
        0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ ∧
        2 * P ^ (2 : ℕ) < H ∧ P / H ≤ 1 / (4 * Real.sqrt Y) := by
  filter_upwards [kC_low_theta_log_slack B ε η (1 / 2) (2 * B) 8 hε
    (by linarith) (by norm_num)] with X hx
  refine ⟨hx.1, fun H hlo hhi => ?_⟩
  let Y := windowY X ε
  let P := Real.log X ^ B
  let K := Y ^ (2 / 3 + η)
  have hX0 : 0 < X := by linarith [hx.1]
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith [hx.1]) (by positivity)
  have hY0 : 0 < Y := by linarith
  have hL1 := (Real.le_log_iff_exp_le hX0).2 (Real.exp_one_lt_three.le.trans hx.1)
  have hL : 0 < Real.log X := zero_lt_one.trans_le hL1
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB
  have hP0 : 0 < P := by linarith
  have hKY : K ≤ Y := (mul_le_mul_iff_left₀ (zpow_pos hP0 _)).1 (hlo.trans hhi)
  have hPpow : P ^ (2 : ℕ) = Real.log X ^ (2 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    congr 1
    push_cast
    ring
  have hmargin : 8 * Real.sqrt Y * P ^ (2 : ℕ) ≤ K * P ^ (-4 : ℤ) := by
    rw [Real.sqrt_eq_rpow, hPpow]
    exact hx.2
  have hroot1 : 1 ≤ Real.sqrt Y := by
    simpa using Real.sqrt_le_sqrt hY1
  have hK : 4 * P ^ (6 : ℕ) ≤ K := by
    have h := hmargin
    rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hP0 4)] at h
    calc
      4 * P ^ (6 : ℕ) ≤ 8 * Real.sqrt Y * P ^ (2 : ℕ) * P ^ (4 : ℕ) := by
        calc
          _ ≤ (8 * Real.sqrt Y) * P ^ (6 : ℕ) := by gcongr; linarith
          _ = _ := by ring
      _ ≤ K := h
  obtain ⟨hw, hsum, hw0⟩ := kC_widths_small hP1 hK hKY hlo hhi
  have hlarge : 8 * Real.sqrt Y * P ^ (2 : ℕ) ≤ H := hmargin.trans hlo
  have hH : 2 * P ^ (2 : ℕ) < H := by
    refine lt_of_lt_of_le ?_ hlarge
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  have hP2 : P ≤ P ^ (2 : ℕ) := by
    nlinarith [mul_nonneg hP0.le (sub_nonneg.mpr hP1)]
  have hdecay : P / H ≤ 1 / (4 * Real.sqrt Y) := by
    rw [div_le_div_iff₀ (by linarith : 0 < H) (by positivity : 0 < 4 * Real.sqrt Y), one_mul]
    calc
      _ = 4 * Real.sqrt Y * P := by ring
      _ ≤ 8 * Real.sqrt Y * P ^ (2 : ℕ) := by
        gcongr
        norm_num
      _ ≤ H := hlarge
  exact ⟨hw, hsum, hw0, hH, hdecay⟩


/-- Display 24 with its explicit arc width conditions. The positive
frequency decay of the square model is used only on these widths. -/
theorem outer_square_model_mean_square_of_width (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hεmax : ε ≤ 5 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop, ∀ H : ℝ,
      2 * (Real.log X ^ B) ^ (2 : ℕ) < H →
      Real.log X ^ B / H ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
      let Y := windowY X ε
      let P := Real.log X ^ B
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P),
        ‖S2star Y H P α‖ ^ 2) ≤ C * P ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, X0, hC, hT⟩ := kC_t2_bound_prop B hB ε hε hεmax
  obtain ⟨Cg, hCg, hG⟩ := kC_b24_gms
  refine ⟨2 * C ^ 2 * (Cg + 1), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), Filter.eventually_ge_atTop X0]
    with X hX3 hX0
  intro H hH hPH
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hXpos : 0 < X := by linarith
  have hlog1 := (Real.le_log_iff_exp_le hXpos).2 (Real.exp_one_lt_three.le.trans hX3)
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
  have hP : 0 < P := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hRP : 2 * P < H / P := by
    rw [lt_div_iff₀ hP]
    nlinarith
  have hT2 : ∀ β : ℝ, |β| ≤ P / H → ‖T2 Y P β‖ ≤ C * Real.sqrt Y / (1 + Y * |β|) :=
    fun β hβ => hT X hX0 β (hβ.trans hPH)
  -- the majorant
  set g : ℕ × ℕ → ℝ → ℝ := fun v => Set.indicator
    {x : ℝ | P ^ 3 / ((v.1 : ℝ) * Y) < |x - (v.2 : ℝ) / v.1|}
    (fun x => ‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2 * (C ^ 2 / Y) /
      (x - (v.2 : ℝ) / v.1) ^ 2) with hgdef
  have hr : ∀ v ∈ arcPairs P, 0 < P ^ 3 / ((v.1 : ℝ) * Y) := fun v hv => by
    have : (1 : ℝ) ≤ v.1 := by exact_mod_cast kC_b24_one_le hv
    positivity
  have hgi : ∀ v ∈ arcPairs P, Integrable (g v) := fun v hv =>
    (kC_b24_tail_int (hr v hv) _).1
  have hGi : Integrable (fun x => ∑ v ∈ arcPairs P, g v x) := integrable_finsetSum _ hgi
  have hg0 : ∀ v x, 0 ≤ g v x := fun v x =>
    Set.indicator_nonneg (fun x _ => by positivity) x
  set S : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P)
  have hSm : MeasurableSet S := measurableSet_Ioc.inter
    ((measurableSet_majorArcs H P).diff (measurableSet_majorArcs _ P))
  have hSI : S ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr ((measure_mono hSI).trans_lt measure_Ioc_lt_top).ne
  obtain ⟨m2, c2, b2⟩ := kC_b24_S2star_props Y H P
  have hfi : IntegrableOn (fun α => ‖S2star Y H P α‖ ^ 2) S := by
    refine (MemLp.of_bound (m2.norm.pow_const 2).aestronglyMeasurable (c2 ^ 2)
      (Filter.Eventually.of_forall fun α => ?_)).integrable le_rfl
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (b2 α) 2
  -- step 1: pointwise majorant on S
  have step1 : (∫ α in S, ‖S2star Y H P α‖ ^ 2) ≤ ∫ α in S, ∑ v ∈ arcPairs P, g v α :=
    setIntegral_mono_on hfi hGi.integrableOn hSm fun α hα =>
      kC_b24_pw hY hP hC hRP hT2 α hα.2.2
  -- step 2: enlarge to the whole line
  have step2 : (∫ α in S, ∑ v ∈ arcPairs P, g v α) ≤ ∫ α, ∑ v ∈ arcPairs P, g v α :=
    setIntegral_le_integral hGi
      (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun v _ => hg0 v x)
  -- step 3: the tail integrals
  have step3 : (∫ α, ∑ v ∈ arcPairs P, g v α) =
      2 * C ^ 2 / P ^ 3 * ∑ v ∈ arcPairs P,
        (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) := by
    rw [integral_finsetSum _ hgi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(kC_b24_tail_int (hr v hv) _).2]
    have hq : (0 : ℝ) < v.1 := by
      have : (1 : ℝ) ≤ v.1 := by exact_mod_cast kC_b24_one_le hv
      linarith
    field_simp
  -- step 4: the arithmetic of display 24
  have step4 := kC_b24_asb hP1 hCg.le hG
  have hP3 : P ^ (5 / 2 : ℝ) / P ^ 3 = P ^ (-(1 / 2 : ℝ)) := by
    rw [show (P ^ 3 : ℝ) = P ^ (3 : ℝ) by norm_cast, ← Real.rpow_sub hP]
    norm_num
  calc (∫ α in S, ‖S2star Y H P α‖ ^ 2)
      ≤ 2 * C ^ 2 / P ^ 3 * ∑ v ∈ arcPairs P,
        (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) :=
        step1.trans (step2.trans step3.le)
    _ ≤ 2 * C ^ 2 / P ^ 3 * ((Cg + 1) * P ^ (5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left step4 (by positivity)
    _ = 2 * C ^ 2 * (Cg + 1) * (P ^ (5 / 2 : ℝ) / P ^ 3) := by ring
    _ = 2 * C ^ 2 * (Cg + 1) * P ^ (-(1 / 2 : ℝ)) := by rw [hP3]


private theorem kC_low_theta_outer_model_mean_square (B ε η : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hεmax : ε ≤ 5 / 6) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop, ∀ H : ℝ,
      windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      let Y := windowY X ε
      let P := Real.log X ^ B
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P),
        ‖S2star Y H P α‖ ^ 2) ≤ C * P ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hcore⟩ := outer_square_model_mean_square_of_width B ε hB hε hεmax
  refine ⟨C, hC, ?_⟩
  filter_upwards [kC_low_theta_major_widths B ε η hB.le hε hη, hcore] with X hWidth hcore
  intro H hlo hhi
  obtain ⟨_, _, _, hH, hPH⟩ := hWidth.2 H hlo hhi
  exact hcore H hH hPH


/-! ### Private helpers of BlockMajorModels628, restated here because they are private
there and this file needs them below.  Statements unchanged. -/

private theorem kA_fourier_shift_memLp_top (k : ℤ) (c : ℝ) :
    MemLp (fun α : ℝ => fourier k ((α - c : ℝ) : AddCircle (1 : ℝ))) ⊤ volume := by
  apply memLp_top_of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall (fun α => by simp [fourier_apply, Circle.norm_coe])

private theorem kA_T1_memLp_top (X Y c : ℝ) : MemLp (fun α => T1 X Y (α - c)) ⊤ volume := by
  unfold T1
  exact memLp_finsetSum _ (fun m _ => (kA_fourier_shift_memLp_top (m : ℤ) c).const_mul _)

private theorem kA_measurableSet_arc (R : ℝ) (v : ℕ × ℕ) : MeasurableSet (arc R v) := by
  unfold arc
  exact measurableSet_le (by fun_prop) measurable_const

private theorem kA_S1star_memLp_top (X Y H P : ℝ) : MemLp (S1star X Y H P) ⊤ volume := by
  unfold S1star
  exact memLp_finsetSum _ (fun v _ =>
    ((kA_T1_memLp_top X Y (v.2 / v.1)).const_mul _).indicator
      (kA_measurableSet_arc (H / P) v).nullMeasurableSet)






/-- Finite Dirichlet identity, auxiliary for P0088 page 7 before display 27. -/
private theorem kA_kernelDirichlet_mul_sin (N : ℕ) (t : ℝ) :
    Real.sin (π * t) * (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t = Real.sin ((2 * (N : ℝ) + 1) * π * t) := by
  have h := Real.sin_mul_sum_cos (N + 1) (2 * π * t) 0
  have he1 : 2 * π * t / 2 = π * t := by ring
  have he2 : (((N + 1 : ℕ) : ℝ) * (2 * π * t) / 2) = ((N : ℝ) + 1) * π * t := by push_cast; ring
  have he3 : ((((N + 1 : ℕ) : ℝ) - 1) * (2 * π * t) / 2 + 0) = (N : ℝ) * π * t := by push_cast; ring
  have hs : (∑ i ∈ Finset.range (N + 1), Real.cos ((2 * π * t) * i + 0)) =
      ∑ i ∈ Finset.range (N + 1), Real.cos (2 * π * (i : ℝ) * t) := by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    ring
  rw [he1, he2, he3, hs] at h
  have hp : 2 * Real.sin (((N : ℝ) + 1) * π * t) * Real.cos ((N : ℝ) * π * t) =
      Real.sin ((2 * (N : ℝ) + 1) * π * t) + Real.sin (π * t) := by
    rw [Real.two_mul_sin_mul_cos]
    rw [add_comm (Real.sin _) (Real.sin _)]
    congr 1 <;> congr 1 <;> ring
  dsimp only []
  nlinarith [hp]

/-- The finite kernel is continuous. -/
private theorem kA_kernelDirichlet_continuous (N : ℕ) : Continuous ((fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N) := by
  dsimp only []
  fun_prop

/-- The finite kernel is bounded by three times its positive index count. -/
private theorem kA_kernelDirichlet_abs_le (N : ℕ) (t : ℝ) :
    |(fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t| ≤ 3 * ((N : ℝ) + 1) := by
  let S := ∑ i ∈ Finset.range (N + 1), Real.cos (2 * π * (i : ℝ) * t)
  have hs : |S| ≤ (N : ℝ) + 1 := by
    calc
      _ ≤ ∑ i ∈ Finset.range (N + 1), |Real.cos (2 * π * (i : ℝ) * t)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (N + 1), (1 : ℝ) :=
        Finset.sum_le_sum (fun i hi => Real.abs_cos_le_one _)
      _ = (N : ℝ) + 1 := by simp
  have hh : |2 * S - 1| ≤ 2 * |S| + 1 := by
    simpa only [Real.norm_eq_abs, abs_mul, abs_two, abs_one] using (norm_sub_le (2 * S) (1 : ℝ))
  change |2 * S - 1| ≤ _
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- The zeroth symmetric mass is the constant Fourier coefficient. -/
private theorem kA_kernelMass_zero (b : ℝ) : (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b 0 = 1 - 2 * b := by
  simp [intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Oscillatory sine integrals have the elementary reciprocal frequency bound. -/
private theorem kA_sine_integral_bound (c a d : ℝ) (hc : 0 < c) :
    |∫ t in a..d, Real.sin (c * t)| ≤ 2 / c := by
  have h := intervalIntegral.mul_integral_comp_mul_left (f := Real.sin) c (a := a) (b := d)
  rw [integral_sin] at h
  have he : |c * ∫ t in a..d, Real.sin (c * t)| ≤ 2 := by
    rw [h, abs_le]
    constructor <;> nlinarith [Real.neg_one_le_cos (c*a), Real.cos_le_one (c*a),
      Real.neg_one_le_cos (c*d), Real.cos_le_one (c*d)]
  rw [abs_mul, abs_of_pos hc] at he
  apply (le_div_iff₀ hc).2
  nlinarith

/-- The symmetric finite kernel mass decays past the arc endpoint. -/
private theorem kA_kernelMass_decay (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N| ≤ 2 / (b * ((N : ℝ) + 1)) := by
  let c : ℝ := (2 * (N : ℝ) + 1) * π
  have hc : 0 < c := by dsimp [c]; positivity
  have hs (t : ℝ) (ht : t ∈ Set.Icc b (1/2 : ℝ)) : 2*b ≤ Real.sin (π*t) := by
    have hh := Real.mul_le_sin (x := π*t) (by apply mul_nonneg Real.pi_pos.le; linarith [ht.1])
      (by nlinarith [ht.2, Real.pi_pos])
    have he : 2/π * (π*t) = 2*t := by field_simp
    rw [he] at hh
    linarith [ht.1]
  have hf : AntitoneOn (fun t : ℝ => 1 / Real.sin (π*t)) (Set.Icc b (1/2 : ℝ)) := by
    intro x hx y hy hxy
    apply one_div_le_one_div_of_le (by nlinarith [hs x hx])
    apply Real.monotoneOn_sin
    · constructor <;> nlinarith [hx.1, hx.2, Real.pi_pos]
    · constructor <;> nlinarith [hy.1, hy.2, Real.pi_pos]
    · exact mul_le_mul_of_nonneg_left hxy Real.pi_pos.le
  have hg : IntervalIntegrable (fun t : ℝ => Real.sin (c*t)) volume b (1/2 : ℝ) :=
    (by fun_prop : Continuous (fun t : ℝ => Real.sin (c*t))).intervalIntegrable _ _
  obtain ⟨ξ, hξ, hξb⟩ :=
    exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn hb'
      (by norm_num [show π*(1/2 : ℝ) = π/2 by ring, Real.sin_pi_div_two] : 0 ≤ 1 / Real.sin (π*(1/2 : ℝ))) hf hg
  have hid : (∫ t in b..(1/2 : ℝ), (1 / Real.sin (π*t)) • Real.sin (c*t)) =
      ∫ t in b..(1/2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc b (1/2 : ℝ) := by simpa only [Set.uIcc_of_le hb'] using ht
    have hst : Real.sin (π*t) ≠ 0 := ne_of_gt (by nlinarith [hs t ht'])
    change (1 / Real.sin (π*t)) * Real.sin (c*t) = _
    have hi := kA_kernelDirichlet_mul_sin N t
    dsimp [c]
    rw [← hi]
    field_simp
  rw [hid, Real.norm_eq_abs, Real.norm_eq_abs] at hξb
  have hsb : 2*b ≤ Real.sin (π*b) := hs b ⟨le_rfl, hb'⟩
  have hrec : 1 / Real.sin (π*b) ≤ 1 / (2*b) :=
    one_div_le_one_div_of_le (by positivity) hsb
  have hi : |∫ t in b..(1/2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t| ≤ 1/(2*b) * (2/c) := by
    exact hξb.trans (mul_le_mul hrec (kA_sine_integral_bound c b ξ hc)
      (abs_nonneg _) (by positivity))
  dsimp only []
  rw [abs_mul, abs_two]
  have hpi : 1 ≤ π := le_trans (by norm_num : (1:ℝ) ≤ 3) Real.pi_gt_three.le
  have hn : (N : ℝ) + 1 ≤ c := by dsimp [c]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hrec' := one_div_le_one_div_of_le (by positivity : 0 < (N : ℝ)+1) hn
  have he : 2 * (1 / (2*b) * (2/c)) = 2/b * (1/c) := by field_simp
  calc
    _ ≤ 2 * (1/(2*b) * (2/c)) := mul_le_mul_of_nonneg_left hi (by norm_num)
    _ = 2/b * (1/c) := he
    _ ≤ 2/b * (1/((N:ℝ)+1)) := mul_le_mul_of_nonneg_left hrec' (by positivity)
    _ = _ := by field_simp

/-- The symmetric finite kernel mass has a uniform absolute bound. -/
private theorem kA_kernelMass_bounded (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N| ≤ 8 := by
  by_cases hN : N = 0
  · subst N
    rw [kA_kernelMass_zero, abs_le]
    constructor <;> linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hN)
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ' : δ ≤ 1/2 := by dsimp [δ]; apply (div_le_iff₀ (by positivity)).2; linarith
  by_cases hbd : δ ≤ b
  · have hh := kA_kernelMass_decay b N hb hb'
    have hbn : 1 ≤ b * ((N : ℝ) + 1) := by
      have hd : δ * ((N : ℝ) + 1) = 1 := by dsimp [δ]; field_simp
      nlinarith [mul_le_mul_of_nonneg_right hbd (by positivity : 0 ≤ (N : ℝ)+1)]
    have hh' : 2 / (b * ((N : ℝ) + 1)) ≤ 2 := by
      apply (div_le_iff₀ (by positivity)).2; linarith
    linarith
  · have hbd' : b ≤ δ := le_of_not_ge hbd
    have hint (x y : ℝ) : IntervalIntegrable ((fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N) volume x y :=
      (kA_kernelDirichlet_continuous N).intervalIntegrable _ _
    have he : (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N = 2 * (∫ t in b..δ, (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t) + (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) δ N := by
      dsimp only []
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint b δ) (hint δ (1/2))]
      ring
    have hi : |∫ t in b..δ, (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t| ≤ 3 * ((N : ℝ)+1) * (δ-b) := by
      have hh := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := b) (b := δ) (fun t _ => (show ‖(fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t‖ ≤ 3*((N:ℝ)+1) by
          simpa only [Real.norm_eq_abs] using kA_kernelDirichlet_abs_le N t))
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hbd')] using hh
    have hm : |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) δ N| ≤ 2 := by
      have hh := kA_kernelMass_decay δ N hδ hδ'
      have hd : δ * ((N : ℝ) + 1) = 1 := by dsimp [δ]; field_simp
      simpa only [hd, div_one] using hh
    have hd : ((N : ℝ)+1) * δ = 1 := by dsimp [δ]; field_simp
    rw [he]
    calc
      _ ≤ |2 * (∫ t in b..δ, (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t)| + |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) δ N| := abs_add_le _ _
      _ ≤ 2 * (3*((N:ℝ)+1)*(δ-b)) + 2 := by
        rw [abs_mul, abs_two]
        nlinarith
      _ ≤ 8 := by nlinarith [mul_nonneg (by positivity : 0 ≤ (N:ℝ)+1) hb.le]

/-- The symmetric finite kernel mass has both uniform size and endpoint decay. -/
private theorem kA_kernelMass_min_bound (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    |(fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N| ≤ 8 * min 1 (1 / (b * ((N : ℝ) + 1))) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 8)]
  apply le_min
  · simpa using kA_kernelMass_bounded b N hb hb'
  · have hh := kA_kernelMass_decay b N hb hb'
    have hp : 0 ≤ 1 / (b * ((N : ℝ)+1)) := by positivity
    have he : 2 / (b * ((N:ℝ)+1)) = 2 * (1 / (b * ((N:ℝ)+1))) := by ring
    rw [he] at hh
    linarith

/-- Adding a frequency adds its two equal Fourier coefficients to the mass. -/
private theorem kA_kernelMass_succ (b : ℝ) (N : ℕ) :
    (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b (N+1) = (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N + 2 * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (N+1 : ℕ) := by
  have hd (t : ℝ) : (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) (N+1) t = (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N t +
      2 * Real.cos (2*π*((N+1:ℕ):ℝ)*t) := by
    dsimp only []
    rw [Finset.sum_range_succ]
    ring
  have hc : (2*π*((N+1:ℕ):ℝ)) ≠ 0 := by positivity
  have hcos := intervalIntegral.mul_integral_comp_mul_left (f := Real.cos)
    (2*π*((N+1:ℕ):ℝ)) (a := b) (b := (1/2:ℝ))
  rw [integral_cos] at hcos
  have he : 2*π*((N+1:ℕ):ℝ)*(1/2:ℝ) = ((N+1:ℕ):ℝ)*π := by ring
  rw [he, Real.sin_nat_mul_pi] at hcos
  have hik : IntervalIntegrable ((fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) N) volume b (1/2:ℝ) :=
    (kA_kernelDirichlet_continuous N).intervalIntegrable _ _
  have hic : IntervalIntegrable (fun t : ℝ => 2 * Real.cos (2*π*((N+1:ℕ):ℝ)*t)) volume b (1/2:ℝ) :=
    (by fun_prop : Continuous (fun t : ℝ => 2 * Real.cos (2*π*((N+1:ℕ):ℝ)*t))).intervalIntegrable _ _
  have hkb : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (N+1 : ℕ) = -Real.sin (2*π*((N+1:ℕ):ℝ)*b) / (π*((N+1:ℕ):ℝ)) := by
    simp [Nat.cast_add, Nat.cast_one, show (N:ℤ)+1 ≠ 0 by omega, neg_div]
  dsimp only []
  simp_rw [hd]
  have hkb2 := hkb; dsimp only [] at hkb2; rw [intervalIntegral.integral_add hik hic, intervalIntegral.integral_const_mul, hkb2]
  have hn : (π*((N+1:ℕ):ℝ)) ≠ 0 := by positivity
  field_simp
  nlinarith [hcos]

/-- The mass is exactly the finite symmetric coefficient sum. -/
private theorem kA_kernelMass_eq_sum (b : ℝ) (N : ℕ) :
    (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) b N = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b 0 + 2 * ∑ i ∈ Finset.range N, (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (i+1 : ℕ) := by
  induction N with
  | zero => simp [kA_kernelMass_zero]; ring
  | succ N ih => rw [kA_kernelMass_succ, Finset.sum_range_succ, ih]; ring

/-- A symmetric finite sum of the paper's kernel has endpoint decay. -/
private theorem kA_kernel_symmetric_sum_bound (b : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b 0 + 2 * ∑ i ∈ Finset.range N, (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (i+1 : ℕ)| ≤
      8 * min 1 (1 / (b * ((N : ℝ) + 1))) := by
  rw [← kA_kernelMass_eq_sum]
  exact kA_kernelMass_min_bound b N hb hb'








/-- PROVED. Swap of the two sums and the triangle inequality. -/
private theorem kA_kernel_sum_swap (X Y z b : ℝ) (n : ℕ) :
    |∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        1 / Real.log (m1 : ℝ) * f2Weight z (m2 : ℝ) *
          (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))| ≤
      ∑ m2 ∈ squareWindow Y, |f2Weight z (m2 : ℝ)| * |(fun (X Y b : ℝ) (n m2 : ℕ) => ∑ m1 ∈ primeWindow X Y, 1 / Real.log (m1 : ℝ) * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) X Y b n m2| := by
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun m2 _ => ?_))
  rw [← abs_mul]; dsimp only []; rw [Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m1 _ => ?_
  ring



/-- PROVED. Spacing of squares: (m' - m) 2m at most m'^2 - m^2 for m at most m'. -/
private theorem kA_sq_gap (m m' : ℕ) (h : m ≤ m') :
    ((m' : ℝ) - m) * (2 * m) ≤ (m' : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
  have h' : (m : ℝ) ≤ m' := by exact_mod_cast h
  nlinarith [sq_nonneg ((m' : ℝ) - m)]

/-- PROVED. The decay weight is at most one. -/
private theorem kA_edgeDecay_le_one (X Y b : ℝ) (n m2 : ℕ) : (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 ≤ 1 :=
  min_le_left _ _

/-- PROVED. The decay weight is nonnegative for b at least zero. -/
private theorem kA_edgeDecay_nonneg (X Y b : ℝ) (n m2 : ℕ) (hb : 0 ≤ b) : 0 ≤ (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 := by
  dsimp only []
  refine le_min zero_le_one (div_nonneg zero_le_one (mul_nonneg hb ?_))
  exact add_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) zero_le_one

/-- PROVED. Product to sum: 2 sin x sin y = cos (x - y) - cos (x + y). -/
private theorem kA_two_sin_mul_sin (x y : ℝ) : 2 * Real.sin x * Real.sin y =
    Real.cos (x - y) - Real.cos (x + y) := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- PROVED. Telescoping: 2 sin x times the sum over j below N of sin 2 (M + j) x equals
cos (2M - 1) x minus cos (2 (M + N) - 1) x. -/
private theorem kA_two_sin_mul_sum_sin (x M : ℝ) (N : ℕ) :
    2 * Real.sin x * ∑ j ∈ Finset.range N, Real.sin (2 * (M + j) * x) =
      Real.cos ((2 * M - 1) * x) - Real.cos ((2 * (M + N) - 1) * x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih, kA_two_sin_mul_sin]
    have h1 : x - 2 * (M + N) * x = -((2 * (M + N) - 1) * x) := by ring
    have h2 : x + 2 * (M + N) * x = (2 * (M + ((N + 1 : ℕ) : ℝ)) - 1) * x := by
      push_cast; ring
    rw [h1, h2, Real.cos_neg]; ring

/-- PROVED. Abel summation input: |sin x| times |sum over j below N of sin 2 (M + j) x| is at
most one. With x = pi b this bounds partial sums of sin 2 pi k b by 1/sin pi b. -/
private theorem kA_abs_sin_mul_sum_le (x M : ℝ) (N : ℕ) :
    |Real.sin x| * |∑ j ∈ Finset.range N, Real.sin (2 * (M + j) * x)| ≤ 1 := by
  have h := kA_two_sin_mul_sum_sin x M N
  set S := ∑ j ∈ Finset.range N, Real.sin (2 * (M + j) * x)
  have hb : |2 * Real.sin x * S| ≤ 2 := by
    rw [h, abs_le]
    have a1 := Real.neg_one_le_cos ((2 * M - 1) * x)
    have a2 := Real.cos_le_one ((2 * M - 1) * x)
    have a3 := Real.neg_one_le_cos ((2 * (M + N) - 1) * x)
    have a4 := Real.cos_le_one ((2 * (M + N) - 1) * x)
    constructor <;> linarith
  rw [abs_mul, abs_mul, abs_two] at hb
  linarith

/-- PROVED. Partial sums of sin 2 pi k b over any run of consecutive k are at most 1/(2b) for
0 < b at most 1/2, by kA_abs_sin_mul_sum_le and Jordan's inequality sin pi b at least 2b. -/
private theorem kA_abs_sum_sin_le (b M : ℝ) (N : ℕ) (hb : 0 < b) (hb' : b ≤ 1 / 2) :
    |∑ j ∈ Finset.range N, Real.sin (2 * (M + j) * (π * b))| ≤ 1 / (2 * b) := by
  have hpi := Real.pi_pos
  have hs : 2 * b ≤ Real.sin (π * b) := by
    have h0 := Real.mul_le_sin (x := π * b) (by positivity) (by nlinarith)
    have e : 2 / π * (π * b) = 2 * b := by field_simp
    linarith
  have h := kA_abs_sin_mul_sum_le (π * b) M N
  set S := ∑ j ∈ Finset.range N, Real.sin (2 * (M + j) * (π * b))
  rw [abs_of_pos (by linarith : 0 < Real.sin (π * b))] at h
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg S)]

/-- PROVED. The kernel at zero is 1 - 2b. -/
private theorem kA_Kb_zero (b : ℝ) : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b 0 = 1 - 2 * b := by
  simp

/-- PROVED. Away from zero the kernel is -sin(2 pi k b)/(pi k), of size at most 1/(pi |k|). -/
private theorem kA_Kb_abs_le (b : ℝ) (k : ℤ) (hk : k ≠ 0) : |(fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b k| ≤ 1 / (π * |(k : ℝ)|) := by
  have hpi := Real.pi_pos
  have hk' : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
  have e : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b k = -(Real.sin (2 * π * (k : ℝ) * b) / (π * (k : ℝ))) := by
    simp [hk]
  rw [e, abs_neg, abs_div, abs_mul, abs_of_pos hpi]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)




/-- PROVED. For e at most z0 at most sqrt u, the integral of 1/(t log t log(u/t)) over
[z0, sqrt u] is at most 1/log z0. -/
private theorem kA_f2_integral_le (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    ∫ t in z0..Real.sqrt u, 1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / Real.log z0 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  set L := Real.log z0
  set M := Real.log (Real.sqrt u)
  have hLM : 0 < L * M := by nlinarith
  have hpt : ∀ t ∈ Set.Icc z0 (Real.sqrt u),
      1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / (L * M) * (1 / t) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hz0 ht.1
    have h1 : L ≤ Real.log t := Real.log_le_log hz0 ht.1
    have hut : Real.sqrt u ≤ u / t := by
      rw [le_div_iff₀ ht0]
      have hs := Real.mul_self_sqrt hu.le
      nlinarith [ht.2]
    have h2 : M ≤ Real.log (u / t) := Real.log_le_log hsu hut
    have hk : t * L * M ≤ t * Real.log t * Real.log (u / t) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 ht0.le) h2 (by linarith)
        (mul_nonneg ht0.le (by linarith))
    calc 1 / (t * Real.log t * Real.log (u / t)) ≤ 1 / (t * L * M) :=
          one_div_le_one_div_of_le (mul_pos (mul_pos ht0 (by linarith)) (by linarith)) hk
      _ = 1 / (L * M) * (1 / t) := by field_simp
  have hg : IntervalIntegrable (fun t : ℝ => 1 / (L * M) * (1 / t)) MeasureTheory.volume
      z0 (Real.sqrt u) := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (continuousOn_const.div continuousOn_id ?_)
    intro x hx
    rw [Set.uIcc_of_le hzu] at hx
    exact ne_of_gt (lt_of_lt_of_le hz0 hx.1)
  have hint : ∫ t in z0..Real.sqrt u, 1 / (L * M) * (1 / t) ≤ 1 / L := by
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hz0 hsu,
      Real.log_div hsu.ne' hz0.ne']
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hLM (by linarith)]
    nlinarith
  by_cases hf : IntervalIntegrable (fun t : ℝ => 1 / (t * Real.log t * Real.log (u / t)))
      MeasureTheory.volume z0 (Real.sqrt u)
  · exact (intervalIntegral.integral_mono_on hzu hf hg hpt).trans hint
  · rw [intervalIntegral.integral_undef hf]
    exact div_nonneg zero_le_one (by linarith)

/-- PROVED. For e at most z0 at most sqrt u, f2Weight z0 u is at most 2. -/
private theorem kA_f2Weight_le_two (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    f2Weight z0 u ≤ 2 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  have hlu : 1 ≤ Real.log u := by
    rw [Real.log_sqrt hu.le] at hM; linarith
  have h1 : 1 / Real.log u ≤ 1 := by rw [div_le_one (by linarith)]; exact hlu
  have h2 : 1 / Real.log z0 ≤ 1 := by rw [div_le_one (by linarith)]; exact hL
  have h3 := kA_f2_integral_le z0 u hz hzu
  unfold f2Weight
  linarith

/-- PROVED. For e at most z0 at most sqrt u, f2Weight z0 u is nonnegative. -/
private theorem kA_f2Weight_nonneg (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    0 ≤ f2Weight z0 u := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hz0 : 0 < z0 := lt_of_lt_of_le he hz
  have hL : 1 ≤ Real.log z0 := by
    have := Real.log_le_log he hz; rwa [Real.log_exp] at this
  have hsu : 0 < Real.sqrt u := lt_of_lt_of_le hz0 hzu
  have hu : 0 < u := Real.sqrt_pos.mp hsu
  have hM : Real.log z0 ≤ Real.log (Real.sqrt u) := Real.log_le_log hz0 hzu
  have hlu : 1 ≤ Real.log u := by
    rw [Real.log_sqrt hu.le] at hM; linarith
  unfold f2Weight
  refine add_nonneg (div_nonneg zero_le_one (by linarith)) ?_
  refine intervalIntegral.integral_nonneg hzu (fun t ht => ?_)
  have ht0 : 0 < t := lt_of_lt_of_le hz0 ht.1
  have h1 : 1 ≤ Real.log t := hL.trans (Real.log_le_log hz0 ht.1)
  have hut : Real.sqrt u ≤ u / t := by
    rw [le_div_iff₀ ht0]
    have hs := Real.mul_self_sqrt hu.le
    nlinarith [ht.2]
  have h2 : 1 ≤ Real.log (u / t) := (hL.trans hM).trans (Real.log_le_log hsu hut)
  exact div_nonneg zero_le_one (mul_nonneg (mul_nonneg ht0.le (by linarith)) (by linarith))

/-- PROVED. |f2Weight z0 u| at most 2 for e at most z0 at most sqrt u. -/
private theorem kA_abs_f2Weight_le_two (z0 u : ℝ) (hz : Real.exp 1 ≤ z0) (hzu : z0 ≤ Real.sqrt u) :
    |f2Weight z0 u| ≤ 2 := by
  rw [abs_of_nonneg (kA_f2Weight_nonneg z0 u hz hzu)]
  exact kA_f2Weight_le_two z0 u hz hzu

/-- PROVED. Square counting: if s at most m < m' and m^2, m'^2 lie in [A, A + H), then
(m' - m) 2s < H. -/
private theorem kA_square_gap_window (s A H : ℝ) (m m' : ℕ) (hs : s ≤ m) (hmm : m ≤ m')
    (hA : A ≤ (m : ℝ) ^ 2) (hH : (m' : ℝ) ^ 2 < A + H) :
    ((m' : ℝ) - m) * (2 * s) < H := by
  have h := kA_sq_gap m m' hmm
  have h' : (m : ℝ) ≤ m' := by exact_mod_cast hmm
  have h3 : ((m' : ℝ) - m) * (2 * s) ≤ ((m' : ℝ) - m) * (2 * m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  linarith



/-- PROVED. If every m in S has s at most m and m^2 in [A, A + H), with s > 0 and H at least 0,
then S has at most H/(2s) + 1 elements. -/
private theorem kA_card_squares_window (s A H : ℝ) (hs : 0 < s) (hH : 0 ≤ H) (S : Finset ℕ)
    (hS : ∀ m ∈ S, s ≤ m ∧ A ≤ (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 < A + H) :
    (S.card : ℝ) ≤ H / (2 * s) + 1 := by
  have hq : 0 ≤ H / (2 * s) := div_nonneg hH (by linarith)
  rcases S.eq_empty_or_nonempty with h | hne
  · subst h; simp only [Finset.card_empty, Nat.cast_zero]; linarith
  set m0 := S.min' hne
  have hm0 := hS m0 (S.min'_mem hne)
  have hsub : S ⊆ Finset.Icc m0 (m0 + ⌊H / (2 * s)⌋₊) := by
    intro m hm
    have hle : m0 ≤ m := S.min'_le m hm
    have hg := kA_square_gap_window s A H m0 m hm0.1 hle hm0.2.1 (hS m hm).2.2
    rw [Finset.mem_Icc]
    refine ⟨hle, ?_⟩
    have h1 : ((m : ℝ) - m0) ≤ H / (2 * s) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have h2 : m - m0 ≤ ⌊H / (2 * s)⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hle]; exact h1)
    omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Icc, show m0 + ⌊H / (2 * s)⌋₊ + 1 - m0 = ⌊H / (2 * s)⌋₊ + 1 by omega] at hc
  have hf := Nat.floor_le hq
  have hc' : (S.card : ℝ) ≤ ((⌊H / (2 * s)⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hc
  push_cast at hc'
  linarith

/-- Parameter step of P0088 page 11: for x at least 3 there is J at most 3 log x
with x below 2^J, the number of dyadic ranges of d. -/
private theorem kA_dyadic_count {x : ℝ} (hx : 3 ≤ x) :
    ∃ J : ℕ, x < (2 : ℝ) ^ J ∧ (J : ℝ) ≤ 3 * Real.log x := by
  have hX1 : 1 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  refine ⟨⌊Real.logb 2 x⌋₊ + 1, ?_, ?_⟩
  · have h1 : Real.logb 2 x < ((⌊Real.logb 2 x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast
      exact Nat.lt_floor_add_one _
    have h2 := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) h1
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith), Real.rpow_natCast] at h2
  · push_cast
    have hlb : 0 ≤ Real.logb 2 x := Real.logb_nonneg (by norm_num) hX1.le
    have h1 : (⌊Real.logb 2 x⌋₊ : ℝ) ≤ Real.logb 2 x := Nat.floor_le hlb
    have h2 : Real.logb 2 x ≤ 2 * Real.log x := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      nlinarith [Real.log_two_gt_d9]
    linarith
/-- P0088 page 2 display 5: the square root window has at most Y^(1/2) + 1 members. -/
private theorem kA_squareWindow_card_le (Y : ℝ) :
    ((squareWindow Y).card : ℝ) ≤ Real.sqrt Y + 1 := by
  have h : (squareWindow Y).card ≤ ⌊Real.sqrt Y⌋₊ + 1 := by
    unfold squareWindow
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h' : ((squareWindow Y).card : ℝ) ≤ (⌊Real.sqrt Y⌋₊ : ℝ) + 1 := by exact_mod_cast h
  linarith [Nat.floor_le (Real.sqrt_nonneg Y)]


/-- The kernel is even in its integer index. -/
private theorem kA_Kb_even (b : ℝ) (k : ℤ) : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-k) = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b k := by
  by_cases hk : k = 0
  · subst k; simp
  · simp [hk, mul_neg, Real.sin_neg, neg_div_neg_eq]


/-- The increment of the finite primitive is the paper kernel. -/
private theorem kA_kernelPrimitive_step (b : ℝ) (k : ℤ) :
    (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (k+1) - (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (k+1) := by
  by_cases hk : 0 ≤ k
  · have hkp : 0 ≤ k+1 := by omega
    have he : (k+1).toNat = k.toNat+1 := by omega
    have he' : (k+1) = (k.toNat+1 : ℕ) := by omega
    simp only [ite_eq_left hk, ite_eq_left hkp, he]
    have hks := kA_kernelMass_succ b k.toNat; dsimp only [] at hks; rw [hks, he']
    ring
  · by_cases hkm : k = -1
    · subst k
      norm_num [kA_kernelMass_zero]
      ring
    · have hkp : ¬0 ≤ k+1 := by omega
      have he : (-k-1).toNat = (- (k+1)-1).toNat+1 := by omega
      have he' : -(k+1) = ((- (k+1)-1).toNat+1 : ℕ) := by omega
      simp only [ite_eq_right hk, ite_eq_right hkp, he]
      have hks := kA_kernelMass_succ b ((-(k+1)-1).toNat); dsimp only [] at hks; rw [hks]
      have hkb : (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b ((- (k+1)-1).toNat+1 : ℕ) = (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (k+1) := by
        rw [← he', kA_Kb_even]
      dsimp only [] at hkb; rw [hkb]
      ring

/-- The finite primitive has uniform size at most four. -/
private theorem kA_kernelPrimitive_bounded (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 := by
  dsimp only []
  split_ifs with hk <;> simp only [abs_div, abs_neg, abs_two]
  · linarith [kA_kernelMass_bounded b k.toNat hb hb']
  · linarith [kA_kernelMass_bounded b (-k-1).toNat hb hb']

/-- The primitive decays with its distance from zero. -/
private theorem kA_kernelPrimitive_decay (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 2 / (b * (|(k : ℝ)| + 1)) := by
  by_cases hk : 0 ≤ k
  · have hkR : 0 ≤ (k:ℝ) := by exact_mod_cast hk
    have he : (k.toNat : ℝ) = (k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
    dsimp only []
    rw [ite_eq_left hk, abs_div, abs_two, abs_of_nonneg hkR]
    have hh := kA_kernelMass_decay b k.toNat hb hb'
    rw [he] at hh
    have hp : 0 ≤ 2/(b*((k:ℝ)+1)) := by positivity
    linarith
  · have hkR : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have he : ((-k-1).toNat : ℝ) = -(k:ℝ)-1 := by
      have hh : ((-k-1).toNat : ℤ) = -k-1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast hh
    dsimp only []
    rw [ite_eq_right hk, abs_div, abs_neg, abs_two, abs_of_nonpos (by linarith : (k:ℝ) ≤ 0)]
    have hh := kA_kernelMass_decay b (-k-1).toNat hb hb'
    rw [he] at hh
    have hd : -(k:ℝ)-1+1 = -(k:ℝ) := by ring
    rw [hd] at hh
    calc
      _ ≤ (2 / (b * -(k:ℝ))) / 2 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = 1 / (b * -(k:ℝ)) := by ring
      _ ≤ 2 / (b * (-(k:ℝ)+1)) := by
        apply (div_le_div_iff₀ (mul_pos hb (by linarith)) (mul_pos hb (by linarith))).2
        nlinarith [mul_nonneg hb.le (by linarith : 0 ≤ -(k:ℝ)-1)]

/-- The finite primitive has both uniform size and endpoint decay. -/
private theorem kA_kernelPrimitive_min_bound (b : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 * min 1 (1 / (b * (|(k:ℝ)|+1))) := by
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  apply le_min
  · simpa using kA_kernelPrimitive_bounded b k hb hb'
  · have hh := kA_kernelPrimitive_decay b k hb hb'
    have he : 2/(b*(|(k:ℝ)|+1)) = 2*(1/(b*(|(k:ℝ)|+1))) := by ring
    rw [he] at hh
    have hp : 0 ≤ 1/(b*(|(k:ℝ)|+1)) := by positivity
    linarith

/-- The kernel sum on any finite consecutive block telescopes. -/
private theorem kA_kernel_sum_range (b : ℝ) (s : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.range N, (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i) =
      (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N-1) - (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hh := kA_kernelPrimitive_step b (s+N-1)
    have he : s+(N:ℤ)-1+1 = s+N := by ring
    rw [he] at hh
    have he' : s+((N+1:ℕ):ℤ)-1 = s+N := by push_cast; ring
    rw [he']
    linarith

/-- Weighted kernel sums obey finite summation by parts. -/
private theorem kA_kernel_weighted_range (b : ℝ) (s : ℤ) (w : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ Finset.range (N+1), w i * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i) =
      w N * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N) - w 0 * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1) -
        ∑ i ∈ Finset.range N, (w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i) := by
  have h := Finset.sum_range_by_parts w (fun i : ℕ => (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i)) (N+1)
  simp only [smul_eq_mul, Nat.add_sub_cancel] at h
  simp_rw [kA_kernel_sum_range] at h
  have he (i : ℕ) : s+((i+1:ℕ):ℤ)-1 = s+i := by push_cast; ring
  simp_rw [he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_range_sub] at h
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [h]
  ring

/-- Weighted finite kernel sums cost endpoint mass plus weight variation. -/
private theorem kA_kernel_weighted_range_bound (b : ℝ) (s : ℤ) (w : ℕ → ℝ) (N : ℕ)
    (hb : 0 < b) (hb' : b ≤ 1/2) (hw : ∀ i ≤ N, 0 ≤ w i)
    (hm : ∀ i < N, w (i+1) ≤ w i) (E : ℝ) (_hE : 0 ≤ E)
    (hlo : |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1)| ≤ E) (hhi : |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N)| ≤ E) :
    |∑ i ∈ Finset.range (N+1), w i * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i)| ≤
      (w N + w 0) * E + 4 * (w 0 - w N) := by
  dsimp only []; rw [kA_kernel_weighted_range]
  have hv : |∑ i ∈ Finset.range N, (w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i)| ≤
      4 * (w 0 - w N) := by
    calc
      _ ≤ ∑ i ∈ Finset.range N, |(w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range N, 4 * (w i - w (i+1)) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr (hm i (Finset.mem_range.mp hi)))]
        have hh := kA_kernelPrimitive_bounded b (s+i) hb hb'
        nlinarith [hm i (Finset.mem_range.mp hi)]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub']
  calc
    _ ≤ |w N * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N) - w 0 * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1)| +
      |∑ i ∈ Finset.range N, (w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sub_le (w N * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N) - w 0 * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1))
          (∑ i ∈ Finset.range N, (w (i+1)-w i) * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+i)))
    _ ≤ (w N + w 0) * E + 4 * (w 0 - w N) := by
      have hh := norm_sub_le (w N * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N)) (w 0 * (fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1))
      simp only [Real.norm_eq_abs] at hh
      rw [abs_mul, abs_mul, abs_of_nonneg (hw N le_rfl), abs_of_nonneg (hw 0 (Nat.zero_le N))] at hh
      nlinarith [mul_le_mul_of_nonneg_left hlo (hw 0 (Nat.zero_le N)),
        mul_le_mul_of_nonneg_left hhi (hw N le_rfl)]

/-- Moving a primitive endpoint by at most one costs only a fixed constant. -/
private theorem kA_kernelPrimitive_near_bound (b r : ℝ) (k : ℤ) (hb : 0 < b) (hb' : b ≤ 1/2)
    (hr : |r-(k:ℝ)| ≤ 1) :
    |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 * min 1 (1/(b*(|r|+1))) := by
  have hdist : |r| ≤ |(k:ℝ)|+1 := by
    have hh := abs_add_le (r-(k:ℝ)) (k:ℝ)
    have he : r-(k:ℝ)+(k:ℝ) = r := by ring
    rw [he] at hh
    linarith
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
  apply le_min
  · simpa using kA_kernelPrimitive_bounded b k hb hb'
  · have hh := kA_kernelPrimitive_decay b k hb hb'
    calc
      _ ≤ 2/(b*(|(k:ℝ)|+1)) := hh
      _ ≤ 4/(b*(|r|+1)) := by
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        nlinarith [mul_nonneg hb.le (abs_nonneg (k:ℝ))]
      _ = _ := by ring

/-- The logarithmic weight varies by at most relative interval length. -/
private theorem kA_reciprocal_log_variation (u v : ℝ) (hu : 0 < u) (hu1 : 1 ≤ Real.log u)
    (huv : u ≤ v) :
    1/Real.log u - 1/Real.log v ≤ (v-u)/u := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hlog : Real.log u ≤ Real.log v := Real.log_le_log hu huv
  have hlp : 0 < Real.log u := by linarith
  have hlvp : 0 < Real.log v := by linarith
  have hh := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div (ne_of_gt hv) (ne_of_gt hu)] at hh
  have he : 1/Real.log u - 1/Real.log v =
      (Real.log v-Real.log u)/(Real.log u * Real.log v) := by field_simp
  rw [he]
  calc
    _ ≤ Real.log v-Real.log u := by
      apply (div_le_iff₀ (mul_pos hlp hlvp)).2
      have hd : 1 ≤ Real.log u * Real.log v := by nlinarith
      nlinarith
    _ ≤ v/u-1 := hh
    _ = _ := by field_simp

/-- The real window endpoints control the logarithmically weighted kernel sum. -/
private theorem kA_inner_window_elementary (X Y b : ℝ) (n m2 : ℕ)
    (hX : 16 ≤ X) (hL : 2 ≤ Real.log X) (hY : 0 < Y) (hYX : Y ≤ X/2)
    (hb : 0 < b) (hb' : b ≤ 1/2) :
    |(fun (X Y b : ℝ) (n m2 : ℕ) => ∑ m1 ∈ primeWindow X Y, 1 / Real.log (m1 : ℝ) * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) X Y b n m2| ≤ 32 * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 / Real.log X + Y/X) := by
  classical
  let a : ℕ := ⌈X-Y⌉₊
  let z : ℕ := ⌈X⌉₊
  have hX0 : 0 < X := by linarith
  have hXY : 0 ≤ X-Y := by linarith
  have ha : X-Y ≤ (a:ℝ) := Nat.le_ceil _
  have ha' : (a:ℝ) < X-Y+1 := Nat.ceil_lt_add_one hXY
  have hz : X ≤ (z:ℝ) := Nat.le_ceil _
  have hz' : (z:ℝ) < X+1 := Nat.ceil_lt_add_one hX0.le
  have haz : a ≤ z := Nat.ceil_mono (by linarith : X-Y ≤ X)
  have he0 : 0 ≤ (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 := kA_edgeDecay_nonneg _ _ _ _ _ hb.le
  have hR : 0 ≤ 32 * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 / Real.log X + Y/X) := by positivity
  by_cases he : a = z
  · dsimp only []
    rw [Task556d.primeWindow_eq_Ico]
    change |∑ _ ∈ Finset.Ico a z, _| ≤ _
    simp only [he, Finset.Ico_self, Finset.sum_empty, abs_zero]
    exact hR
  let N : ℕ := z-a-1
  have hNz : a+N+1 = z := by dsimp [N]; omega
  have hN : z-a = N+1 := by omega
  have ha0 : 0 < (a:ℝ) := by linarith
  have hlast : (a:ℝ)+(N:ℝ) < X := by
    have hh : (a:ℝ)+(N:ℝ)+1 = (z:ℝ) := by exact_mod_cast hNz
    linarith
  have hloga : Real.log X / 2 ≤ Real.log (a:ℝ) := by
    have hh := Real.log_le_log (by positivity : 0 < X/2) (by linarith : X/2 ≤ (a:ℝ))
    rw [Real.log_div (ne_of_gt hX0) (by norm_num)] at hh
    have h2 : Real.log 2 ≤ 1 := by have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
    linarith
  have hloga1 : 1 ≤ Real.log (a:ℝ) := by linarith
  let w : ℕ → ℝ := fun i => 1 / Real.log ((a:ℝ)+i)
  have hwlog (i : ℕ) : 1 ≤ Real.log ((a:ℝ)+i) := by
    have hh := Real.log_le_log ha0 (show (a:ℝ) ≤ (a:ℝ)+i by exact le_add_of_nonneg_right (Nat.cast_nonneg i))
    linarith
  have hw (i : ℕ) : 0 ≤ w i := by dsimp [w]; exact div_nonneg zero_le_one (by linarith [hwlog i])
  have hwL (i : ℕ) : w i ≤ 2/Real.log X := by
    have hh := Real.log_le_log ha0 (show (a:ℝ) ≤ (a:ℝ)+i by exact le_add_of_nonneg_right (Nat.cast_nonneg i))
    dsimp [w]
    apply (div_le_div_iff₀ (by linarith [hwlog i]) (by linarith : 0 < Real.log X)).2
    linarith
  have hwm (i : ℕ) : w (i+1) ≤ w i := by
    dsimp [w]
    apply one_div_le_one_div_of_le (by linarith [hwlog i])
    apply Real.log_le_log (by positivity)
    push_cast
    linarith
  have hv : w 0 - w N ≤ 2*Y/X := by
    have hh := kA_reciprocal_log_variation (a:ℝ) ((a:ℝ)+N) ha0 hloga1 (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
    dsimp [w]
    simp only [Nat.cast_zero, add_zero]
    apply hh.trans
    apply (div_le_div_iff₀ ha0 hX0).2
    have hn : 0 ≤ (N:ℝ) := by positivity
    have hNY : (N:ℝ) ≤ Y := by linarith
    nlinarith
  let s : ℤ := -(n:ℤ)+((m2^2:ℕ):ℤ)+a
  let rlo : ℝ := -(n:ℝ)+(m2:ℝ)^2+(X-Y)
  let rhi : ℝ := -(n:ℝ)+(m2:ℝ)^2+X
  have heD : (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 = min 1 (1/(b*(min |rlo| |rhi|+1))) := by
    dsimp only []
    have hlo : (n:ℝ)-(m2:ℝ)^2-(X-Y) = -rlo := by dsimp [rlo]; ring
    have hhi : (n:ℝ)-(m2:ℝ)^2-X = -rhi := by dsimp [rhi]; ring
    rw [hlo, hhi, abs_neg, abs_neg]
  have hbound (r : ℝ) (k : ℤ) (hr : |r-(k:ℝ)| ≤ 1) (hd : min |rlo| |rhi| ≤ |r|) :
      |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b k| ≤ 4 * (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 := by
    apply (kA_kernelPrimitive_near_bound b r k hb hb' hr).trans
    rw [heD]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply min_le_min_left
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  have hlo : |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s-1)| ≤ 4 * (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 := by
    apply hbound rlo (s-1) _ (min_le_left _ _)
    have he : rlo-((s-1:ℤ):ℝ) = X-Y-(a:ℝ)+1 := by dsimp [rlo,s]; push_cast; ring
    rw [he, abs_le]
    constructor <;> linarith
  have hhi : |(fun (bb : ℝ) (kk : ℤ) => if 0 ≤ kk then (fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb kk.toNat / 2 else -((fun (bb : ℝ) (NN : ℕ) => 2 * ∫ tt in bb..(1 / 2 : ℝ), (fun (NN : ℕ) (tt : ℝ) => 2 * ∑ i ∈ Finset.range (NN + 1), Real.cos (2 * π * (i : ℝ) * tt) - 1) NN tt) bb (-kk-1).toNat) / 2) b (s+N)| ≤ 4 * (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 := by
    apply hbound rhi (s+N) _ (min_le_right _ _)
    have he : rhi-((s+N:ℤ):ℝ) = X-((a:ℝ)+N) := by dsimp [rhi,s]; push_cast; ring
    rw [he, abs_le]
    have hh : (a:ℝ)+(N:ℝ)+1 = (z:ℝ) := by exact_mod_cast hNz
    constructor <;> linarith
  have hh := kA_kernel_weighted_range_bound b s w N hb hb' (fun i _ => hw i)
    (fun i _ => hwm i) (4*(fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2) (by positivity) hlo hhi
  have hsum : (fun (X Y b : ℝ) (n m2 : ℕ) => ∑ m1 ∈ primeWindow X Y, 1 / Real.log (m1 : ℝ) * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) X Y b n m2 = ∑ i ∈ Finset.range (N+1), w i * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (s+i) := by
    dsimp only []
    rw [Task556d.primeWindow_eq_Ico, Finset.sum_Ico_eq_sum_range]
    change (∑ i ∈ Finset.range (z-a), _) = _
    rw [hN]
    apply Finset.sum_congr rfl
    intro i hi
    dsimp [w, s, a]
    push_cast
    ring_nf
  rw [hsum]
  apply hh.trans
  have hcoeff : w N + w 0 ≤ 4/Real.log X := by
    calc
      _ ≤ 2/Real.log X + 2/Real.log X := add_le_add (hwL N) (hwL 0)
      _ = _ := by ring
  have hprod := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ 4*(fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2)
  have he : 4/Real.log X * (4*(fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2) = 16*((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m2 / Real.log X) := by ring
  rw [he] at hprod
  rw [mul_div_assoc] at hv
  nlinarith [div_nonneg he0 (by linarith : 0 ≤ Real.log X), div_nonneg hY.le hX0.le]


/-- P0088 page 7 before display 27. The unchanged inner estimate follows from the
finite primitive and logarithmic weight variation, with constant 32. -/
private theorem kA_inner_window_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n m2 : ℕ,
        m2 ∈ squareWindow (windowY X ε) →
        |(fun (X Y b : ℝ) (n m2 : ℕ) => ∑ m1 ∈ primeWindow X Y, 1 / Real.log (m1 : ℝ) * (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))) X (windowY X ε) ((fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q) n m2| ≤
          C * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X (windowY X ε) ((fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q) n m2 / Real.log X + windowY X ε / X) := by
  intro B hB ε hε hε'
  have e1 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 2
  have e2 := (isLittleO_log_rpow_rpow_atTop (3*B)
    (by norm_num : (0:ℝ) < 7/12)).bound (by norm_num : (0:ℝ) < 1/2)
  have e3 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ X ^ (5/12-ε/2) :=
    (tendsto_rpow_atTop (by linarith : (0:ℝ) < 5/12-ε/2)).eventually_ge_atTop 2
  obtain ⟨X1, hbig⟩ := Filter.eventually_atTop.mp (e1.and (e2.and e3))
  refine ⟨32, max 16 X1, by norm_num, ?_⟩
  intro X hX q hq1 hqP n m2 hm2
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  obtain ⟨hL, hsmall, hpow⟩ := hbig X ((le_max_right _ _).trans hX)
  let P : ℝ := Real.log X ^ B
  let Y : ℝ := windowY X ε
  have hL0 : 0 < Real.log X := by linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hYhalf : Y ≤ X/2 := by
    have he : Y * X ^ (5/12-ε/2) = X := by
      dsimp [Y, windowY]
      rw [← Real.rpow_add hX0]
      rw [show 7/12+ε/2+(5/12-ε/2) = (1:ℝ) by ring, Real.rpow_one]
    have hh := mul_le_mul_of_nonneg_left hpow hY0.le
    rw [he] at hh
    linarith
  have hYlo : X ^ (7/12:ℝ) ≤ Y := by
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hP3 : P ^ 3 = Real.log X ^ (3*B) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hPY : P ^ 3 ≤ Y/2 := by
    rw [hP3]
    change ‖Real.log X ^ (3*B)‖ ≤ (1/2:ℝ) * ‖X ^ (7/12:ℝ)‖ at hsmall
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hL0 _), abs_of_pos (Real.rpow_pos_of_pos hX0 _)] at hsmall
    linarith
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1' : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hbEq : (fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q = P^3/((q:ℝ)*Y) := by
    dsimp only []
    change (Y * P ^ (-2:ℤ) / P)⁻¹ / q = _
    rw [zpow_neg, zpow_ofNat]
    field_simp
  have hb : 0 < (fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q := by rw [hbEq]; positivity
  have hb' : (fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q ≤ 1/2 := by
    rw [hbEq]
    apply (div_le_iff₀ (by positivity : 0 < (q:ℝ)*Y)).2
    nlinarith [mul_le_mul_of_nonneg_right hq1' hY0.le]
  exact kA_inner_window_elementary X Y ((fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q) n m2 hX16 hL hY0 hYhalf hb hb'



/-- P0088 page 7 before display 27: a dyadic majorant for one edge weight. -/
private theorem kA_edge_dyadic_majorant (b d Y : ℝ) (J : ℕ) (hb : 0 < b) (hb1 : b ≤ 1)
    (_hd : 0 ≤ d) (hY : 0 < Y) (hJ : Y < (2 : ℝ) ^ J) :
    min 1 (1 / (b * (d + 1))) ≤
      (if d < b⁻¹ then 1 else 0) +
      (∑ j ∈ Finset.range J, if d < (2 : ℝ) ^ (j + 1) / b then (1 / 2 : ℝ) ^ j else 0) +
      1 / (b * Y) := by
  classical
  have hsum : 0 ≤ ∑ j ∈ Finset.range J,
      if d < (2 : ℝ) ^ (j + 1) / b then (1 / 2 : ℝ) ^ j else 0 := by
    apply Finset.sum_nonneg
    intro j hj
    split_ifs <;> positivity
  have hinit : 0 ≤ (if d < b⁻¹ then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  have htail : 0 ≤ 1 / (b * Y) := by positivity
  by_cases hsmall : d < b⁻¹
  · rw [if_pos hsmall]
    exact (min_le_left _ _).trans (by linarith)
  by_cases hfar : (2 : ℝ) ^ J / b ≤ d
  · have hdY : Y ≤ d := by
      have hp0 : 0 ≤ (2 : ℝ) ^ J := by positivity
      have hp : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ J / b := (le_div_iff₀ hb).mpr (by nlinarith)
      exact hJ.le.trans (hp.trans hfar)
    have hrec : 1 / (b * (d + 1)) ≤ 1 / (b * Y) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    exact (min_le_right _ _).trans (hrec.trans (by linarith))
  have hbd : 1 ≤ b * d := by
    have := (le_of_not_gt hsmall)
    have : 1 / b ≤ d := by simpa only [one_div] using this
    exact (div_le_iff₀ hb).mp this |>.trans_eq (by ring)
  have hbdJ : b * d < (2 : ℝ) ^ J := by
    have := (not_le.mp hfar)
    have := (lt_div_iff₀ hb).mp this
    nlinarith
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hbd (by norm_num : (1 : ℝ) < 2)
  have hjJ : j < J := by
    by_contra h
    have hh : (2 : ℝ) ^ J ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hcond : d < (2 : ℝ) ^ (j + 1) / b := by
    rw [lt_div_iff₀ hb]
    nlinarith
  have hw : min 1 (1 / (b * (d + 1))) ≤ (1 / 2 : ℝ) ^ j := by
    refine (min_le_right _ _).trans ?_
    have hden : (2 : ℝ) ^ j ≤ b * (d + 1) := by linarith
    have hh := one_div_le_one_div_of_le (pow_pos (by norm_num : (0 : ℝ) < 2) j) hden
    simpa only [one_div_pow, one_pow] using hh
  have hterm : (1 / 2 : ℝ) ^ j ≤
      ∑ i ∈ Finset.range J, if d < (2 : ℝ) ^ (i + 1) / b then (1 / 2 : ℝ) ^ i else 0 := by
    have hh := Finset.single_le_sum
      (f := fun i : ℕ => if d < (2 : ℝ) ^ (i + 1) / b then (1 / 2 : ℝ) ^ i else 0)
      (fun i hi => by split_ifs <;> positivity) (Finset.mem_range.mpr hjJ)
    simpa only [if_pos hcond] using hh
  linarith

/-- P0088 page 7 before display 27: one edge summed over the square window. -/
private theorem kA_square_edge_sum_le (Y b r : ℝ) (J : ℕ) (hY : 1 ≤ Y)
    (hb : 0 < b) (hb1 : b ≤ 1) (hJ : Y < (2 : ℝ) ^ J) :
    (∑ m ∈ squareWindow Y,
      min 1 (1 / (b * (|(m : ℝ) ^ 2 - r| + 1)))) ≤
      (4 * (J : ℝ) + 4) / (b * Real.sqrt Y) + 3 := by
  classical
  set R := Real.sqrt Y with hR
  set S := squareWindow Y with hSdef
  let d : ℕ → ℝ := fun m => |(m : ℝ) ^ 2 - r|
  have hY0 : 0 < Y := by linarith
  have hR0 : 0 < R := Real.sqrt_pos.mpr hY0
  have hR1 : 1 ≤ R := by
    have hh := Real.sqrt_le_sqrt hY
    simpa only [Real.sqrt_one] using hh
  have hR2 : R * R = Y := Real.mul_self_sqrt hY0.le
  have hcard : ∀ T : ℝ, 0 ≤ T →
      ((S.filter (fun m => d m < T)).card : ℝ) ≤ 2 * T / R + 1 := by
    intro T hT
    have hh := kA_card_squares_window (R / 2) (r - T) (2 * T)
      (by linarith) (by linarith) (S.filter (fun m => d m < T)) (fun m hm => ?_)
    · have he : 2 * (R / 2) = R := by ring
      rwa [he] at hh
    · obtain ⟨hmS, hmT⟩ := Finset.mem_filter.mp hm
      have hmwin := (Finset.mem_filter.mp hmS).2
      have hd := abs_lt.mp hmT
      exact ⟨hmwin.1, by linarith [hd.1], by linarith [hd.2]⟩
  have hScard : (S.card : ℝ) ≤ 2 * R := by
    have hsub : S ⊆ Finset.range (⌊R⌋₊ + 1) := fun m hm => (Finset.mem_filter.mp hm).1
    have hh := Finset.card_le_card hsub
    rw [Finset.card_range] at hh
    have hh' : (S.card : ℝ) ≤ (⌊R⌋₊ : ℝ) + 1 := by exact_mod_cast hh
    have hf := Nat.floor_le hR0.le
    linarith
  have sum_ind (T v : ℝ) :
      (∑ m ∈ S, if d m < T then v else 0) = ((S.filter (fun m => d m < T)).card : ℝ) * v := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul]
  have hinner : ((S.filter (fun m => d m < b⁻¹)).card : ℝ) ≤ 2 / (b * R) + 1 := by
    have hh := hcard b⁻¹ (by positivity)
    convert hh using 1
    field_simp
  have hdyadic : ∀ j : ℕ,
      ((S.filter (fun m => d m < (2 : ℝ) ^ (j + 1) / b)).card : ℝ) * (1 / 2 : ℝ) ^ j ≤
        4 / (b * R) + (1 / 2 : ℝ) ^ j := by
    intro j
    have hh := mul_le_mul_of_nonneg_right
      (hcard ((2 : ℝ) ^ (j + 1) / b) (by positivity)) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ j)
    refine hh.trans (le_of_eq ?_)
    rw [pow_succ, one_div_pow]
    field_simp
    ring
  have hdyadicSum :
      (∑ j ∈ Finset.range J,
        ((S.filter (fun m => d m < (2 : ℝ) ^ (j + 1) / b)).card : ℝ) * (1 / 2 : ℝ) ^ j) ≤
        4 * (J : ℝ) / (b * R) + 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range J, (4 / (b * R) + (1 / 2 : ℝ) ^ j) :=
        Finset.sum_le_sum (fun j _ => hdyadic j)
      _ = (J : ℝ) * (4 / (b * R)) + ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 4 * (J : ℝ) / (b * R) + ∑ j ∈ Finset.range J, (1 / 2 : ℝ) ^ j := by ring
      _ ≤ 4 * (J : ℝ) / (b * R) + 2 := add_le_add le_rfl (sum_geometric_two_le J)
  have htail : (S.card : ℝ) / (b * Y) ≤ 2 / (b * R) := by
    refine (div_le_div_of_nonneg_right hScard (by positivity)).trans (le_of_eq ?_)
    field_simp
    nlinarith [hR2]
  calc
    _ ≤ ∑ m ∈ S, ((if d m < b⁻¹ then 1 else 0) +
        (∑ j ∈ Finset.range J, if d m < (2 : ℝ) ^ (j + 1) / b then (1 / 2 : ℝ) ^ j else 0) +
        1 / (b * Y)) := by
      apply Finset.sum_le_sum
      intro m hm
      exact kA_edge_dyadic_majorant b (d m) Y J hb hb1 (abs_nonneg _) hY0 hJ
    _ = ((S.filter (fun m => d m < b⁻¹)).card : ℝ) +
        (∑ j ∈ Finset.range J,
          ((S.filter (fun m => d m < (2 : ℝ) ^ (j + 1) / b)).card : ℝ) * (1 / 2 : ℝ) ^ j) +
        (S.card : ℝ) / (b * Y) := by
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      simp_rw [sum_ind]
      simp [nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ (2 / (b * R) + 1) + (4 * (J : ℝ) / (b * R) + 2) + 2 / (b * R) :=
      add_le_add (add_le_add hinner hdyadicSum) htail
    _ = (4 * (J : ℝ) + 4) / (b * R) + 3 := by ring

/-- P0088 page 7 before display 27: the two square-window edges. -/
private theorem kA_edgeDecay_sum_le (X Y b : ℝ) (n : ℕ) (J : ℕ) (hY : 1 ≤ Y)
    (hb : 0 < b) (hb1 : b ≤ 1) (hJ : Y < (2 : ℝ) ^ J) :
    (∑ m ∈ squareWindow Y, (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m) ≤
      (8 * (J : ℝ) + 8) / (b * Real.sqrt Y) + 6 := by
  set r1 := (n : ℝ) - (X - Y)
  set r2 := (n : ℝ) - X
  have hterm : ∀ m : ℕ, (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m ≤
      min 1 (1 / (b * (|(m : ℝ) ^ 2 - r1| + 1))) +
      min 1 (1 / (b * (|(m : ℝ) ^ 2 - r2| + 1))) := by
    intro m
    have he1 : (n : ℝ) - (m : ℝ) ^ 2 - (X - Y) = -((m : ℝ) ^ 2 - r1) := by dsimp [r1]; ring
    have he2 : (n : ℝ) - (m : ℝ) ^ 2 - X = -((m : ℝ) ^ 2 - r2) := by dsimp [r2]; ring
    dsimp only []
    rw [he1, he2, abs_neg, abs_neg]
    have hpos (r : ℝ) : 0 ≤ min 1 (1 / (b * (|(m : ℝ) ^ 2 - r| + 1))) := by
      apply le_min zero_le_one
      positivity
    by_cases hd : |(m : ℝ) ^ 2 - r1| ≤ |(m : ℝ) ^ 2 - r2|
    · rw [min_eq_left hd]
      linarith [hpos r2]
    · rw [min_eq_right (le_of_lt (lt_of_not_ge hd))]
      linarith [hpos r1]
  calc
    _ ≤ ∑ m ∈ squareWindow Y,
        (min 1 (1 / (b * (|(m : ℝ) ^ 2 - r1| + 1))) +
        min 1 (1 / (b * (|(m : ℝ) ^ 2 - r2| + 1)))) :=
      Finset.sum_le_sum (fun m _ => hterm m)
    _ = (∑ m ∈ squareWindow Y, min 1 (1 / (b * (|(m : ℝ) ^ 2 - r1| + 1)))) +
        ∑ m ∈ squareWindow Y, min 1 (1 / (b * (|(m : ℝ) ^ 2 - r2| + 1))) :=
      Finset.sum_add_distrib
    _ ≤ ((4 * (J : ℝ) + 4) / (b * Real.sqrt Y) + 3) +
        ((4 * (J : ℝ) + 4) / (b * Real.sqrt Y) + 3) :=
      add_le_add (kA_square_edge_sum_le Y b r1 J hY hb hb1 hJ)
        (kA_square_edge_sum_le Y b r2 J hY hb hb1 hJ)
    _ = (8 * (J : ℝ) + 8) / (b * Real.sqrt Y) + 6 := by ring







/-- LEAF: P0088 page 7, the display before 27, kA_kernel_sum_bound step 3, sum over squares. MEDIUM.
Squares near m2 ~ Y^(1/2) are spaced about Y^(1/2) apart, so at most q Y^(1/2)/P^3 + 1 of them
lie within 1/b of an edge, the rest give a harmonic sum of size q Y^(1/2) log Y / P^3, and
|f2Weight| is O(1/log Y); hence the total is O(Y^(1/2) P^(-2)). -/
private theorem kA_outer_square_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∀ C : ℝ, 0 < C → ∃ C' X0 : ℝ, 0 < C' ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n : ℕ,
        ∑ m2 ∈ squareWindow (windowY X ε),
            |f2Weight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m2 : ℝ)| *
              (C * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X (windowY X ε) ((fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q) n m2 / Real.log X + windowY X ε / X)) ≤
          C' * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-2 : ℤ) := by
  intro B hB ε hε hε' C hC
  set c : ℝ := min ((5 / 6 - ε) / 4) (7 / 96) with hcdef
  have hcpos : 0 < c := lt_min (by linarith) (by norm_num)
  have hc1 : c ≤ (5 / 6 - ε) / 4 := min_le_left _ _
  have hc2 : c ≤ 7 / 96 := min_le_right _ _
  have e1 : ∀ᶠ X : ℝ in Filter.atTop, 1 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually_ge_atTop 1
  have e2 : ∀ᶠ X : ℝ in Filter.atTop, 2 ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  have e3 := (isLittleO_log_rpow_rpow_atTop (2 * B) hcpos).bound (by norm_num : (0 : ℝ) < 1)
  have e4 : ∀ᶠ X : ℝ in Filter.atTop, Real.exp 1 ≤ X ^ c :=
    (tendsto_rpow_atTop hcpos).eventually_ge_atTop (Real.exp 1)
  obtain ⟨X1, hbig⟩ := Filter.eventually_atTop.mp (e1.and (e2.and (e3.and e4)))
  refine ⟨80 * C, max 9 X1, by positivity, ?_⟩
  intro X hX q hq1 hqP n
  have hX9 : 9 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  obtain ⟨hL1, hP2, habs, he⟩ := hbig X ((le_max_right _ _).trans hX)
  let L := Real.log X
  let P := L ^ B
  let Y := windowY X ε
  let R := Real.sqrt Y
  let T := Y ^ (1 / 4 : ℝ)
  let z := T * P ^ (-2 : ℤ)
  let b := (fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q
  change (∑ m ∈ squareWindow Y, |f2Weight z (m : ℝ)| *
      (C * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m / L + Y / X))) ≤ (80 * C) * R * P ^ (-2 : ℤ)
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hP0 : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hP1 : 1 ≤ P := by dsimp [P, L]; linarith
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith)
  have hY3 : 3 ≤ Y := by
    have h1 : 3 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by nlinarith)
    have h2 : Real.sqrt X ≤ Y := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    linarith
  have hR0 : 0 < R := Real.sqrt_pos.mpr hY0
  have hR1 : 1 ≤ R := by
    have hh := Real.sqrt_le_sqrt hY1
    simpa only [Real.sqrt_one] using hh
  have hR2 : R * R = Y := Real.mul_self_sqrt hY0.le
  have hP2eq : P ^ 2 = L ^ (2 * B) := by
    dsimp [P]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    congr 1
    ring
  have hPsmall : P ^ 2 ≤ X ^ c := by
    rw [hP2eq]
    change ‖L ^ (2 * B)‖ ≤ 1 * ‖X ^ c‖ at habs
    simpa only [Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hL0 (2 * B)),
      abs_of_pos (Real.rpow_pos_of_pos hX0 c), one_mul] using habs
  have hTlo : X ^ (7 / 48 : ℝ) ≤ T := by
    change X ^ (7 / 48 : ℝ) ≤ (X ^ (7 / 12 + ε / 2)) ^ (1 / 4 : ℝ)
    rw [← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have heP : Real.exp 1 * P ^ 2 ≤ T := by
    calc
      _ ≤ X ^ c * X ^ c :=
        mul_le_mul he hPsmall (sq_nonneg P) (Real.rpow_nonneg hX0.le _)
      _ = X ^ (2 * c) := by
        rw [← Real.rpow_add hX0]
        congr 1
        ring
      _ ≤ X ^ (7 / 48 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ ≤ T := hTlo
  have hzEq : z = T / P ^ 2 := by simp only [z, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hze : Real.exp 1 ≤ z := by
    rw [hzEq]
    exact (le_div_iff₀ (by positivity : 0 < P ^ 2)).mpr heP
  have hT2 : T ^ 2 = R := by
    dsimp [T, R]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    norm_num
  have hzsq : z ^ 2 = R / P ^ 4 := by
    rw [hzEq, div_pow, hT2]
    congr 1
    ring
  have hP4 : 2 ≤ P ^ 4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP2 4
    norm_num at hh
    linarith
  have hf2 : ∀ m ∈ squareWindow Y, |f2Weight z (m : ℝ)| ≤ 2 := by
    intro m hm
    have hmwin := (Finset.mem_filter.mp hm).2
    have hzm : z ≤ Real.sqrt (m : ℝ) := by
      apply Real.le_sqrt_of_sq_le
      rw [hzsq]
      refine le_trans ?_ hmwin.1
      exact div_le_div_of_nonneg_left hR0.le (by norm_num) hP4
    exact kA_abs_f2Weight_le_two z (m : ℝ) hze hzm
  have hRlo : X ^ (7 / 24 : ℝ) ≤ R := by
    change X ^ (7 / 24 : ℝ) ≤ Real.sqrt (X ^ (7 / 12 + ε / 2))
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hPR : P ^ 2 ≤ R := hPsmall.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : c ≤ 7 / 24)).trans hRlo)
  have hYP : Y * P ^ 2 ≤ X := by
    calc
      _ ≤ Y * X ^ c := mul_le_mul_of_nonneg_left hPsmall hY0.le
      _ = X ^ (7 / 12 + ε / 2 + c) := by
        change X ^ (7 / 12 + ε / 2) * X ^ c = _
        rw [← Real.rpow_add hX0]
      _ ≤ X := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1
          (by linarith : 7 / 12 + ε / 2 + c ≤ (1 : ℝ))
  have hP3Y : P ^ 3 ≤ Y := by
    calc
      P ^ 3 ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
      _ = (P ^ 2) ^ 2 := by ring
      _ ≤ (X ^ c) ^ 2 := pow_le_pow_left₀ (sq_nonneg P) hPsmall 2
      _ = X ^ (2 * c) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        congr 1
        push_cast
        ring
      _ ≤ X ^ (7 / 48 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
      _ ≤ T := hTlo
      _ ≤ Y := by
        change Y ^ (1 / 4 : ℝ) ≤ Y
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hbEq : b = P ^ 3 / ((q : ℝ) * Y) := by
    dsimp only [b]
    change (Y * P ^ (-2 : ℤ) / P)⁻¹ / q = _
    rw [zpow_neg, zpow_ofNat]
    field_simp
  have hb0 : 0 < b := by rw [hbEq]; positivity
  have hb1 : b ≤ 1 := by
    rw [hbEq, div_le_one (by positivity)]
    exact hP3Y.trans (le_mul_of_one_le_left hY0.le hq1')
  have hbY : b * Y = P ^ 3 / (q : ℝ) := by rw [hbEq]; field_simp
  have hscale : 1 / (b * R) ≤ R / P ^ 2 := by
    rw [div_le_div_iff₀ (by positivity : 0 < b * R) (by positivity : 0 < P ^ 2)]
    have hh : P ^ 2 ≤ b * Y := by
      rw [hbY, le_div_iff₀ hq0]
      have hmul := mul_le_mul_of_nonneg_right hqP (sq_nonneg P)
      nlinarith
    calc
      1 * P ^ 2 ≤ b * Y := by simpa using hh
      _ = b * (R * R) := by rw [hR2]
      _ = R * (b * R) := by ring
  have hsmall : 1 / L ≤ R / P ^ 2 := by
    have hh : 1 ≤ R / P ^ 2 := (one_le_div (by positivity)).mpr hPR
    have hL1' : 1 ≤ L := hL1
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hL1').trans (by simpa using hh)
  obtain ⟨J, hJ, hJL⟩ := kA_dyadic_count hY3
  have hYX : Y ≤ X := by
    exact (le_mul_of_one_le_right hY0.le (one_le_pow₀ hP1)).trans hYP
  have hlog : Real.log Y ≤ L := Real.log_le_log hY0 hYX
  have hJ32 : 8 * (J : ℝ) + 8 ≤ 32 * L := by linarith
  have hw : (∑ m ∈ squareWindow Y, (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m) / L ≤ 38 * R / P ^ 2 := by
    have hh := kA_edgeDecay_sum_le X Y b n J hY1 hb0 hb1 hJ
    have hh2 : (8 * (J : ℝ) + 8) / (b * R) + 6 ≤ 32 * L / (b * R) + 6 := by gcongr
    have hh3 := div_le_div_of_nonneg_right (hh.trans hh2) hL0.le
    calc
      _ ≤ (32 * L / (b * R) + 6) / L := hh3
      _ = 32 * (1 / (b * R)) + 6 * (1 / L) := by field_simp
      _ ≤ 32 * (R / P ^ 2) + 6 * (R / P ^ 2) := by gcongr
      _ = 38 * R / P ^ 2 := by ring
  have hcard : ((squareWindow Y).card : ℝ) ≤ 2 * R := by
    have hh := kA_squareWindow_card_le Y
    linarith
  have hYXscale : Y / X ≤ 1 / P ^ 2 := by
    rw [div_le_div_iff₀ hX0 (by positivity)]
    simpa using hYP
  have herr : ((squareWindow Y).card : ℝ) * (Y / X) ≤ 2 * R / P ^ 2 := by
    calc
      _ ≤ (2 * R) * (Y / X) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (2 * R) * (1 / P ^ 2) := mul_le_mul_of_nonneg_left hYXscale (by positivity)
      _ = 2 * R / P ^ 2 := by ring
  calc
    _ ≤ ∑ m ∈ squareWindow Y, 2 * (C * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m / L + Y / X)) := by
      apply Finset.sum_le_sum
      intro m hm
      have hp : 0 ≤ C * ((fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m / L + Y / X) := by
        have hd := kA_edgeDecay_nonneg X Y b n m hb0.le
        positivity
      exact mul_le_mul_of_nonneg_right (hf2 m hm) hp
    _ = 2 * C * ((∑ m ∈ squareWindow Y, (fun (X Y b : ℝ) (n m2 : ℕ) => min 1 (1 / (b * (min |(n : ℝ) - (m2 : ℝ) ^ 2 - (X - Y)| |(n : ℝ) - (m2 : ℝ) ^ 2 - X| + 1)))) X Y b n m) / L +
        ((squareWindow Y).card : ℝ) * (Y / X)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
        Finset.sum_const, nsmul_eq_mul]
      ring
    _ ≤ 2 * C * (38 * R / P ^ 2 + 2 * R / P ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add hw herr) (by positivity)
    _ = (80 * C) * R * P ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat]
      ring




/-- P0088 page 7 before display 27. The original finite kernel tail estimate, proved
from the finite primitive, logarithmic weight variation and square spacing. -/
private theorem kA_kernel_sum_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n : ℕ,
        |∑ m1 ∈ primeWindow X (windowY X ε), ∑ m2 ∈ squareWindow (windowY X ε),
          1 / Real.log (m1 : ℝ) *
            f2Weight (windowY X ε ^ (1 / 4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ)) (m2 : ℝ) *
          ((if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then 1 else 0) -
            (if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then
              2 * ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) else
              Real.sin (2 * π * ((-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) *
                  ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q)) /
                (π * ((-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℤ) : ℝ))))| ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-2 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C, X1, hC, hI⟩ := kA_inner_window_bound B hB ε hε hε'
  obtain ⟨C', X2, hC', hO⟩ := kA_outer_square_bound B hB ε hε hε' C hC
  refine ⟨C', max X1 X2, hC', fun X hX q hq1 hqP n => ?_⟩
  have h1 : X1 ≤ X := (le_max_left _ _).trans hX
  have h2 : X2 ≤ X := (le_max_right _ _).trans hX
  let Y := windowY X ε
  let z := Y ^ (1/4:ℝ) * (Real.log X ^ B) ^ (-2:ℤ)
  let b := (fun (X ε B : ℝ) (q : ℕ) => (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q) X ε B q
  change |∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
    1 / Real.log (m1:ℝ) * f2Weight z (m2:ℝ) *
      (fun (bb : ℝ) (kk : ℤ) => (if kk = 0 then (1 : ℝ) else 0) - (if kk = 0 then 2 * bb else Real.sin (2 * π * (kk : ℝ) * bb) / (π * (kk : ℝ)))) b (-(n:ℤ)+(m1:ℤ)+((m2^2:ℕ):ℤ))| ≤ _
  apply (kA_kernel_sum_swap X Y z b n).trans
  apply (Finset.sum_le_sum fun m hm => mul_le_mul_of_nonneg_left
    (hI X h1 q hq1 hqP n m hm) (abs_nonneg (f2Weight z (m:ℝ)))).trans
  exact hO X h2 q hq1 hqP n

private theorem kA_arcPairs_unique {P r1 r2 α : ℝ} {v w : ℕ × ℕ} (hv : v ∈ arcPairs P)
    (hw : w ∈ arcPairs P) (h1 : |(v.1 : ℝ) * α - v.2| ≤ r1)
    (h2 : |(w.1 : ℝ) * α - w.2| ≤ r2) (hr : P * (r1 + r2) < 1) : v = w := by
  simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_range] at hv hw
  obtain ⟨⟨⟨hv1, hvP⟩, -⟩, -, hvc⟩ := hv
  obtain ⟨⟨⟨hw1, hwP⟩, -⟩, -, hwc⟩ := hw
  have hP1 : 1 ≤ P := Nat.floor_pos.mp (lt_of_lt_of_le Nat.one_pos (hv1.trans hvP))
  have hvP' : (v.1 : ℝ) ≤ P := (Nat.cast_le.mpr hvP).trans (Nat.floor_le (by linarith))
  have hwP' : (w.1 : ℝ) ≤ P := (Nat.cast_le.mpr hwP).trans (Nat.floor_le (by linarith))
  have hr1 : 0 ≤ r1 := (abs_nonneg _).trans h1
  have hr2 : 0 ≤ r2 := (abs_nonneg _).trans h2
  set d : ℤ := (w.2 : ℤ) * v.1 - (v.2 : ℤ) * w.1 with hd
  have hdr : (d : ℝ) = (w.1 : ℝ) * ((v.1 : ℝ) * α - v.2) - (v.1 : ℝ) * ((w.1 : ℝ) * α - w.2) := by
    rw [hd]; push_cast; ring
  have hdabs : |(d : ℝ)| < 1 := by
    rw [hdr]
    have e1 : |(w.1 : ℝ) * ((v.1 : ℝ) * α - v.2)| ≤ P * r1 := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hwP' h1 (abs_nonneg _) (by linarith)
    have e2 : |(v.1 : ℝ) * ((w.1 : ℝ) * α - w.2)| ≤ P * r2 := by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul hvP' h2 (abs_nonneg _) (by linarith)
    calc _ ≤ |(w.1 : ℝ) * ((v.1 : ℝ) * α - v.2)| + |(v.1 : ℝ) * ((w.1 : ℝ) * α - w.2)| :=
          abs_sub _ _
      _ ≤ P * r1 + P * r2 := add_le_add e1 e2
      _ < 1 := by linarith
  have hd0 : d = 0 := by
    have : |d| < 1 := by exact_mod_cast (Int.cast_abs (R := ℝ) (a := d)) ▸ hdabs
    rw [abs_lt] at this; omega
  have heq : v.2 * w.1 = w.2 * v.1 := by
    have : (v.2 : ℤ) * w.1 = (w.2 : ℤ) * v.1 := by omega
    exact_mod_cast this
  have hd1 : v.1 ∣ w.1 := by
    have : v.1 ∣ v.2 * w.1 := ⟨w.2, by rw [heq, mul_comm]⟩
    exact (Nat.Coprime.symm hvc).dvd_of_dvd_mul_left this
  have hd2 : w.1 ∣ v.1 := by
    have : w.1 ∣ w.2 * v.1 := ⟨v.2, by rw [← heq, mul_comm]⟩
    exact (Nat.Coprime.symm hwc).dvd_of_dvd_mul_left this
  have hq : v.1 = w.1 := Nat.dvd_antisymm hd1 hd2
  have ha : v.2 = w.2 := by
    rw [hq] at heq
    exact Nat.eq_of_mul_eq_mul_right (by omega) heq
  exact Prod.ext hq ha

/-- PROVED. P0088 page 4 display 15 and page 6 display 23: on one period the set M0 of
display 23 is the union of the arcs around a/q with q at most P, 0 at most a at most q,
a coprime to q, once the width P^3/Y is below one. -/
private theorem kA_Ioc_inter_majorArcs_eq {R0 P : ℝ} (hP1 : 1 ≤ P) (h1 : (R0 / P)⁻¹ < 1) :
    Set.Ioc (0 : ℝ) 1 ∩ majorArcs R0 P =
      ⋃ v ∈ arcPairs P, Set.Ioc (0 : ℝ) 1 ∩ arc (R0 / P) v := by
  ext α
  simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨hα, q, hq1, hqP, a, hcop, habs⟩
    obtain ⟨hα0, hα1⟩ := hα
    have hab := abs_le.mp habs
    have hqα : (q : ℝ) * α ≤ q := by
      have : (0:ℝ) ≤ q := Nat.cast_nonneg q
      nlinarith
    have hqα0 : 0 ≤ (q : ℝ) * α := by positivity
    have ha0' : (-1 : ℝ) < a := by linarith [hab.1, hab.2]
    have haq' : (a : ℝ) < q + 1 := by linarith [hab.1, hab.2]
    have ha0 : (-1 : ℤ) < a := by exact_mod_cast ha0'
    have haq : a < (q : ℤ) + 1 := by exact_mod_cast haq'
    have hqfl : q ≤ ⌊P⌋₊ := Nat.le_floor hqP
    lift a to ℕ using (by omega)
    refine ⟨(q, a), ?_, ⟨hα0, hα1⟩, ?_⟩
    · simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range]
      refine ⟨⟨⟨hq1, hqfl⟩, by omega⟩, by omega, ?_⟩
      have hg := Int.isCoprime_iff_gcd_eq_one.mp hcop
      simpa [Int.gcd_natCast_natCast] using hg
    · show |((q : ℕ) : ℝ) * α - ((a : ℕ) : ℝ)| ≤ (R0 / P)⁻¹
      simpa using habs
  · rintro ⟨v, hv, hα, harc⟩
    refine ⟨hα, v.1, ?_, ?_, (v.2 : ℤ), ?_, ?_⟩
    · simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv
      exact hv.1.1.1
    · simp only [arcPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hv
      exact (Nat.cast_le.mpr hv.1.1.2).trans (Nat.floor_le (by linarith))
    · simp only [arcPairs, Finset.mem_filter] at hv
      apply Int.isCoprime_iff_gcd_eq_one.mpr
      simpa [Int.gcd_natCast_natCast] using hv.2.2
    · simpa [arc] using harc

/-- PROVED. P0088 page 5 displays 16 and 17: on M0, inside the arc around a/q, the
models S1* and S2* reduce to the single term of that arc, given P times the two widths
P^3/Y and P/H is below one and P^3/Y is at most P/H. -/
private theorem kA_S1star_on_arc {X Y H P R0 α : ℝ} {v : ℕ × ℕ} (hv : v ∈ arcPairs P)
    (hδ : (R0 / P)⁻¹ ≤ (H / P)⁻¹) (hs : P * ((R0 / P)⁻¹ + (H / P)⁻¹) < 1)
    (hα : α ∈ arc (R0 / P) v) :
    S1star X Y H P α = ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
      T1 X Y (α - v.2 / v.1) := by
  unfold S1star
  rw [Finset.sum_eq_single v]
  · exact Set.indicator_of_mem (show α ∈ arc (H / P) v from le_trans hα hδ) _
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro hαw
    exact hne (kA_arcPairs_unique hv hw hα hαw hs).symm
  · intro h; exact absurd hv h

/-- PROVED. P0088 page 5 displays 16 and 17, the same reduction for S2*. -/
private theorem kA_S2star_on_arc {Y H P R0 α : ℝ} {v : ℕ × ℕ} (hv : v ∈ arcPairs P)
    (hδ : (R0 / P)⁻¹ ≤ (H / P)⁻¹) (hs : P * ((R0 / P)⁻¹ + (H / P)⁻¹) < 1)
    (hα : α ∈ arc (R0 / P) v) :
    S2star Y H P α = U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
      T2 Y P (α - v.2 / v.1) := by
  unfold S2star
  rw [Finset.sum_eq_single v]
  · exact Set.indicator_of_mem (show α ∈ arc (H / P) v from le_trans hα hδ) _
  · intro w hw hne
    apply Set.indicator_of_notMem
    intro hαw
    exact hne (kA_arcPairs_unique hv hw hα hαw hs).symm
  · intro h; exact absurd hv h

/-- PROVED. P0088 page 7, step to display 27: under the width conditions the integral
termA over M0 splits as the sum over the arcs of the single arc terms. -/
private theorem kA_termA_eq_general (X Y H P : ℝ) (n : ℕ) (hP1 : 1 ≤ P)
    (hδ : (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹)
    (hs : P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1)
    (hδ0 : 0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹) :
    termA X Y H P n =
      ∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc (Y * P ^ (-2 : ℤ) / P) v,
          fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
            (T1 X Y (α - v.2 / v.1) * T2 Y P (α - v.2 / v.1)) := by
  set R0 := Y * P ^ (-2 : ℤ) with hR0
  have hη0 : 0 ≤ (H / P)⁻¹ := hδ0.trans hδ
  have h1 : (R0 / P)⁻¹ < 1 := by nlinarith
  have hss : P * ((R0 / P)⁻¹ + (R0 / P)⁻¹) < 1 := by nlinarith
  unfold termA
  rw [kA_Ioc_inter_majorArcs_eq hP1 h1]
  have hmeas : ∀ v ∈ arcPairs P, MeasurableSet (Set.Ioc (0 : ℝ) 1 ∩ arc (R0 / P) v) :=
    fun v _ => measurableSet_Ioc.inter (kA_measurableSet_arc _ v)
  have hdisj : Set.Pairwise (↑(arcPairs P))
      (Function.onFun Disjoint fun v => Set.Ioc (0 : ℝ) 1 ∩ arc (R0 / P) v) := by
    intro v hv w hw hne
    rw [Function.onFun, Set.disjoint_left]
    rintro α ⟨-, hαv⟩ ⟨-, hαw⟩
    exact hne (kA_arcPairs_unique hv hw hαv hαw hss)
  have he : MemLp (fun α : ℝ => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))) ⊤ volume := by
    simpa only [sub_zero] using kA_fourier_shift_memLp_top (-(n : ℤ)) 0
  have hf : MemLp (fun α : ℝ => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
      (S1star X Y H P α * S2star Y H P α)) ⊤ volume :=
    he.mul (r := ⊤) ((kA_S1star_memLp_top X Y H P).mul (r := ⊤) (S2star_memLp_top Y H P))
  have hper : IntegrableOn (fun α : ℝ => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
      (S1star X Y H P α * S2star Y H P α)) (Set.Ioc (0 : ℝ) 1) :=
    MemLp.integrable (by simp) (hf.mono_measure Measure.restrict_le_self)
  rw [integral_biUnion_finset _ hmeas hdisj (fun v _ => hper.mono_set Set.inter_subset_left)]
  refine Finset.sum_congr rfl (fun v hv => ?_)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (hmeas v hv) (fun α hα => ?_)
  rw [kA_S1star_on_arc hv hδ hs hα.2, kA_S2star_on_arc hv hδ hs hα.2]
  ring

/-- PROVED. P0088 page 4 display 14 and page 6 display 23: in the block range, with
4 P^6 at most K = X^(7/18), K at most Y and K P^(-4) at most H at most Y P^(-4), the M0
width P^3/Y is at most the M width P/H, and P times their sum is below one. -/
private theorem kA_widths_small {P H Y K : ℝ} (hP1 : 1 ≤ P) (hK : 4 * P ^ 6 ≤ K) (hKY : K ≤ Y)
    (hHlo : K * P ^ (-4 : ℤ) ≤ H) (hHhi : H ≤ Y * P ^ (-4 : ℤ)) :
    (Y * P ^ (-2 : ℤ) / P)⁻¹ ≤ (H / P)⁻¹ ∧
      P * ((Y * P ^ (-2 : ℤ) / P)⁻¹ + (H / P)⁻¹) < 1 ∧
      0 ≤ (Y * P ^ (-2 : ℤ) / P)⁻¹ := by
  have hP : 0 < P := by linarith
  have hP4 : 0 < P ^ 4 := by positivity
  have hP6 : 0 < P ^ 6 := by positivity
  have hKpos : 0 < K := by linarith
  have hY : 0 < Y := by linarith
  have e4 : P ^ (-4 : ℤ) = (P ^ 4)⁻¹ := by rw [zpow_neg]; norm_cast
  have e2 : P ^ (-2 : ℤ) = (P ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [e4] at hHlo hHhi
  have hKH : K ≤ H * P ^ 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hP4] at hHlo; exact hHlo
  have hHY : H * P ^ 4 ≤ Y := by
    rw [← div_eq_mul_inv, le_div_iff₀ hP4] at hHhi; exact hHhi
  have hH : 0 < H := by
    by_contra h; push Not at h; nlinarith
  have hδe : (Y * P ^ (-2 : ℤ) / P)⁻¹ = P ^ 3 / Y := by
    rw [e2]; field_simp
  have hηe : (H / P)⁻¹ = P / H := inv_div H P
  rw [hδe, hηe]
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hp42 : P ^ 4 = P ^ 2 * P ^ 2 := by ring
  have hp6 : P ^ 6 = P ^ 2 * P ^ 4 := by ring
  refine ⟨?_, ?_, by positivity⟩
  · rw [div_le_div_iff₀ hY hH]
    have : P ^ 3 * H * P ^ 2 ≤ P * Y := by nlinarith
    nlinarith
  · have a1 : P * (P ^ 3 / Y) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hY]
      have : P * P ^ 3 = P ^ 4 := by ring
      rw [this]; nlinarith
    have a2 : P * (P / H) ≤ 1 / 4 := by
      rw [← mul_div_assoc, div_le_iff₀ hH]
      have : 4 * P ^ 2 * P ^ 4 ≤ H * P ^ 4 := by nlinarith
      have h4 : 4 * P ^ 2 ≤ H := le_of_mul_le_mul_right this hP4
      nlinarith
    rw [mul_add]; linarith

/-- PROVED. P0088 page 7, step to display 27, arc disjointness on M0: for large X in the
block range termA splits as the sum over the arcs of the single arc terms. -/
private theorem kA_termA_arc_sum :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X H : ℝ, X0 ≤ X →
      X ^ (7 / 18 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
      H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) → ∀ n : ℕ,
        termA X (windowY X ε) H (Real.log X ^ B) n =
          ∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
            ∫ α in Set.Ioc (0 : ℝ) 1 ∩
                arc (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B) v,
              fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
                (T1 X (windowY X ε) (α - v.2 / v.1) *
                  T2 (windowY X ε) (Real.log X ^ B) (α - v.2 / v.1)) := by
  intro B hB ε hε
  have hlit := (isLittleO_log_rpow_rpow_atTop (B * 6)
    (show (0 : ℝ) < 7 / 18 by norm_num)).bound (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop (3 : ℝ)).and hlit)
  refine ⟨X0, ?_⟩
  intro X H hX hlo hhi n
  obtain ⟨hX3, hbd⟩ := hX0 X hX
  have hX0' : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hX0']
    exact Real.exp_one_lt_three.le.trans hX3
  set P := Real.log X ^ B with hPdef
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP6 : Real.log X ^ (B * 6) = P ^ 6 := by
    rw [Real.rpow_mul (by linarith), ← Real.rpow_natCast]; norm_num [hPdef]
  rw [hP6, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (Real.rpow_nonneg hX0'.le _)] at hbd
  have hK : 4 * P ^ 6 ≤ X ^ (7 / 18 : ℝ) := by linarith
  have hKY : X ^ (7 / 18 : ℝ) ≤ windowY X ε :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  obtain ⟨hδ, hs, hδ0⟩ := kA_widths_small hP1 hK hKY hlo hhi
  exact kA_termA_eq_general X (windowY X ε) H P n hP1 hδ hs hδ0

/-- PROVED. P0088 page 7 display 27: for large X the M0 arc parameter Y P^(-3) exceeds one,
so each M0 arc has half width below 1/q. -/
private theorem kA_R_gt_one (B : ℝ) (_hB : 0 < B) (ε : ℝ) (hε : 0 < ε) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      1 < windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (3 * B) (by norm_num : (0:ℝ) < 7 / 12)).bound
    (by norm_num : (0:ℝ) < 1 / 2)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (h1.and (Filter.eventually_ge_atTop (3 : ℝ)))
  refine ⟨X0, fun X hX => ?_⟩
  obtain ⟨hb, hX3⟩ := hX0 X hX
  have hXpos : 0 < X := by linarith
  have hL : 1 < Real.log X := by
    rw [Real.lt_log_iff_exp_lt hXpos]
    have := Real.exp_one_lt_d9; linarith
  have hLpos : 0 < Real.log X := by linarith
  have hPpos : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hLpos _
  have hP3 : (Real.log X ^ B) ^ (3 : ℕ) = Real.log X ^ (3 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; ring_nf
  have hY : X ^ (7 / 12 : ℝ) ≤ windowY X ε := by
    unfold windowY
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hXp : 0 < X ^ (7 / 12 : ℝ) := Real.rpow_pos_of_pos hXpos _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
    Real.norm_of_nonneg hXp.le] at hb
  have hlt : (Real.log X ^ B) ^ (3 : ℕ) < windowY X ε := by rw [hP3]; linarith
  rw [zpow_neg, zpow_two, div_eq_mul_inv, mul_assoc, ← mul_inv, mul_comm (Real.log X ^ B * Real.log X ^ B), ← div_eq_mul_inv, one_lt_div (by positivity)]
  calc (Real.log X ^ B * (Real.log X ^ B * Real.log X ^ B)) = (Real.log X ^ B) ^ (3 : ℕ) := by ring
    _ < _ := hlt

/-- PROVED. P0088 page 4 display 15: the arc M(q, a) is the closed interval
a/q - r/q to a/q + r/q with r = R^(-1). -/
private theorem kA_mem_arc_iff (R : ℝ) (q a : ℕ) (hq : 0 < q) (α : ℝ) :
    α ∈ arc R (q, a) ↔ α ∈ Set.Icc ((a : ℝ) / q - R⁻¹ / q) ((a : ℝ) / q + R⁻¹ / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  simp only [arc, Set.mem_setOf_eq, Set.mem_Icc, abs_le]
  rw [← sub_div, ← add_div, div_le_iff₀ hq', le_div_iff₀ hq']
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

/-- PROVED. P0088 page 7 display 27: shifting alpha by c turns e(-n alpha) into
e(-n c) e(-n beta). -/
private theorem kA_shift_integral (n : ℕ) (g : ℝ → ℂ) (l u c : ℝ) :
    (∫ α in l..u, fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - c)) =
      fourier (-(n : ℤ)) (c : AddCircle (1 : ℝ)) *
        ∫ β in (l - c)..(u - c), fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
  set F : ℝ → ℂ := fun β => fourier (-(n : ℤ)) (c : AddCircle (1 : ℝ)) *
        (fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β) with hF
  have h : ∀ α : ℝ, fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - c) = F (α - c) := by
    intro α
    simp only [hF]
    have : fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) = fourier (-(n : ℤ)) (c : AddCircle (1 : ℝ))
        * fourier (-(n : ℤ)) ((α - c : ℝ) : AddCircle (1 : ℝ)) := by
      rw [fourier_coe_apply, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [this]; ring
  calc (∫ α in l..u, fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - c))
      = ∫ α in l..u, F (α - c) := by congr 1; funext α; exact h α
    _ = ∫ β in (l - c)..(u - c), F β := intervalIntegral.integral_comp_sub_right F c
    _ = _ := by rw [hF]; exact intervalIntegral.integral_const_mul _ _

/-- PROVED. P0088 page 9 display 45: e(-n a/q) on the circle is ee(-an/q). -/
private theorem kA_fourier_rat (n a q : ℕ) :
    fourier (-(n : ℤ)) (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ)) =
      U1534.ee (-((a * n : ℕ) : ℝ) / q) := by
  rw [fourier_coe_apply]
  unfold U1534.ee
  congr 1
  push_cast
  ring

/-- PROVED. P0088 page 7: e(-n) on the circle at one is one. -/
private theorem kA_fourier_at_one (n : ℕ) :
    fourier (-(n : ℤ)) (((1 : ℝ)) : AddCircle (1 : ℝ)) = 1 := by
  rw [AddCircle.coe_period]
  simp

/-- PROVED. P0088 page 4 display 8: S(1, a) = 1. -/
private theorem kA_gaussS_one (a : ℕ) : U1534.gaussS 1 a = 1 := by
  unfold U1534.gaussS
  have h2 : (Finset.range 1).filter (fun x => Nat.Coprime x 1) = {0} := rfl
  rw [h2, Finset.sum_singleton]
  simp [U1534.ee]

/-- PROVED. P0088 page 7 display 27: for q at least 2 and 1 at most a below q, the arc around
a/q of half width R^(-1)/q with R above one lies inside the period, and shifting by a/q gives
e(-an/q) times the integral over the centred interval. -/
private theorem kA_term_ge_two (R : ℝ) (hR : 1 < R) (q a : ℕ) (hq : 2 ≤ q) (ha1 : 1 ≤ a) (ha2 : a < q)
    (n : ℕ) (g : ℝ → ℂ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - (a : ℝ) / q)) =
      U1534.ee (-((a * n : ℕ) : ℝ) / q) *
        ∫ β in -(R⁻¹ / q)..(R⁻¹ / q), fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < q := by linarith
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have ha2' : (a : ℝ) + 1 ≤ q := by exact_mod_cast ha2
  have hr0 : 0 < R⁻¹ := inv_pos.mpr (by linarith)
  have hr1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hset : Set.Ioc (0 : ℝ) 1 ∩ arc R (q, a) =
      Set.Icc ((a : ℝ) / q - R⁻¹ / q) ((a : ℝ) / q + R⁻¹ / q) := by
    ext α
    rw [Set.mem_inter_iff, kA_mem_arc_iff R q a (by omega)]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨⟨?_, ?_⟩, h⟩
      · have : 0 < (a : ℝ) / q - R⁻¹ / q := by
          rw [← sub_div]; exact div_pos (by linarith) hqpos
        linarith [h.1]
      · have : (a : ℝ) / q + R⁻¹ / q ≤ 1 := by
          rw [← add_div, div_le_one hqpos]; linarith
        linarith [h.2]
  rw [hset, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by have : 0 ≤ R⁻¹ / q := by positivity
        linarith), kA_shift_integral, kA_fourier_rat]
  congr 2 <;> ring

/-- PROVED. P0088 page 7 display 27 at q = 1: the half arcs at 0 and at 1 inside the period
join, after the shift at 1, into one integral over the interval from -R^(-1) to R^(-1). -/
private theorem kA_term_one (R : ℝ) (hR : 1 < R) (n : ℕ) (g : ℝ → ℂ) (hg : Continuous g) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 0),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) +
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 1),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) =
      ∫ β in -(R⁻¹ / ((1 : ℕ) : ℝ))..(R⁻¹ / ((1 : ℕ) : ℝ)),
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
  have hr0 : 0 < R⁻¹ := inv_pos.mpr (by linarith)
  have hr1 : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hs0 : Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 0) = Set.Ioc 0 R⁻¹ := by
    ext α
    rw [Set.mem_inter_iff, kA_mem_arc_iff R 1 0 (by norm_num)]
    simp only [Set.mem_Ioc, Set.mem_Icc, Nat.cast_zero, Nat.cast_one, div_one, zero_sub,
      zero_add]
    constructor
    · rintro ⟨⟨h1, _⟩, _, h4⟩; exact ⟨h1, h4⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith⟩, by linarith, h2⟩
  have hs1 : Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 1) = Set.Icc (1 - R⁻¹) 1 := by
    ext α
    rw [Set.mem_inter_iff, kA_mem_arc_iff R 1 1 (by norm_num)]
    simp only [Set.mem_Ioc, Set.mem_Icc, Nat.cast_one, div_one]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, _⟩; exact ⟨h3, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, h2⟩, h1, by linarith⟩
  have hf : Continuous (fun β : ℝ => fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β) := by
    fun_prop
  have h0 : (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 0),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - ((0 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) =
      ∫ β in (0 : ℝ)..R⁻¹, fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
    rw [hs0, intervalIntegral.integral_of_le hr0.le]
    simp
  have h1 : (∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R (1, 1),
        fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - ((1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ))) =
      ∫ β in -R⁻¹..0, fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
    rw [hs1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have := kA_shift_integral n g (1 - R⁻¹) 1 1
    simp only [Nat.cast_one, div_one]
    rw [this, kA_fourier_at_one, one_mul]
    congr 1 <;> ring
  rw [h0, h1, add_comm, intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  simp

/-- PROVED. P0088 page 7 display 27 with page 9 display 45: the sum over the arc pairs q, a
of mu(q) S(q, a) / phi(q)^2 times the arc integrals regroups by q into A2(n, q) times the
integral over the interval from -R^(-1)/q to R^(-1)/q, for any R above one. -/
private theorem kA_regroup_general (P R : ℝ) (hR : 1 < R) (n : ℕ) (g : ℝ → ℂ) (hg : Continuous g) :
    (∑ v ∈ arcPairs P,
        ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
          (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
        ∫ α in Set.Ioc (0 : ℝ) 1 ∩ arc R v,
          fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) * g (α - v.2 / v.1)) =
      ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q *
        ∫ β in -(R⁻¹ / q)..(R⁻¹ / q), fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * g β := by
  unfold arcPairs
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  rw [← Finset.sum_filter]
  rw [Finset.mem_Icc] at hq
  rcases Nat.lt_or_ge q 2 with hq2 | hq2
  · have hq1 : q = 1 := by omega
    subst hq1
    have hset : (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ 1 ∧ Nat.Coprime a 1) = {0, 1} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
        Nat.coprime_one_right_eq_true, and_true]
      omega
    rw [hset, Finset.sum_pair (by norm_num), U1534.A2_one, one_mul]
    simp only [ArithmeticFunction.moebius_apply_one, Nat.totient_one, kA_gaussS_one]
    norm_num only [Int.cast_one, Nat.cast_one, div_one, one_mul]
    have := kA_term_one R hR n g hg
    simp only [Nat.cast_one, Nat.cast_zero, div_one] at this
    simpa using this
  · have hset : (Finset.range (⌊P⌋₊ + 1)).filter (fun a => a ≤ q ∧ Nat.Coprime a q) =
        (Finset.range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, h2, h3⟩
        refine ⟨lt_of_le_of_ne h2 ?_, h3⟩
        rintro rfl
        rw [Nat.coprime_self] at h3; omega
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h1.le, h2⟩
    rw [hset]
    unfold U1534.A2
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a ha => ?_)
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have ha1 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; rw [Nat.coprime_zero_left] at ha; omega
      · exact h
    simp only
    rw [kA_term_ge_two R hR q a hq2 ha1 ha.1 n g]
    ring

/-- PROVED. P0088 page 5: T1 times T2 is continuous in beta, a finite trigonometric sum. -/
private theorem kA_T1T2_continuous (X Y P : ℝ) : Continuous (fun β => T1 X Y β * T2 Y P β) := by
  unfold T1 T2
  fun_prop

/-- PROVED. P0088 page 7 display 27 with page 9 display 45: regrouping of the M0 arc integrals
by q into A2(n, q) times the centred interval integrals. -/
private theorem kA_arc_sum_regroup :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X →
      ∀ n : ℕ,
        (∑ v ∈ arcPairs (Real.log X ^ B),
            ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
              (U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ)) *
            ∫ α in Set.Ioc (0 : ℝ) 1 ∩
                arc (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B) v,
              fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
                (T1 X (windowY X ε) (α - v.2 / v.1) *
                  T2 (windowY X ε) (Real.log X ^ B) (α - v.2 / v.1))) =
          ∑ q ∈ Finset.Icc 1 ⌊Real.log X ^ B⌋₊, U1534.A2 n q *
            ∫ β in -((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q)..
                ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q),
              fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
                (T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β) := by
  intro B hB ε hε
  obtain ⟨X0, hX0⟩ := kA_R_gt_one B hB ε hε
  refine ⟨X0, fun X hX n => ?_⟩
  exact kA_regroup_general (Real.log X ^ B) _ (hX0 X hX) n
    (fun β => T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β)
    (kA_T1T2_continuous _ _ _)

/-- PROVED. P0088 page 7: e(k beta) integrates to one over [-1/2, 1/2] when k = 0 and to
zero otherwise. -/
private theorem kA_fourier_interval_integral (k : ℤ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2), fourier k (β : AddCircle (1 : ℝ))) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [fourier_zero, intervalIntegral.integral_const, ite_true]
    norm_num
  · rw [if_neg hk]
    have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have h : (fun β : ℝ => fourier k (β : AddCircle (1 : ℝ))) =
        fun β : ℝ => Complex.exp ((2 * π * Complex.I * k) * β) := by
      funext β
      rw [fourier_coe_apply]; push_cast; rw [div_one]
    rw [h, integral_exp_mul_complex hc]
    have e : Complex.exp (2 * π * Complex.I * k * ((1 / 2 : ℝ) : ℂ)) =
        Complex.exp (2 * π * Complex.I * k * ((-(1 / 2 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (k * (2 * π * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [e, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- PROVED. P0088 page 7 after display 27, I(n) as the full integral of T1 T2 e(-beta n)
over [-1/2, 1/2], equal to the sum of f1(m1) f2(m2) over m1 + m2^2 = n, that is singInt.
Orthogonality of e(k beta) on one period, finite sums. -/
private theorem kA_fourier_completion (X Y P : ℝ) (n : ℕ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2),
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β)) =
      (singInt X Y P n : ℂ) := by
  set z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  set a : ℕ → ℂ := fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  set b : ℕ → ℂ := fun m => ((f2Weight z0 (m : ℝ) : ℝ) : ℂ)
  have hexp : ∀ β : ℝ, fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β) =
      ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (a m1 * b m2) * fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))
          (β : AddCircle (1 : ℝ)) := by
    intro β
    unfold T1 T2
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m1 _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m2 _ => ?_)
    rw [fourier_add, fourier_add]
    simp only [a, b, z0]
    ring
  simp_rw [hexp]
  have hint : ∀ k : ℤ, IntervalIntegrable (fun β : ℝ => fourier k (β : AddCircle (1 : ℝ)))
      volume (-(1 / 2 : ℝ)) (1 / 2) := fun k =>
    ((fourier k).continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable _ _
  have hc1 : ∀ k : ℤ, Continuous (fun β : ℝ => fourier k (β : AddCircle (1 : ℝ))) := fun k =>
    (fourier k).continuous.comp (AddCircle.continuous_mk' 1)
  have hcont : ∀ m1 : ℕ, Continuous (fun β : ℝ => ∑ m2 ∈ squareWindow Y,
      a m1 * b m2 * fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ))) :=
    fun m1 => continuous_finset_sum _ (fun m2 _ => continuous_const.mul (hc1 _))
  rw [intervalIntegral.integral_finsetSum (fun m1 _ => (hcont m1).intervalIntegrable _ _)]
  have hin : ∀ m1 : ℕ, (∫ β in (-(1 / 2 : ℝ))..(1 / 2), ∑ m2 ∈ squareWindow Y,
      a m1 * b m2 * fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ))) =
      ∑ m2 ∈ squareWindow Y, a m1 * b m2 *
        (if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then 1 else 0) := by
    intro m1
    rw [intervalIntegral.integral_finsetSum (f := fun m2 (β : ℝ) => a m1 * b m2 *
        fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ)))
      (fun m2 _ => (continuous_const.mul (hc1 _)).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl (fun m2 _ => ?_)
    rw [intervalIntegral.integral_const_mul, kA_fourier_interval_integral]
  simp_rw [hin]
  rw [← Finset.sum_product' (primeWindow X Y) (squareWindow Y) (fun m1 m2 => a m1 * b m2 *
    (if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then (1 : ℂ) else 0))]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  unfold singInt windowPairs
  push_cast
  apply Finset.sum_congr
  · ext v
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, primeWindow, squareWindow]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      refine ⟨⟨h1, h3⟩, h2.1, h2.2, h4.1, h4.2, ?_⟩
      have := (Nat.cast_pow v.2 2 : ((v.2 ^ 2 : ℕ) : ℤ) = (v.2 : ℤ) ^ 2)
      omega
    · rintro ⟨⟨h1, h3⟩, h2a, h2b, h4a, h4b, h5⟩
      refine ⟨⟨⟨h1, h2a, h2b⟩, h3, h4a, h4b⟩, ?_⟩
      have := (Nat.cast_pow v.2 2 : ((v.2 ^ 2 : ℕ) : ℤ) = (v.2 : ℤ) ^ 2)
      omega
  · intro v _
    simp only [a, b, z0]
    push_cast
    ring

/-- PROVED. P0088 page 7 display 27: the integral of e(k beta) over [-b, b] is 2b for k = 0
and sin(2 pi k b)/(pi k) otherwise. -/
private theorem kA_fourier_symm_integral (k : ℤ) (b : ℝ) :
    (∫ β in (-b)..b, fourier k (β : AddCircle (1 : ℝ))) =
      ((if k = 0 then 2 * b else Real.sin (2 * π * k * b) / (π * k) : ℝ) : ℂ) := by
  by_cases hk : k = 0
  · subst hk
    simp only [fourier_zero, intervalIntegral.integral_const, if_pos]
    simp
    ring
  · rw [if_neg hk]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      simp [hpi, hk', Complex.I_ne_zero]
    have h : (fun β : ℝ => fourier k (β : AddCircle (1 : ℝ))) =
        fun β : ℝ => Complex.exp ((2 * π * Complex.I * k) * β) := by
      funext β
      rw [fourier_coe_apply]; push_cast; rw [div_one]
    rw [h, integral_exp_mul_complex hc]
    push_cast
    rw [Complex.sin]
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-- PROVED. P0088 page 7 display 27: the integral of T1 T2 e(-n beta) over any interval
expands into the double sum over the two windows of f1 f2 times the integral of e(k beta),
k = m1 + m2^2 - n. -/
private theorem kA_integral_expand (X Y P c d : ℝ) (n : ℕ) :
    (∫ β in c..d, fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β)) =
      ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (((1 / Real.log (m1 : ℝ) : ℝ) : ℂ) *
          ((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) : ℝ) : ℂ)) *
        ∫ β in c..d, fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ)) := by
  set z0 := Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  set a : ℕ → ℂ := fun m => ((1 / Real.log (m : ℝ) : ℝ) : ℂ)
  set b : ℕ → ℂ := fun m => ((f2Weight z0 (m : ℝ) : ℝ) : ℂ)
  have hexp : ∀ β : ℝ, fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β) =
      ∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        (a m1 * b m2) * fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ))
          (β : AddCircle (1 : ℝ)) := by
    intro β
    unfold T1 T2
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m1 _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m2 _ => ?_)
    rw [fourier_add, fourier_add]
    simp only [a, b, z0]
    ring
  simp_rw [hexp]
  have hc1 : ∀ k : ℤ, Continuous (fun β : ℝ => fourier k (β : AddCircle (1 : ℝ))) := fun k =>
    (fourier k).continuous.comp (AddCircle.continuous_mk' 1)
  have hcont : ∀ m1 : ℕ, Continuous (fun β : ℝ => ∑ m2 ∈ squareWindow Y,
      a m1 * b m2 * fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ))) :=
    fun m1 => continuous_finset_sum _ (fun m2 _ => continuous_const.mul (hc1 _))
  rw [intervalIntegral.integral_finsetSum (fun m1 _ => (hcont m1).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun m1 _ => ?_)
  rw [intervalIntegral.integral_finsetSum (f := fun m2 (β : ℝ) => a m1 * b m2 *
      fourier (-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ)) (β : AddCircle (1 : ℝ)))
    (fun m2 _ => (continuous_const.mul (hc1 _)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl (fun m2 _ => ?_)
  rw [intervalIntegral.integral_const_mul]

/-- PROVED. P0088 page 7, the display before 27, in kernel form: the full integral minus the
integral over [-b, b] is the sum of f1(m1) f2(m2) K(m1 + m2^2 - n), with K(k) = 1 - 2b at
k = 0 and K(k) = -sin(2 pi k b)/(pi k) otherwise. -/
private theorem kA_tail_kernel_identity (X Y P b : ℝ) (n : ℕ) :
    (∫ β in (-(1 / 2 : ℝ))..(1 / 2),
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β)) -
      (∫ β in (-b)..b,
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X Y β * T2 Y P β)) =
      ((∑ m1 ∈ primeWindow X Y, ∑ m2 ∈ squareWindow Y,
        1 / Real.log (m1 : ℝ) * f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m2 : ℝ) *
          ((if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then 1 else 0) -
            (if -(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) = 0 then 2 * b else
              Real.sin (2 * π * ((-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * b) /
                (π * ((-(n : ℤ) + (m1 : ℤ) + ((m2 ^ 2 : ℕ) : ℤ) : ℤ) : ℝ)))) : ℝ) : ℂ) := by
  rw [kA_integral_expand, kA_integral_expand, ← Finset.sum_sub_distrib]
  push_cast
  refine Finset.sum_congr rfl (fun m1 _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun m2 _ => ?_)
  rw [kA_fourier_interval_integral, kA_fourier_symm_integral]
  split_ifs <;> push_cast <;> ring

/-- PROVED from kA_kernel_sum_bound and kA_tail_kernel_identity. P0088 page 7, the display before 27:
the integral of T1 T2 e(-beta n) over 1/(q Q0) at most |beta| at most 1/2 is O(Y^(1/2) P^(-2)),
uniformly in q at most P and in n. -/
private theorem kA_tail_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n : ℕ,
        ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2),
            fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
              (T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β)) -
          ∫ β in -((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q)..
              ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q),
            fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
              (T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-2 : ℤ) := by
  intro B hB ε hε hε'
  obtain ⟨C, X0, hC, hK⟩ := kA_kernel_sum_bound B hB ε hε hε'
  refine ⟨C, X0, hC, fun X hX q hq1 hqP n => ?_⟩
  rw [kA_tail_kernel_identity, Complex.norm_real, Real.norm_eq_abs]
  exact hK X hX q hq1 hqP n

/-- PROVED. P0088 page 3: e(x) has norm one. -/
private theorem kA_ee_norm (x : ℝ) : ‖U1534.ee x‖ = 1 := by
  unfold U1534.ee
  have h : (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- PROVED. P0088 page 3 display 8: |S(q, a)| is at most phi(q), the number of
reduced residues in the sum. -/
private theorem kA_gaussS_norm_le (q a : ℕ) : ‖U1534.gaussS q a‖ ≤ (Nat.totient q : ℝ) := by
  unfold U1534.gaussS
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x ∈ (Finset.range q).filter (fun x => Nat.Coprime x q),
      ‖U1534.ee ((a * x ^ 2 : ℕ) / (q : ℝ))‖ = 1 := fun x _ => kA_ee_norm _
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.totient]
  have : (Finset.range q).filter (fun x => Nat.Coprime x q) =
      (Finset.range q).filter (Nat.Coprime q) := by
    apply Finset.filter_congr
    intro x _
    exact Nat.coprime_comm
  rw [this]

/-- PROVED. P0088 page 9 display 45: |A2(n, q)| is at most one, from
|mu(q)| at most one, |S(q, a)| at most phi(q) and phi(q) terms in a. -/
private theorem kA_A2_norm_le_one (n q : ℕ) : ‖U1534.A2 n q‖ ≤ 1 := by
  unfold U1534.A2
  rw [norm_mul]
  have hmu : ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  by_cases hq : Nat.totient q = 0
  · simp [hq]
  have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.pos_of_ne_zero hq
  have hsum : ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      U1534.gaussS q a * U1534.ee (-((a * n : ℕ) : ℝ) / q)‖ ≤
        (Nat.totient q : ℝ) * (Nat.totient q : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
        ‖U1534.gaussS q a * U1534.ee (-((a * n : ℕ) : ℝ) / q)‖ ≤ (Nat.totient q : ℝ) := by
      intro a _
      rw [norm_mul]
      have he : ‖U1534.ee (-((a * n : ℕ) : ℝ) / q)‖ = 1 := kA_ee_norm _
      rw [he, mul_one]
      exact kA_gaussS_norm_le q a
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.range q).filter (fun a => Nat.Coprime a q)).card = Nat.totient q := by
      rw [Nat.totient]
      congr 1
      apply Finset.filter_congr
      intro x _
      exact Nat.coprime_comm
    rw [hc]
  rw [norm_div, norm_pow, Complex.norm_natCast]
  calc ‖((ArithmeticFunction.moebius q : ℤ) : ℂ)‖ / (Nat.totient q : ℝ) ^ 2 *
        ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
          U1534.gaussS q a * U1534.ee (-((a * n : ℕ) : ℝ) / q)‖
      ≤ 1 / (Nat.totient q : ℝ) ^ 2 * ((Nat.totient q : ℝ) * (Nat.totient q : ℝ)) := by
        gcongr
    _ = 1 := by field_simp
/-- Page 7 before display 27 at the endpoint Y = X. The square weight's
logarithmic saving absorbs the number of dyadic shells. -/
private theorem kA_tail_at_equal_windows (B : ℝ) (hB : 0 < B) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ n : ℕ,
      ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2),
          fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
            (T1 X X β * T2 X (Real.log X ^ B) β)) -
        ∫ β in -((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q)..
            ((X * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q),
          fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
            (T1 X X β * T2 X (Real.log X ^ B) β)‖ ≤
        480 * Real.sqrt X * (Real.log X ^ B) ^ (-2 : ℤ) := by
  have eL := Real.tendsto_log_atTop.eventually_ge_atTop (5 : ℝ)
  have eP := ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop (2 : ℝ)
  have eSmall := (isLittleO_log_rpow_rpow_atTop (2 * B)
    (by norm_num : (0 : ℝ) < 1 / 20)).bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp (eL.and (eP.and eSmall))
  refine ⟨max 4 A, ?_⟩
  intro X hX q hq hqP n
  obtain ⟨hL, hP, hsmall⟩ := hA X ((le_max_right _ _).trans hX)
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hRge : 2 ≤ Real.sqrt X := Real.le_sqrt_of_sq_le (by nlinarith : (2 : ℝ) ^ 2 ≤ X)
  let L := Real.log X
  let P := L ^ B
  let R := Real.sqrt X
  let z := X ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
  let b := (X * P ^ (-2 : ℤ) / P)⁻¹ / q
  change 5 ≤ L at hL
  change 2 ≤ P at hP
  change (q : ℝ) ≤ P at hqP
  have hL0 : 0 < L := by linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hR0 : 0 < R := Real.sqrt_pos.mpr hX0
  have hR2 : R * R = X := Real.mul_self_sqrt hX0.le
  have hP2 : P ^ 2 ≤ X ^ (1 / 20 : ℝ) := by
    have hp : P ^ 2 = L ^ (2 * B) := by
      dsimp only [P]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num [mul_comm]
    rw [hp]
    change ‖L ^ (2 * B)‖ ≤ 1 * ‖X ^ (1 / 20 : ℝ)‖ at hsmall
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 _),
      abs_of_pos (Real.rpow_pos_of_pos hX0 _), one_mul] using hsmall
  have hP2R : P ^ 2 ≤ R := by
    rw [show R = X ^ (1 / 2 : ℝ) by exact Real.sqrt_eq_rpow X]
    exact hP2.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hP4R : P ^ 4 ≤ R := by
    calc
      P ^ 4 = (P ^ 2) ^ 2 := by ring
      _ ≤ (X ^ (1 / 20 : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hP2 2
      _ = X ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        norm_num
      _ ≤ R := by
        dsimp only [R]
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hbEq : b = P ^ 3 / ((q : ℝ) * X) := by
    dsimp only [b]
    rw [zpow_neg, zpow_ofNat]
    field_simp
  have hb0 : 0 < b := by rw [hbEq]; positivity
  have hbHalf : b ≤ 1 / 2 := by
    have hP3 : P ^ 3 ≤ R := (pow_le_pow_right₀ hP1 (by norm_num)).trans hP4R
    have hqx := le_mul_of_one_le_left hX0.le hq1
    rw [hbEq, div_le_iff₀ (by positivity : 0 < (q : ℝ) * X)]
    nlinarith [mul_le_mul_of_nonneg_right hRge hR0.le]
  have hfactor : 1 / (b * R) ≤ R / P ^ 2 := by
    rw [div_le_div_iff₀ (by positivity : 0 < b * R) (by positivity : 0 < P ^ 2)]
    have hmul : P ^ 2 ≤ b * X := by
      rw [hbEq]
      have he : (P ^ 3 / ((q : ℝ) * X)) * X = P ^ 3 / (q : ℝ) := by field_simp
      rw [he, le_div_iff₀ hq0]
      nlinarith [mul_le_mul_of_nonneg_right hqP (sq_nonneg P)]
    nlinarith [congrArg (b * ·) hR2]
  have hz0 : 0 < z := by dsimp [z]; positivity
  have hzlog : L / 5 ≤ Real.log z := by
    have hlogP := Real.log_le_log (by positivity : 0 < P ^ 2) hP2
    rw [Real.log_pow, Real.log_rpow hX0] at hlogP
    dsimp only [z]
    rw [Real.log_mul (Real.rpow_pos_of_pos hX0 _).ne' (zpow_ne_zero _ hP0.ne'),
      Real.log_rpow hX0, Real.log_zpow]
    norm_num at hlogP ⊢
    linarith
  have hze : Real.exp 1 ≤ z := (Real.le_log_iff_exp_le hz0).mp (by linarith)
  have hzsq : z ^ 2 = R / P ^ 4 := by
    have hr : (X ^ (1 / 4 : ℝ)) ^ 2 = R := by
      dsimp only [R]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
      norm_num
    dsimp only [z]
    rw [mul_pow, hr, zpow_neg, zpow_ofNat, inv_pow]
    simp only [div_eq_mul_inv]
    congr 2
    ring
  have hzsq_le : z ^ 2 ≤ R / 2 := by
    rw [hzsq]
    exact div_le_div_of_nonneg_left hR0.le (by norm_num)
      (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hP 4])
  have hzlog0 : 0 < Real.log z := by linarith
  have hcoeff : 24 / Real.log z ≤ 120 / L :=
    (div_le_div_iff₀ hzlog0 hL0).mpr (by linarith)
  have hlogR : 1 + Real.log R ≤ L := by
    dsimp only [R, L]
    rw [Real.log_sqrt hX0.le]
    linarith
  have hlogRnonneg : 0 ≤ Real.log R := Real.log_nonneg (show 1 ≤ R by linarith)
  have hE : 2 + 2 * (1 + Real.log R) / (b * R) ≤ 4 * (L * (R / P ^ 2)) := by
    have hRdiv : 1 ≤ R / P ^ 2 := (one_le_div (by positivity)).mpr hP2R
    have hscaled : 1 ≤ L * (R / P ^ 2) := by
      nlinarith [mul_le_mul (show 1 ≤ L by linarith) hRdiv (by norm_num) hL0.le]
    have hh := mul_le_mul hlogR hfactor (by positivity : 0 ≤ 1 / (b * R)) hL0.le
    rw [mul_one_div] at hh
    calc
      _ = 2 + 2 * ((1 + Real.log R) / (b * R)) := by ring
      _ ≤ _ := by linarith
  have hphase (β : ℝ) :
      Complex.exp (-(Complex.I * (2 * Real.pi * (n : ℝ) * β))) =
        fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) := by
    rw [fourier_coe_apply]
    congr 2
    push_cast
    ring
  have htail := LEAF_L7_tail_bound_uniform (X := X) (Y := X) (P := P) (n := n)
    (b := b) (by linarith) hX0 le_rfl hRge hP1 hze hzsq_le hb0 hbHalf
  simp_rw [hphase, mul_assoc (fourier _ _) (T1 _ _ _) (T2 _ _ _)] at htail
  -- The supplier subtracts a constant inside an integral over a unit interval.
  have hcont : Continuous (fun β : ℝ =>
      fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X X β * T2 X P β)) :=
    ((fourier (-(n : ℤ))).continuous.comp (AddCircle.continuous_mk' 1)).mul
      (BlockSplit628.T1T2_continuous X X P)
  have hlen : (1 / 2 : ℝ) - (-(1 / 2)) = 1 := by ring
  rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, hlen, one_smul] at htail
  change ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2),
      fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) * (T1 X X β * T2 X P β)) -
      ∫ β in (-b)..b, fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
        (T1 X X β * T2 X P β)‖ ≤ 480 * R * P ^ (-2 : ℤ)
  refine htail.trans ?_
  calc
    _ ≤ (120 / L) * (2 + 2 * (1 + Real.log R) / (b * R)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ ≤ (120 / L) * (4 * (L * (R / P ^ 2))) :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    _ = 480 * R * P ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_ofNat]
      field_simp
      norm_num

/-- Page 7 display 27. A uniform tail bound for each modulus completes the
inner arc model. Summing over the moduli spends one power of P. -/
private theorem kA_complete_termA (B : ℝ) (hB : 0 < B) (ε : ℝ) (hε : 0 < ε)
    (hTail : ∃ C X0 : ℝ, 0 < C ∧
      ∀ X : ℝ, X0 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → ∀ n : ℕ,
        ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2),
            fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
              (T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β)) -
          ∫ β in -((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q)..
              ((windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ) / Real.log X ^ B)⁻¹ / q),
            fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
              (T1 X (windowY X ε) β * T2 (windowY X ε) (Real.log X ^ B) β)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-2 : ℤ)) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨X1, hA⟩ := kA_termA_arc_sum B hB ε hε
  obtain ⟨X2, hR⟩ := kA_arc_sum_regroup B hB ε hε
  obtain ⟨C, X3, hC, hT⟩ := hTail
  refine ⟨C, max (max X1 X2) (max X3 3), hC, ?_⟩
  intro X H hX hlo hhi n
  have hX1 : X1 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hX
  have hX2 : X2 ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hX
  have hX3 : X3 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hX
  have hX4 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hX
  set Y := windowY X ε with hY
  set P := Real.log X ^ B with hP
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX4
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hPpos : 0 < P := by linarith
  set F : ℝ → ℂ := fun β => fourier (-(n : ℤ)) (β : AddCircle (1 : ℝ)) *
    (T1 X Y β * T2 Y P β) with hF
  set b : ℕ → ℝ := fun q => (Y * P ^ (-2 : ℤ) / P)⁻¹ / q with hb
  have hfull : (singInt X Y P n : ℂ) = ∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β :=
    (kA_fourier_completion X Y P n).symm
  have hser : series2 n P = ∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q := rfl
  have hid : termA X Y H P n - series2 n P * (singInt X Y P n : ℂ) =
      -∑ q ∈ Finset.Icc 1 ⌊P⌋₊, U1534.A2 n q *
        ((∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) - ∫ β in -(b q)..(b q), F β) := by
    rw [hA X H hX1 hlo hhi n, hR X hX2 n, hfull, hser, Finset.sum_mul,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring
  show ‖termA X Y H P n - series2 n P * (singInt X Y P n : ℂ)‖ ≤ _
  rw [hid, norm_neg]
  have hterm : ∀ q ∈ Finset.Icc 1 ⌊P⌋₊, ‖U1534.A2 n q *
      ((∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) - ∫ β in -(b q)..(b q), F β)‖ ≤
        C * Real.sqrt Y * P ^ (-2 : ℤ) := by
    intro q hq
    rw [Finset.mem_Icc] at hq
    have hq1 : 1 ≤ q := hq.1
    have hqP : (q : ℝ) ≤ P := (Nat.cast_le.mpr hq.2).trans (Nat.floor_le hPpos.le)
    rw [norm_mul]
    calc ‖U1534.A2 n q‖ * ‖(∫ β in (-(1 / 2 : ℝ))..(1 / 2), F β) -
          ∫ β in -(b q)..(b q), F β‖
        ≤ 1 * (C * Real.sqrt Y * P ^ (-2 : ℤ)) :=
          mul_le_mul (kA_A2_norm_le_one n q) (hT X hX3 q hq1 hqP n) (norm_nonneg _) zero_le_one
      _ = C * Real.sqrt Y * P ^ (-2 : ℤ) := one_mul _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hfl : ((⌊P⌋₊ : ℕ) : ℝ) ≤ P := Nat.floor_le hPpos.le
  have hs : 0 ≤ C * Real.sqrt Y := mul_nonneg hC.le (Real.sqrt_nonneg _)
  have hz : P * P ^ (-2 : ℤ) ≤ P ^ (-(1 / 4 : ℝ)) := by
    have e1 : P * P ^ (-2 : ℤ) = P ^ (-1 : ℝ) := by
      rw [show (-1 : ℝ) = ((-2 : ℤ) : ℝ) + 1 by norm_num,
        Real.rpow_add hPpos, Real.rpow_intCast, Real.rpow_one, mul_comm]
    rw [e1]
    exact Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
  have hzpos : 0 ≤ P ^ (-2 : ℤ) := (zpow_pos hPpos _).le
  calc ((⌊P⌋₊ : ℕ) : ℝ) * (C * Real.sqrt Y * P ^ (-2 : ℤ))
      ≤ P * (C * Real.sqrt Y * P ^ (-2 : ℤ)) := by
        gcongr
    _ = C * Real.sqrt Y * (P * P ^ (-2 : ℤ)) := by ring
    _ ≤ C * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by gcongr

/-- PROVED. Class MEDIUM. P0088 page 7 display 27.
The proof is the display 27 assembly: the M0 arc sum of the two smooth models,
the regrouping by q into A2(n,q) times the centred interval integrals, the exact
completion to the full period equal to singInt, the kernel tail bound of
KernelBound687, and |A2(n,q)| at most one.  The old LEAF marker is replaced.
Complete the product of the two smooth models from the inner arcs to the
singular main term. The far frequencies use the weighted kernel tail.
The weaker saving P to the minus one quarter suffices. -/
private theorem kA_block_inner_model_tail :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε'
  exact kA_complete_termA B hB ε hε (kA_tail_bound B hB ε hε hε')


/-- Display 27 on the low theta2 slice for every `ε < 5/6`: the inner smooth
model matches the singular main term, from the relaxed display 27 chain with
the block lower end `X^(7/18) P^(-4)` in place of `X^(7/18+ε) P^(-4)` and the
`termA` independence of `H` in the admissible range. -/
private theorem kA_leaf_termA_lt :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε < 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε56 η hη
  obtain ⟨C, X0, hC, htail⟩ := kA_block_inner_model_tail B hB ε hε hε56
  obtain ⟨X1, hW⟩ := Filter.eventually_atTop.mp
    (kC_low_theta_major_widths B ε η hB.le hε hη)
  refine ⟨C, max (max X0 X1) 3, hC, ?_⟩
  intro X H hX hlo hmid hhi n
  have hX0 : X0 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) hX
  have hX1 : X1 ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hP1 : 1 ≤ Real.log X ^ B := by
    refine Real.one_le_rpow ?_ hB.le
    rw [Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX3
  have hPpos : 0 < Real.log X ^ B := by linarith
  set Y := windowY X ε
  set P := Real.log X ^ B
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith)
  have hw := hW X hX1
  have hwH := hw.2 H hlo hhi
  let H' := Y * P ^ (-4 : ℤ)
  have hOld : X ^ (7 / 18 : ℝ) * P ^ (-4 : ℤ) ≤ H' := by
    refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hPpos.le _)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hhi' : H' ≤ Y * P ^ (-4 : ℤ) := le_rfl
  by_cases hη13 : η ≤ 1 / 3
  · have hlo' : Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) ≤ H' := by
      refine mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hPpos.le _)
      calc Y ^ (2 / 3 + η) ≤ Y ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
        _ = Y := Real.rpow_one Y
    have hW' := hw.2 H' hlo' hhi'
    have hSame : termA X Y H P n = termA X Y H' P n := by
      rw [kA_termA_eq_general X Y H P n hP1 hwH.1 hwH.2.1 hwH.2.2.1,
          kA_termA_eq_general X Y H' P n hP1 hW'.1 hW'.2.1 hW'.2.2.1]
    rw [hSame]
    exact htail X H' hX0 hOld hhi' n
  · exfalso
    push_neg at hη13
    have hYgt1 : 1 < Y := Real.one_lt_rpow (by linarith) (by linarith : 0 < 7 / 12 + ε / 2)
    have hbad : Y ^ (2 / 3 + η) * P ^ (-4 : ℤ) ≤ Y ^ (1 : ℝ) * P ^ (-4 : ℤ) := by
      simpa only [Real.rpow_one] using hlo.trans hhi
    have hle : Y ^ (2 / 3 + η) ≤ Y ^ (1 : ℝ) :=
      le_of_mul_le_mul_right hbad (zpow_pos hPpos _)
    have := (Real.rpow_le_rpow_left_iff hYgt1).mp hle
    linarith

/-- P0088 page 7 display 27. The inner smooth model agrees with the singular
main term up to the stated error on the low slice. The equal-window endpoint
uses the square-shell bound for the finite Fourier tail. -/
theorem leaf_termA_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε56 η hη
  rcases lt_or_eq_of_le hε56 with hεlt | rfl
  · exact kA_leaf_termA_lt B hB ε hε hεlt η hη
  have hYX (X : ℝ) : windowY X (5 / 6) = X := by
    unfold windowY
    rw [show (7 / 12 + (5 / 6 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
  obtain ⟨T, hT⟩ := kA_tail_at_equal_windows B hB
  obtain ⟨C, S, hC, hS⟩ := kA_complete_termA B hB (5 / 6) hε (by
    refine ⟨480, T, by norm_num, ?_⟩
    simpa only [hYX] using hT)
  refine ⟨C, max S 1, hC, ?_⟩
  intro X H hX hlo _hmid hhi n
  have hX1 : 1 ≤ X := (le_max_right _ _).trans hX
  have hlo' : X ^ (7 / 18 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H := by
    refine le_trans ?_ hlo
    rw [hYX]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
      (zpow_nonneg (Real.rpow_nonneg (Real.log_nonneg hX1) _) _)
  exact hS X H ((le_max_left _ _).trans hX) hlo' hhi n

/-- P0088 page 6 display 20, the second term of display 28, low theta2 slice.
Gallagher's lemma with hypothesis A2.2; the edge term needs only H at
most about Y P ^ (-4). Same body as BlockSplit628.bound_termB on the low
slice blocks. Split by job P13 in SPLIT_P13_termB.lean, with no sorry of its
own. CONDITIONAL ON the two open leaves P13.leaf_prime_primitive_energy_upper
and P13.leaf_semiprime_primitive_energy_upper and on the existing primitive
leaves of BlockSplit628. -/
theorem leaf_termB_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termB X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) :=
  P13.termB_low_theta_of_leaves

/-- LEAF: P0088 page 6 display 24, the third term of display 28 over M minus M0, low theta2 slice. Class HARD.
CITED. Same body as BlockSplit628.bound_termC on the low slice blocks. -/
theorem leaf_termC_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ, ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε56 η hη
  obtain ⟨D, hD, hE⟩ := kC_low_theta_outer_model_mean_square B ε η hB hε hε56 hη
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp hE
  refine ⟨Real.sqrt (2 * D), max a 3, Real.sqrt_pos.2 (by positivity), ?_⟩
  intro X H hX hlo _hmid hhi n
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hXa : a ≤ X := (le_max_left _ _).trans hX
  have hX1 : 1 ≤ X := by linarith
  have hY1 : 1 ≤ windowY X ε := Real.one_le_rpow hX1 (by positivity)
  have hYX : windowY X ε ≤ X := by
    change X ^ (7 / 12 + ε / 2 : ℝ) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 7 / 12 + ε / 2 ≤ 1)
  have hP : 0 < Real.log X ^ B := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  exact prime_pair_integral_le (sub_nonneg.mpr hYX) hY1 Set.inter_subset_left
    (S2star (windowY X ε) H (Real.log X ^ B)) (S2star_memLp_top _ _ _) hD.le
    (ha X hXa H hlo hhi) hP n

/-- Display 24 for lengths at least four times the square root of Y times
the logarithmic cutoff. The outer model tail uses the same Gauss sum bound. -/
theorem outer_model_term_of_sqrt_length (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
      4 * Real.sqrt (windowY X ε) * Real.log X ^ B ≤ H →
      ∀ n : ℕ, ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ≤
        C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨D, hD, henergy⟩ := outer_square_model_mean_square_of_width B ε hB hε hεhi
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp
    (henergy.and (logPower_lt_roughCutoff B ε hε))
  refine ⟨Real.sqrt (2 * D), max S 3, Real.sqrt_pos.2 (by positivity), ?_⟩
  intro X H hX hsmall n
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  obtain ⟨henergy, hcut⟩ := hS X ((le_max_left _ _).trans hX)
  let Y := windowY X ε
  let P := Real.log X ^ B
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by positivity)
  have hYX : Y ≤ X := by
    change X ^ (7 / 12 + ε / 2 : ℝ) ≤ X
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 7 / 12 + ε / 2 ≤ 1)
  have hlog1 : 1 ≤ Real.log X := (Real.le_log_iff_exp_le hX0).mpr
    (Real.exp_one_lt_three.le.trans hX3)
  have hP1 : 1 ≤ P := Real.one_le_rpow hlog1 hB.le
  have hP : 0 < P := by linarith
  have hPinv : P ^ (-2 : ℤ) ≤ 1 := by
    rw [zpow_neg]
    exact inv_le_one_of_one_le₀ (one_le_zpow₀ hP1 (by norm_num))
  have hroot : 0 < Real.sqrt Y := Real.sqrt_pos.mpr (by linarith)
  have hPsmall : P < Real.sqrt Y := calc
    _ < Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ) := hcut
    _ ≤ Y ^ (1 / 4 : ℝ) := mul_le_of_le_one_right (by positivity) hPinv
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hHpos : 0 < H :=
    (show 0 < 4 * Real.sqrt Y * P by positivity).trans_le hsmall
  have hH : 2 * P ^ 2 < H := by
    nlinarith [mul_lt_mul_of_pos_right hPsmall hP, mul_pos hroot hP]
  have hwidth : P / H ≤ 1 / (4 * Real.sqrt Y) := by
    rw [div_le_div_iff₀ hHpos (by positivity), one_mul]
    linarith only [hsmall]
  exact prime_pair_integral_le (sub_nonneg.mpr hYX) hY1 Set.inter_subset_left
    (S2star Y H P) (S2star_memLp_top _ _ _) hD.le (henergy H hH hwidth) hP n

/-- P0088 page 7 display 26, the fourth term of display 28 over M0, low theta2 slice.
No sorry of its own, design item Q3, 2027-01-01. CONDITIONAL ON the cited leaves
psc_leaf_huxley_short and psc_leaf_siegel_walfisz_short, hypothesis A1.2 for the
primes, through TermDLowThetaUpstream.lean. Same body as
BlockSplit628.block_inner_prime_correction on the low slice blocks. -/
theorem leaf_termD_low_theta :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖(primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α) *
            S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) :=
  TermDUpstream.termD_low_theta

/-- The Fourier factor has norm one. -/
private theorem fourier_shift_memLp_top (k : ℤ) (c : ℝ) :
    MemLp (fun α : ℝ => fourier k ((α - c : ℝ) : AddCircle (1 : ℝ))) ⊤ volume := by
  apply memLp_top_of_bound (by fun_prop) 1
  exact Filter.Eventually.of_forall (fun α => by simp [fourier_apply, Circle.norm_coe])

/-- Page 5 display 21: the finite model sum T1 is essentially bounded. -/
private theorem T1_memLp_top (X Y c : ℝ) : MemLp (fun α => T1 X Y (α - c)) ⊤ volume := by
  unfold T1
  exact memLp_finsetSum _ (fun m _ => (fourier_shift_memLp_top (m : ℤ) c).const_mul _)

/-- Page 5 display 21: the finite model sum T2 is essentially bounded. -/
private theorem T2_memLp_top (Y P c : ℝ) : MemLp (fun α => T2 Y P (α - c)) ⊤ volume := by
  unfold T2
  exact memLp_finsetSum _ (fun m _ => (fourier_shift_memLp_top ((m ^ 2 : ℕ) : ℤ) c).const_mul _)

/-- Page 4 display 15: each closed major arc is measurable. -/
private theorem measurableSet_arc (R : ℝ) (v : ℕ × ℕ) : MeasurableSet (arc R v) := by
  unfold arc
  exact measurableSet_le (by fun_prop) measurable_const

/-- Page 5 display 16: the piecewise model S1star is essentially bounded. -/
private theorem S1star_memLp_top (X Y H P : ℝ) : MemLp (S1star X Y H P) ⊤ volume := by
  unfold S1star
  exact memLp_finsetSum _ (fun v _ =>
    ((T1_memLp_top X Y (v.2 / v.1)).const_mul _).indicator
      (measurableSet_arc (H / P) v).nullMeasurableSet)

/-- Page 5 display 17: the piecewise model S2star is essentially bounded. -/
theorem S2star_memLp_top (Y H P : ℝ) : MemLp (S2star Y H P) ⊤ volume := by
  unfold S2star
  exact memLp_finsetSum _ (fun v _ =>
    ((T2_memLp_top Y P (v.2 / v.1)).const_mul _).indicator
      (measurableSet_arc (H / P) v).nullMeasurableSet)

/-- Page 4 display 13: the prime sum is essentially bounded. -/
private theorem primeSum_memLp_top (X Y : ℝ) : MemLp (primeSum X Y) ⊤ volume := by
  unfold primeSum
  simpa only [sub_zero] using
    memLp_finsetSum ((primeWindow X Y).filter Nat.Prime)
      (fun m _ => fourier_shift_memLp_top (m : ℤ) 0)

/-- Page 4 display 13: the rough sum is essentially bounded. -/
theorem roughSum_memLp_top (Y P : ℝ) : MemLp (roughSum Y P) ⊤ volume := by
  unfold roughSum
  simpa only [sub_zero] using memLp_finsetSum (squareWindow Y)
    (fun m _ => (fourier_shift_memLp_top ((m ^ 2 : ℕ) : ℤ) 0).const_mul
      (roughWeight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) m))

/-- Page 4 display 15: increasing H narrows the major arcs. -/
private theorem majorArcs_antitone {H K P : ℝ} (hH : 0 < H) (hP : 0 < P) (hHK : H ≤ K) :
    majorArcs K P ⊆ majorArcs H P := by
  rintro α ⟨q, hq, hqP, a, hcop, hα⟩
  exact ⟨q, hq, hqP, a, hcop, hα.trans
    (inv_anti₀ (div_pos hH hP) (div_le_div_of_nonneg_right hHK hP.le))⟩

/-- P0088 page 7 display 28, the four term identity of
BlockSplit628.major_error_decomposition, for every positive block length H.
The 7/18 lower bound of the original is used there only to get H positive. -/
theorem major_error_decomposition_pos {X B ε H : ℝ} (hX : 3 ≤ X)
    (hB : 0 < B)
    (hHpos : 0 < H)
    (hhi : H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ))
    (n : ℕ) :
    let Y := windowY X ε
    let P := Real.log X ^ B
    majorError X Y H P n =
      (termA X Y H P n - series2 n P * (singInt X Y P n : ℂ)) +
        termB X Y H P n + termC X Y H P n + termD X Y H P n := by
  dsimp only
  have hdecomp : let Y := windowY X ε; let P := Real.log X ^ B
      majorIntegral X Y H P n =
        termA X Y H P n + termB X Y H P n + termC X Y H P n + termD X Y H P n := by
    let Y := windowY X ε
    let P := Real.log X ^ B
    have hX0 : 0 < X := by linarith
    have hL1 : 1 ≤ Real.log X := by
      rw [Real.le_log_iff_exp_le hX0]
      exact Real.exp_one_lt_three.le.trans hX
    have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
    have hP : 0 < P := by linarith
    have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
    have hH : 0 < H := hHpos
    have hHK : H ≤ Y * P ^ (-2 : ℤ) := hhi.trans
      (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hP1 (by norm_num)) hY.le)
    have hsub : majorArcs (Y * P ^ (-2 : ℤ)) P ⊆ majorArcs H P :=
      majorArcs_antitone hH hP hHK
    let e : ℝ → ℂ := fun α => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))
    let p : ℝ → ℂ := primeSum X Y
    let r : ℝ → ℂ := roughSum Y P
    let s : ℝ → ℂ := S1star X Y H P
    let t : ℝ → ℂ := S2star Y H P
    let M := Set.Ioc (0 : ℝ) 1 ∩ majorArcs H P
    let M0 := Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P
    have he : MemLp e ⊤ volume := by
      simpa only [sub_zero] using fourier_shift_memLp_top (-(n : ℤ)) 0
    have hp : MemLp p ⊤ volume := primeSum_memLp_top X Y
    have hr : MemLp r ⊤ volume := roughSum_memLp_top Y P
    have hs : MemLp s ⊤ volume := S1star_memLp_top X Y H P
    have ht : MemLp t ⊤ volume := S2star_memLp_top Y H P
    have hint (f : ℝ → ℂ) (hf : MemLp f ⊤ volume) (U : Set ℝ)
        (hU : U ⊆ Set.Ioc (0 : ℝ) 1) : IntegrableOn f U := by
      have hper : IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
        MemLp.integrable (by simp) (hf.mono_measure Measure.restrict_le_self)
      exact hper.mono_set hU
    have hB : IntegrableOn (fun α => e α * (p α * (r α - t α))) M :=
      hint _ (he.mul (r := ⊤) (hp.mul (r := ⊤) (hr.sub ht))) _ Set.inter_subset_left
    have hpt : IntegrableOn (fun α => e α * (p α * t α)) M :=
      hint _ (he.mul (r := ⊤) (hp.mul (r := ⊤) ht)) _ Set.inter_subset_left
    have hst : IntegrableOn (fun α => e α * (s α * t α)) M0 :=
      hint _ (he.mul (r := ⊤) (hs.mul (r := ⊤) ht)) _ Set.inter_subset_left
    have hD : IntegrableOn (fun α => e α * ((p α - s α) * t α)) M0 :=
      hint _ (he.mul (r := ⊤) ((hp.sub hs).mul (r := ⊤) ht)) _ Set.inter_subset_left
    have hsplit := integral_inter_add_sdiff
      (measurableSet_majorArcs (Y * P ^ (-2 : ℤ)) P) hpt
    have hset0 : M ∩ majorArcs (Y * P ^ (-2 : ℤ)) P = M0 := by
      ext α
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, hsub h.2⟩, h.2⟩
    have hsetC : M \ majorArcs (Y * P ^ (-2 : ℤ)) P =
        Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) := by
      ext α
      simp only [M, Set.mem_sdiff, Set.mem_inter_iff]
      tauto
    rw [hset0, hsetC] at hsplit
    change (∫ α in M, e α * (p α * r α)) =
      (∫ α in M0, e α * (s α * t α)) +
      (∫ α in M, e α * (p α * (r α - t α))) +
      (∫ α in Set.Ioc (0 : ℝ) 1 ∩
        (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P), e α * (p α * t α)) +
      (∫ α in M0, e α * ((p α - s α) * t α))
    have hfirst : (∫ α in M, e α * (p α * r α)) =
        (∫ α in M, e α * (p α * (r α - t α))) +
        (∫ α in M, e α * (p α * t α)) := by
      rw [← integral_add hB hpt]
      congr 1
      ext α
      ring
    have hsecond : (∫ α in M0, e α * (p α * t α)) =
        (∫ α in M0, e α * (s α * t α)) +
        (∫ α in M0, e α * ((p α - s α) * t α)) := by
      rw [← integral_add hst hD]
      congr 1
      ext α
      ring
    rw [hfirst, ← hsplit, hsecond]
    ring
  have h := majorError_eq_major_integral X (windowY X ε) H (Real.log X ^ B) n
  simp_rw [Task556d.representationPolynomial_eq_prime_mul_rough] at h
  change majorError X (windowY X ε) H (Real.log X ^ B) n =
    majorIntegral X (windowY X ε) H (Real.log X ^ B) n - _ at h
  rw [h, hdecomp]
  ring

/-- P0088 page 7 display 28 squared on the blocks of the low theta2 slice,
from the four term LEAFs above, by the proof of Task628.major_arc_block.
Exact twin of Task768c.leaf_major_arc_block_low_theta. -/
theorem major_arc_block_low_theta_of_terms (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∀ η : ℝ, 0 < η →
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
          ∀ n : ℕ, ‖majorError X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2 ≤
            C * windowY X ε / Real.log X ^ A := by
  refine ⟨2 * A + 1, by linarith, ?_⟩
  intro B hB ε hε hε56 η hη
  have hBpos : 0 < B := by linarith
  obtain ⟨C1, X1, hC1, h27⟩ := leaf_termA_low_theta B hBpos ε hε hε56 η hη
  obtain ⟨C2, X2, hC2, h20⟩ := leaf_termB_low_theta B hBpos ε hε hε56 η hη
  obtain ⟨C3, X3, hC3, h24⟩ := leaf_termC_low_theta B hBpos ε hε hε56 η hη
  obtain ⟨C4, X4, hC4, h26⟩ := leaf_termD_low_theta B hBpos ε hε hε56 η hη
  set K := C1 + C2 + C3 + C4 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨K ^ 2, max (max X1 (max X2 X3)) (max X4 3), by positivity,
    le_trans (by norm_num) (le_max_right _ _ |>.trans (le_max_right _ _)), ?_⟩
  intro X H hX hlo hmid hhi n
  have hX1 : X1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX2 : X2 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_right _ _ |>.trans
    (le_max_left _ _))) hX
  have hX3 : X3 ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _ |>.trans
    (le_max_left _ _))) hX
  have hX4 : X4 ≤ X := le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) hX
  have hX5 : (3 : ℝ) ≤ X := le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) hX
  set Y := windowY X ε with hY
  set L := Real.log X with hLdef
  have hXpos : 0 < X := by linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hXpos]
    exact Real.exp_one_lt_three.le.trans hX5
  have hLpos : 0 < L := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hYnn : 0 ≤ Y := hYpos.le
  have hHpos : 0 < H := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hYpos _)
    (zpow_pos (Real.rpow_pos_of_pos hLpos _) _)) hlo
  set E := ‖majorError X Y H (L ^ B) n‖ with hE
  set R := (L ^ B) ^ (-(1 / 4 : ℝ)) with hR
  have hsplit : majorError X Y H (L ^ B) n =
      (termA X Y H (L ^ B) n - series2 n (L ^ B) * (singInt X Y (L ^ B) n : ℂ)) +
        termB X Y H (L ^ B) n + termC X Y H (L ^ B) n + termD X Y H (L ^ B) n := by
    exact major_error_decomposition_pos hX5 hBpos hHpos hhi n
  have hbound : E ≤ K * Real.sqrt Y * R := by
    rw [hE, hsplit]
    have a1 := h27 X H hX1 hlo hmid hhi n
    have a2 := h20 X H hX2 hlo hmid hhi n
    have a3 := h24 X H hX3 hlo hmid hhi n
    have a4 := (inner_prime_correction_norm_le X Y H (L ^ B) n).trans
      (h26 X H hX4 hlo hmid hhi)
    calc _ ≤ ‖termA X Y H (L ^ B) n - series2 n (L ^ B) * (singInt X Y (L ^ B) n : ℂ)‖ +
          ‖termB X Y H (L ^ B) n‖ + ‖termC X Y H (L ^ B) n‖ + ‖termD X Y H (L ^ B) n‖ :=
            norm_add₄_le
      _ ≤ C1 * Real.sqrt Y * R + C2 * Real.sqrt Y * R + C3 * Real.sqrt Y * R +
          C4 * Real.sqrt Y * R := by gcongr
      _ = K * Real.sqrt Y * R := by rw [hK]; ring
  have hRsq : R ^ 2 ≤ L ^ (-A) := by
    have h1 : R = L ^ (B * (-(1 / 4 : ℝ))) := by rw [hR, ← Real.rpow_mul hLpos.le]
    have h2 : R ^ 2 = L ^ (-(B / 2)) := by
      rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1
      push_cast
      ring
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hEnn : 0 ≤ E := norm_nonneg _
  calc E ^ 2 ≤ (K * Real.sqrt Y * R) ^ 2 := pow_le_pow_left₀ hEnn hbound 2
    _ = K ^ 2 * Y * R ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hYnn]
    _ ≤ K ^ 2 * Y * L ^ (-A) := by gcongr
    _ = K ^ 2 * Y / L ^ A := by rw [Real.rpow_neg hLpos.le, div_eq_mul_inv]

#print axioms kA_tail_at_equal_windows
#print axioms kA_complete_termA
#print axioms leaf_termA_low_theta

/-! ### Public restatements for the shorter residue, job P11, 2026-12-25.
The three arc lemmas are the private lemmas above with their statements
unchanged. The display 27 bound is the proof of leaf_termA_low_theta with the
block lower end `X^(7/18) P^(-4)` kept in place of `Y^(2/3+η) P^(-4)`, which
is all that proof used. Nothing above is changed. -/

/-- PROVED. Public restatement of kA_Ioc_inter_majorArcs_eq: on one period the
set M0 is the union of the arcs around a/q once the width P^3/Y is below one. -/
theorem Ioc_inter_majorArcs_eq_arcs {R0 P : ℝ} (hP1 : 1 ≤ P) (h1 : (R0 / P)⁻¹ < 1) :
    Set.Ioc (0 : ℝ) 1 ∩ majorArcs R0 P =
      ⋃ v ∈ arcPairs P, Set.Ioc (0 : ℝ) 1 ∩ arc (R0 / P) v :=
  kA_Ioc_inter_majorArcs_eq hP1 h1

/-- PROVED. Public restatement of kA_S1star_on_arc: inside the arc around a/q of
M0 the model S1* reduces to the single term of that arc. -/
theorem S1star_on_arc {X Y H P R0 α : ℝ} {v : ℕ × ℕ} (hv : v ∈ arcPairs P)
    (hδ : (R0 / P)⁻¹ ≤ (H / P)⁻¹) (hs : P * ((R0 / P)⁻¹ + (H / P)⁻¹) < 1)
    (hα : α ∈ arc (R0 / P) v) :
    S1star X Y H P α = ((ArithmeticFunction.moebius v.1 : ℤ) : ℂ) / (Nat.totient v.1 : ℂ) *
      T1 X Y (α - v.2 / v.1) :=
  kA_S1star_on_arc hv hδ hs hα

/-- PROVED. Public restatement of kA_S2star_on_arc. -/
theorem S2star_on_arc {Y H P R0 α : ℝ} {v : ℕ × ℕ} (hv : v ∈ arcPairs P)
    (hδ : (R0 / P)⁻¹ ≤ (H / P)⁻¹) (hs : P * ((R0 / P)⁻¹ + (H / P)⁻¹) < 1)
    (hα : α ∈ arc (R0 / P) v) :
    S2star Y H P α = U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
      T2 Y P (α - v.2 / v.1) :=
  kA_S2star_on_arc hv hδ hs hα

/-- PROVED. P0088 page 7 display 27 for every block length between
`X^(7/18) P^(-4)` and `Y P^(-4)`, for every `ε` in `(0, 5/6]`. The proof of
leaf_termA_low_theta, without its lower bound `Y^(2/3+η) P^(-4)`. -/
theorem termA_main_of_lower_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        X ^ (7 / 18 : ℝ) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ n : ℕ,
          ‖termA X (windowY X ε) H (Real.log X ^ B) n -
            series2 n (Real.log X ^ B) * (singInt X (windowY X ε) (Real.log X ^ B) n : ℂ)‖ ≤
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε56
  rcases lt_or_eq_of_le hε56 with hεlt | rfl
  · exact kA_block_inner_model_tail B hB ε hε hεlt
  have hYX (X : ℝ) : windowY X (5 / 6) = X := by
    unfold windowY
    rw [show (7 / 12 + (5 / 6 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
  obtain ⟨T, hT⟩ := kA_tail_at_equal_windows B hB
  exact kA_complete_termA B hB (5 / 6) hε (by
    refine ⟨480, T, by norm_num, ?_⟩
    simpa only [hYX] using hT)

#print axioms Ioc_inter_majorArcs_eq_arcs
#print axioms S1star_on_arc
#print axioms S2star_on_arc
#print axioms termA_main_of_lower_bound

end LeanLab.KumchevLiu2007.Task768e

#print axioms LeanLab.KumchevLiu2007.Task768e.major_error_decomposition_pos
#print axioms LeanLab.KumchevLiu2007.Task768e.major_arc_block_low_theta_of_terms
