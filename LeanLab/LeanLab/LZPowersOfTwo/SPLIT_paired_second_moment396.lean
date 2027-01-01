/-
Split of the paired second moment leaf paired_second_moment396.
AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.LZPowersOfTwo.Decomp396d
import LeanLab.PNTPort.StrongPNT.MediumPNT

open Real Finset MeasureTheory Filter
noncomputable section
namespace LeanLab.LZPowersOfTwo


private theorem character_neg396_z6v3q (u : ℝ) :
    character293 (-u) = starRingEnd ℂ (character293 u) := by
  unfold character293
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem paired_square_expansion396_z6v3q (l m L ε X α : ℝ) :
    (((‖primeSum293 ε X (l * α) * powerSum293 L (m * α)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ m1 ∈ Icc 1 ⌊L⌋₊, ∑ m2 ∈ Icc 1 ⌊L⌋₊,
        ∑ p1 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        ∑ p2 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        ((log p1 * log p2 : ℝ) : ℂ) *
          character293 ((l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2)) * α) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold primeSum293 powerSum293
  simp only [map_mul, map_sum, Complex.conj_ofReal]
  have e1 : ∀ x y z w : ℂ, x * z * (y * w) = (z * w) * (x * y) := fun _ _ _ _ => by ring
  rw [e1, sum_mul_sum, sum_mul_sum]
  simp_rw [sum_mul, mul_sum]
  apply sum_congr rfl; intro m1 _
  apply sum_congr rfl; intro m2 _
  apply sum_congr rfl; intro p1 _
  apply sum_congr rfl; intro p2 _
  rw [← character_neg396_z6v3q, ← character_neg396_z6v3q]
  have h : (l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2)) * α =
      (p1 : ℝ) * (l * α) + -((p2 : ℝ) * (l * α)) +
        ((2 : ℝ) ^ m1 * (m * α) + -((2 : ℝ) ^ m2 * (m * α))) := by ring
  rw [h, character_add293, character_add293, character_add293]
  push_cast
  ring

private theorem paired_tent_identity396_z6v3q (l m L η ε X : ℝ) (hη : 0 < η) :
    (∫ α : ℝ, pairedMoment396 l m L η ε X α) =
      ∑ m1 ∈ Icc 1 ⌊L⌋₊, ∑ m2 ∈ Icc 1 ⌊L⌋₊,
        ∑ p1 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        ∑ p2 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        log p1 * log p2 *
          max 0 (η - |l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2)|) := by
  let T := Icc 1 ⌊L⌋₊ ×ˢ (Icc 1 ⌊L⌋₊ ×ˢ
    ((range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)) ×ˢ
      ((range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)))))
  let w : ℕ × ℕ × ℕ × ℕ → ℂ := fun x => ((log x.2.2.1 * log x.2.2.2 : ℝ) : ℂ)
  let φ : ℕ × ℕ × ℕ × ℕ → ℝ := fun x =>
    l * ((x.2.2.1 : ℝ) - x.2.2.2) + m * ((2 : ℝ) ^ x.1 - 2 ^ x.2.1)
  have key : ∀ α : ℝ, ((pairedMoment396 l m L η ε X α : ℝ) : ℂ) =
      (∑ x ∈ T, w x * character293 (φ x * α)) * (kernel293 η α : ℂ) := by
    intro α
    unfold pairedMoment396
    rw [Complex.ofReal_mul, paired_square_expansion396_z6v3q]
    simp only [T, w, φ, sum_product]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [key]
  rw [finite_kernel_integral293 T w φ η hη]
  simp only [T, w, φ, sum_product]
  push_cast
  rfl

private theorem tent_lattice396_z6v3q (l m η : ℝ) (r : ℚ) (hl : l ≠ 0) (hm : m ≠ 0)
    (hr : (r : ℝ) = l / m) (hη : 0 < η) (hη' : η < |l / r.num|) (u v : ℤ) :
    max 0 (η - |l * (u : ℝ) + m * v|) = if l * (u : ℝ) + m * v = 0 then η else 0 := by
  have hnum : r.num ≠ 0 := by
    intro h
    have : (r : ℝ) = 0 := by rw [Rat.cast_def, h]; simp
    rw [hr] at this
    exact div_ne_zero hl hm this
  have hq : (r.den : ℤ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hr' : l / m = (r.num : ℝ) / ((r.den : ℤ) : ℝ) := by
    rw [← hr, Rat.cast_def]; push_cast; rfl
  have H := rational_lattice_lt_iff293 l m η r.num r.den u v hl hm hnum hq hr' hη hη'
  split_ifs with h0
  · rw [h0]; simp [hη.le]
  · have : η ≤ |l * (u : ℝ) + m * v| := by
      by_contra hc; exact h0 (H.mp (lt_of_not_ge hc))
    simp [this]

private theorem moment_solutions396_z6v3q (l m L η ε X : ℝ) (r : ℚ) (hl : l ≠ 0) (hm : m ≠ 0)
    (hr : (r : ℝ) = l / m) (hη : 0 < η) (hη' : η < |l / r.num|) :
    (∫ α : ℝ, pairedMoment396 l m L η ε X α) =
      η * ∑ m1 ∈ Icc 1 ⌊L⌋₊, ∑ m2 ∈ Icc 1 ⌊L⌋₊,
        ∑ p1 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        ∑ p2 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0 := by
  rw [paired_tent_identity396_z6v3q l m L η ε X hη]
  have ht : ∀ p1 p2 m1 m2 : ℕ,
      max 0 (η - |l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2)|) =
        if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0 then η else 0 := by
    intro p1 p2 m1 m2
    have := tent_lattice396_z6v3q l m η r hl hm hr hη hη' ((p1 : ℤ) - p2) ((2 : ℤ) ^ m1 - 2 ^ m2)
    push_cast at this
    exact this
  simp_rw [ht]
  simp_rw [mul_sum]
  apply sum_congr rfl; intro m1 _
  apply sum_congr rfl; intro m2 _
  apply sum_congr rfl; intro p1 _
  apply sum_congr rfl; intro p2 _
  split_ifs <;> ring

/-- LEAF: the Fourier expansion and the rational-lattice reduction rewrite the paired integral as eta times the finite sum over the solutions of the linear equation. -/
theorem leaf_paired_moment_eq_solutions396
    (l m L η ε X : ℝ) (r : ℚ) (hl : l ≠ 0) (hm : m ≠ 0)
    (hr : (r : ℝ) = l / m) (hη : 0 < η) (hη' : η < |l / r.num|) :
    (∫ α : ℝ, pairedMoment396 l m L η ε X α) =
      η * ∑ m1 ∈ Icc 1 ⌊L⌋₊, ∑ m2 ∈ Icc 1 ⌊L⌋₊,
        ∑ p1 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        ∑ p2 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0 := by
  exact moment_solutions396_z6v3q l m L η ε X r hl hm hr hη hη'

/-- LEAF: for a fixed equal power index m1, the solution sum collapses to the diagonal prime sum. -/
theorem leaf_diagonal_solution396 (l ε X : ℝ) (hl : l ≠ 0) :
    (∑ p1 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
      ∑ p2 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        if l * ((p1 : ℝ) - p2) = 0 then log p1 * log p2 else 0) =
      ∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        log p * log p := by
  apply sum_congr rfl; intro p1 hp1
  have hiff : ∀ p2 : ℕ, (l * ((p1 : ℝ) - p2) = 0) ↔ p1 = p2 := by
    intro p2
    simp only [mul_eq_zero, hl, false_or, sub_eq_zero]
    exact_mod_cast Iff.rfl
  simp_rw [hiff]
  rw [sum_ite_eq]
  simp [hp1]


private theorem sqrt_isLittleO_id396_z6v3q : Real.sqrt =o[atTop] (fun x : ℝ => x) := by
  rw [Asymptotics.isLittleO_iff_tendsto (fun x hx => by simp [hx])]
  have h : Tendsto (fun x : ℝ => (Real.sqrt x)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (by
      simpa using (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr' (by
        filter_upwards [eventually_ge_atTop 0] with x hx
        rw [Real.sqrt_eq_rpow]))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  rw [eq_div_iff hx.ne']
  nth_rewrite 2 [← Real.mul_self_sqrt hx.le]
  field_simp

private theorem theta_div_tendsto_one396_z6v3q :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) := by
  obtain ⟨c, hc, hO⟩ := _root_.MediumPNT
  have hexp : Tendsto (fun x : ℝ => Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10)))
      atTop (nhds 0) := by
    apply tendsto_exp_atBot.comp
    apply Tendsto.const_mul_atTop_of_neg (by linarith)
    exact (tendsto_rpow_atTop (by norm_num)).comp tendsto_log_atTop
  have h1 : (fun x : ℝ => x * Real.exp (-c * Real.log x ^ ((1 : ℝ) / 10))) =o[atTop]
      (fun x : ℝ => x) := by
    have := ((Asymptotics.isLittleO_one_iff ℝ).mpr hexp).mul_isBigO
      (Asymptotics.isBigO_refl (fun x : ℝ => x) atTop)
    simpa [mul_comm] using this
  have hpsi : (Chebyshev.psi - id) =o[atTop] (fun x : ℝ => x) := hO.trans_isLittleO h1
  have hpt : (Chebyshev.psi - Chebyshev.theta) =o[atTop] (fun x : ℝ => x) :=
    Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO sqrt_isLittleO_id396_z6v3q
  have hth : (fun x : ℝ => Chebyshev.theta x - x) =o[atTop] (fun x : ℝ => x) := by
    have := hpsi.sub hpt
    refine this.congr_left ?_
    intro x
    simp
  have ht := hth.tendsto_div_nhds_zero
  have := ht.add_const 1
  rw [zero_add] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  field_simp
  ring

private theorem theta_bounds396_z6v3q (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in atTop, (1 - δ) * x ≤ Chebyshev.theta x ∧ Chebyshev.theta x ≤ (1 + δ) * x := by
  have h := (theta_div_tendsto_one396_z6v3q.eventually (Metric.ball_mem_nhds 1 hδ))
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hx0
  rw [Real.dist_eq, abs_lt] at hx
  obtain ⟨h1, h2⟩ := hx
  constructor
  · have := (le_div_iff₀ hx0).mp (by linarith : 1 - δ ≤ Chebyshev.theta x / x)
    linarith
  · have := (div_le_iff₀ hx0).mp (by linarith : Chebyshev.theta x / x ≤ 1 + δ)
    linarith

private theorem log_nat_nonneg396_z6v3q (n : ℕ) : 0 ≤ log (n : ℝ) :=
  Real.log_natCast_nonneg n

private theorem diag_theta396_z6v3q (ε X : ℝ) (hε : 0 < ε) (hε' : ε < 1) (hX : 1 ≤ X) :
    (∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        log p * log p) ≤
      log X * (Chebyshev.theta X - Chebyshev.theta (ε * X / 2)) := by
  have hX0 : 0 ≤ X := by linarith
  have h1 : (∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        log (p : ℝ) * log p) ≤
      ∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        log X * log p := by
    apply sum_le_sum; intro p hp
    simp only [mem_filter, mem_range] at hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.2.1.pos
    have hpX : (p : ℝ) ≤ X := by
      have := Nat.floor_le hX0
      have h2 : (p : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp hp.1
      linarith
    exact mul_le_mul_of_nonneg_right (log_le_log hp0 hpX) (log_nat_nonneg396_z6v3q p)
  rw [← mul_sum] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (log_nonneg hX))
  let Q := (Ioc 0 ⌊ε * X / 2⌋₊).filter (fun p : ℕ => p.Prime)
  let R := (Ioc 0 ⌊X⌋₊).filter (fun p : ℕ => p.Prime)
  have hdisj : Disjoint
      ((range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ))) Q := by
    rw [disjoint_left]
    intro p hp hq
    simp only [Q, mem_filter, mem_Ioc, mem_range] at hp hq
    have h2 : (p : ℝ) ≤ ⌊ε * X / 2⌋₊ := by exact_mod_cast hq.1.2
    have h3 := Nat.floor_le (show 0 ≤ ε * X / 2 by positivity)
    have h4 : 0 < ε * X := by nlinarith
    linarith [hp.2.2]
  have hsub :
      ((range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ))) ∪ Q ⊆ R := by
    intro p hp
    simp only [Q, R, mem_union, mem_filter, mem_Ioc, mem_range] at hp ⊢
    rcases hp with hp | hp
    · exact ⟨⟨hp.2.1.pos, Nat.lt_succ_iff.mp hp.1⟩, hp.2.1⟩
    · refine ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_le_floor ?_)⟩, hp.2⟩
      nlinarith
  have hθX : Chebyshev.theta X = ∑ p ∈ R, log (p : ℝ) := rfl
  have hθY : Chebyshev.theta (ε * X / 2) = ∑ p ∈ Q, log (p : ℝ) := rfl
  have := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_nat_nonneg396_z6v3q p)
  rw [sum_union hdisj] at this
  rw [hθX, hθY]
  linarith

/-- LEAF: the diagonal contribution with the prime number theorem is at most log 2 times X times the square of the cutoff. -/
theorem leaf_diagonal_bound396 (s : ℕ) (μ : ℕ → ℝ) (ε : ℝ)
    (hM : 0 < ∑ i : Fin s, |μ i|) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop,
      (⌊cutoff293 s μ ε X⌋₊ : ℝ) *
        (∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
          log p * log p) ≤
      log 2 * X * (cutoff293 s μ ε X) ^ 2 := by
  set M := ∑ i : Fin s, |μ i| with hMdef
  set c := log (2 * M) - log ε
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  set K := max 0 (c * (1 - ε / 4) / (ε / 4 * log 2))
  have hcut := cutoff_tendsto353 s μ ε hM hε
  have hhalf : Tendsto (fun X : ℝ => ε * X / 2) atTop atTop := by
    have : Tendsto (fun X : ℝ => (ε / 2) * X) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    convert this using 2; ring
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    theta_bounds396_z6v3q (ε / 8) (by positivity),
    hhalf.eventually (theta_bounds396_z6v3q (ε / 8) (by positivity)),
    hcut.eventually (eventually_ge_atTop K)] with X hX1 hθ hθh hLK
  set L := cutoff293 s μ ε X with hL
  set N := ⌊L⌋₊
  have hX0 : 0 ≤ X := by linarith
  have hL0 : 0 ≤ L := le_trans (le_max_left _ _) hLK
  have hNL : (N : ℝ) ≤ L := Nat.floor_le hL0
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hlogX : log X = L * log 2 + c := by
    have hpos : 0 < ε * X / (2 * M) := by positivity
    have h := Real.log_div_log (b := 2) (x := ε * X / (2 * M))
    rw [hL]
    unfold cutoff293
    rw [← h, div_mul_cancel₀ _ hlog2.ne', Real.log_div (by positivity) (by positivity),
      Real.log_mul hε.ne' (by positivity)]
    ring
  have hlogX0 : 0 ≤ log X := log_nonneg hX1
  have hD : (∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
        log p * log p) ≤ log X * (X * (1 - ε / 4)) := by
    refine (diag_theta396_z6v3q ε X hε hε' hX1).trans (mul_le_mul_of_nonneg_left ?_ hlogX0)
    have h1 := hθ.2
    have h2 := hθh.1
    nlinarith
  have hLc : c * (1 - ε / 4) ≤ ε / 4 * log 2 * L := by
    have h := le_trans (le_max_right _ _) hLK
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hdiag : (N : ℝ) *
        (∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
          log p * log p) ≤ log 2 * X * L ^ 2 := by
    calc (N : ℝ) *
          (∑ p ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
            log p * log p)
        ≤ L * (log X * (X * (1 - ε / 4))) := by
          apply mul_le_mul hNL hD (sum_nonneg (fun p _ =>
            mul_nonneg (log_nat_nonneg396_z6v3q p) (log_nat_nonneg396_z6v3q p))) hL0
      _ = X * (L * ((L * log 2 + c) * (1 - ε / 4))) := by rw [hlogX]; ring
      _ ≤ X * (L * (L * log 2)) := by
          apply mul_le_mul_of_nonneg_left _ hX0
          apply mul_le_mul_of_nonneg_left _ hL0
          nlinarith
      _ = log 2 * X * L ^ 2 := by ring
  simpa [L, N] using hdiag

/-- LEAF: the off-diagonal solution sum is at most bigC times Sprime of the reduced denominator times X times the square of the cutoff. -/
theorem leaf_offdiagonal_bound396 (s : ℕ) (μ : ℕ → ℝ) (l m ε : ℝ)
    (hM : 0 < ∑ i : Fin s, |μ i|) (hl : l ≠ 0) (hm : m ≠ 0)
    (r : ℚ) (hr : (r : ℝ) = l / m) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop,
      (∑ m1 ∈ Icc 1 ⌊cutoff293 s μ ε X⌋₊,
        ∑ m2 ∈ (Icc 1 ⌊cutoff293 s μ ε X⌋₊).erase m1,
          ∑ p1 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
          ∑ p2 ∈ (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)),
            if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
              then log p1 * log p2 else 0) ≤
      bigC * Sprime r.den * X * (cutoff293 s μ ε X) ^ 2 := by
  sorry

/-- Assembly of the paired second moment bound from the four split leaves. -/
theorem paired_second_moment396_split (s : ℕ) (μ : ℕ → ℝ) (l m η ε : ℝ)
    (hM : 0 < ∑ i : Fin s, |μ i|) (hl : l ≠ 0) (hm : m ≠ 0)
    (r : ℚ) (hr : (r : ℝ) = l / m) (hη : 0 < η) (hη' : η < |l / r.num|)
    (hε : 0 < ε) (hε' : ε < 1) :
    ∀ᶠ X : ℝ in atTop,
      (∫ α : ℝ, pairedMoment396 l m (cutoff293 s μ ε X) η ε X α) ≤
        (log 2 + bigC * Sprime r.den) * η * X * (cutoff293 s μ ε X) ^ 2 := by
  filter_upwards [leaf_diagonal_bound396 s μ ε hM hε hε',
    leaf_offdiagonal_bound396 s μ l m ε hM hl hm r hr hε hε'] with X hdiag hoff
  set L := cutoff293 s μ ε X
  set N := ⌊L⌋₊
  let box : Finset ℕ :=
    (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ))
  have hdiag' : (N : ℝ) * (∑ p ∈ box, log p * log p) ≤ log 2 * X * L ^ 2 := by
    simpa [L, N, box] using hdiag
  have hoff' : (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).erase m1,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0) ≤
      bigC * Sprime r.den * X * L ^ 2 := by
    simpa [L, N, box] using hoff
  have hsplit : ∀ m1 ∈ Icc 1 N,
      (∑ m2 ∈ Icc 1 N,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0) =
      (∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m1) = 0
            then log p1 * log p2 else 0) +
      ∑ m2 ∈ (Icc 1 N).erase m1,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0 := by
    intro m1 hm1
    exact (add_sum_erase (Icc 1 N)
      (fun m2 => ∑ p1 ∈ box, ∑ p2 ∈ box,
        if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
          then log p1 * log p2 else 0) hm1).symm
  have hdiagSol : ∀ m1 ∈ Icc 1 N,
      (∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m1) = 0
            then log p1 * log p2 else 0) =
      ∑ p ∈ box, log p * log p := by
    intro m1 _
    have h : ∀ p1 p2 : ℕ,
        (if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m1) = 0
          then log p1 * log p2 else 0) =
        (if l * ((p1 : ℝ) - p2) = 0 then log p1 * log p2 else 0) := by
      intro p1 p2
      simp
    simp_rw [h]
    simpa [box] using leaf_diagonal_solution396 l ε X hl
  have hsum : (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0) =
      (N : ℝ) * (∑ p ∈ box, log p * log p) +
      ∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).erase m1,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0 := by
    rw [sum_congr rfl hsplit, sum_add_distrib]
    congr 1
    calc (∑ m1 ∈ Icc 1 N, ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m1) = 0
            then log p1 * log p2 else 0)
        = ∑ m1 ∈ Icc 1 N, ∑ p ∈ box, log p * log p := by
          apply sum_congr rfl
          intro m1 hm1
          exact hdiagSol m1 hm1
      _ = (N : ℝ) * (∑ p ∈ box, log p * log p) := by
          rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  have hsumBound : (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0) ≤
      (log 2 + bigC * Sprime r.den) * X * L ^ 2 := by
    rw [hsum]
    calc (N : ℝ) * (∑ p ∈ box, log p * log p) +
          (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ (Icc 1 N).erase m1,
            ∑ p1 ∈ box, ∑ p2 ∈ box,
              if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
                then log p1 * log p2 else 0)
        ≤ log 2 * X * L ^ 2 + bigC * Sprime r.den * X * L ^ 2 :=
          add_le_add hdiag' hoff'
      _ = (log 2 + bigC * Sprime r.den) * X * L ^ 2 := by ring
  rw [leaf_paired_moment_eq_solutions396 l m L η ε X r hl hm hr hη hη']
  calc η * (∑ m1 ∈ Icc 1 N, ∑ m2 ∈ Icc 1 N,
        ∑ p1 ∈ box, ∑ p2 ∈ box,
          if l * ((p1 : ℝ) - p2) + m * ((2 : ℝ) ^ m1 - 2 ^ m2) = 0
            then log p1 * log p2 else 0)
      ≤ η * ((log 2 + bigC * Sprime r.den) * X * L ^ 2) :=
        mul_le_mul_of_nonneg_left hsumBound hη.le
    _ = (log 2 + bigC * Sprime r.den) * η * X * L ^ 2 := by ring

end LeanLab.LZPowersOfTwo
