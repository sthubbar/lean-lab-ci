/-
P0069 pages 24 and 27. Second-order quadrature for the
smooth free factor on a residue class.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SmoothTaper860
import Mathlib.MeasureTheory.Integral.IntervalIntegral.TrapezoidalRule

namespace LeanLab.BHP1997.LowerSupply795
open Classical Complex MeasureTheory
open scoped Interval

/-- For a complex smooth weight that vanishes at both endpoints, the
sum over an equally spaced grid, times the step, differs from the
integral by at most the second derivative bound times the length
times the square of the step divided by six. P0069 pages 24 and 27,
display 4.1 and the free factor after display 4.12. -/
theorem norm_grid_sum_sub_integral {a h K : ℝ} (hh : 0 < h)
    {N : ℕ} (hN : 0 < N) (f : ℝ → ℂ) :
    let b := a + (N : ℝ) * h
    ContDiffOn ℝ 2 f (Set.Icc a b) → f a = 0 → f b = 0 →
    (∀ u ∈ Set.Icc a b, ‖iteratedDerivWithin 2 f (Set.Icc a b) u‖ ≤ K) →
    ‖(h : ℂ) * (∑ i ∈ Finset.range (N - 1), f (a + ((i : ℝ) + 1) * h)) -
      (∫ u in a..b, f u)‖ ≤ K * ((N : ℝ) * h) * h ^ 2 / 6 := by
  intro b hf hfa hfb hbound
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  have hab : a < b := lt_add_of_pos_right _ (mul_pos hNR hh)
  have hb : b - a = (N : ℝ) * h := by dsimp only [b]; ring
  have hstep : (b - a) / (N : ℝ) = h := by rw [hb, mul_div_cancel_left₀ _ hNR.ne']
  have hpoint (i : ℕ) : a + ((i : ℝ) + 1) * (b - a) / (N : ℝ) =
      a + ((i : ℝ) + 1) * h := by rw [mul_div_assoc, hstep]
  let S := (h : ℂ) * ∑ i ∈ Finset.range (N - 1), f (a + ((i : ℝ) + 1) * h)
  have hfi : IntervalIntegrable f volume a b :=
    hf.continuousOn.intervalIntegrable_of_Icc hab.le
  have hQ (L : ℂ →L[ℝ] ℝ) (hL : ∀ z : ℂ, |L z| ≤ ‖z‖) :
      |L (S - ∫ u in a..b, f u)| ≤ ((N : ℝ) * h) ^ 3 * K / (12 * (N : ℝ) ^ 2) := by
    have hLdiff : ContDiffOn ℝ 2 (L ∘ f) [[a, b]] := by
      rw [Set.uIcc_of_le hab.le]
      exact L.contDiff.comp_contDiffOn hf
    have hLbound (u : ℝ) : |iteratedDerivWithin 2 (L ∘ f) [[a, b]] u| ≤ K := by
      rw [Set.uIcc_of_le hab.le]
      by_cases hu : u ∈ Set.Icc a b
      · simp only [iteratedDerivWithin_eq_iteratedFDerivWithin]
        rw [L.iteratedFDerivWithin_comp_left (hf u hu) (uniqueDiffOn_Icc hab) hu le_rfl]
        exact (hL _).trans (hbound u hu)
      · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure
          (by rwa [isClosed_Icc.closure_eq])]
        have hK : 0 ≤ K := (norm_nonneg _).trans (hbound a ⟨le_rfl, hab.le⟩)
        simpa using hK
    have hT := trapezoidal_error_le_of_c2 hLdiff hLbound hN
    rw [abs_of_nonneg (sub_nonneg.mpr hab.le), hb] at hT
    have hTr : trapezoidal_integral (L ∘ f) N a b = L S := by
      unfold trapezoidal_integral
      simp only [Function.comp_apply, hfa, hfb, map_zero, add_zero, zero_div, zero_add,
        hstep, hpoint, S, ← Complex.real_smul, map_smul, map_sum, smul_eq_mul]
    rw [trapezoidal_error, hTr] at hT
    rw [map_sub, ← L.intervalIntegral_comp_comm hfi]
    exact hT
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hr := hQ Complex.reCLM Complex.abs_re_le_norm
  have hi := hQ Complex.imCLM Complex.abs_im_le_norm
  calc
    _ ≤ ((N : ℝ) * h) ^ 3 * K / (12 * (N : ℝ) ^ 2) +
        ((N : ℝ) * h) ^ 3 * K / (12 * (N : ℝ) ^ 2) := add_le_add hr hi
    _ = _ := by field_simp; ring

/-- A residue class of spacing at most half the scale has a second-order
quadrature error proportional to the grid step and the scale.
P0069 pages 24 and 27, the smoothed free factor. -/
theorem norm_residue_sum_sub_integral {x K : ℝ} (hx : 0 < x) (f : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f)
    (hsupport : ∀ u : ℝ, u ≤ x / 2 ∨ 2 * x ≤ u → f u = 0)
    (hbound : ∀ u : ℝ, ‖iteratedDeriv 2 f u‖ ≤ K)
    {q r : ℕ} (hq : 0 < q) (hr : r < q) (hqx : (q : ℝ) ≤ x / 2) :
    ‖(∑ k ∈ (Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊).filter (fun k => k % q = r), f k) -
      (∫ u in (x / 2)..(2 * x), f u) / (q : ℂ)‖ ≤ K * x * q / 2 := by
  classical
  let N := ⌈2 * x / (q : ℝ)⌉₊ + 1
  let b := (r : ℝ) + (N : ℝ) * q
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hrq : (r : ℝ) < q := by exact_mod_cast hr
  have hrx : (r : ℝ) < x / 2 := hrq.trans_le hqx
  have hN : 0 < N := by dsimp only [N]; omega
  have hNlo : 2 * x / q + 1 ≤ (N : ℝ) := by
    dsimp only [N]
    push_cast
    linarith [Nat.le_ceil (2 * x / (q : ℝ))]
  have hNhi : (N : ℝ) ≤ 2 * x / q + 2 := by
    dsimp only [N]
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * x / (q : ℝ) by positivity)]
  have hNb : 2 * x ≤ b := by
    have h := mul_le_mul_of_nonneg_right hNlo hqR.le
    rw [add_mul, div_mul_cancel₀ _ hqR.ne', one_mul] at h
    dsimp only [b]
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hwidth : (N : ℝ) * q ≤ 3 * x := by
    have h := mul_le_mul_of_nonneg_right hNhi hqR.le
    rw [add_mul, div_mul_cancel₀ _ hqR.ne'] at h
    linarith
  have hrb : (r : ℝ) < b := lt_add_of_pos_right _ (mul_pos (by exact_mod_cast hN) hqR)
  have hD u (hu : u ∈ Set.Icc (r : ℝ) b) :
      ‖iteratedDerivWithin 2 f (Set.Icc (r : ℝ) b) u‖ ≤ K := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hrb) hf.contDiffAt hu]
    exact hbound u
  have hQ := norm_grid_sum_sub_integral (a := (r : ℝ)) (h := (q : ℝ)) hqR hN f
    hf.contDiffOn (hsupport _ (Or.inl hrx.le)) (hsupport _ (Or.inr hNb)) hD
  have hfs : Function.support f ⊆ Set.Ioc (x / 2) (2 * x) := by
    intro u hu
    rw [Set.mem_Ioc]
    exact ⟨not_le.mp (fun h => hu (hsupport u (Or.inl h))),
      (not_le.mp (fun h => hu (hsupport u (Or.inr h)))).le⟩
  have hfb : Function.support f ⊆ Set.Ioc (r : ℝ) b :=
    hfs.trans (Set.Ioc_subset_Ioc hrx.le hNb)
  have hI : (∫ u in (r : ℝ)..b, f u) = ∫ u in (x / 2)..(2 * x), f u := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset hfb,
      intervalIntegral.integral_eq_integral_of_support_subset hfs]
  let grid (i : ℕ) := r + (i + 1) * q
  let S := (Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊).filter (fun k => k % q = r)
  let T := (Finset.range (N - 1)).image grid
  have hgrid : Function.Injective grid := by
    intro i j hij
    have he := Nat.add_left_cancel hij
    have := (Nat.mul_right_cancel_iff hq).mp he
    omega
  have hS : S ⊆ T := by
    intro k hk
    obtain ⟨hkI, hkr⟩ := Finset.mem_filter.mp hk
    have hklo := Nat.lt_of_floor_lt (Finset.mem_Ioc.mp hkI).1
    have hkhi : (k : ℝ) ≤ 2 * x := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hkI).2).trans
      (Nat.floor_le (by positivity))
    have he := Nat.mod_add_div k q
    rw [hkr] at he
    have hkd : 0 < k / q := by
      by_contra! hd
      rw [Nat.eq_zero_of_le_zero hd, mul_zero, add_zero] at he
      exact (not_lt_of_ge (show (k : ℝ) ≤ x / 2 by rw [← he]; exact hrx.le)) hklo
    have hprod : ((k / q : ℕ) : ℝ) * q ≤ (k : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self k q
    have hmax : k / q ≤ ⌈2 * x / (q : ℝ)⌉₊ := by
      exact_mod_cast ((le_div_iff₀ hqR).mpr (hprod.trans hkhi)).trans
        (Nat.le_ceil (2 * x / (q : ℝ)))
    apply Finset.mem_image.mpr
    refine ⟨k / q - 1, Finset.mem_range.mpr (by dsimp only [N]; omega), ?_⟩
    change r + (k / q - 1 + 1) * q = k
    rw [Nat.sub_add_cancel hkd, mul_comm _ q, he]
  have hsumS : (∑ k ∈ S, f k) = ∑ k ∈ T, f k := by
    apply Finset.sum_subset hS
    intro k hkT hkS
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hkT
    have hmod : grid i % q = r := by
      simp [grid, Nat.add_mod, Nat.mod_eq_of_lt hr]
    have hno : grid i ∉ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊ :=
      fun hmem => hkS (Finset.mem_filter.mpr ⟨hmem, hmod⟩)
    rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hno
    exact hsupport _ (hno.elim
      (fun hlo => Or.inl ((Nat.cast_le.mpr hlo).trans (Nat.floor_le (by positivity))))
      (fun hhi => Or.inr (Nat.lt_of_floor_lt hhi).le))
  have hsum : (∑ k ∈ S, f k) =
      ∑ i ∈ Finset.range (N - 1), f ((r : ℝ) + ((i : ℝ) + 1) * q) := by
    rw [hsumS, Finset.sum_image hgrid.injOn]
    simp only [grid, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [← hsum, hI] at hQ
  let I := ∫ u in (x / 2)..(2 * x), f u
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have he : (q : ℂ) * (∑ k ∈ S, f k) - I = (q : ℂ) * ((∑ k ∈ S, f k) - I / (q : ℂ)) := by
    field_simp
  change ‖(q : ℂ) * (∑ k ∈ S, f k) - I‖ ≤ K * ((N : ℝ) * q) * (q : ℝ) ^ 2 / 6 at hQ
  rw [he, norm_mul, Complex.norm_natCast] at hQ
  have hK : 0 ≤ K := (norm_nonneg _).trans (hbound x)
  have hmain : (q : ℝ) * ‖(∑ k ∈ S, f k) - I / (q : ℂ)‖ ≤
      (q : ℝ) * (K * x * q / 2) := by
    refine hQ.trans ?_
    calc
      _ ≤ K * (3 * x) * (q : ℝ) ^ 2 / 6 := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left hmain hqR

/-- The tapered sum over multiples of s can be grouped into q residue
classes modulo s times q. Second-order quadrature costs q squared
times s after summing those classes. P0069 page 27, the free factor. -/
theorem norm_divisor_supported_sum_sub_integral {x K : ℝ} (hx : 0 < x) (f : ℝ → ℂ)
    (hf : ContDiff ℝ 2 f)
    (hsupport : ∀ u : ℝ, u ≤ x / 2 ∨ 2 * x ≤ u → f u = 0)
    (hbound : ∀ u : ℝ, ‖iteratedDeriv 2 f u‖ ≤ K)
    {q s : ℕ} (hq : 0 < q) (hs : 0 < s) (hqx : ((s * q : ℕ) : ℝ) ≤ x / 2)
    (χ : DirichletCharacter ℂ q) :
    let μ := (∑ r ∈ Finset.range q, χ ((s * r : ℕ) : ZMod q)) / ((s * q : ℕ) : ℂ)
    ‖(∑ k ∈ Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊, f k * (if s ∣ k then χ (k : ZMod q) else 0)) -
      (∫ u in (x / 2)..(2 * x), f u) * μ‖ ≤ K * x * s * (q : ℝ) ^ 2 / 2 := by
  intro μ
  classical
  let P := Finset.Ioc ⌊x / 2⌋₊ ⌊2 * x⌋₊
  let W := Finset.range q
  let S := P.filter (fun k => s ∣ k)
  let D (k : ℕ) := k / s % q
  let c (r : ℕ) := χ ((s * r : ℕ) : ZMod q)
  let F (r : ℕ) := P.filter (fun k => k % (s * q) = s * r)
  have hD (k : ℕ) (_ : k ∈ S) : D k ∈ W := Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have hmod {k : ℕ} (hk : s ∣ k) : k % (s * q) = s * D k := by
    change k % (s * q) = s * (k / s % q)
    nth_rw 1 [← Nat.mul_div_cancel' hk]
    exact Nat.mul_mod_mul_left s (k / s) q
  have hfilter (r : ℕ) : S.filter (fun k => D k = r) = F r := by
    ext k
    simp only [S, F, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hk, hdk⟩, hkr⟩
      exact ⟨hk, (hmod hdk).trans (congrArg (fun n : ℕ => s * n) hkr)⟩
    · rintro ⟨hk, hkr⟩
      have hdk : s ∣ k := by
        refine ⟨r + q * (k / (s * q)), ?_⟩
        have h := Nat.mod_add_div k (s * q)
        rw [hkr] at h
        rw [Nat.mul_add, ← Nat.mul_assoc]
        exact h.symm
      exact ⟨⟨hk, hdk⟩, Nat.mul_left_cancel hs ((hmod hdk).symm.trans hkr)⟩
  have hχ (r k : ℕ) (hk : k ∈ F r) : χ (k : ZMod q) = c r := by
    have he := Nat.mod_add_div k (s * q)
    rw [(Finset.mem_filter.mp hk).2] at he
    rw [← he]
    simp [c, Nat.cast_add, Nat.cast_mul]
  have hsum :
      (∑ k ∈ P, f k * (if s ∣ k then χ (k : ZMod q) else 0)) =
        ∑ r ∈ W, c r * ∑ k ∈ F r, f k := by
    calc
      _ = ∑ k ∈ S, f k * χ (k : ZMod q) := by
        simp only [S, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro k _
        split_ifs <;> simp
      _ = ∑ r ∈ W, ∑ k ∈ S.filter (fun k => D k = r), f k * χ (k : ZMod q) :=
        (Finset.sum_fiberwise_of_maps_to hD _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        rw [hfilter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k hk => by rw [hχ r k hk, mul_comm]
  rw [hsum]
  let I := ∫ u in (x / 2)..(2 * x), f u
  have hsplit : (∑ r ∈ W, c r * ∑ k ∈ F r, f k) - I * μ =
      ∑ r ∈ W, c r * ((∑ k ∈ F r, f k) - I / ((s * q : ℕ) : ℂ)) := by
    simp only [μ, c, W, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, div_eq_mul_inv]
    ring
  change ‖(∑ r ∈ W, c r * ∑ k ∈ F r, f k) - I * μ‖ ≤ _
  rw [hsplit]
  calc
    _ ≤ ∑ r ∈ W, ‖c r * ((∑ k ∈ F r, f k) - I / ((s * q : ℕ) : ℂ))‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ W, K * x * ((s * q : ℕ) : ℝ) / 2 := by
      apply Finset.sum_le_sum
      intro r hr
      rw [norm_mul]
      have hb := norm_residue_sum_sub_integral hx f hf hsupport hbound (Nat.mul_pos hs hq)
        (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr) hs) hqx
      exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans hb
    _ = _ := by
      simp only [W, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul]
      ring

end LeanLab.BHP1997.LowerSupply795
