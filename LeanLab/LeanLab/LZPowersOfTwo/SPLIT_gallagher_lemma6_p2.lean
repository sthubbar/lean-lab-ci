/-
Split of `gallagher_lemma6_p2` into four leaves, one for each band of the allowed
range of `Y`, together with the assembly theorem `gallagher_lemma6_p2_split`.
-/
import LeanLab.LZPowersOfTwo.Burst8Major
import LeanLab.PNTPort.LargeSieve.MontgomeryBT

open Real Finset MeasureTheory Filter Asymptotics
noncomputable section
namespace LeanLab.LZPowersOfTwo.Burst8P2

open LeanLab.LZPowersOfTwo

/-! ### Private helpers for the band leaves (tag `_k7q2`)

These helpers transplant, in expanded form, the finite Gallagher lemma for
exponential sums on a finite set of integers. -/

/-- Overlap of two one-sided windows of length `h`. -/
private theorem win_inter_k7q2 (h : ℝ) (hh : 0 < h) (m n : ℕ) :
    volume.real (Set.Ico ((m : ℝ) - h) m ∩ Set.Ico ((n : ℝ) - h) n) =
      max 0 (h - |(m : ℝ) - n|) := by
  rw [Set.Ico_inter_Ico, measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal', max_comm]
  congr 1
  rcases le_total (m : ℝ) n with hmn | hmn
  · rw [max_eq_right (by linarith), min_eq_left hmn, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_right hmn, abs_of_nonneg (by linarith)]; ring

/-- The square of a window sum is the double sum over overlapping windows. -/
private theorem winSum_sq_k7q2 (T : Finset ℕ) (a : ℕ → ℝ) (h x : ℝ) :
    (∑ n ∈ T, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x) ^ 2 =
      ∑ m ∈ T, ∑ n ∈ T,
        (Set.Ico ((m : ℝ) - h) m ∩ Set.Ico ((n : ℝ) - h) n).indicator
          (fun _ => a m * a n) x := by
  rw [sq, sum_mul_sum]
  apply sum_congr rfl; intro m _
  apply sum_congr rfl; intro n _
  by_cases hm : x ∈ Set.Ico ((m : ℝ) - h) m <;>
    by_cases hn : x ∈ Set.Ico ((n : ℝ) - h) n <;>
    simp [hm, hn, Set.indicator_of_mem, Set.indicator_of_notMem]

private theorem winSum_sq_integral_k7q2 (T : Finset ℕ) (a : ℕ → ℝ) (h : ℝ) (hh : 0 < h) :
    Integrable (fun x : ℝ =>
        (∑ n ∈ T, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x) ^ 2) ∧
    (∫ x : ℝ, (∑ n ∈ T, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x) ^ 2) =
      ∑ m ∈ T, ∑ n ∈ T, a m * a n * max 0 (h - |(m : ℝ) - n|) := by
  have hmeas : ∀ m n : ℕ,
      MeasurableSet (Set.Ico ((m : ℝ) - h) m ∩ Set.Ico ((n : ℝ) - h) n) := fun m n =>
    measurableSet_Ico.inter measurableSet_Ico
  have hfin : ∀ m n : ℕ,
      volume (Set.Ico ((m : ℝ) - h) m ∩ Set.Ico ((n : ℝ) - h) n) ≠ ⊤ := fun m n =>
    ((measure_mono Set.inter_subset_left).trans_lt measure_Ico_lt_top).ne
  have hint : ∀ m n : ℕ,
      Integrable ((Set.Ico ((m : ℝ) - h) m ∩ Set.Ico ((n : ℝ) - h) n).indicator
        (fun _ => a m * a n)) :=
    fun m n => (integrable_indicator_iff (hmeas m n)).mpr (integrableOn_const (hfin m n))
  simp_rw [winSum_sq_k7q2]
  constructor
  · exact integrable_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => hint m n))
  rw [integral_finsetSum _ (fun m _ => integrable_finsetSum _ (fun n _ => hint m n))]
  apply sum_congr rfl; intro m _
  rw [integral_finsetSum _ (fun n _ => hint m n)]
  apply sum_congr rfl; intro n _
  rw [integral_indicator_const _ (hmeas m n), win_inter_k7q2 h hh, smul_eq_mul]
  ring

/-- Negating the phase conjugates the character. -/
private theorem character_neg_k7q2 (u : ℝ) :
    character293 (-u) = starRingEnd ℂ (character293 u) := by
  unfold character293
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem expSum_sq_k7q2 (T : Finset ℕ) (a : ℕ → ℝ) (α : ℝ) :
    ((‖∑ n ∈ T, (a n : ℂ) * character293 ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ T, ∑ n ∈ T,
        ((a m * a n : ℝ) : ℂ) * character293 (((m : ℝ) - n) * α) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [map_sum, map_mul, Complex.conj_ofReal]
  rw [sum_mul_sum]
  apply sum_congr rfl; intro m _
  apply sum_congr rfl; intro n _
  rw [← character_neg_k7q2, show ((m : ℝ) - n) * α = (m : ℝ) * α + -((n : ℝ) * α) by ring,
    character_add293]
  push_cast
  ring

/-- Gallagher's identity in expanded form. -/
private theorem gallagher_identity_k7q2 (T : Finset ℕ) (a : ℕ → ℝ) (h : ℝ) (hh : 0 < h) :
    (∫ α : ℝ, ‖∑ n ∈ T, (a n : ℂ) * character293 ((n : ℝ) * α)‖ ^ 2 * kernel293 h α) =
      ∫ x : ℝ, (∑ n ∈ T, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x) ^ 2 := by
  rw [(winSum_sq_integral_k7q2 T a h hh).2]
  let w : ℕ × ℕ → ℂ := fun x => ((a x.1 * a x.2 : ℝ) : ℂ)
  let φ : ℕ × ℕ → ℝ := fun x => (x.1 : ℝ) - x.2
  have key : ∀ α : ℝ,
      (((‖∑ n ∈ T, (a n : ℂ) * character293 ((n : ℝ) * α)‖ ^ 2 * kernel293 h α : ℝ)) : ℂ) =
      (∑ x ∈ T ×ˢ T, w x * character293 (φ x * α)) * (kernel293 h α : ℂ) := by
    intro α
    rw [Complex.ofReal_mul, expSum_sq_k7q2]
    simp only [w, φ, sum_product]
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [key]
  rw [finite_kernel_integral293 (T ×ˢ T) w φ h hh]
  simp only [w, φ, sum_product]
  push_cast
  rfl

private theorem sinc_ge_k7q2 (t : ℝ) (ht : |t| ≤ π / 2) : 2 / π ≤ Real.sinc t := by
  rcases eq_or_ne t 0 with h0 | h0
  · rw [h0, Real.sinc_zero, div_le_one pi_pos]; linarith [pi_gt_three]
  rw [Real.sinc_of_ne_zero h0]
  have key : ∀ u : ℝ, 0 < u → u ≤ π / 2 → 2 / π ≤ sin u / u := by
    intro u hu hu'
    rw [le_div_iff₀ hu]
    exact Real.mul_le_sin hu.le hu'
  rcases lt_or_gt_of_ne h0 with hn | hp
  · have := key (-t) (by linarith) (by rw [abs_of_neg hn] at ht; linarith)
    rwa [Real.sin_neg, neg_div_neg_eq] at this
  · exact key t hp (by rwa [abs_of_pos hp] at ht)

private theorem kernel_ge_k7q2 (h α : ℝ) (hh : 0 < h) (hα : |α| ≤ 1 / (2 * h)) :
    (2 * h / π) ^ 2 ≤ kernel293 h α := by
  unfold kernel293
  have ht : |π * h * α| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < π * h)]
    calc π * h * |α| ≤ π * h * (1 / (2 * h)) := by gcongr
      _ = π / 2 := by field_simp
  have hs := sinc_ge_k7q2 _ ht
  have h1 : 2 * h / π ≤ h * Real.sinc (π * h * α) := by
    calc 2 * h / π = h * (2 / π) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hh.le
  exact pow_le_pow_left₀ (by positivity) h1 2

/-- Finite Gallagher inequality, in expanded form. -/
private theorem gallagher_bound_k7q2 (T : Finset ℕ) (a : ℕ → ℝ) (Y : ℝ) (hY : 0 < Y) :
    (∫ α in (-Y)..Y, ‖∑ n ∈ T, (a n : ℂ) * character293 ((n : ℝ) * α)‖ ^ 2) ≤
      π ^ 2 * Y ^ 2 * ∫ x : ℝ,
        (∑ n ∈ T, (Set.Ico ((n : ℝ) - (1 / (2 * Y))) n).indicator (fun _ => a n) x) ^ 2 := by
  set h := 1 / (2 * Y) with hh_def
  have hh : 0 < h := by positivity
  let E : ℝ → ℂ := fun α => ∑ n ∈ T, (a n : ℂ) * character293 ((n : ℝ) * α)
  let W : ℝ → ℝ := fun x =>
    ∑ n ∈ T, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x
  change (∫ α in (-Y)..Y, ‖E α‖ ^ 2) ≤ π ^ 2 * Y ^ 2 * ∫ x : ℝ, W x ^ 2
  have hc : Continuous (fun α => ‖E α‖ ^ 2) := by
    have hE : Continuous E := by
      dsimp [E]
      unfold character293
      fun_prop
    exact hE.norm.pow 2
  have hK : Integrable (fun α => ‖E α‖ ^ 2 * kernel293 h α) := by
    let P := ∑ n ∈ T, |a n|
    apply (kernel_integrable293 h).bdd_mul (c := P ^ 2) hc.aestronglyMeasurable
    apply Eventually.of_forall; intro α
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply sum_congr rfl; intro n _
    rw [norm_mul, character_norm293, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hYh : Y = 1 / (2 * h) := by rw [hh_def]; field_simp
  have hpt : ∀ α ∈ Set.Icc (-Y) Y, ‖E α‖ ^ 2 ≤
      (π / (2 * h)) ^ 2 * (‖E α‖ ^ 2 * kernel293 h α) := by
    intro α hα
    have hα' : |α| ≤ 1 / (2 * h) := by rw [← hYh]; exact abs_le.mpr hα
    have hk := kernel_ge_k7q2 h α hh hα'
    have e : (π / (2 * h)) ^ 2 * (2 * h / π) ^ 2 = 1 := by field_simp
    have hn : 0 ≤ ‖E α‖ ^ 2 := sq_nonneg _
    calc ‖E α‖ ^ 2 = (π / (2 * h)) ^ 2 * (2 * h / π) ^ 2 * ‖E α‖ ^ 2 := by
          rw [e, one_mul]
      _ ≤ (π / (2 * h)) ^ 2 * kernel293 h α * ‖E α‖ ^ 2 := by gcongr
      _ = _ := by ring
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc]
  calc (∫ α in Set.Icc (-Y) Y, ‖E α‖ ^ 2)
      ≤ ∫ α in Set.Icc (-Y) Y, (π / (2 * h)) ^ 2 * (‖E α‖ ^ 2 * kernel293 h α) :=
        setIntegral_mono_on (hc.integrableOn_Icc) (hK.const_mul _).integrableOn
          measurableSet_Icc hpt
    _ ≤ ∫ α : ℝ, (π / (2 * h)) ^ 2 * (‖E α‖ ^ 2 * kernel293 h α) :=
        setIntegral_le_integral (hK.const_mul _) (Eventually.of_forall (fun α =>
          mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (kernel_nonneg293 h α))))
    _ = (π / (2 * h)) ^ 2 * ∫ α : ℝ, ‖E α‖ ^ 2 * kernel293 h α := integral_const_mul _ _
    _ = π ^ 2 * Y ^ 2 * ∫ x : ℝ, W x ^ 2 := by
        rw [gallagher_identity_k7q2 T a h hh, hYh]; field_simp; rfl

/-- Measurability of the Selberg integrand, from the monotonicity of `θ`. -/
private theorem selberg_integrand_measurable_k7q2 (h : ℝ) :
    Measurable (fun x : ℝ => (Chebyshev.theta (x + h) - Chebyshev.theta x - h) ^ 2) := by
  have hm : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
  exact (((hm.comp (measurable_id.add_const h)).sub hm).sub_const h).pow_const 2

/-- `S - U` is the exponential sum with coefficient `Λ' - 1` on `εX ≤ n ≤ X`. -/
private theorem su_eq_expSum_k7q2 (ε X α : ℝ) :
    primeSum293 ε X α - discretePrime396 ε X α =
      ∑ n ∈ (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ)),
        (((if n.Prime then log (n : ℝ) else 0) - 1 : ℝ) : ℂ) *
          character293 ((n : ℝ) * α) := by
  let T : Finset ℕ := (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ))
  let a : ℕ → ℝ := fun n => (if n.Prime then log (n : ℝ) else 0) - 1
  change primeSum293 ε X α - discretePrime396 ε X α =
    ∑ n ∈ T, ((a n : ℝ) : ℂ) * character293 ((n : ℝ) * α)
  have hS : primeSum293 ε X α =
      ∑ n ∈ T, (((if n.Prime then log (n : ℝ) else 0 : ℝ)) : ℂ) *
        character293 ((n : ℝ) * α) := by
    unfold primeSum293
    have hset : (range (⌊X⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ)) =
        T.filter (fun n : ℕ => n.Prime) := by
      ext n; simp only [T, mem_filter]; tauto
    rw [hset, sum_filter]
    apply sum_congr rfl; intro n _
    split_ifs <;> simp
  rw [hS]
  unfold discretePrime396
  change (∑ n ∈ T, (((if n.Prime then log (n : ℝ) else 0 : ℝ)) : ℂ) *
      character293 ((n : ℝ) * α)) -
      (∑ n ∈ (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ)),
        character293 ((n : ℝ) * α)) =
    ∑ n ∈ T, ((a n : ℝ) : ℂ) * character293 ((n : ℝ) * α)
  rw [← sum_sub_distrib]
  apply sum_congr rfl; intro n _
  dsimp only [a]
  push_cast
  ring

/-- The window sum over `T` is the sum over the integers of the window. -/
private theorem winSum_eq_filter_k7q2 (T : Finset ℕ) (a : ℕ → ℝ) (h x : ℝ) :
    (∑ n ∈ T, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x) =
      ∑ n ∈ T.filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + h), a n := by
  rw [sum_filter]
  apply sum_congr rfl; intro n _
  have hmem : x ∈ Set.Ico ((n : ℝ) - h) n ↔ x < n ∧ (n : ℝ) ≤ x + h := by
    simp only [Set.mem_Ico]; constructor <;> intro H <;> constructor <;> linarith [H.1, H.2]
  by_cases hx : x ∈ Set.Ico ((n : ℝ) - h) n
  · rw [Set.indicator_of_mem hx, if_pos (hmem.mp hx)]
  · rw [Set.indicator_of_notMem hx, if_neg (fun H => hx (hmem.mpr H))]

/-- Pointwise bound for the window sum of `S - U` with the boundary controlled by `c`. -/
private theorem winSum_su_pointwise_k7q2
    (ε X h c : ℝ) (hε : 0 < ε) (hε' : ε < 1) (hX : 1 ≤ X) (hh : 0 < h) (hc : 0 ≤ c)
    (hbd : ∀ x : ℝ, x ∈ Set.Ico (ε * X - h) (ε * X) ∪ Set.Ioo (X - h) X →
      (∑ n ∈ (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ)),
        (Set.Ico ((n : ℝ) - h) n).indicator
          (fun _ => (if n.Prime then log (n : ℝ) else 0) - 1) x) ^ 2 ≤ c) :
    ∀ x : ℝ,
      (∑ n ∈ (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ)),
        (Set.Ico ((n : ℝ) - h) n).indicator
          (fun _ => (if n.Prime then log (n : ℝ) else 0) - 1) x) ^ 2 ≤
        2 * (Set.Icc (ε * X) X).indicator
            (fun x => (Chebyshev.theta (x + h) - Chebyshev.theta x - h) ^ 2) x +
          2 * (Set.Icc (ε * X) X).indicator (fun _ => (1 : ℝ)) x +
          (Set.Ico (ε * X - h) (ε * X) ∪ Set.Ioo (X - h) X).indicator
            (fun _ => c) x := by
  let T : Finset ℕ := (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ))
  let a : ℕ → ℝ := fun n => (if n.Prime then log (n : ℝ) else 0) - 1
  let W : ℝ → ℝ := fun x => ∑ n ∈ T, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x
  let g : ℝ → ℝ := fun x => (Chebyshev.theta (x + h) - Chebyshev.theta x - h) ^ 2
  let Bd : Set ℝ := Set.Ico (ε * X - h) (ε * X) ∪ Set.Ioo (X - h) X
  change ∀ x : ℝ, W x ^ 2 ≤
    2 * (Set.Icc (ε * X) X).indicator g x +
      2 * (Set.Icc (ε * X) X).indicator (fun _ => (1 : ℝ)) x +
      Bd.indicator (fun _ => c) x
  have hεX : 0 < ε * X := by positivity
  have hX0 : 0 ≤ X := by linarith
  intro x
  have hI1 : 0 ≤ (Set.Icc (ε * X) X).indicator g x :=
    Set.indicator_nonneg (fun _ _ => sq_nonneg _) x
  have hI2 : 0 ≤ (Set.Icc (ε * X) X).indicator (fun _ => (1 : ℝ)) x :=
    Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hI3 : 0 ≤ Bd.indicator (fun _ => c) x :=
    Set.indicator_nonneg (fun _ _ => hc) x
  have hWf : W x = ∑ n ∈ T.filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + h), a n :=
    winSum_eq_filter_k7q2 T a h x
  by_cases hout : x < ε * X - h ∨ X ≤ x
  · have hF : T.filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + h) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro n hn
      simp only [T, mem_filter, mem_range] at hn
      have hnX : (n : ℝ) ≤ X := by
        have := Nat.floor_le hX0
        have h2 : (n : ℝ) ≤ ⌊X⌋₊ := by exact_mod_cast Nat.lt_succ_iff.mp hn.1.1
        linarith
      rcases hout with h1 | h1 <;> linarith [hn.1.2, hn.2.1, hn.2.2]
    rw [hWf, hF, sum_empty]
    nlinarith
  push_neg at hout
  by_cases hbd' : x ∈ Bd
  · rw [Set.indicator_of_mem hbd']
    exact (hbd x hbd').trans (by linarith)
  · have hx_left : ε * X ≤ x := by
      by_contra hx
      push_neg at hx
      exact hbd' (Or.inl ⟨by linarith [hout.1], hx⟩)
    have hxh_le : x + h ≤ X := by
      by_contra hx
      push_neg at hx
      exact hbd' (Or.inr ⟨by linarith, hout.2⟩)
    have hmem : x ∈ Set.Icc (ε * X) X := ⟨hx_left, le_of_lt hout.2⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem,
      Set.indicator_of_notMem hbd']
    have hF : T.filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + h) = Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
      apply Finset.Subset.antisymm
      · intro n hn
        simp only [T, mem_filter, mem_range] at hn
        rw [mem_Ioc]
        have hn1 : (0 : ℝ) < n := lt_of_lt_of_le hεX hn.1.2
        constructor
        · exact (Nat.floor_lt (by linarith)).mpr hn.2.1
        · exact Nat.le_floor hn.2.2
      · intro n hn
        rw [mem_Ioc] at hn
        have h1 : x < n := (Nat.floor_lt (by linarith)).mp hn.1
        have h2 : (n : ℝ) ≤ x + h := (Nat.le_floor_iff (by linarith)).mp hn.2
        simp only [T, mem_filter, mem_range]
        refine ⟨⟨Nat.lt_succ_iff.mpr (Nat.le_floor (by linarith)), by linarith⟩, h1, h2⟩
    have hmono : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
    have htheta : Chebyshev.theta (x + h) - Chebyshev.theta x =
        ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + h⌋₊, (if n.Prime then log (n : ℝ) else 0) := by
      have e : ∀ y : ℝ, Chebyshev.theta y =
          ∑ n ∈ Ioc 0 ⌊y⌋₊, (if n.Prime then log (n : ℝ) else 0) := by
        intro y; unfold Chebyshev.theta; rw [sum_filter]
      rw [e, e, ← sum_Ioc_consecutive _ (Nat.zero_le _) hmono]
      ring
    have hsum : ∑ n ∈ T.filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + h), a n =
        (Chebyshev.theta (x + h) - Chebyshev.theta x - h) +
          (h - ((⌊x + h⌋₊ : ℝ) - ⌊x⌋₊)) := by
      rw [hF, htheta]
      dsimp only [a]
      rw [sum_sub_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hmono]
      ring
    have hE : |h - ((⌊x + h⌋₊ : ℝ) - ⌊x⌋₊)| ≤ 1 := by
      have h1 := Nat.floor_le (by linarith : (0 : ℝ) ≤ x)
      have h2 := Nat.lt_floor_add_one x
      have h3 := Nat.floor_le (show 0 ≤ x + h by linarith)
      have h4 := Nat.lt_floor_add_one (x + h)
      rw [abs_le]; constructor <;> linarith
    rw [hWf, hsum]
    have hE2 : (h - ((⌊x + h⌋₊ : ℝ) - ⌊x⌋₊)) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (h - ((⌊x + h⌋₊ : ℝ) - ⌊x⌋₊))]
    dsimp only [g]
    nlinarith [sq_nonneg ((Chebyshev.theta (x + h) - Chebyshev.theta x - h) -
      (h - ((⌊x + h⌋₊ : ℝ) - ⌊x⌋₊)))]

/-- Integral bound for the window sum of `S - U` with boundary constant `c`. -/
private theorem winSum_su_integral_le_k7q2
    (ε X h c : ℝ) (hε : 0 < ε) (hε' : ε < 1) (hX : 1 ≤ X) (hh : 0 < h) (hc : 0 ≤ c)
    (hbd : ∀ x : ℝ, x ∈ Set.Ico (ε * X - h) (ε * X) ∪ Set.Ioo (X - h) X →
      (∑ n ∈ (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ)),
        (Set.Ico ((n : ℝ) - h) n).indicator
          (fun _ => (if n.Prime then log (n : ℝ) else 0) - 1) x) ^ 2 ≤ c) :
    Integrable (fun x : ℝ =>
        (∑ n ∈ (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ)),
          (Set.Ico ((n : ℝ) - h) n).indicator
            (fun _ => (if n.Prime then log (n : ℝ) else 0) - 1) x) ^ 2) ∧
    (∫ x : ℝ,
        (∑ n ∈ (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ)),
          (Set.Ico ((n : ℝ) - h) n).indicator
            (fun _ => (if n.Prime then log (n : ℝ) else 0) - 1) x) ^ 2) ≤
      2 * selbergJ ε X h + 2 * X + 2 * h * c := by
  let T : Finset ℕ := (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ))
  let a : ℕ → ℝ := fun n => (if n.Prime then log (n : ℝ) else 0) - 1
  let W : ℝ → ℝ := fun x => ∑ n ∈ T, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x
  let g : ℝ → ℝ := fun x => (Chebyshev.theta (x + h) - Chebyshev.theta x - h) ^ 2
  let Bd : Set ℝ := Set.Ico (ε * X - h) (ε * X) ∪ Set.Ioo (X - h) X
  have hεX : 0 < ε * X := by positivity
  have hεXle : ε * X ≤ X := by nlinarith
  change Integrable (fun x => W x ^ 2) ∧ (∫ x, W x ^ 2) ≤ 2 * selbergJ ε X h + 2 * X + 2 * h * c
  have hpoint := winSum_su_pointwise_k7q2 ε X h c hε hε' hX hh hc hbd
  have hWint : Integrable (fun x => W x ^ 2) := by
    have h := (winSum_sq_integral_k7q2 T a h hh).1
    simpa [W] using h
  constructor
  · exact hWint
  have hBd : MeasurableSet Bd := measurableSet_Ico.union measurableSet_Ioo
  have hBdf : volume Bd < ⊤ :=
    (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨measure_Ico_lt_top, measure_Ioo_lt_top⟩)
  have hgI : IntegrableOn g (Set.Icc (ε * X) X) := by
    apply IntegrableOn.of_bound measure_Icc_lt_top
      (selberg_integrand_measurable_k7q2 h).aestronglyMeasurable
      ((2 * Chebyshev.theta (X + h) + h) ^ 2)
    rw [ae_restrict_iff' measurableSet_Icc]
    apply Eventually.of_forall
    intro x hx
    have t1 := Chebyshev.theta_nonneg x
    have t2 := Chebyshev.theta_nonneg (x + h)
    have t3 : Chebyshev.theta (x + h) ≤ Chebyshev.theta (X + h) :=
      Chebyshev.theta_mono (by linarith [hx.2])
    have t4 : Chebyshev.theta x ≤ Chebyshev.theta (X + h) :=
      Chebyshev.theta_mono (by linarith [hx.2])
    change ‖(Chebyshev.theta (x + h) - Chebyshev.theta x - h) ^ 2‖ ≤
      (2 * Chebyshev.theta (X + h) + h) ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2 |>.trans' (le_of_eq (sq_abs _).symm)
    rw [abs_le]; constructor <;> linarith
  have i1 : Integrable ((Set.Icc (ε * X) X).indicator g) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hgI
  have i2 : Integrable ((Set.Icc (ε * X) X).indicator (fun _ => (1 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const measure_Icc_lt_top.ne)
  have i3 : Integrable (Bd.indicator (fun _ => c)) :=
    (integrable_indicator_iff hBd).mpr (integrableOn_const hBdf.ne)
  have hGint : Integrable (fun x => 2 * (Set.Icc (ε * X) X).indicator g x +
      2 * (Set.Icc (ε * X) X).indicator (fun _ => (1 : ℝ)) x +
      Bd.indicator (fun _ => c) x) :=
    ((i1.const_mul 2).add (i2.const_mul 2)).add i3
  have hpoint' : ∀ x : ℝ, W x ^ 2 ≤
      2 * (Set.Icc (ε * X) X).indicator g x +
        2 * (Set.Icc (ε * X) X).indicator (fun _ => (1 : ℝ)) x +
        Bd.indicator (fun _ => c) x := by
    intro x
    simpa [W, g, Bd] using hpoint x
  calc (∫ x : ℝ, W x ^ 2)
      ≤ ∫ x : ℝ, (2 * (Set.Icc (ε * X) X).indicator g x +
          2 * (Set.Icc (ε * X) X).indicator (fun _ => (1 : ℝ)) x +
          Bd.indicator (fun _ => c) x) :=
        integral_mono hWint hGint hpoint'
    _ = 2 * (∫ x : ℝ, (Set.Icc (ε * X) X).indicator g x) +
          2 * (∫ x : ℝ, (Set.Icc (ε * X) X).indicator (fun _ => (1 : ℝ)) x) +
          ∫ x : ℝ, Bd.indicator (fun _ => c) x := by
        rw [integral_add (f := fun x => 2 * (Set.Icc (ε * X) X).indicator g x +
            2 * (Set.Icc (ε * X) X).indicator (fun _ => (1 : ℝ)) x)
            (g := fun x => Bd.indicator (fun _ => c) x)
            ((i1.const_mul 2).add (i2.const_mul 2)) i3,
          integral_add (f := fun x => 2 * (Set.Icc (ε * X) X).indicator g x)
            (g := fun x => 2 * (Set.Icc (ε * X) X).indicator (fun _ => (1 : ℝ)) x)
            (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * selbergJ ε X h + 2 * X + 2 * h * c := by
        have e1 : (∫ x : ℝ, (Set.Icc (ε * X) X).indicator g x) = selbergJ ε X h := by
          rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hεXle]
          rfl
        have e2 : (∫ x : ℝ, (Set.Icc (ε * X) X).indicator (fun _ => (1 : ℝ)) x) ≤ X := by
          rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, mul_one,
            Real.volume_real_Icc_of_le hεXle]
          nlinarith
        have e3 : (∫ x : ℝ, Bd.indicator (fun _ => c) x) ≤ 2 * h * c := by
          rw [integral_indicator_const _ hBd, smul_eq_mul]
          have hv : volume.real Bd ≤ 2 * h := by
            have := measureReal_union_le (μ := volume) (Set.Ico (ε * X - h) (ε * X))
              (Set.Ioo (X - h) X)
            rw [Real.volume_real_Ico_of_le (by linarith),
              Real.volume_real_Ioo_of_le (by linarith)] at this
            linarith
          nlinarith
        linarith

/-- The integers of a window lie in `(⌊x⌋, ⌊x + h⌋]`. -/
private theorem window_subset_k7q2 (ε X h x : ℝ) (hεX : 0 < ε * X) :
    (((range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ))).filter
      (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + h)) ⊆ Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
  intro n hn
  simp only [mem_filter, mem_range] at hn
  rw [mem_Ioc]
  have hn1 : (0 : ℝ) < n := lt_of_lt_of_le hεX hn.1.2
  constructor
  · rcases le_or_gt 0 x with hx | hx
    · exact (Nat.floor_lt hx).mpr hn.2.1
    · rw [Nat.floor_of_nonpos hx.le]; exact_mod_cast hn1
  · exact Nat.le_floor hn.2.2

/-- At most `h + 1` integers lie in a window of length `h`. -/
private theorem window_card_k7q2 (h x : ℝ) (hh : 0 < h) :
    ((Ioc ⌊x⌋₊ ⌊x + h⌋₊).card : ℝ) ≤ h + 1 := by
  rw [Nat.card_Ioc]
  have hmono : ⌊x⌋₊ ≤ ⌊x + h⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.cast_sub hmono]
  have h1 := Nat.lt_floor_add_one x
  rcases le_or_gt 0 (x + h) with hxh | hxh
  · have h2 := Nat.floor_le hxh
    rcases le_or_gt 0 x with hx | hx
    · linarith
    · rw [Nat.floor_of_nonpos hx.le]; push_cast; linarith
  · rw [Nat.floor_of_nonpos hxh.le]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊]

/-- Crude boundary control: on the two boundary strips the window sum is at most
`(h + 1)(log X + 1)`. -/
private theorem boundary_crude_k7q2 (ε X h x : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hX : 1 ≤ X) (hh : 0 < h)
    (hx : x ∈ Set.Ico (ε * X - h) (ε * X) ∪ Set.Ioo (X - h) X) :
    (∑ n ∈ (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ)),
        (Set.Ico ((n : ℝ) - h) n).indicator
          (fun _ => (if n.Prime then log (n : ℝ) else 0) - 1) x) ^ 2 ≤
      ((h + 1) * (log X + 1)) ^ 2 := by
  let T : Finset ℕ := (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ))
  let a : ℕ → ℝ := fun n => (if n.Prime then log (n : ℝ) else 0) - 1
  let F : Finset ℕ := T.filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + h)
  have hW : (∑ n ∈ T, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x) =
      ∑ n ∈ F, a n := winSum_eq_filter_k7q2 T a h x
  have hsub : F ⊆ Ioc ⌊x⌋₊ ⌊x + h⌋₊ :=
    window_subset_k7q2 ε X h x (by positivity)
  have hcard : (F.card : ℝ) ≤ h + 1 :=
    (Nat.cast_le.mpr (card_le_card hsub)).trans (window_card_k7q2 h x hh)
  have hlogX0 : 0 ≤ log X := Real.log_nonneg hX
  have hX0 : 0 ≤ X := by linarith
  have habs : |∑ n ∈ F, a n| ≤ (h + 1) * (log X + 1) := by
    calc |∑ n ∈ F, a n| ≤ ∑ n ∈ F, |a n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ F, (log X + 1) := by
          apply sum_le_sum; intro n hn
          have hnT : n ∈ T := (mem_filter.mp hn).1
          have hnr : n ∈ range (⌊X⌋₊ + 1) := (mem_filter.mp hnT).1
          have hnlt : n < ⌊X⌋₊ + 1 := mem_range.mp hnr
          have hnX : (n : ℝ) ≤ X := by
            have := Nat.floor_le hX0
            have h2 : (n : ℝ) ≤ ⌊X⌋₊ := by
              exact_mod_cast (Nat.lt_succ_iff.mp hnlt)
            linarith
          dsimp only [a]
          split_ifs with hp
          · have hnpos : (0 : ℝ) < n := by exact_mod_cast hp.pos
            have hln : log (n : ℝ) ≤ log X := Real.log_le_log hnpos hnX
            have hln0 : 0 ≤ log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
            rw [abs_le]; constructor <;> linarith
          · rw [show (0 : ℝ) - 1 = -1 by ring, abs_neg, abs_one]; linarith
      _ = (F.card : ℝ) * (log X + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (h + 1) * (log X + 1) :=
          mul_le_mul_of_nonneg_right hcard (by linarith)
  have hsq : (∑ n ∈ F, a n) ^ 2 ≤ ((h + 1) * (log X + 1)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [hW]
  exact hsq

/-- The crude Gallagher bound for `S - U` with window `h = 1/(2Y)`. -/
private theorem gallagher_su_crude_k7q2 (ε X Y : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hX : 1 ≤ X) (hY : 0 < Y) :
    (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
      π ^ 2 * Y ^ 2 * (2 * selbergJ ε X (1 / (2 * Y)) + 2 * X +
        2 * (1 / (2 * Y)) * (((1 / (2 * Y)) + 1) * (log X + 1)) ^ 2) := by
  set h := 1 / (2 * Y) with hh_def
  have hh : 0 < h := by positivity
  let T : Finset ℕ := (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ))
  let a : ℕ → ℝ := fun n => (if n.Prime then log (n : ℝ) else 0) - 1
  have hSU : ∀ α : ℝ, primeSum293 ε X α - discretePrime396 ε X α =
      ∑ n ∈ T, (a n : ℂ) * character293 ((n : ℝ) * α) := by
    intro α
    exact su_eq_expSum_k7q2 ε X α
  simp_rw [hSU]
  refine (gallagher_bound_k7q2 T a Y hY).trans ?_
  rw [hh_def]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc : 0 ≤ ((h + 1) * (log X + 1)) ^ 2 := sq_nonneg _
  have hbd : ∀ x : ℝ, x ∈ Set.Ico (ε * X - h) (ε * X) ∪ Set.Ioo (X - h) X →
      (∑ n ∈ (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ)),
        (Set.Ico ((n : ℝ) - h) n).indicator
          (fun _ => (if n.Prime then log (n : ℝ) else 0) - 1) x) ^ 2 ≤
        ((h + 1) * (log X + 1)) ^ 2 :=
    fun x hx => boundary_crude_k7q2 ε X h x hε hε' hX hh hx
  exact (winSum_su_integral_le_k7q2 ε X h (((h + 1) * (log X + 1)) ^ 2)
    hε hε' hX hh hc hbd).2

/-- Integrability of the squared Selberg integrand on `[εX, X]`. -/
private theorem selberg_sq_integrableOn_k7q2 (ε X h : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hX : 1 ≤ X) (hh : 0 < h) :
    IntegrableOn (fun x : ℝ => (Chebyshev.theta (x + h) - Chebyshev.theta x - h) ^ 2)
      (Set.Icc (ε * X) X) := by
  have hεXle : ε * X ≤ X := by nlinarith
  apply IntegrableOn.of_bound measure_Icc_lt_top
    (selberg_integrand_measurable_k7q2 h).aestronglyMeasurable
    ((2 * Chebyshev.theta (X + h) + h) ^ 2)
  rw [ae_restrict_iff' measurableSet_Icc]
  apply Eventually.of_forall
  intro x hx
  have t1 := Chebyshev.theta_nonneg x
  have t2 := Chebyshev.theta_nonneg (x + h)
  have t3 : Chebyshev.theta (x + h) ≤ Chebyshev.theta (X + h) :=
    Chebyshev.theta_mono (by linarith [hx.2])
  have t4 : Chebyshev.theta x ≤ Chebyshev.theta (X + h) :=
    Chebyshev.theta_mono (by linarith [hx.2])
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (abs_nonneg _) _ 2 |>.trans' (le_of_eq (sq_abs _).symm)
  rw [abs_le]; constructor <;> linarith

/-- Halving the shift of the Selberg integral costs at most a factor two plus `H^2 X`. -/
private theorem selbergJ_half_le_k7q2 (ε X H : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hX : 1 ≤ X) (hH : 0 < H) :
    selbergJ ε X (H / 2) ≤ 2 * selbergJ ε X H + H ^ 2 * X / 2 := by
  have hεXle : ε * X ≤ X := by nlinarith
  have hpt : ∀ x : ℝ,
      (Chebyshev.theta (x + H / 2) - Chebyshev.theta x - H / 2) ^ 2 ≤
        2 * (Chebyshev.theta (x + H) - Chebyshev.theta x - H) ^ 2 + H ^ 2 / 2 := by
    intro x
    set A := Chebyshev.theta (x + H) - Chebyshev.theta x - H with hA
    set B := Chebyshev.theta (x + H / 2) - Chebyshev.theta x - H / 2 with hB
    have h1 : Chebyshev.theta (x + H / 2) ≤ Chebyshev.theta (x + H) :=
      Chebyshev.theta_mono (by linarith)
    have h2 : Chebyshev.theta x ≤ Chebyshev.theta (x + H / 2) :=
      Chebyshev.theta_mono (by linarith)
    have hBle : B ≤ A + H / 2 := by rw [hA, hB]; linarith
    have hBge : -H / 2 ≤ B := by rw [hB]; linarith
    have hBabs : |B| ≤ |A| + H / 2 := by
      rw [abs_le]
      constructor
      · have := abs_nonneg A; linarith
      · linarith [le_abs_self A]
    have hsq : |B| ^ 2 ≤ (|A| + H / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hBabs 2
    have hsq2 : (|A| + H / 2) ^ 2 ≤ 2 * A ^ 2 + H ^ 2 / 2 := by
      have hAsq : A ^ 2 = |A| ^ 2 := (sq_abs A).symm
      nlinarith [sq_nonneg (|A| - H / 2), hH, hAsq]
    rw [← sq_abs B]
    exact hsq.trans hsq2
  have hL : selbergJ ε X (H / 2) =
      ∫ x in Set.Icc (ε * X) X,
        (Chebyshev.theta (x + H / 2) - Chebyshev.theta x - H / 2) ^ 2 := by
    unfold selbergJ
    rw [intervalIntegral.integral_of_le hεXle, ← integral_Icc_eq_integral_Ioc]
  have hR : selbergJ ε X H =
      ∫ x in Set.Icc (ε * X) X,
        (Chebyshev.theta (x + H) - Chebyshev.theta x - H) ^ 2 := by
    unfold selbergJ
    rw [intervalIntegral.integral_of_le hεXle, ← integral_Icc_eq_integral_Ioc]
  have hI1 := selberg_sq_integrableOn_k7q2 ε X (H / 2) hε hε' hX (by positivity)
  have hI2 := selberg_sq_integrableOn_k7q2 ε X H hε hε' hX hH
  have hI3 : IntegrableOn (fun x : ℝ =>
      2 * (Chebyshev.theta (x + H) - Chebyshev.theta x - H) ^ 2 + H ^ 2 / 2)
      (Set.Icc (ε * X) X) :=
    (hI2.const_mul 2).add (integrableOn_const measure_Icc_lt_top.ne)
  have hvol : volume.real (Set.Icc (ε * X) X) = X - ε * X :=
    Real.volume_real_Icc_of_le hεXle
  rw [hL, hR]
  calc (∫ x in Set.Icc (ε * X) X,
        (Chebyshev.theta (x + H / 2) - Chebyshev.theta x - H / 2) ^ 2)
      ≤ ∫ x in Set.Icc (ε * X) X,
          (2 * (Chebyshev.theta (x + H) - Chebyshev.theta x - H) ^ 2 + H ^ 2 / 2) :=
        setIntegral_mono_on hI1 hI3 measurableSet_Icc (fun x _ => hpt x)
    _ = 2 * (∫ x in Set.Icc (ε * X) X,
          (Chebyshev.theta (x + H) - Chebyshev.theta x - H) ^ 2) +
          (H ^ 2 / 2) * volume.real (Set.Icc (ε * X) X) := by
        rw [integral_add (hI2.const_mul 2) (integrableOn_const measure_Icc_lt_top.ne),
          integral_const_mul, integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
        ring
    _ = 2 * (∫ x in Set.Icc (ε * X) X,
          (Chebyshev.theta (x + H) - Chebyshev.theta x - H) ^ 2) +
          (H ^ 2 / 2) * (X - ε * X) := by rw [hvol]
    _ ≤ 2 * (∫ x in Set.Icc (ε * X) X,
          (Chebyshev.theta (x + H) - Chebyshev.theta x - H) ^ 2) + H ^ 2 * X / 2 := by
        have : 0 ≤ H ^ 2 / 2 := by positivity
        nlinarith [show 0 ≤ ε * X by positivity]

/-- Trivial sup-norm bound for `S - U`. -/
private theorem norm_SU_le_k7q2 (ε X α : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hX : 1 ≤ X) :
    ‖primeSum293 ε X α - discretePrime396 ε X α‖ ≤ (Real.log 4 + 2) * X := by
  have hX0 : 0 ≤ X := by linarith
  let T : Finset ℕ := (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ))
  have hU : ‖discretePrime396 ε X α‖ ≤ 2 * X := by
    unfold discretePrime396
    calc ‖∑ n ∈ T, character293 ((n : ℝ) * α)‖
        ≤ ∑ n ∈ T, ‖character293 ((n : ℝ) * α)‖ := norm_sum_le _ _
      _ = ∑ _n ∈ T, (1 : ℝ) := by
          apply sum_congr rfl; intro n _; rw [character_norm293]
      _ = (T.card : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 2 * X := by
          have hcard : T.card ≤ ⌊X⌋₊ + 1 := by
            calc T.card ≤ (range (⌊X⌋₊ + 1)).card := card_filter_le _ _
              _ = ⌊X⌋₊ + 1 := card_range _
          have hfloor : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
          have hcard' : (T.card : ℝ) ≤ (⌊X⌋₊ : ℝ) + 1 := by
            exact_mod_cast hcard
          linarith
  have hS : ‖primeSum293 ε X α‖ ≤ Real.log 4 * X := by
    refine (primeSum_norm_le293 ε X α).trans ?_
    let F : Finset ℕ := (range (⌊X⌋₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ ε * X ≤ (p : ℝ))
    have hsub : F ⊆ (Icc 0 ⌊X⌋₊).filter Nat.Prime := by
      intro n hn
      simp only [F, mem_filter, mem_range, mem_Icc] at hn ⊢
      exact ⟨⟨Nat.zero_le _, Nat.lt_succ_iff.mp hn.1⟩, hn.2.1⟩
    have hlogX0 : 0 ≤ log X := Real.log_nonneg hX
    have hsum : ∑ p ∈ F, |log (p : ℝ)| ≤ ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, log (p : ℝ) := by
      calc ∑ p ∈ F, |log (p : ℝ)|
          = ∑ p ∈ F, log (p : ℝ) := by
            apply sum_congr rfl; intro p hp
            rw [abs_of_nonneg]
            have hpP : p.Prime := (mem_filter.mp hp).2.1
            exact Real.log_nonneg (by exact_mod_cast hpP.one_lt.le)
        _ ≤ ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, log (p : ℝ) := by
            apply sum_le_sum_of_subset_of_nonneg hsub
            intro p hp _
            have hpP : p.Prime := (mem_filter.mp hp).2
            exact Real.log_nonneg (by exact_mod_cast hpP.one_lt.le)
    have htheta : Chebyshev.theta X =
        ∑ p ∈ (Icc 0 ⌊X⌋₊).filter Nat.Prime, log (p : ℝ) := by
      rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
    have hsum' : ∑ p ∈ F, |log (p : ℝ)| ≤ Chebyshev.theta X := by
      rw [htheta]; exact hsum
    have hsum'' : ∑ p ∈ F, |log (p : ℝ)| ≤ Real.log 4 * X :=
      hsum'.trans (Chebyshev.theta_le_log4_mul_x hX0)
    simpa [F] using hsum''
  calc ‖primeSum293 ε X α - discretePrime396 ε X α‖
      ≤ ‖primeSum293 ε X α‖ + ‖discretePrime396 ε X α‖ := norm_sub_le _ _
    _ ≤ Real.log 4 * X + 2 * X := add_le_add hS hU
    _ = (Real.log 4 + 2) * X := by ring

/-- Brun-Titchmarsh gives a short-interval bound for `θ(b) - θ(a)` when `h` is large. -/
private theorem theta_window_le_bt_k7q2
    (X h a b : ℝ) (hX : 1 ≤ X) (hh1 : 1 ≤ h)
    (hlog : 1000 ≤ Real.log X)
    (hlogsmall : Real.log X + 1 ≤ X ^ ((1 : ℝ) / 12))
    (hh_large : X ^ ((1 : ℝ) / 3) / (8 * (Real.log X + 1) ^ ((2 : ℝ) / 3)) ≤ h)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbX : b ≤ X) (hba : b - a ≤ h) :
    Chebyshev.theta b - Chebyshev.theta a ≤ 200 * h := by
  have hXpos : 0 < X := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hhpos : 0 < h := by linarith
  have hLpos : 0 < Real.log X := by linarith
  have hlogXp_pos : 0 < Real.log X + 1 := by linarith
  have hnum : 0 < X ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hXpos _
  have hden : 0 < 8 * (Real.log X + 1) ^ ((2 : ℝ) / 3) := by
    apply mul_pos (by norm_num)
    exact Real.rpow_pos_of_pos hlogXp_pos _
  have hlogh_step : Real.log (X ^ ((1 : ℝ) / 3)) -
      Real.log (8 * (Real.log X + 1) ^ ((2 : ℝ) / 3)) ≤ Real.log h := by
    have := Real.log_le_log (div_pos hnum hden) hh_large
    rwa [Real.log_div hnum.ne' hden.ne'] at this
  have hlog_num : Real.log (X ^ ((1 : ℝ) / 3)) = (1 / 3 : ℝ) * Real.log X := by
    rw [Real.log_rpow hXpos]
  have hlog_den : Real.log (8 * (Real.log X + 1) ^ ((2 : ℝ) / 3)) =
      Real.log 8 + (2 / 3 : ℝ) * Real.log (Real.log X + 1) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt (Real.rpow_pos_of_pos hlogXp_pos _)),
      Real.log_rpow hlogXp_pos]
  have hlogsmall' : Real.log (Real.log X + 1) ≤ (1 / 12 : ℝ) * Real.log X := by
    have h := Real.log_le_log hlogXp_pos hlogsmall
    rw [Real.log_rpow hXpos] at h
    simpa using h
  have hlog8 : Real.log 8 ≤ Real.log X / 100 := by
    have h1 : Real.log 8 ≤ 7 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
      norm_num at this ⊢
      linarith
    linarith
  have hlogh : Real.log X / 4 ≤ Real.log h := by
    rw [hlog_num, hlog_den] at hlogh_step
    linarith
  have hLsq_le_h : Real.log X ^ 2 ≤ h := by
    have hexp : Real.log X ^ 2 ≤ Real.exp (Real.log X / 4) := by
      have hxpos : 0 ≤ Real.log X / 4 := by linarith
      have h3 := Real.pow_div_factorial_le_exp (Real.log X / 4) hxpos 3
      have hcube : (Real.log X / 4) ^ 3 / (Nat.factorial 3 : ℝ) =
          Real.log X ^ 3 / 384 := by norm_num [Nat.factorial]; ring
      rw [hcube] at h3
      have hle : Real.log X ^ 2 ≤ Real.log X ^ 3 / 384 := by
        have hLge : (384 : ℝ) ≤ Real.log X := by linarith
        nlinarith [sq_nonneg (Real.log X), hLpos]
      linarith
    have hhexp : Real.exp (Real.log X / 4) ≤ h := by
      calc Real.exp (Real.log X / 4) ≤ Real.exp (Real.log h) := Real.exp_le_exp.mpr hlogh
        _ = h := Real.exp_log hhpos
    linarith
  have hsqrt_ge : Real.log X ≤ Real.sqrt h := Real.le_sqrt_of_sq_le hLsq_le_h
  have hsqrtpos : 0 < Real.sqrt h := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt h := by linarith
  let Q : ℕ := ⌊Real.sqrt h⌋₊ + 1
  let q : ℝ := (Q : ℝ)
  have hQ1 : 1 ≤ Q := by dsimp [Q]; omega
  have hq_gt : Real.sqrt h < q := by
    have := Nat.lt_floor_add_one (Real.sqrt h)
    simpa [q, Q] using this
  have hq_le : q ≤ 2 * Real.sqrt h := by
    have hfloor : (⌊Real.sqrt h⌋₊ : ℝ) ≤ Real.sqrt h := Nat.floor_le (Real.sqrt_nonneg h)
    have : q ≤ Real.sqrt h + 1 := by dsimp [q, Q]; push_cast; linarith
    linarith
  have hq_le_2h : q ≤ 2 * h / Real.log X := by
    have hsq : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (by linarith)
    have h2 : 2 * Real.sqrt h ≤ 2 * h / Real.log X := by
      rw [le_div_iff₀ hLpos]
      nlinarith [hsqrt_ge, hsq, hsqrtpos]
    linarith [hq_le]
  have hq_nonneg : 0 ≤ q := by dsimp [q, Q]; positivity
  have hq_sq_le : q ^ 2 ≤ 4 * h := by
    have hfloor : (⌊Real.sqrt h⌋₊ : ℝ) ≤ Real.sqrt h := Nat.floor_le (Real.sqrt_nonneg h)
    have hle : q ≤ Real.sqrt h + 1 := by dsimp [q, Q]; push_cast; linarith
    have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt (by linarith)
    have hsqrt_le_h : Real.sqrt h ≤ h := by nlinarith [hsq, hsqrt_ge1, hsqrtpos]
    nlinarith [hle, hsq, hh1, hq_nonneg, sq_nonneg q, hsqrtpos, hsqrt_le_h]
  have hlogQ_ge : Real.log X / 8 ≤ Real.log (q + 1) := by
    have hq1pos : 0 < q + 1 := by linarith
    have hle : Real.sqrt h ≤ q + 1 := by linarith
    have h1 := Real.log_le_log hsqrtpos hle
    rw [Real.log_sqrt (by linarith : 0 ≤ h)] at h1
    linarith
  have hfloor_ab : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor hab
  have e : ∀ y : ℝ, Chebyshev.theta y =
      ∑ n ∈ Ioc 0 ⌊y⌋₊, (if n.Prime then log (n : ℝ) else 0) := by
    intro y; unfold Chebyshev.theta; rw [sum_filter]
  have htheta_diff : Chebyshev.theta b - Chebyshev.theta a =
      ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (if n.Prime then log (n : ℝ) else 0) := by
    rw [e, e, ← sum_Ioc_consecutive _ (Nat.zero_le _) hfloor_ab]
    ring
  have hsum_le : ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (if n.Prime then log (n : ℝ) else 0) ≤
      (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) * Real.log X := by
    have hsum1 : ∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, (if n.Prime then log (n : ℝ) else 0) =
        ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, log (p : ℝ) := by
      rw [← sum_filter]
    rw [hsum1]
    calc ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, log (p : ℝ)
        ≤ ∑ _p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, Real.log X := by
          apply sum_le_sum; intro p hp
          simp only [mem_filter, mem_Ioc] at hp
          have hpP : p.Prime := hp.2
          have hb0 : 0 ≤ b := by linarith
          have hn1le : (p : ℝ) ≤ (⌊b⌋₊ : ℝ) := by exact_mod_cast hp.1.2
          have hfloorb : (⌊b⌋₊ : ℝ) ≤ b := Nat.floor_le hb0
          have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpP.pos
          exact Real.log_le_log hp_pos (le_trans (le_trans hn1le hfloorb) hbX)
      _ = (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) * Real.log X := by
          rw [sum_const, nsmul_eq_mul]
  let n0 : ℕ := ⌊a⌋₊
  let n1 : ℕ := ⌊b⌋₊
  let y0 : ℕ := n1 - n0
  have hcard_bt : (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) ≤
      q + (((y0 : ℝ) + 2 * q ^ 2) / Real.log (q + 1)) := by
    have h := LeanLab.PNTPort.LargeSieve.brun_titchmarsh_montgomery n0 y0 Q hQ1
    have hEq : n0 + y0 = n1 := by dsimp [y0]; exact Nat.add_sub_of_le hfloor_ab
    rw [hEq] at h
    simpa [q, n0, n1, Q] using h
  have hy0_cast : (y0 : ℝ) = (n1 : ℝ) - (n0 : ℝ) := by
    dsimp [y0]; exact Nat.cast_sub hfloor_ab
  have hy0_le : (y0 : ℝ) ≤ 2 * h := by
    have hb0 : 0 ≤ b := by linarith
    have hn1 : (n1 : ℝ) ≤ b := by dsimp [n1]; exact Nat.floor_le hb0
    have hn0 : a - 1 < (n0 : ℝ) := by
      dsimp [n0]; have := Nat.lt_floor_add_one a; linarith
    have hlt : (y0 : ℝ) < h + 1 := by linarith
    linarith
  have hy0_nonneg : 0 ≤ (y0 : ℝ) := Nat.cast_nonneg _
  have hlogQpos : 0 < Real.log (q + 1) := by linarith
  have hfrac : (((y0 : ℝ) + 2 * q ^ 2) / Real.log (q + 1)) ≤ 80 * h / Real.log X := by
    have hnum2 : (y0 : ℝ) + 2 * q ^ 2 ≤ 10 * h := by linarith [hy0_le, hq_sq_le]
    rw [div_le_iff₀ hlogQpos]
    calc (y0 : ℝ) + 2 * q ^ 2 ≤ 10 * h := hnum2
      _ = (80 * h / Real.log X) * (Real.log X / 8) := by field_simp [hLpos.ne']; ring
      _ ≤ (80 * h / Real.log X) * Real.log (q + 1) := by
          apply mul_le_mul_of_nonneg_left hlogQ_ge
          positivity
  have hcardLe : (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) ≤
      100 * h / Real.log X := by
    refine hcard_bt.trans ?_
    rw [le_div_iff₀ hLpos]
    have h1 : q * Real.log X ≤ 2 * h := by
      calc q * Real.log X ≤ (2 * h / Real.log X) * Real.log X :=
            mul_le_mul_of_nonneg_right hq_le_2h (le_of_lt hLpos)
        _ = 2 * h := by field_simp [hLpos.ne']
    have h2 : (((y0 : ℝ) + 2 * q ^ 2) / Real.log (q + 1)) * Real.log X ≤ 80 * h := by
      calc (((y0 : ℝ) + 2 * q ^ 2) / Real.log (q + 1)) * Real.log X
          ≤ (80 * h / Real.log X) * Real.log X :=
            mul_le_mul_of_nonneg_right hfrac (le_of_lt hLpos)
        _ = 80 * h := by field_simp [hLpos.ne']
    have h3 : (q + (((y0 : ℝ) + 2 * q ^ 2) / Real.log (q + 1))) * Real.log X =
        q * Real.log X + (((y0 : ℝ) + 2 * q ^ 2) / Real.log (q + 1)) * Real.log X := by
      ring
    rw [h3]
    linarith
  have hcard_mul : (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) * Real.log X ≤ 100 * h := by
    have hm := mul_le_mul_of_nonneg_right hcardLe (le_of_lt hLpos)
    rwa [div_mul_cancel₀ _ hLpos.ne'] at hm
  calc Chebyshev.theta b - Chebyshev.theta a
      ≤ (((Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime).card : ℝ) * Real.log X := by
        rw [htheta_diff]; exact hsum_le
    _ ≤ 100 * h := hcard_mul
    _ ≤ 200 * h := by linarith

/-- Brun-Titchmarsh boundary control: when `h` is large the window sum on the boundary
strips is at most `202 h`. -/
private theorem boundary_bt_k7q2 (ε X h x : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hX : 1 ≤ X) (hh1 : 1 ≤ h)
    (hlog : 1000 ≤ Real.log X)
    (hlogsmall : Real.log X + 1 ≤ X ^ ((1 : ℝ) / 12))
    (hh_large : X ^ ((1 : ℝ) / 3) / (8 * (Real.log X + 1) ^ ((2 : ℝ) / 3)) ≤ h)
    (hx : x ∈ Set.Ico (ε * X - h) (ε * X) ∪ Set.Ioo (X - h) X) :
    (∑ n ∈ (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ)),
        (Set.Ico ((n : ℝ) - h) n).indicator
          (fun _ => (if n.Prime then log (n : ℝ) else 0) - 1) x) ^ 2 ≤
      (202 * h) ^ 2 := by
  have hhpos : 0 < h := by linarith
  let T : Finset ℕ := (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ))
  let a : ℕ → ℝ := fun n => (if n.Prime then log (n : ℝ) else 0) - 1
  let F : Finset ℕ := T.filter (fun n : ℕ => x < n ∧ (n : ℝ) ≤ x + h)
  let P : ℝ := ∑ n ∈ F, (if n.Prime then log (n : ℝ) else 0)
  let N : ℝ := (F.card : ℝ)
  have hW : (∑ n ∈ T, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x) =
      ∑ n ∈ F, a n := winSum_eq_filter_k7q2 T a h x
  have hWN : ∑ n ∈ F, a n = P - N := by
    dsimp only [P, N, a]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]
  have hX0 : 0 ≤ X := by linarith
  have hεXle : ε * X ≤ X := by
    nlinarith [mul_pos (show 0 < X by linarith) (show 0 < 1 - ε by linarith)]
  have hleX : x < X := by
    rcases hx with h1 | h1
    · linarith [h1.2, hεXle]
    · exact h1.2
  have hP_nonneg : 0 ≤ P := by
    dsimp only [P]
    apply sum_nonneg; intro n _
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    · exact le_rfl
  have hP : P ≤ 200 * h := by
    by_cases hxh : 0 ≤ x + h
    · set aa := max 0 x
      set bb := min X (x + h)
      have haa0 : 0 ≤ aa := le_max_left _ _
      have hxaa : x ≤ aa := le_max_right _ _
      have hbbX : bb ≤ X := min_le_left _ _
      have hbbxh : bb ≤ x + h := min_le_right _ _
      have hb0 : 0 ≤ bb := le_min hX0 hxh
      have hxx : x ≤ X := le_of_lt hleX
      have hxbb : x ≤ bb := le_min hxx (by linarith)
      have haabb : aa ≤ bb := max_le hb0 hxbb
      have hba : bb - aa ≤ h := by
        rcases le_total 0 x with hx0 | hx0
        · have haaeq : aa = x := max_eq_right hx0
          have : bb ≤ x + h := hbbxh
          rw [haaeq]; linarith
        · have haaeq : aa = 0 := max_eq_left hx0
          rw [haaeq]
          have : bb ≤ x + h := hbbxh
          linarith
      have htheta := theta_window_le_bt_k7q2 X h aa bb hX hh1 hlog hlogsmall hh_large
        haa0 haabb hbbX hba
      have hPs : P ≤ Chebyshev.theta bb - Chebyshev.theta aa := by
        have e : ∀ y : ℝ, Chebyshev.theta y =
            ∑ n ∈ Ioc 0 ⌊y⌋₊, (if n.Prime then log (n : ℝ) else 0) := by
          intro y; unfold Chebyshev.theta; rw [sum_filter]
        have hfloor_ab : ⌊aa⌋₊ ≤ ⌊bb⌋₊ := Nat.floor_le_floor haabb
        have hthdiff : Chebyshev.theta bb - Chebyshev.theta aa =
            ∑ n ∈ Ioc ⌊aa⌋₊ ⌊bb⌋₊, (if n.Prime then log (n : ℝ) else 0) := by
          rw [e, e, ← sum_Ioc_consecutive _ (Nat.zero_le _) hfloor_ab]
          ring
        rw [hthdiff]
        have hsub : F ⊆ Ioc ⌊aa⌋₊ ⌊bb⌋₊ := by
          intro p hp
          have hpTwin := mem_filter.mp hp
          have hpwin : x < (p : ℝ) ∧ (p : ℝ) ≤ x + h := hpTwin.2
          have hpT : p ∈ T := hpTwin.1
          have hprange : p ∈ range (⌊X⌋₊ + 1) := (mem_filter.mp hpT).1
          have hpnat : p ≤ ⌊X⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp hprange)
          have hpX : (p : ℝ) ≤ X :=
            le_trans (by exact_mod_cast hpnat) (Nat.floor_le hX0)
          have hppos : (0 : ℝ) < p :=
            lt_of_lt_of_le (by positivity : 0 < ε * X) (mem_filter.mp hpT).2
          have hp_gt_aa : aa < (p : ℝ) := by
            rcases le_total 0 x with hx0 | hx0
            · have haaeq : aa = x := max_eq_right hx0
              rw [haaeq]; exact hpwin.1
            · have haaeq : aa = 0 := max_eq_left hx0
              rw [haaeq]; exact hppos
          have hp_le_bb : (p : ℝ) ≤ bb := le_min hpX hpwin.2
          rw [mem_Ioc]
          exact ⟨(Nat.floor_lt haa0).mpr hp_gt_aa, Nat.le_floor hp_le_bb⟩
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro n _ _
        split_ifs with hp
        · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
        · exact le_rfl
      exact hPs.trans htheta
    · have hFempty : F = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro n hn
        simp only [F, T, mem_filter, mem_range] at hn
        have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity : 0 < ε * X) hn.1.2
        linarith [hn.2.2, hxh]
      have hP0 : P = 0 := by dsimp only [P]; rw [hFempty, sum_empty]
      rw [hP0]; linarith
  have hN : N ≤ 2 * h := by
    have hsubF : F ⊆ Ioc ⌊x⌋₊ ⌊x + h⌋₊ :=
      window_subset_k7q2 ε X h x (by positivity)
    have hcard : (F.card : ℝ) ≤ h + 1 :=
      (Nat.cast_le.mpr (card_le_card hsubF)).trans (window_card_k7q2 h x hhpos)
    dsimp only [N]; linarith
  have hWN_abs : |P - N| ≤ 202 * h := by
    rw [abs_le]
    constructor
    · linarith [hP_nonneg, hN, hh1]
    · have hN0 : 0 ≤ N := Nat.cast_nonneg F.card
      linarith [hP, hN0, hh1]
  rw [hW, hWN]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hWN_abs 2

/-- The Gallagher bound for `S - U` with the Brun-Titchmarsh boundary constant. -/
private theorem gallagher_su_bt_k7q2 (ε X Y : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hX : 1 ≤ X) (hY : 0 < Y) (hY2 : Y ≤ 1 / 2)
    (hlog : 1000 ≤ Real.log X)
    (hlogsmall : Real.log X + 1 ≤ X ^ ((1 : ℝ) / 12))
    (hh_large : X ^ ((1 : ℝ) / 3) / (8 * (Real.log X + 1) ^ ((2 : ℝ) / 3)) ≤
      1 / (2 * Y)) :
    (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
      π ^ 2 * Y ^ 2 * (2 * selbergJ ε X (1 / (2 * Y)) + 2 * X +
        2 * (1 / (2 * Y)) * (202 * (1 / (2 * Y))) ^ 2) := by
  set h := 1 / (2 * Y) with hh_def
  have hhpos : 0 < h := by positivity
  have hh1 : 1 ≤ h := by
    rw [hh_def, le_div_iff₀ (by positivity)]
    linarith
  let T : Finset ℕ := (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ))
  let a : ℕ → ℝ := fun n => (if n.Prime then log (n : ℝ) else 0) - 1
  have hSU : ∀ α : ℝ, primeSum293 ε X α - discretePrime396 ε X α =
      ∑ n ∈ T, (a n : ℂ) * character293 ((n : ℝ) * α) := by
    intro α
    exact su_eq_expSum_k7q2 ε X α
  simp_rw [hSU]
  refine (gallagher_bound_k7q2 T a Y hY).trans ?_
  rw [hh_def]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc : 0 ≤ (202 * h) ^ 2 := sq_nonneg _
  have hbd : ∀ x : ℝ, x ∈ Set.Ico (ε * X - h) (ε * X) ∪ Set.Ioo (X - h) X →
      (∑ n ∈ (range (⌊X⌋₊ + 1)).filter (fun n : ℕ => ε * X ≤ (n : ℝ)),
        (Set.Ico ((n : ℝ) - h) n).indicator
          (fun _ => (if n.Prime then log (n : ℝ) else 0) - 1) x) ^ 2 ≤
        (202 * h) ^ 2 :=
    fun x hx => boundary_bt_k7q2 ε X h x hε hε' hX hh1 hlog hlogsmall hh_large hx
  exact (winSum_su_integral_le_k7q2 ε X h ((202 * h) ^ 2)
    hε hε' hX hhpos hc hbd).2

/-- Nonnegativity of the Selberg integral. -/
private theorem selbergJ_nonneg_k7q2 (ε X h : ℝ)
    (hε : 0 < ε) (hε' : ε < 1) (hX : 1 ≤ X) (hh : 0 < h) :
    0 ≤ selbergJ ε X h := by
  have hεXle : ε * X ≤ X := by nlinarith
  unfold selbergJ
  apply intervalIntegral.integral_nonneg hεXle
  intro x _
  exact sq_nonneg _

/-- The Gallagher bound on the whole band `1/8 ≤ Y ≤ 1/2`. -/
private theorem gallagher_ge_eighth_k7q2 (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 / 8 ≤ Y → Y ≤ 1 / 2 →
      (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        C * (log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y)) := by
  refine ⟨100000, by norm_num, ?_⟩
  have hev_log2 : ∀ᶠ X : ℝ in atTop, Real.log X ^ 2 ≤ X := by
    have h := (isLittleO_pow_log_id_atTop (n := 2)).bound (c := 1) (by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with X hX hX1
    have hnorm1 : ‖Real.log X ^ 2‖ = Real.log X ^ 2 :=
      Real.norm_of_nonneg (sq_nonneg _)
    have hnorm2 : ‖(id X : ℝ)‖ = X := by
      change ‖X‖ = X
      exact Real.norm_of_nonneg (by linarith)
    have hX' := hX
    rw [hnorm1, hnorm2] at hX'
    simpa using hX'
  have hev_log : ∀ᶠ X : ℝ in atTop, (Real.log X + 1) ^ 2 ≤ 4 * X := by
    filter_upwards [hev_log2, tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
      with X hX hL
    nlinarith only [hX, hL]
  filter_upwards [hev_log, eventually_ge_atTop (1 : ℝ)] with X hlogb hX1
  intro Y hY1 hY2
  have hYpos : 0 < Y := by linarith
  have hXpos : 0 < X := by linarith
  have hLnonneg : 0 ≤ log X := Real.log_nonneg hX1
  set J : ℝ := selbergJ ε X (1 / Y) with hJdef
  have hJnonneg : 0 ≤ J := selbergJ_nonneg_k7q2 ε X (1 / Y) hε hε' hX1 (by positivity)
  set h : ℝ := 1 / (2 * Y) with hhdef
  have hhpos : 0 < h := by positivity
  have hh1 : 1 ≤ h := by
    rw [hhdef, le_div_iff₀ (by positivity)]
    linarith
  have hcr := gallagher_su_crude_k7q2 ε X Y hε hε' hX1 hYpos
  have hcomp := selbergJ_half_le_k7q2 ε X (1 / Y) hε hε' hX1 (by positivity)
  have hcomp' : selbergJ ε X (1 / (2 * Y)) ≤ 2 * J + X / (2 * Y ^ 2) := by
    have he : (1 / (2 * Y) : ℝ) = (1 / Y) / 2 := by
      field_simp [hYpos.ne']
    rw [he]
    have hright : (1 / Y) ^ 2 * X / 2 = X / (2 * Y ^ 2) := by
      field_simp [hYpos.ne']
    rw [← hright]
    exact hcomp
  have h1 : 2 * selbergJ ε X (1 / (2 * Y)) ≤ 4 * J + X / Y ^ 2 := by
    have hmul2 := mul_le_mul_of_nonneg_left hcomp' (by norm_num : (0 : ℝ) ≤ 2)
    have hxeq : 2 * (X / (2 * Y ^ 2)) = X / Y ^ 2 := by
      field_simp [hYpos.ne']
    have hRHS : 2 * (2 * J + X / (2 * Y ^ 2)) = 4 * J + X / Y ^ 2 := by
      rw [show 2 * (2 * J + X / (2 * Y ^ 2)) = 4 * J + 2 * (X / (2 * Y ^ 2)) by ring, hxeq]
    rwa [hRHS] at hmul2
  have hboundary : 2 * h * (((h + 1) * (log X + 1)) ^ 2) ≤ 2048 * X := by
    have h2h : 2 * h = 1 / Y := by
      rw [hhdef]; field_simp [hYpos.ne']
    have hsq_le : (h + 1) ^ 2 ≤ (1 / Y) ^ 2 := by
      have hle : h + 1 ≤ 1 / Y := by
        have : h + 1 ≤ 2 * h := by linarith [hh1]
        linarith
      exact pow_le_pow_left₀ (by linarith) hle 2
    have h2' : 2 * h * (((h + 1) * (log X + 1)) ^ 2) ≤
        2 * h * ((1 / Y) ^ 2 * (log X + 1) ^ 2) := by
      have hsqc : ((h + 1) * (log X + 1)) ^ 2 = (h + 1) ^ 2 * (log X + 1) ^ 2 := by ring
      rw [hsqc]
      gcongr
    have hYc : 2 * h * ((1 / Y) ^ 2 * (log X + 1) ^ 2) =
        (log X + 1) ^ 2 / Y ^ 3 := by
      rw [hhdef]
      field_simp [hYpos.ne']
    have hinv3 : (1 / Y) ^ 3 ≤ 512 := by
      have hinv : 1 / Y ≤ 8 := by
        rw [div_le_iff₀ hYpos]; linarith
      calc (1 / Y) ^ 3 ≤ (8 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hinv 3
        _ = 512 := by norm_num
    have hdiv : (log X + 1) ^ 2 / Y ^ 3 = (1 / Y) ^ 3 * (log X + 1) ^ 2 := by
      field_simp [hYpos.ne']
    have hY3le : (log X + 1) ^ 2 / Y ^ 3 ≤ 512 * (log X + 1) ^ 2 := by
      rw [hdiv]
      exact mul_le_mul_of_nonneg_right hinv3 (sq_nonneg _)
    calc 2 * h * (((h + 1) * (log X + 1)) ^ 2)
        ≤ 2 * h * ((1 / Y) ^ 2 * (log X + 1) ^ 2) := h2'
      _ = (log X + 1) ^ 2 / Y ^ 3 := hYc
      _ ≤ 512 * (log X + 1) ^ 2 := hY3le
      _ ≤ 2048 * X := by linarith
  have hbracket : 2 * selbergJ ε X (1 / (2 * Y)) + 2 * X +
      2 * (1 / (2 * Y)) * (((1 / (2 * Y)) + 1) * (log X + 1)) ^ 2 ≤
      4 * J + X / Y ^ 2 + 2050 * X := by
    have hh_eq : (1 / (2 * Y) : ℝ) = h := rfl
    rw [hh_eq]
    linarith [h1, hboundary]
  have hpi : π ^ 2 ≤ 16 := by
    have hpi0 : 0 ≤ π := Real.pi_pos.le
    have hpi4 : π < 4 := pi_lt_four
    nlinarith only [hpi0, hpi4]
  have hXle : X ≤ 64 * Y ^ 2 * X := by
    have hYsq : (1 / 64 : ℝ) ≤ Y ^ 2 := by nlinarith only [hY1]
    nlinarith only [hXpos, hYsq]
  have hcr2 : (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
      π ^ 2 * (4 * Y ^ 2 * J + 2114 * Y ^ 2 * X) := by
    have hcr' : (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        π ^ 2 * (Y ^ 2 * (2 * selbergJ ε X (1 / (2 * Y)) + 2 * X +
          2 * (1 / (2 * Y)) * (((1 / (2 * Y)) + 1) * (log X + 1)) ^ 2)) := by
      refine hcr.trans (le_of_eq ?_)
      ring
    refine hcr'.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg π))
    have hYmul : Y ^ 2 * (2 * selbergJ ε X (1 / (2 * Y)) + 2 * X +
        2 * (1 / (2 * Y)) * (((1 / (2 * Y)) + 1) * (log X + 1)) ^ 2) ≤
        Y ^ 2 * (4 * J + X / Y ^ 2 + 2050 * X) :=
      mul_le_mul_of_nonneg_left hbracket (sq_nonneg Y)
    have hsimp : Y ^ 2 * (4 * J + X / Y ^ 2 + 2050 * X) =
        4 * Y ^ 2 * J + X + 2050 * Y ^ 2 * X := by
      field_simp [hYpos.ne']
    calc Y ^ 2 * (2 * selbergJ ε X (1 / (2 * Y)) + 2 * X +
          2 * (1 / (2 * Y)) * (((1 / (2 * Y)) + 1) * (log X + 1)) ^ 2)
        ≤ Y ^ 2 * (4 * J + X / Y ^ 2 + 2050 * X) := hYmul
      _ = 4 * Y ^ 2 * J + X + 2050 * Y ^ 2 * X := hsimp
      _ ≤ 4 * Y ^ 2 * J + 64 * Y ^ 2 * X + 2050 * Y ^ 2 * X := by linarith [hXle]
      _ = 4 * Y ^ 2 * J + 2114 * Y ^ 2 * X := by ring
  have hfinal : π ^ 2 * (4 * Y ^ 2 * J + 2114 * Y ^ 2 * X) ≤
      100000 * (log X / Y + Y ^ 2 * X + Y ^ 2 * J) := by
    have hLdiv : 0 ≤ log X / Y := div_nonneg hLnonneg hYpos.le
    have hY2X : 0 ≤ Y ^ 2 * X := by positivity
    have hY2J : 0 ≤ Y ^ 2 * J := by positivity
    have hinner : 4 * Y ^ 2 * J + 2114 * Y ^ 2 * X ≤
        100000 / 16 * (log X / Y + Y ^ 2 * X + Y ^ 2 * J) := by
      nlinarith only [hLdiv, hY2X, hY2J]
    calc π ^ 2 * (4 * Y ^ 2 * J + 2114 * Y ^ 2 * X)
        ≤ 16 * (4 * Y ^ 2 * J + 2114 * Y ^ 2 * X) :=
          mul_le_mul_of_nonneg_right hpi (by positivity)
      _ ≤ 16 * (100000 / 16 * (log X / Y + Y ^ 2 * X + Y ^ 2 * J)) :=
          mul_le_mul_of_nonneg_left hinner (by norm_num)
      _ = 100000 * (log X / Y + Y ^ 2 * X + Y ^ 2 * J) := by ring
  exact hcr2.trans hfinal

/-- LEAF: the first band of the `Y` range, `1 / X ≤ Y ≤ 1 / 8`: the squared norm
of the difference of the prime sum and the discrete prime sum integrated over
`(-Y)..Y` is bounded by the sum of the three main terms. -/
theorem gallagher_lemma6_p2_split_low (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 / X ≤ Y → Y ≤ 1 / 8 →
      (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        C * (log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y)) := by
  sorry

/-- LEAF: the second band of the `Y` range, `1 / 8 ≤ Y ≤ 1 / 4`: the same
integrated bound on that smaller interval. -/
theorem gallagher_lemma6_p2_split_midlow (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 / 8 ≤ Y → Y ≤ 1 / 4 →
      (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        C * (log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y)) := by
  obtain ⟨C, hC, H⟩ := gallagher_ge_eighth_k7q2 ε hε hε'
  refine ⟨C, hC, ?_⟩
  filter_upwards [H] with X hX
  intro Y hY1 hY2
  exact hX Y (by linarith) (by linarith)

/-- LEAF: the third band of the `Y` range, `1 / 4 ≤ Y ≤ 3 / 8`: the same
integrated bound on that smaller interval. -/
theorem gallagher_lemma6_p2_split_midhigh (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 / 4 ≤ Y → Y ≤ 3 / 8 →
      (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        C * (log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y)) := by
  obtain ⟨C, hC, H⟩ := gallagher_ge_eighth_k7q2 ε hε hε'
  refine ⟨C, hC, ?_⟩
  filter_upwards [H] with X hX
  intro Y hY1 hY2
  exact hX Y (by linarith) (by linarith)

/-- LEAF: the fourth band of the `Y` range, `3 / 8 ≤ Y ≤ 1 / 2`: the same
integrated bound on the last interval. -/
theorem gallagher_lemma6_p2_split_high (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 3 / 8 ≤ Y → Y ≤ 1 / 2 →
      (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        C * (log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y)) := by
  obtain ⟨C, hC, H⟩ := gallagher_ge_eighth_k7q2 ε hε hε'
  refine ⟨C, hC, ?_⟩
  filter_upwards [H] with X hX
  intro Y hY1 hY2
  exact hX Y (by linarith) (by linarith)

/-- Assembly of `gallagher_lemma6_p2` from the four band leaves. -/
theorem gallagher_lemma6_p2_split (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, 1 / X ≤ Y → Y ≤ 1 / 2 →
      (∫ α in (-Y)..Y, ‖primeSum293 ε X α - discretePrime396 ε X α‖ ^ 2) ≤
        C * (log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y)) := by
  obtain ⟨C1, hC1, H1⟩ := gallagher_lemma6_p2_split_low ε hε hε'
  obtain ⟨C2, hC2, H2⟩ := gallagher_lemma6_p2_split_midlow ε hε hε'
  obtain ⟨C3, hC3, H3⟩ := gallagher_lemma6_p2_split_midhigh ε hε hε'
  obtain ⟨C4, hC4, H4⟩ := gallagher_lemma6_p2_split_high ε hε hε'
  refine ⟨C1 + C2 + C3 + C4, by linarith, ?_⟩
  filter_upwards [H1, H2, H3, H4, eventually_ge_atTop (1 : ℝ)] with X h1 h2 h3 h4 hX1
  intro Y hY1 hY2
  have hXpos : 0 < X := by linarith
  have hinvX : 0 < 1 / X := by positivity
  have hYpos : 0 < Y := by linarith
  have hS : 0 ≤ log X / Y + Y ^ 2 * X + Y ^ 2 * selbergJ ε X (1 / Y) := by
    have hlog : 0 ≤ log X := Real.log_nonneg hX1
    have h1' : 0 ≤ log X / Y := div_nonneg hlog hYpos.le
    have h2' : 0 ≤ Y ^ 2 * X := mul_nonneg (sq_nonneg Y) hXpos.le
    have h3' : 0 ≤ Y ^ 2 * selbergJ ε X (1 / Y) := by
      apply mul_nonneg (sq_nonneg _)
      unfold selbergJ
      apply intervalIntegral.integral_nonneg
      · nlinarith [hε, hε']
      · intro x hx
        exact sq_nonneg _
    linarith
  have hC1le : C1 ≤ C1 + C2 + C3 + C4 := by linarith
  have hC2le : C2 ≤ C1 + C2 + C3 + C4 := by linarith
  have hC3le : C3 ≤ C1 + C2 + C3 + C4 := by linarith
  have hC4le : C4 ≤ C1 + C2 + C3 + C4 := by linarith
  by_cases hb1 : Y ≤ 1 / 8
  · exact (h1 Y hY1 hb1).trans (mul_le_mul_of_nonneg_right hC1le hS)
  · have hb1' : (1 / 8 : ℝ) ≤ Y := le_of_not_ge hb1
    by_cases hb2 : Y ≤ 1 / 4
    · exact (h2 Y hb1' hb2).trans (mul_le_mul_of_nonneg_right hC2le hS)
    · have hb2' : (1 / 4 : ℝ) ≤ Y := le_of_not_ge hb2
      by_cases hb3 : Y ≤ 3 / 8
      · exact (h3 Y hb2' hb3).trans (mul_le_mul_of_nonneg_right hC3le hS)
      · have hb3' : (3 / 8 : ℝ) ≤ Y := le_of_not_ge hb3
        exact (h4 Y hb3' hY2).trans (mul_le_mul_of_nonneg_right hC4le hS)

end LeanLab.LZPowersOfTwo.Burst8P2
