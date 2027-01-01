/-
Kumchev and Liu, arXiv:0801.0130, pages 4 to 7, displays 15, 22, 24 and 28.
Use the narrow reference length from task923. Expand the added band by
square roots and separate nearby and separated pairs. The separated pair
bound is an open extension of the paper range. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556b
import LeanLab.KumchevLiu2007.Eq33RouteC
import LeanLab.KumchevLiu2007.P11TermC923
import LeanLab.KumchevLiu2007.SPLIT_block_outer_model_mean_square

namespace LeanLab.KumchevLiu2007.Task972

open Filter Real Complex MeasureTheory Task556a Task556d BlockSplit628
open scoped BigOperators Topology

open private fourier_shift_memLp_top primeSum_memLp_top measurableSet_arc
  from LeanLab.KumchevLiu2007.BlockMajorModels628

open private f2_integral_bound f2Weight_eq f2Weight_mono norm_sum_mono_weight_le
  sum_e_le_of_mono_steps from LeanLab.KumchevLiu2007.SPLIT_block_outer_model_mean_square

/-- Page 5, model after hypothesis A2.2. This is the contribution of one
weighted root to the square model on the major arcs. -/
noncomputable def oneRootModel (Y H P : ℝ) (m : ℕ) (α : ℝ) : ℂ :=
  ∑ v ∈ arcPairs P, (arc (H / P) v).indicator
    (fun α => U1534.gaussS v.1 v.2 / (Nat.totient v.1 : ℂ) *
      (((f2Weight (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) (m : ℝ) : ℝ) : ℂ) *
        fourier ((m ^ 2 : ℕ) : ℤ) ((α - v.2 / v.1 : ℝ) : AddCircle (1 : ℝ)))) α

/-- Page 7 display 28. The added band Fourier coefficient contributed by
one weighted root of the square model. -/
noncomputable def rootBandCoefficient (X Y H K P : ℝ) (n m : ℕ) : ℂ :=
  ∫ α in Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P), fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
    (primeSum X Y α * oneRootModel Y H P m α)

/-- LEAF: EASY. Page 5 square model and page 7 display 28. Expand the
added band integral as the finite sum over the roots. -/
theorem leaf_expand_root_band (X Y H K P : ℝ) (n : ℕ) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩
      ((majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P) \ majorArcs K P), fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
      (primeSum X Y α * S2star Y H P α)) =
      ∑ m ∈ squareWindow Y, rootBandCoefficient X Y H K P n m := by
  have hmodel (α : ℝ) :
      S2star Y H P α = ∑ m ∈ squareWindow Y, oneRootModel Y H P m α := by
    unfold S2star oneRootModel
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : α ∈ arc (H / P) v
    · simp only [Set.indicator_of_mem hv, T2, Finset.mul_sum]
    · simp [Set.indicator_of_notMem hv]
  have he : MemLp (fun α : ℝ => fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ))) ⊤ volume := by
    simpa only [sub_zero] using fourier_shift_memLp_top (-(n : ℤ)) 0
  have hm (m : ℕ) : MemLp (oneRootModel Y H P m) ⊤ volume := by
    unfold oneRootModel
    exact memLp_finsetSum _ fun v _ =>
      (((fourier_shift_memLp_top ((m ^ 2 : ℕ) : ℤ) (v.2 / v.1)).const_mul _).const_mul _).indicator
        (measurableSet_arc (H / P) v).nullMeasurableSet
  simp only [hmodel, Finset.mul_sum, rootBandCoefficient]
  apply integral_finsetSum
  intro m _
  let f (α : ℝ) : ℂ := fourier (-(n : ℤ)) (α : AddCircle (1 : ℝ)) *
    (primeSum X Y α * oneRootModel Y H P m α)
  have hf : MemLp f ⊤ volume :=
    he.mul (r := ⊤) ((primeSum_memLp_top X Y).mul (r := ⊤) (hm m))
  have hint : IntegrableOn f (Set.Ioc (0 : ℝ) 1) :=
    MemLp.integrable (by simp) (hf.mono_measure Measure.restrict_le_self)
  exact hint.mono_set Set.inter_subset_left

/-- LEAF: EASY. Page 7 display 28, finite coefficient mean square.
Pairs of roots within distance D cost at most the root count times
2D plus 1 times the uniform squared coefficient bound. The remaining
pair terms are kept with their signs. -/
theorem leaf_root_pairs_le (s : Finset ℕ) (D : ℕ) (z : ℕ → ℂ) {U : ℝ}
    (hU : 0 ≤ U) (hz : ∀ m ∈ s, ‖z m‖ ≤ U) :
    ‖∑ m ∈ s, z m‖ ^ 2 ≤
      (s.card : ℝ) * (2 * (D : ℝ) + 1) * U ^ 2 +
      ∑ m ∈ s, ∑ r ∈ s with ¬(m ≤ r + D ∧ r ≤ m + D),
        (z m * (starRingEnd ℂ) (z r)).re := by
  have henergy : ‖∑ m ∈ s, z m‖ ^ 2 =
      ∑ m ∈ s, ∑ r ∈ s, (z m * (starRingEnd ℂ) (z r)).re := by
    have h := congrArg Complex.re (Complex.mul_conj (∑ m ∈ s, z m))
    rw [map_sum, Finset.sum_mul] at h
    simpa only [Complex.ofReal_re, Complex.normSq_eq_norm_sq, Finset.mul_sum,
      Complex.re_sum] using h.symm
  have hnear (m : ℕ) (hm : m ∈ s) :
      (∑ r ∈ s with m ≤ r + D ∧ r ≤ m + D, (z m * (starRingEnd ℂ) (z r)).re) ≤
        (2 * (D : ℝ) + 1) * U ^ 2 := by
    let S := s.filter (fun r => m ≤ r + D ∧ r ≤ m + D)
    have hsub : S ⊆ Finset.Icc (m - D) (m + D) := by
      intro r hr
      have hh := (Finset.mem_filter.mp hr).2
      exact Finset.mem_Icc.mpr ⟨by omega, hh.2⟩
    have hcard : S.card ≤ 2 * D + 1 := by
      refine (Finset.card_le_card hsub).trans ?_
      rw [Nat.card_Icc]
      omega
    have hcard' : (S.card : ℝ) ≤ 2 * (D : ℝ) + 1 := by exact_mod_cast hcard
    calc
      _ ≤ ∑ _r ∈ S, U ^ 2 := by
        apply Finset.sum_le_sum
        intro r hr
        calc
          _ ≤ ‖z m * (starRingEnd ℂ) (z r)‖ := Complex.re_le_norm _
          _ = ‖z m‖ * ‖z r‖ := by rw [norm_mul, Complex.norm_conj]
          _ ≤ U ^ 2 := by
            rw [pow_two]
            exact mul_le_mul (hz m hm) (hz r (Finset.mem_filter.mp hr).1) (norm_nonneg _) hU
      _ = (S.card : ℝ) * U ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard' (sq_nonneg _)
  rw [henergy]
  calc
    _ = (∑ m ∈ s, ∑ r ∈ s with m ≤ r + D ∧ r ≤ m + D,
        (z m * (starRingEnd ℂ) (z r)).re) +
        ∑ m ∈ s, ∑ r ∈ s with ¬(m ≤ r + D ∧ r ≤ m + D),
          (z m * (starRingEnd ℂ) (z r)).re := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro m _
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ _ := by
      gcongr
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using Finset.sum_le_sum hnear

/-- LEAF: MEDIUM. Pages 4 and 5, major arc intervals and the square model.
The sinc kernel of each interval gives a harmonic sum over the prime
positions for a single root. Sum this bound over the arc pairs. -/
theorem leaf_one_root_band_size (B ε : ℝ) (hB : 0 < B)
    (hεlo : 17 / 30 ≤ ε) (hεhi : ε ≤ 5 / 6) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      let K := 4 * Real.sqrt Y * P
      ∀ H : ℝ, 2 * P ^ (2 : ℕ) < H → H < K →
        ∀ n ∈ intervalNumbers X H, ∀ m ∈ squareWindow Y,
          ‖rootBandCoefficient X Y H K P n m‖ ≤ D * P ^ (2 : ℕ) * Real.log X := by
  sorry

/-- LEAF: EASY. Pages 2 and 7, display 5 and the coefficient window.
The nearby root pair count and the single-root envelope fit the budget
for all sufficiently large X by power domination of logarithms. -/
theorem leaf_close_root_log_budget (A B ε D : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      let Y := windowY X ε
      let P := Real.log X ^ B
      ∀ H : ℝ, 1 ≤ H →
        ((intervalNumbers X H).card : ℝ) * ((squareWindow Y).card : ℝ) *
          (2 * (⌊Y ^ (1 / 4 : ℝ)⌋₊ : ℝ) + 1) *
          (D * P ^ (2 : ℕ) * Real.log X) ^ 2 ≤
          (12 * D ^ 2) * H * Y / Real.log X ^ (3 * A) := by
  have hpow := (isLittleO_log_rpow_rpow_atTop (4 * B + 2 + 3 * A)
    (by norm_num : (0 : ℝ) < 7 / 48)).bound one_pos
  filter_upwards [hpow, eventually_ge_atTop (3 : ℝ)] with X hpow hX
  intro Y P H hH
  have hXpos : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX1 (by linarith : 0 ≤ 7 / 12 + ε / 2)
  have hYpos : 0 < Y := by linarith
  let r := Y ^ (1 / 4 : ℝ)
  have hr1 : 1 ≤ r := Real.one_le_rpow hY1 (by norm_num)
  have hrpos : 0 < r := by linarith
  have hsqrt1 : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.mpr hY1
  have hcN : ((intervalNumbers X H).card : ℝ) ≤ 2 * H := by
    rw [Task556b.intervalNumbers_eq_Ioc hXpos.le]
    exact Task506aTask271a.interval_card_le hXpos.le hH
  have hcS : ((squareWindow Y).card : ℝ) ≤ 2 * Real.sqrt Y := by
    linarith only [Eq33RouteC.squareWindow_card_le Y, hsqrt1]
  have hd : 2 * (⌊r⌋₊ : ℝ) + 1 ≤ 3 * r := by
    linarith [Nat.floor_le hrpos.le]
  have hlog_le : Real.log X ^ (4 * B + 2 + 3 * A) ≤ r := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), one_mul] at hpow
    apply hpow.trans
    change _ ≤ (X ^ (7 / 12 + ε / 2 : ℝ)) ^ (1 / 4 : ℝ)
    rw [← Real.rpow_mul hXpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hP4 : P ^ (4 : ℕ) = Real.log X ^ (4 * B) := by
    change (Real.log X ^ B) ^ (4 : ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    push_cast
    ring_nf
  have hL2 : (Real.log X) ^ (2 : ℕ) = Real.log X ^ (2 : ℝ) :=
    (Real.rpow_natCast _ 2).symm
  have hprod : (D * P ^ (2 : ℕ) * Real.log X) ^ 2 * Real.log X ^ (3 * A) =
      D ^ 2 * Real.log X ^ (4 * B + 2 + 3 * A) := by
    calc
      _ = D ^ 2 * (P ^ (4 : ℕ) * (Real.log X) ^ (2 : ℕ) *
          Real.log X ^ (3 * A)) := by ring
      _ = _ := by rw [hP4, hL2, ← Real.rpow_add hL, ← Real.rpow_add hL]
  have hYsplit : Real.sqrt Y * r * r = Y := by
    rw [Real.sqrt_eq_rpow]
    change Y ^ (1 / 2 : ℝ) * Y ^ (1 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) = Y
    rw [← Real.rpow_add hYpos, ← Real.rpow_add hYpos]
    norm_num
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hL _)).mpr
  calc
    _ ≤ (2 * H) * (2 * Real.sqrt Y) * (3 * r) *
        (D * P ^ (2 : ℕ) * Real.log X) ^ 2 * Real.log X ^ (3 * A) := by gcongr
    _ = 12 * D ^ 2 * H * (Real.sqrt Y * r) * Real.log X ^ (4 * B + 2 + 3 * A) := by
      calc
        _ = ((2 * H) * (2 * Real.sqrt Y) * (3 * r)) *
            ((D * P ^ (2 : ℕ) * Real.log X) ^ 2 * Real.log X ^ (3 * A)) := by ring
        _ = _ := by rw [hprod]; ring
    _ ≤ 12 * D ^ 2 * H * (Real.sqrt Y * r) * r := by gcongr
    _ = 12 * D ^ 2 * H * Y := by
      rw [mul_assoc (12 * D ^ 2 * H), hYsplit]

/-- LEAF: HARD. Pages 6 and 7, displays 24 and 28. New dispersion estimate
for the added band below the reference scale. Only the signed correlation
of roots farther apart than the fourth root of Y remains. The paper
does not give this correlation estimate on the shorter residue. -/
theorem leaf_separated_root_correlation (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η C : ℝ, 0 < η ∧ 0 < C ∧
        ∀ᶠ X : ℝ in atTop,
          let Y := windowY X ε
          let P := Real.log X ^ B
          let K := 4 * Real.sqrt Y * P
          let D := ⌊Y ^ (1 / 4 : ℝ)⌋₊
          ∀ H : ℝ, X ^ (1 - ε) < H → H ≤ X → H ≤ Y →
            H < X ^ (7 / 18 + ε) →
            H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
            H < Y ^ (2 / 3 + η) → H < K →
            (∑ n ∈ intervalNumbers X H, ∑ m ∈ squareWindow Y,
              ∑ r ∈ squareWindow Y with ¬(m ≤ r + D ∧ r ≤ m + D),
                (rootBandCoefficient X Y H K P n m *
                  (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) ≤
              C * H * Y / Real.log X ^ (3 * A) := by
  sorry

set_option maxHeartbeats 5000000 in
/-- LEAF: MEDIUM. P0088 page 6 displays 22 and 24. Narrow reference
estimate in the form used by task923. The proof follows the verified
Task768e calculation and uses the standalone square model helpers.
This keeps the reference independent of the term B character estimates. -/
theorem leaf_narrow_reference (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
    (hεhi : ε ≤ 5 / 6) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
      4 * Real.sqrt (windowY X ε) * Real.log X ^ B ≤ H →
      ∀ n : ℕ, ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ≤
        C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  classical
  have trivial_square_bound :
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
  have narrow_square_decay :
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
  have narrow_square_bound : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ β : ℝ, |β| ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
        ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤
          C * Real.sqrt (windowY X ε) / (1 + windowY X ε * |β|) := by
    intro B hB ε hε hε'
    obtain ⟨C1, X1, hC1, k1⟩ := trivial_square_bound B hB ε hε hε'
    obtain ⟨C2, X2, hC2, k2⟩ := narrow_square_decay B hB ε hε hε'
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
  have narrow_square_energy (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε)
      (hεmax : ε ≤ 5 / 6) :
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop, ∀ H : ℝ,
        2 * (Real.log X ^ B) ^ (2 : ℕ) < H →
        Real.log X ^ B / H ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
        let Y := windowY X ε
        let P := Real.log X ^ B
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P),
          ‖S2star Y H P α‖ ^ 2) ≤ C * P ^ (-(1 / 2 : ℝ)) := by
    obtain ⟨C, X0, hC, hT⟩ := narrow_square_bound B hB ε hε hεmax
    obtain ⟨Cg, hCg, hG⟩ := b24_gms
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

    set g : ℕ × ℕ → ℝ → ℝ := fun v => Set.indicator
      {x : ℝ | P ^ 3 / ((v.1 : ℝ) * Y) < |x - (v.2 : ℝ) / v.1|}
      (fun x => ‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2 * (C ^ 2 / Y) /
        (x - (v.2 : ℝ) / v.1) ^ 2) with hgdef
    have hr : ∀ v ∈ arcPairs P, 0 < P ^ 3 / ((v.1 : ℝ) * Y) := fun v hv => by
      have : (1 : ℝ) ≤ v.1 := by exact_mod_cast b24_one_le hv
      positivity
    have hgi : ∀ v ∈ arcPairs P, Integrable (g v) := fun v hv =>
      (b24_tail_int (hr v hv) _).1
    have hGi : Integrable (fun x => ∑ v ∈ arcPairs P, g v x) := integrable_finsetSum _ hgi
    have hg0 : ∀ v x, 0 ≤ g v x := fun v x =>
      Set.indicator_nonneg (fun x _ => by positivity) x
    set S : Set ℝ := Set.Ioc (0 : ℝ) 1 ∩ (majorArcs H P \ majorArcs (Y * P ^ (-2 : ℤ)) P)
    have hSm : MeasurableSet S := measurableSet_Ioc.inter
      ((measurableSet_majorArcs H P).diff (measurableSet_majorArcs _ P))
    have hSI : S ⊆ Set.Ioc (0 : ℝ) 1 := Set.inter_subset_left
    have : IsFiniteMeasure (volume.restrict S) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hSI).trans_lt measure_Ioc_lt_top).ne
    obtain ⟨m2, c2, b2⟩ := b24_S2star_props Y H P
    have hfi : IntegrableOn (fun α => ‖S2star Y H P α‖ ^ 2) S := by
      refine (MemLp.of_bound (m2.norm.pow_const 2).aestronglyMeasurable (c2 ^ 2)
        (Filter.Eventually.of_forall fun α => ?_)).integrable le_rfl
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (b2 α) 2

    have step1 : (∫ α in S, ‖S2star Y H P α‖ ^ 2) ≤ ∫ α in S, ∑ v ∈ arcPairs P, g v α :=
      setIntegral_mono_on hfi hGi.integrableOn hSm fun α hα =>
        b24_pw hY hP hC hRP hT2 α hα.2.2

    have step2 : (∫ α in S, ∑ v ∈ arcPairs P, g v α) ≤ ∫ α, ∑ v ∈ arcPairs P, g v α :=
      setIntegral_le_integral hGi
        (Filter.Eventually.of_forall fun x => Finset.sum_nonneg fun v _ => hg0 v x)

    have step3 : (∫ α, ∑ v ∈ arcPairs P, g v α) =
        2 * C ^ 2 / P ^ 3 * ∑ v ∈ arcPairs P,
          (v.1 : ℝ) * (‖U1534.gaussS v.1 v.2‖ ^ 2 / (Nat.totient v.1 : ℝ) ^ 2) := by
      rw [integral_finsetSum _ hgi, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [(b24_tail_int (hr v hv) _).2]
      have hq : (0 : ℝ) < v.1 := by
        have : (1 : ℝ) ≤ v.1 := by exact_mod_cast b24_one_le hv
        linarith
      field_simp

    have step4 := b24_asb hP1 hCg.le hG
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
  obtain ⟨D, hD, henergy⟩ := narrow_square_energy B ε hB hε hεhi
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

/-- Page 6 display 24 on the shorter residue. Exact sealed statement.
CONDITIONAL on leaf_one_root_band_size and leaf_separated_root_correlation. -/
theorem termC_wide_arcs_mean_square_of_root_pairs (A : ℝ) (hA : 2 ≤ A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∀ ε : ℝ,
      17 / 30 ≤ ε → ε ≤ 5 / 6 → ∃ η : ℝ, 0 < η ∧
        ∃ C X0 : ℝ, 0 < C ∧ 2 ≤ X0 ∧ ∀ X H : ℝ,
          X0 ≤ X → X ^ (1 - ε) < H → H ≤ X → H ≤ windowY X ε →
          H < X ^ (7 / 18 + ε) → H < X ^ (7 / 18 + ε) * (Real.log X ^ (B + A)) ^ (-4 : ℤ) →
          H < windowY X ε ^ (2 / 3 + η) →
          (∑ n ∈ intervalNumbers X H,
            ‖termC X (windowY X ε) H (Real.log X ^ B) n‖ ^ 2) ≤
            C * H * windowY X ε / Real.log X ^ (3 * A) := by
  refine Task923.termC_wide_of_outer_band ?_ leaf_narrow_reference A hA
  intro A hA
  obtain ⟨B0, hB0, hsep⟩ := leaf_separated_root_correlation A hA
  refine ⟨B0, hB0, ?_⟩
  intro B hB ε hεlo hεhi
  have hBp : 0 < B := hB0.trans_le hB
  have hεp : 0 < ε := by linarith
  obtain ⟨η, C, hη, hC, hsep⟩ := hsep B hB ε hεlo hεhi
  obtain ⟨D, hD, hroot⟩ := leaf_one_root_band_size B ε hBp hεlo hεhi
  refine ⟨η, 12 * D ^ 2 + C, hη, by positivity, ?_⟩
  filter_upwards [hsep, hroot, leaf_close_root_log_budget A B ε D hεp,
    Task923.residue_arcs_disjoint_eventually B ε hBp.le hεhi,
    eventually_ge_atTop (3 : ℝ)] with X hsep hroot hclose hgeom hX
  intro Y P K H hHlo hHX hHY h718 hdisc htheta hHK
  let d := ⌊Y ^ (1 / 4 : ℝ)⌋₊
  let u := D * P ^ (2 : ℕ) * Real.log X
  have hu : 0 ≤ u := mul_nonneg (mul_nonneg hD.le (sq_nonneg P)) (Real.log_nonneg (by linarith))
  have hH1 : 1 ≤ H := le_trans
    (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ X) (by linarith : 0 ≤ 1 - ε))
    hHlo.le
  have hs := hsep H hHlo hHX hHY h718 hdisc htheta hHK
  have hnear := hclose H hH1
  have hb := hroot H (hgeom.2.trans_lt hHlo) hHK
  simp only [leaf_expand_root_band]
  calc
    _ ≤ ∑ n ∈ intervalNumbers X H,
        (((squareWindow Y).card : ℝ) * (2 * (d : ℝ) + 1) * u ^ 2 +
          ∑ m ∈ squareWindow Y, ∑ r ∈ squareWindow Y with ¬(m ≤ r + d ∧ r ≤ m + d),
            (rootBandCoefficient X Y H K P n m *
              (starRingEnd ℂ) (rootBandCoefficient X Y H K P n r)).re) := by
      exact Finset.sum_le_sum fun n hn => leaf_root_pairs_le _ d _ hu (hb n hn)
    _ ≤ _ := by
      have hscale : 12 * D ^ 2 * H * Y / Real.log X ^ (3 * A) +
          C * H * Y / Real.log X ^ (3 * A) =
          (12 * D ^ 2 + C) * H * Y / Real.log X ^ (3 * A) := by ring
      simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Y, P, K, d, u, mul_assoc] using
        (add_le_add hnear hs).trans_eq hscale

end LeanLab.KumchevLiu2007.Task972
