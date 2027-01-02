/-
Split of the fourth major arc term on the low theta2 slice into its pieces,
for workers to pick up one piece at a time. The fourth term is the integral
over the inner major arcs of the prime discrepancy times the square model.
This file states the pointwise prime discrepancy bound, the L1 bound for the
square model on the same inner arcs, and the measure bound for the arc set.
The assembly multiplies the pointwise bound by the L1 bound and closes the
sealed fourth term estimate from those two leaves.

The leaves are independent of each other; the assembly uses the first two.
No paper error is claimed. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_major_arc_low_theta_terms

namespace LeanLab.KumchevLiu2007.Task768e

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

open private arcPairs_sum_le log_one_add_cube_le eventually_small
  S2star_norm_le_on_M0 T2_arc_integral arc_eq_Icc
  f2_integral_bound f2Weight_eq f2Weight_mono norm_sum_mono_weight_le
  sum_e_le_of_mono_steps trig_continuous t2_measurableSet_arc
  complete_gauss_le gaussS_moebius card_divisors_le_rpow
  from LeanLab.KumchevLiu2007.SPLIT_block_inner_prime_correction

/-! ### Leaf one, display 25 for the fourth term: the pointwise prime
discrepancy on the inner major arcs. -/

/-- LEAF: display 25, the pointwise prime discrepancy on the inner major arcs.
On every inner arc point, the prime exponential sum minus its smooth model is
at most a constant times the window times P to the minus two. This is the
pointwise input for the fourth term: one norm inequality, no integral, and no
square model factor. -/
theorem leaf_termD_pointwise_discrepancy :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        ∀ α ∈ Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖primeSum X (windowY X ε) α -
              S1star X (windowY X ε) H (Real.log X ^ B) α‖ ≤
            C * windowY X ε * (Real.log X ^ B) ^ (-2 : ℝ) := by
  sorry

/-! ### Private helpers for leaf two, generalized to the low theta range. -/

private theorem t2_trivial_k7q2 :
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
private theorem t2_decay_k7q2 :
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

private theorem t2_bound_k7q2 : ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
    ∀ β : ℝ, |β| ≤ 1 / (4 * Real.sqrt (windowY X ε)) →
      ‖T2 (windowY X ε) (Real.log X ^ B) β‖ ≤
        C * Real.sqrt (windowY X ε) / (1 + windowY X ε * |β|) := by
  intro B hB ε hε hε'
  obtain ⟨C1, X1, hC1, k1⟩ := t2_trivial_k7q2 B hB ε hε hε'
  obtain ⟨C2, X2, hC2, k2⟩ := t2_decay_k7q2 B hB ε hε hε'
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

private theorem gaussS_norm_le_k7q2 : ∃ C : ℝ, 0 < C ∧ ∀ q a : ℕ, 1 ≤ q → Nat.Coprime a q →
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

private theorem S2star_M0_L1_k7q2 :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
        windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
        H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
            C * (Real.log X ^ B) ^ (7 / 4 : ℝ) / Real.sqrt (windowY X ε) := by
  intro B hB ε hε hε' η hη
  obtain ⟨CT, XT, hCT, hT⟩ := t2_bound_k7q2 B hB ε hε hε'
  obtain ⟨CG, hCG, hG⟩ := gaussS_norm_le_k7q2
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
  have hX14Y : X ^ (1 / 4 : ℝ) ≤ Y ^ (2 / 3 + η) := by
    rw [hYdef, windowY, ← Real.rpow_mul hX0.le]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
    nlinarith [mul_nonneg hε.le hη.le]
  have hH : 4 * P ^ 2 ≤ H := by
    rw [hPm4] at hlo
    have h4 : X ^ (1 / 4 : ℝ) * (P ^ 4)⁻¹ ≤ H :=
      (mul_le_mul_of_nonneg_right hX14Y (by positivity)).trans hlo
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

/-! ### Leaf two, display 26 first step: the square model in L1 on the inner
major arcs. -/

/-- LEAF: display 26, the L1 bound for the square model on the inner major
arcs. The integral over the inner arc set of the norm of the square model is
at most a constant times P to the seven quarters divided by the square root
of the window. This is the L1 input for the fourth term: one integral
estimate, with no prime factor. -/
theorem leaf_termD_square_model_l1 :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 → ∀ η : ℝ, 0 < η →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X H : ℝ, X0 ≤ X →
          windowY X ε ^ (2 / 3 + η) * (Real.log X ^ B) ^ (-4 : ℤ) ≤ H →
          H < X ^ (7 / 18 + ε) * (Real.log X ^ B) ^ (-4 : ℤ) →
          H ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
        (∫ α in Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B),
          ‖S2star (windowY X ε) H (Real.log X ^ B) α‖) ≤
            C * (Real.log X ^ B) ^ (7 / 4 : ℝ) / Real.sqrt (windowY X ε) := by
  intro B hB ε hε hε56 η hη
  obtain ⟨C, X0, hC, h⟩ := S2star_M0_L1_k7q2 B hB ε hε hε56 η hη
  exact ⟨C, X0, hC, fun X H hX hlo _hmid hhi => h X H hX hlo hhi⟩

/-! ### Leaf three, the measure of the inner major arc set. -/

/-- LEAF: the measure of the inner major arc set in one period. The inner arc
set is a union of arcs whose radius is P to the third over the window, over at
most P conductors with at most q coprime numerators each, so its measure is at
most a constant times P to the fourth over the window. This is the crude arc
count behind the L1 estimates: one measure inequality, no integrand. -/
theorem leaf_termD_inner_arc_volume_bound :
    ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε → ε ≤ 5 / 6 →
      ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
        (volume (Set.Ioc (0 : ℝ) 1 ∩
            majorArcs (windowY X ε * (Real.log X ^ B) ^ (-2 : ℤ)) (Real.log X ^ B))).toReal ≤
          C * (Real.log X ^ B) ^ (4 : ℝ) / windowY X ε := by
  intro B hB ε hε hε56
  obtain ⟨Xe, hE⟩ := eventually_small B
  refine ⟨6, Xe, by norm_num, ?_⟩
  intro X hX
  obtain ⟨hX3, hsm⟩ := hE X hX
  set L := Real.log X with hLdef
  set P := L ^ B with hPdef
  set Y := windowY X ε with hYdef
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le hX0]
    exact Real.exp_one_lt_three.le.trans hX3
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP0 : 0 < P := by linarith
  have hY1 : 1 ≤ Y := by
    rw [hYdef, windowY]
    exact Real.one_le_rpow hX1 (by linarith)
  have hY0 : 0 < Y := by linarith
  have hP3 : P ^ 3 ≤ Y := by
    have h3 : P ^ 3 ≤ P ^ 6 := pow_le_pow_right₀ hP1 (by norm_num)
    have h6 : P ^ 6 ≤ X ^ (1 / 4 : ℝ) := by
      have hnn : 0 ≤ P ^ 6 := by positivity
      linarith
    have h14 : X ^ (1 / 4 : ℝ) ≤ X ^ (7 / 12 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
    have hYb : X ^ (7 / 12 : ℝ) ≤ Y := by
      rw [hYdef, windowY]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    exact h3.trans (h6.trans (h14.trans hYb))
  have hH : P ≤ Y * P ^ (-2 : ℤ) := by
    have hpos : 0 < P ^ (2 : ℕ) := by positivity
    have hz : Y * P ^ (-2 : ℤ) = Y / P ^ 2 := by
      rw [zpow_neg, zpow_ofNat, div_eq_mul_inv]
    rw [hz, le_div_iff₀ (by positivity)]
    calc P * P ^ 2 = P ^ 3 := by ring
      _ ≤ Y := hP3
  have hR0 : 0 < Y * P ^ (-2 : ℤ) := by
    rw [zpow_neg, zpow_ofNat]
    positivity
  have hv := Eq33RouteC.majorArcs_unit_volume_le (Y * P ^ (-2 : ℤ)) P hP0 hR0 hH
  have hconv : 6 * P ^ 2 / (Y * P ^ (-2 : ℤ)) = 6 * P ^ (4 : ℝ) / Y := by
    rw [zpow_neg, zpow_ofNat]
    have h4 : P ^ (4 : ℝ) = P ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h4]
    field_simp
  have hv' : volume (Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P) ≤
      ENNReal.ofReal (6 * P ^ (4 : ℝ) / Y) := by
    rw [← hconv]
    exact hv
  calc (volume (Set.Ioc (0 : ℝ) 1 ∩ majorArcs (Y * P ^ (-2 : ℤ)) P)).toReal
      ≤ (ENNReal.ofReal (6 * P ^ (4 : ℝ) / Y)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hv'
    _ = 6 * P ^ (4 : ℝ) / Y := ENNReal.toReal_ofReal (by positivity)

/-! ### Private helpers for the assembly, proved here. -/

/-- Integrability and monotonicity give the product integral bound: the
integral of the prime discrepancy times the square model is at most the pointwise
bound for the prime discrepancy times the L1 norm of the square model. -/
private theorem low_theta_product_integral_le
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

/-! ### The assembly: the sealed fourth term estimate from the two leaves. -/

/-- Display 26 from the two leaves above: the integral over the inner major arcs
of the prime discrepancy times the square model is at most a constant times the
square root of the window times P to the minus one quarter. The assembly
multiplies the pointwise bound by the L1 bound and collects the exponents. -/
theorem leaf_termD_low_theta_split :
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
          C * Real.sqrt (windowY X ε) * (Real.log X ^ B) ^ (-(1 / 4 : ℝ)) := by
  intro B hB ε hε hε56 η hη
  obtain ⟨C1, X1, hC1, k1⟩ := leaf_termD_pointwise_discrepancy B hB ε hε hε56 η hη
  obtain ⟨C2, X2, hC2, k2⟩ := leaf_termD_square_model_l1 B hB ε hε hε56 η hη
  refine ⟨C1 * C2, max (max X1 X2) 3, by positivity, ?_⟩
  intro X H hX hlo hmid hhi
  have hX1 : X1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX2 : X2 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX3 : (3 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  set Y := windowY X ε
  set P := Real.log X ^ B
  have hP : 0 < P := Real.rpow_pos_of_pos hL B
  have hY : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hK := k1 X H hX1 hlo hmid hhi
  have hS2 := k2 X H hX2 hlo hmid hhi
  have hprod := low_theta_product_integral_le X Y H P (C1 * Y * P ^ (-2 : ℝ)) hK
  have hKnn : 0 ≤ C1 * Y * P ^ (-2 : ℝ) :=
    mul_nonneg (mul_nonneg hC1.le hY.le) (Real.rpow_nonneg hP.le _)
  refine hprod.trans ?_
  refine (mul_le_mul_of_nonneg_left hS2 hKnn).trans (le_of_eq ?_)
  have hp : P ^ (-2 : ℝ) * P ^ (7 / 4 : ℝ) = P ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hP]; norm_num
  have hyy : Y / Real.sqrt Y = Real.sqrt Y := Real.div_sqrt
  calc C1 * Y * P ^ (-2 : ℝ) * (C2 * P ^ (7 / 4 : ℝ) / Real.sqrt Y)
      = C1 * C2 * (Y / Real.sqrt Y) * (P ^ (-2 : ℝ) * P ^ (7 / 4 : ℝ)) := by ring
    _ = C1 * C2 * Real.sqrt Y * P ^ (-(1 / 4 : ℝ)) := by rw [hp, hyy]

#print axioms LeanLab.KumchevLiu2007.Task768e.leaf_termD_pointwise_discrepancy
#print axioms LeanLab.KumchevLiu2007.Task768e.leaf_termD_square_model_l1
#print axioms LeanLab.KumchevLiu2007.Task768e.leaf_termD_inner_arc_volume_bound
#print axioms LeanLab.KumchevLiu2007.Task768e.leaf_termD_low_theta_split

end LeanLab.KumchevLiu2007.Task768e
