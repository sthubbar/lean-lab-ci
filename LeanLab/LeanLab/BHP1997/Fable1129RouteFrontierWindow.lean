/-
Route frontier, window part: display 5.17 of P0069 Baker Harman Pintz 1997, page 51, in the
short window form, re-run with the two open main-term statements as HYPOTHESES.
CLOUD S5 burst fable-20261129, unit route-frontier.

The bodies below are the bodies of `DQ517Window.two_window_of_leaves`,
`DQ517Window.four_window_of_leaves` and `DQ517Window.sub_517_window_of_leaves`, copied with the
calls to the sorried constants `DQ517Window.leaf_two_main_window` and
`DQ517Window.leaf_four_main_window` replaced by the hypotheses `hF517two` and `hF517four`. Every
other lemma is reused by name. No admitted step, no new definition, no LEAF.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.DQLowerExceptional520Split

namespace LeanLab.BHP1997.Fable1129RouteFrontier
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 LowerShortMeanSquare
open LeanLab.BHP1997.DQLowerExceptionalMeanSquare
open LeanLab.BHP1997.DQ517Window
open scoped BigOperators

/-- P0069 page 51 display 5.17, the E2 term on integer windows: the statement of
`DQ517Window.leaf_two_window`, from the hypothesis `hF517two`, the statement of the open
`DQ517Window.leaf_two_main_window`. Body of `DQ517Window.two_window_of_leaves`. -/
theorem two_window_of_frontier
    (hF517two : type_of% @DQ517Window.leaf_two_main_window) :
    type_of% @DQ517Window.leaf_two_window := by
  intro ω hω hz ε hε hε8
  obtain ⟨C0, hC0, hbb⟩ := leaf_rough_window_density ω hω hz (c := 1 / 10) (by norm_num)
    20 (by norm_num)
  obtain ⟨C1, hmainleaf⟩ := hF517two ω hω hz hε hε8
  refine ⟨max (1024 * C0 + C1) (max ((2 : ℝ) ^ 36) (max (C0 ^ 2) C1)), ?_⟩
  intro x hx a b ha hb
  have hCm : 1024 * C0 + C1 ≤ max (1024 * C0 + C1) (max ((2 : ℝ) ^ 36) (max (C0 ^ 2) C1)) :=
    le_max_left _ _
  have hx36 : (2 : ℝ) ^ 36 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxC : C0 ^ 2 ≤ x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hxC1 : C1 ≤ x :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx36
  obtain ⟨hY49, hYC, hlog8, hL1, hL4⟩ := window_scale_facts hε hε8 hx36 hxC
  have hYpos : 0 < x ^ (11 / 20 + ε) := lt_of_lt_of_le (by norm_num) hY49
  have hNle : (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    Nat.floor_le (by linarith)
  have hN1 : 1 ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hbR : (b : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := (Nat.cast_le.mpr hb).trans hNle
  have hsp := family_density_split
    (((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
        (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ =>
        i.1.Prime ∧ i.2.Prime ∧ i.2 < i.1 ∧
          lowerTwoDiscarded ε (expo ε x i.1) (expo ε x i.2)))
    (Finset.Ioc a b)
    (lowerTwoTerms ε x)
    (fun m : ℕ => lowerTwoDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
          Real.log (scaleZ ε x))
    (fun (i : ℕ × ℕ) (m : ℕ) => Task308.roughIndicator (m / (i.1 * i.2)) i.2)
    (fun (i : ℕ × ℕ) (m : ℕ) =>
      ω (Real.log ((m / (i.1 * i.2) : ℕ) : ℝ) / Real.log (i.2 : ℝ)) / Real.log (i.2 : ℝ))
    (fun (i : ℕ × ℕ) (m : ℕ) => i.1 * i.2 ∣ m)
    (fun m hm => by
      have hm' := Finset.mem_Ioc.mp hm
      exact Decomp514a.lowerTwoTerms_eq_family ε x (by omega) (hm'.2.trans hb))
  have h1 := rough_family_window_sum ω hC0.le (Real.exp_pos _).le
    (hbb (2 * x ^ (11 / 20 + ε)) (by linarith))
    (((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
        (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ =>
        i.1.Prime ∧ i.2.Prime ∧ i.2 < i.1 ∧
          lowerTwoDiscarded ε (expo ε x i.1) (expo ε x i.2)))
    (fun i : ℕ × ℕ => i.1 * i.2) (fun i : ℕ × ℕ => i.2)
    a b ((2 * Real.log (2 * x ^ (11 / 20 + ε))) ^ 2)
    (by
      intro i hi
      obtain ⟨-, hp1, hp2, -, hdisc⟩ := Finset.mem_filter.mp hi
      obtain ⟨hb1, hb2⟩ := Decomp514a.lowerTwo_outer_bounds hε8 hY49 hp1 hp2 hdisc
      exact ⟨Nat.mul_pos hp1.pos hp2.pos, hb1.trans ha, hb2⟩)
    hbR
    (by
      refine le_trans (Decomp514a.pair_reciprocal_sum_le ⌊2 * x ^ (11 / 20 + ε)⌋₊ _
        (Finset.filter_subset _ _)) ?_
      have hNR : (1 : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by exact_mod_cast hN1
      have hlogN0 : 0 ≤ Real.log (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := Real.log_nonneg hNR
      have hlogN : Real.log (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤
          Real.log (2 * x ^ (11 / 20 + ε)) := Real.log_le_log (by linarith) hNle
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2)
  have h2 := hmainleaf x hxC1 a b ha hb
  have hM : (2 * Real.log (2 * x ^ (11 / 20 + ε))) ^ 2 ≤ 512 * perronT0 x ^ 5 :=
    (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 4)).trans
      (pow_four_le_perronT0 hx1 (by linarith) hL4)
  have h3 := window_error_arith hC0.le (sq_nonneg _) (Nat.cast_nonneg b) (Real.exp_pos _).le
    (Real.exp_pos _) hM hbR (exp_decay_le_perronT0 hx1 hlog8)
  refine (congrArg abs hsp).le.trans ((abs_add_le _ _).trans
    ((add_le_add (h1.trans h3) h2).trans ?_))
  have hT : 0 ≤ (perronT0 x ^ 5)⁻¹ := inv_nonneg.mpr (pow_nonneg (Real.exp_pos _).le 5)
  calc 1024 * C0 * x ^ (11 / 20 + ε) * (perronT0 x ^ 5)⁻¹ +
        C1 * x ^ (11 / 20 + ε) * (perronT0 x ^ 5)⁻¹
      = (1024 * C0 + C1) * (x ^ (11 / 20 + ε) * (perronT0 x ^ 5)⁻¹) := by ring
    _ ≤ max (1024 * C0 + C1) (max ((2 : ℝ) ^ 36) (max (C0 ^ 2) C1)) *
          (x ^ (11 / 20 + ε) * (perronT0 x ^ 5)⁻¹) :=
        mul_le_mul_of_nonneg_right hCm (mul_nonneg hYpos.le hT)
    _ = _ := by ring

/-- P0069 page 51 display 5.17, the E4 term on integer windows: the statement of
`DQ517Window.leaf_four_window`, from the hypothesis `hF517four`, the statement of the open
`DQ517Window.leaf_four_main_window`. Body of `DQ517Window.four_window_of_leaves`. -/
theorem four_window_of_frontier
    (hF517four : type_of% @DQ517Window.leaf_four_main_window) :
    type_of% @DQ517Window.leaf_four_window := by
  intro ω hω hz ε hε hε8
  obtain ⟨C0, hC0, hbb⟩ := leaf_rough_window_density ω hω hz (c := 1 / 10) (by norm_num)
    20 (by norm_num)
  obtain ⟨C1, hmainleaf⟩ := hF517four ω hω hz hε hε8
  refine ⟨max (1024 * C0 + C1) (max ((2 : ℝ) ^ 36) (max (C0 ^ 2) C1)), ?_⟩
  intro x hx a b ha hb
  have hCm : 1024 * C0 + C1 ≤ max (1024 * C0 + C1) (max ((2 : ℝ) ^ 36) (max (C0 ^ 2) C1)) :=
    le_max_left _ _
  have hx36 : (2 : ℝ) ^ 36 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxC : C0 ^ 2 ≤ x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hxC1 : C1 ≤ x :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hx
  have hx1 : (1 : ℝ) ≤ x := le_trans (by norm_num) hx36
  obtain ⟨hY49, hYC, hlog8, hL1, hL4⟩ := window_scale_facts hε hε8 hx36 hxC
  have hY43 : (4 : ℝ) ^ 3 ≤ x ^ (11 / 20 + ε) := le_trans (by norm_num) hY49
  have hYpos : 0 < x ^ (11 / 20 + ε) := lt_of_lt_of_le (by norm_num) hY49
  have hNle : (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ 2 * x ^ (11 / 20 + ε) :=
    Nat.floor_le (by linarith)
  have hN1 : 1 ≤ ⌊2 * x ^ (11 / 20 + ε)⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one]; linarith)
  have hbR : (b : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := (Nat.cast_le.mpr hb).trans hNle
  have hsp := family_density_split
    (((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
        (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
        (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
        (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
        i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
          i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
          lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
            (expo ε x i.2.2.2)))
    (Finset.Ioc a b)
    (lowerFourTerms ε x)
    (fun m : ℕ => lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) /
          Real.log (scaleZ ε x))
    (fun (i : ℕ × ℕ × ℕ × ℕ) (m : ℕ) =>
      Task308.roughIndicator (m / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2)) i.2.2.2)
    (fun (i : ℕ × ℕ × ℕ × ℕ) (m : ℕ) =>
      ω (Real.log ((m / (i.1 * i.2.1 * i.2.2.1 * i.2.2.2) : ℕ) : ℝ) /
          Real.log (i.2.2.2 : ℝ)) / Real.log (i.2.2.2 : ℝ))
    (fun (i : ℕ × ℕ × ℕ × ℕ) (m : ℕ) => i.1 * i.2.1 * i.2.2.1 * i.2.2.2 ∣ m)
    (fun m hm => by
      have hm' := Finset.mem_Ioc.mp hm
      exact Decomp514a.four_terms_eq_family ε x (by omega) (hm'.2.trans hb))
  have h1 := rough_family_window_sum ω hC0.le (Real.exp_pos _).le
    (hbb (2 * x ^ (11 / 20 + ε)) (by linarith))
    (((Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
        (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
        (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊) ×ˢ
        (Finset.Icc 1 ⌊2 * x ^ (11 / 20 + ε)⌋₊)).filter (fun i : ℕ × ℕ × ℕ × ℕ =>
        i.1.Prime ∧ i.2.1.Prime ∧ i.2.2.1.Prime ∧ i.2.2.2.Prime ∧ i.2.1 < i.1 ∧
          i.2.2.1 < i.2.1 ∧ i.2.2.2 < i.2.2.1 ∧
          lowerFourRegion ε (expo ε x i.1) (expo ε x i.2.1) (expo ε x i.2.2.1)
            (expo ε x i.2.2.2)))
    (fun i : ℕ × ℕ × ℕ × ℕ => i.1 * i.2.1 * i.2.2.1 * i.2.2.2)
    (fun i : ℕ × ℕ × ℕ × ℕ => i.2.2.2)
    a b ((2 * Real.log (2 * x ^ (11 / 20 + ε))) ^ 4)
    (by
      intro i hi
      obtain ⟨-, hp1, hp2, hp3, hp4, -, -, -, hreg⟩ := Finset.mem_filter.mp hi
      obtain ⟨hb1, hb2⟩ := Decomp514a.four_outer_bounds hε hε8 hY43 hp1 hp2 hp3 hp4 hreg
      exact ⟨Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp1.pos hp2.pos) hp3.pos) hp4.pos,
        hb1.trans ha, hb2⟩)
    hbR
    (by
      refine le_trans (Decomp514a.four_reciprocal_sum_le ⌊2 * x ^ (11 / 20 + ε)⌋₊ _
        (Finset.filter_subset _ _)) ?_
      have hNR : (1 : ℝ) ≤ (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by exact_mod_cast hN1
      have hlogN0 : 0 ≤ Real.log (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := Real.log_nonneg hNR
      have hlogN : Real.log (⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤
          Real.log (2 * x ^ (11 / 20 + ε)) := Real.log_le_log (by linarith) hNle
      exact pow_le_pow_left₀ (by linarith) (by linarith) 4)
  have h2 := hmainleaf x hxC1 a b ha hb
  have hM : (2 * Real.log (2 * x ^ (11 / 20 + ε))) ^ 4 ≤ 512 * perronT0 x ^ 5 :=
    pow_four_le_perronT0 hx1 (by linarith) hL4
  have h3 := window_error_arith hC0.le (by positivity) (Nat.cast_nonneg b) (Real.exp_pos _).le
    (Real.exp_pos _) hM hbR (exp_decay_le_perronT0 hx1 hlog8)
  refine (congrArg abs hsp).le.trans ((abs_add_le _ _).trans
    ((add_le_add (h1.trans h3) h2).trans ?_))
  have hT : 0 ≤ (perronT0 x ^ 5)⁻¹ := inv_nonneg.mpr (pow_nonneg (Real.exp_pos _).le 5)
  calc 1024 * C0 * x ^ (11 / 20 + ε) * (perronT0 x ^ 5)⁻¹ +
        C1 * x ^ (11 / 20 + ε) * (perronT0 x ^ 5)⁻¹
      = (1024 * C0 + C1) * (x ^ (11 / 20 + ε) * (perronT0 x ^ 5)⁻¹) := by ring
    _ ≤ max (1024 * C0 + C1) (max ((2 : ℝ) ^ 36) (max (C0 ^ 2) C1)) *
          (x ^ (11 / 20 + ε) * (perronT0 x ^ 5)⁻¹) :=
        mul_le_mul_of_nonneg_right hCm (mul_nonneg hYpos.le hT)
    _ = _ := by ring

/-- P0069 page 51 display 5.17 at `z' = z0`: the statement of
`DQLowerExceptionalMeanSquare.sub_517_window`, from the two frontier hypotheses. Body of
`DQ517Window.sub_517_window_of_leaves`. -/
theorem sub_517_window_of_frontier
    (hF517two : type_of% @DQ517Window.leaf_two_main_window)
    (hF517four : type_of% @DQ517Window.leaf_four_main_window) :
    type_of% @DQLowerExceptionalMeanSquare.sub_517_window := by
  intro ω hω hz ε hε hε8
  obtain ⟨C1, hC1⟩ := prime_window hε hε8
  obtain ⟨C2, hC2⟩ := two_window_of_frontier hF517two ω hω hz hε hε8
  obtain ⟨C3, hC3⟩ := four_window_of_frontier hF517four ω hω hz hε hε8
  obtain ⟨C4, hC4⟩ := weight_sub_center ω hω hz hε hε8
  obtain ⟨C5, hC5⟩ := factor_increment_of_density ω hω hz hε hε8
  set K : ℝ := 2 * (|C1| + |C2| + |C3|) with hK
  refine ⟨max (max (max (max C1 C2) (max C3 C4)) (max C5 (Real.exp 1))) K,
    fun x hx y hy => ?_⟩
  have hxM := le_trans (le_max_left _ _) hx
  have hx1 : C1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hxM
  have hx2 : C2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hxM
  have hx3 : C3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hxM
  have hx4 : C4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_left _ _))) hxM
  have hx5 : C5 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxM
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxM
  have hxK : K ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hx1' : 1 ≤ x := le_trans (by
    have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num); linarith) hxe
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY1 : 1 ≤ Y := Real.one_le_rpow hx1' (by linarith)
  have hY0 : 0 < Y := by linarith
  set T := perronT0 x with hTdef
  have hT0 : 0 < (T ^ 5)⁻¹ := by
    have : 0 < T := by rw [hTdef]; unfold perronT0; positivity
    positivity
  have hy0 : 0 < y := lt_of_lt_of_le (by linarith) hy.1
  rw [window_eq_Ioc ε x y (perronZ0 x) hy0 (perronZ0_pos x).le]
  set a := max ⌊Y⌋₊ (⌈y⌉₊ - 1) with ha
  set b := min ⌊2 * Y⌋₊ ⌊y + y * perronZ0 x⌋₊ with hb
  have haY : ⌊Y⌋₊ ≤ a := le_max_left _ _
  have hbY : b ≤ ⌊2 * Y⌋₊ := min_le_left _ _
  -- the complex sum is the real sum
  have hcast : (∑ m ∈ Finset.Ioc a b, ((lowerShortWeight ω ε x m : ℂ) -
      ((lowerV0 ω ε / Real.log Y : ℝ) : ℂ))) =
      ((∑ m ∈ Finset.Ioc a b, (lowerShortWeight ω ε x m - lowerV0 ω ε / Real.log Y) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  -- the identity on J
  set f : ℕ → ℝ := fun m => lowerFactor ω ε x m with hf
  set dP : ℕ → ℝ := fun m => primeWeight m - 1 / Real.log m with hdP
  set dT : ℕ → ℝ := fun m => lowerTwoTerms ε x m -
    lowerTwoDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) / Real.log (scaleZ ε x) with hdT
  set dF : ℕ → ℝ := fun m => lowerFourTerms ε x m -
    lowerFourDensityAt ω ε (Real.log m / Real.log (scaleZ ε x)) / Real.log (scaleZ ε x) with hdF
  have hid : ∑ m ∈ Finset.Ioc a b, (lowerShortWeight ω ε x m - lowerV0 ω ε / Real.log Y) =
      (∑ m ∈ Finset.Ioc a b, f m * dP m) - (∑ m ∈ Finset.Ioc a b, f m * dT m) -
        ∑ m ∈ Finset.Ioc a b, f m * dF m := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_Ioc.mp hm
    rw [hC4 x hx4 m (lt_of_le_of_lt haY hm'.1) (hm'.2.trans hbY)]
    simp only [hf, hdP, hdT, hdF]; ring
  rw [hid]
  -- summation by parts for each term
  have hfinc : ∀ i : ℕ, a < i → i < b → |f (i + 1) - f i| ≤ 1 / (2 * Y) := fun i h1 h2 =>
    hC5 x hx5 hx1' i (Finset.mem_Ico.mpr ⟨(haY.trans h1.le), lt_of_lt_of_le h2 hbY⟩)
  have hf1 : ∀ i : ℕ, a < i → i ≤ b → |f i| ≤ 1 := fun i _ _ => by
    rw [abs_le]; exact ⟨by linarith [lowerFactor_nonneg ω ε x i], lowerFactor_le_one ω ε x i⟩
  have hδ : 0 ≤ 1 / (2 * Y) := by positivity
  -- the length factor is at most two
  have hlen : ∀ hab : a ≤ b, (1 + ((b - a : ℕ) : ℝ) * (1 / (2 * Y))) ≤ 2 := by
    intro hab
    have h1 : ((b - a : ℕ) : ℝ) ≤ Y + 1 := by
      have hfl1 : (⌊2 * Y⌋₊ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
      have hfl2 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have hba : ((b - a : ℕ) : ℝ) = (b : ℝ) - a := by rw [Nat.cast_sub hab]
      have hb' : (b : ℝ) ≤ ⌊2 * Y⌋₊ := by exact_mod_cast hbY
      have ha' : (⌊Y⌋₊ : ℝ) ≤ a := by exact_mod_cast haY
      linarith
    have h2 : ((b - a : ℕ) : ℝ) * (1 / (2 * Y)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  have hE : ∀ (d : ℕ → ℝ) (Ci : ℝ), (∀ c : ℕ, a ≤ c → c ≤ b →
      |∑ m ∈ Finset.Ioc c b, d m| ≤ Ci * Y * (T ^ 5)⁻¹) →
      |∑ m ∈ Finset.Ioc a b, f m * d m| ≤ 2 * |Ci| * Y * (T ^ 5)⁻¹ := by
    intro d Ci hR
    rcases le_or_gt a b with hab | hab
    · have hR' : ∀ c : ℕ, a ≤ c → c ≤ b → |∑ m ∈ Finset.Ioc c b, d m| ≤ |Ci| * Y * (T ^ 5)⁻¹ :=
        fun c h1 h2 => (hR c h1 h2).trans (by gcongr; exact le_abs_self _)
      have := abel_window f d hab (by positivity) hδ hR' hfinc hf1
      calc _ ≤ _ := this
        _ ≤ 2 * (|Ci| * Y * (T ^ 5)⁻¹) :=
            mul_le_mul_of_nonneg_right (hlen hab) (by positivity)
        _ = _ := by ring
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, abs_zero]; positivity
  have b1 := hE dP C1 fun c h1 h2 => hC1 x hx1 c b (haY.trans h1) hbY
  have b2 := hE dT C2 fun c h1 h2 => hC2 x hx2 c b (haY.trans h1) hbY
  have b3 := hE dF C3 fun c h1 h2 => hC3 x hx3 c b (haY.trans h1) hbY
  have hz2 : 0 ≤ perronZ0 x ^ 2 := sq_nonneg _
  have htot : |(∑ m ∈ Finset.Ioc a b, f m * dP m) - (∑ m ∈ Finset.Ioc a b, f m * dT m) -
      ∑ m ∈ Finset.Ioc a b, f m * dF m| ≤ K * Y * (T ^ 5)⁻¹ := by
    calc _ ≤ |(∑ m ∈ Finset.Ioc a b, f m * dP m) - (∑ m ∈ Finset.Ioc a b, f m * dT m)| +
          |∑ m ∈ Finset.Ioc a b, f m * dF m| := abs_sub _ _
      _ ≤ |∑ m ∈ Finset.Ioc a b, f m * dP m| + |∑ m ∈ Finset.Ioc a b, f m * dT m| +
          |∑ m ∈ Finset.Ioc a b, f m * dF m| := by gcongr; exact abs_sub _ _
      _ ≤ 2 * |C1| * Y * (T ^ 5)⁻¹ + 2 * |C2| * Y * (T ^ 5)⁻¹ + 2 * |C3| * Y * (T ^ 5)⁻¹ := by
          gcongr
      _ = K * Y * (T ^ 5)⁻¹ := by rw [hK]; ring
  have hK0 : 0 ≤ K := by positivity
  set M := max (max (max (max C1 C2) (max C3 C4)) (max C5 (Real.exp 1))) K
  have hKM : K ≤ M := le_max_right _ _
  calc _ ≤ K * Y * (T ^ 5)⁻¹ := htot
    _ ≤ M * Y * ((T ^ 5)⁻¹ + perronZ0 x ^ 2) := by
        have : K * Y * (T ^ 5)⁻¹ ≤ K * Y * ((T ^ 5)⁻¹ + perronZ0 x ^ 2) := by
          gcongr; linarith
        exact this.trans (by gcongr)

/- Feed1122 S82: the twin check `sub_517_window_split_twin` moved to `DQ517WindowTwin.lean`,
so that this file no longer imports `DQLowerExceptional520Split` and that file can import this
one and close `sub_517_window` with `sub_517_window_of_leaves`. -/

end LeanLab.BHP1997.Fable1129RouteFrontier
