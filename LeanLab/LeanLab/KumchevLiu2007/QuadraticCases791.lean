/-
P0088 pages 10 to 12. Quadratic Type I and Type II inputs and the three cases of Lemma 3.4.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.CofactorTypeIFiniteBound628
import LeanLab.KumchevLiu2007.CofactorWeightedResidues628
import LeanLab.KumchevLiu2007.SPLIT_type_one_offdiagonal
import LeanLab.KumchevLiu2007.SPLIT_cofactor_typeI628
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_one_corrected
import LeanLab.KumchevLiu2007.SPLIT_lemma34_large_right
import LeanLab.KumchevLiu2007.Prep1122KLLemma34Cases
import LeanLab.KumchevLiu2007.SPLIT_upper_half_type_two
import LeanLab.KumchevLiu2007.SPLIT_upper_half_case_three_general

namespace LeanLab.KumchevLiu2007.Task791

open LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov BlockSplit628 Filter MeasureTheory
open scoped BigOperators Interval Topology
attribute [local instance] Classical.propDecidable

/-- Liu and Zhan 1997 pages 384 and 385, displays 17 through 20.
The grouped frequency bound controls the absolute value of the
Type I off-diagonal square-window energy. -/
theorem cofactor_typeI_abs_finite_bound (x H α R : ℝ) (hx : 0 < x) (hH : 0 ≤ H)
    (hR : 1 ≤ R) (hRx : 4 * R ^ 2 ≤ Real.sqrt x)
    (c : ℕ → ℂ) (hc : ∀ m ∈ cofactorTypeIIBlock R, ‖c m‖ ≤ (m.divisors.card : ℝ)) :
    |quadraticOffDiagonal (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
        (cofactorTypeIWeight R c)| ≤
      8 * H * ∑ j ∈ Finset.Icc 1 ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊,
        (j.divisors.card : ℝ) ^ 5 * G (H / j) (α * (2 * j)) := by
  let N := ⌊Real.sqrt (3 * x)⌋₊ + 1
  let D := min N ⌊H / (2 * Real.sqrt x)⌋₊
  let T := ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊
  let M := cofactorTypeIIBlock R
  let g (n : ℕ) := G (H / n) (α * (2 * n))
  let F (r n : ℕ) : ℂ := quadraticOverlap H x (2 * x) (n + r) n •
    (cofactorTypeIWeight R c (n + r) * (starRingEnd ℂ) (cofactorTypeIWeight R c n) *
      e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2)))
  let W (r a b : ℕ) : ℂ :=
    ∑ n ∈ (Finset.range (N - r)).filter (fun n => a ∣ n + r ∧ b ∣ n),
      quadraticOverlap H x (2 * x) (n + r) n •
        e (α * (((n + r : ℕ) : ℝ) ^ 2 - (n : ℝ) ^ 2))
  have hs := Real.sqrt_pos.2 hx
  have hM (a : ℕ) (ha : a ∈ M) : R ≤ (a : ℝ) ∧ (a : ℝ) < 2 * R := (Finset.mem_filter.mp ha).2
  have hM0 (a : ℕ) (ha : a ∈ M) : 0 < a := by
    have ha0 : (0 : ℝ) < a := zero_lt_one.trans_le (hR.trans (hM a ha).1)
    exact_mod_cast ha0
  have hDr (r : ℕ) (hr : r ∈ Finset.Icc 1 D) : (r : ℝ) ≤ H / (2 * Real.sqrt x) := by
    have hr' : r ≤ ⌊H / (2 * Real.sqrt x)⌋₊ := (Finset.mem_Icc.mp hr).2.trans (min_le_right _ _)
    exact (Nat.le_floor_iff (by positivity)).1 hr'
  have hfreq (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      (r : ℝ) * Nat.lcm a b ≤ 2 * H * R ^ 2 / Real.sqrt x := by
    have hab : (Nat.lcm a b : ℝ) ≤ (a : ℝ) * b := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (hM0 a ha) (hM0 b hb)) (Nat.lcm_dvd_mul a b)
    have hab' : (a : ℝ) * b ≤ 4 * R ^ 2 := by
      have h := mul_le_mul (hM a ha).2.le (hM b hb).2.le (Nat.cast_nonneg b) (by positivity)
      nlinarith
    calc
      _ ≤ (H / (2 * Real.sqrt x)) * (4 * R ^ 2) :=
        mul_le_mul (hDr r hr) (hab.trans hab') (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hcap : 2 * H * R ^ 2 / Real.sqrt x ≤ H / 2 := by
    apply (div_le_iff₀ hs).2
    nlinarith [mul_le_mul_of_nonneg_left hRx hH]
  have hN : (∑ r ∈ Finset.Icc 1 N, ∑ n ∈ Finset.range (N - r), F r n) =
      ∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.range (N - r), F r n := by
    symm
    apply Finset.sum_subset
    · intro r hr
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2.trans (min_le_left _ _)⟩
    · intro r hr hr'
      apply Finset.sum_eq_zero
      intro n _
      have hW : quadraticOverlap H x (2 * x) (n + r) n = 0 := by
        refine le_antisymm (le_of_not_gt (fun h => ?_)) (le_max_left _ _)
        have rr := (cofactor_overlap_gap_support hx h).2.2
        exact hr' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hr).1,
          le_min (Finset.mem_Icc.mp hr).2 ((Nat.le_floor_iff (by positivity)).2 rr)⟩)
      simp [F, hW]
  have hExpand : (∑ r ∈ Finset.Icc 1 D, ∑ n ∈ Finset.range (N - r), F r n) =
      ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M, (c a * (starRingEnd ℂ) (c b)) * W r a b := by
    refine Finset.sum_congr rfl (fun r hr => ?_)
    exact cofactor_typeI_gap_reindex x H α R hx c N r (Finset.mem_Icc.mp hr).1
  have hW (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      ‖W r a b‖ ≤ 4 * H * g (r * Nat.lcm a b) := by
    have hp := cofactor_typeI_progression_row x H α hx hH a b r N
      (hM0 a ha) (hM0 b hb) (Finset.mem_Icc.mp hr).1 ((hfreq r a b hr ha hb).trans hcap)
    simpa only [W, g, Nat.cast_mul, mul_assoc] using hp
  have hterm (r a b : ℕ) (hr : r ∈ Finset.Icc 1 D) (ha : a ∈ M) (hb : b ∈ M) :
      ‖(c a * (starRingEnd ℂ) (c b)) * W r a b‖ ≤
        4 * H * (‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b)) := by
    simp only [norm_mul, Complex.norm_conj]
    refine (mul_le_mul_of_nonneg_left (hW r a b hr ha hb) (by positivity)).trans_eq ?_
    ring
  have hsum : ‖∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
      (c a * (starRingEnd ℂ) (c b)) * W r a b‖ ≤
        4 * H * ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
          ‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b) := by
    simp only [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun r hr => ?_))
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun a ha => ?_))
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun b hb => hterm r a b hr ha hb))
  have hg (n : ℕ) : 0 ≤ g n := G_nonneg (by positivity) _
  have hCount := cofactor_typeI_frequency_multiplicity M D T (fun a => ‖c a‖) g hM0
    (fun a ha => ⟨norm_nonneg _, hc a ha⟩) hg (fun r hr a ha b hb => by
      apply (Nat.le_floor_iff (by positivity)).2
      push_cast
      exact hfreq r a b hr ha hb)
  rw [cofactor_offDiagonal_by_gap N H α x (2 * x), hN, hExpand, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ ≤ 2 * ‖∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
        (c a * (starRingEnd ℂ) (c b)) * W r a b‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by norm_num)
    _ ≤ 2 * (4 * H * ∑ r ∈ Finset.Icc 1 D, ∑ a ∈ M, ∑ b ∈ M,
        ‖c a‖ * ‖c b‖ * g (r * Nat.lcm a b)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc, show (2 : ℝ) * (4 * H) = 8 * H by ring]
      exact mul_le_mul_of_nonneg_left hCount (by positivity)

/-- P0088 page 10 Lemma 3.1, the part with distinct products.
The log saving holds down to the square root endpoint for that part.
This proves the exact sealed off-diagonal declaration. -/
theorem type_one_offdiagonal_clean : type_of% @BlockSplit628.type_one_offdiagonal := by
  intro A hA
  let d : ℕ := 2 ^ (2 * 5)
  let K : ℝ := 240 * (2 : ℝ) ^ d
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨max 2 (2 * A + (d : ℝ) + 1), by positivity, ?_⟩
  intro B hB
  have hB2 := (le_max_left (2 : ℝ) _).trans hB
  have hB' := (le_max_right (2 : ℝ) (2 * A + (d : ℝ) + 1)).trans hB
  refine ⟨8 * Real.sqrt K, Real.exp 2, by positivity, ?_, ?_⟩
  · linarith [Real.add_one_le_exp (2 : ℝ)]
  intro x H hx hmargin hHx α q a hcop hqlo hqhi hα w hw R hR hRcap c hc
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hs := Real.sqrt_pos.2 hx0
  let L := Real.log x
  have hL : 2 ≤ L := (Real.le_log_iff_exp_le hx0).2 hx
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLP : 0 < L ^ B := Real.rpow_pos_of_pos hL0 _
  have hL2 : 2 ≤ L ^ B := by
    calc
      _ ≤ L := hL
      _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hH : 0 ≤ H := hs.le.trans hmargin
  have hR2 : R ^ 2 * (L ^ B) ^ 2 ≤ Real.sqrt x := by
    have hr := pow_le_pow_left₀ (show 0 ≤ R by linarith) hRcap 2
    rw [div_pow, ← Real.rpow_mul_natCast hx0.le,
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hr
    exact (le_div_iff₀ (sq_pos_of_pos hLP)).1 hr
  have hRsmall : 4 * R ^ 2 ≤ Real.sqrt x := by
    have ht := pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hL2 2
    exact (show 4 * R ^ 2 ≤ R ^ 2 * (L ^ B) ^ 2 by
      nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg R)]).trans hR2
  let N := ⌊2 * H * R ^ 2 / Real.sqrt x⌋₊
  have hN : (N : ℝ) ≤ H / L ^ B := by
    refine (Nat.floor_le (by positivity : 0 ≤ 2 * H * R ^ 2 / Real.sqrt x)).trans ?_
    have hh : 2 * R ^ 2 * L ^ B ≤ Real.sqrt x := by
      have hh' := mul_le_mul_of_nonneg_right hL2 (show 0 ≤ R ^ 2 * L ^ B by positivity)
      exact (show 2 * R ^ 2 * L ^ B ≤ R ^ 2 * (L ^ B) ^ 2 by nlinarith).trans hR2
    apply (le_div_iff₀ hLP).2
    calc
      _ = H * ((2 * R ^ 2 * L ^ B) / Real.sqrt x) := by ring
      _ ≤ H * 1 := mul_le_mul_of_nonneg_left ((div_le_one hs).2 hh) hH
      _ = _ := mul_one _
  let S := ∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ) ^ (5 : ℕ) * G (H / n) (α * (2 * n))
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (by positivity) (G_nonneg (by positivity) _))
  have hS2 : S ^ 2 ≤ K * H ^ 2 / (L ^ A) ^ 2 :=
    cofactor_weighted_reciprocal_residue_saving 5 N q a A B x H α hA.le hB' hL1 hH hHx
      hN hqlo hqhi hcop hα.le
  have hS : S ≤ Real.sqrt K * (H / L ^ A) := by
    apply (sq_le_sq₀ hS0 (by positivity)).1
    rw [mul_pow, Real.sq_sqrt hK.le, div_pow, ← mul_div_assoc]
    exact hS2
  have hweight (m : ℕ) (hm : m ∈ cofactorTypeIIBlock R) : ‖w m‖ ≤ (m.divisors.card : ℝ) := by
    have hm0 : m ≠ 0 := by
      have hRm := (Finset.mem_filter.mp hm).2.1
      rintro rfl
      norm_num at hRm
      linarith
    refine (hw m).trans ?_
    have hm1 : 1 ≤ m.divisors.card :=
      Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm0⟩)
    exact_mod_cast hm1
  simp_rw [hc]
  change |quadraticOffDiagonal (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)) H α x (2 * x)
    (cofactorTypeIWeight R w)| ≤ (8 * Real.sqrt K) * H ^ 2 / L ^ A
  calc
    _ ≤ 8 * H * S := cofactor_typeI_abs_finite_bound x H α R hx0 hH hR hRsmall w hweight
    _ ≤ 8 * H * (Real.sqrt K * (H / L ^ A)) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by ring

/-- P0088 page 10 Lemma 3.1 with the lab's logarithmic window margin.
The cofactor mean-square theorem applies to unit weights because
only positive divisors contribute. This supplies the exact corrected
upper-half Type I statement. -/
theorem upper_half_type_one_corrected_clean : type_of% @BlockSplit628.upper_half_type_one_corrected := by
  intro A hA
  obtain ⟨B0, hB0, h⟩ := cofactor_typeI628 A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, hx0, ?_⟩
  intro x y hx hy hyx α q a hcop hqL hqU happ w hw M hM hMU
  let w' (m : ℕ) : ℂ := if m = 0 then 0 else w m
  have hw' (m : ℕ) : ‖w' m‖ ≤ (m.divisors.card : ℝ) := by
    by_cases hm : m = 0
    · simp [w', hm]
    have hpos : 1 ≤ m.divisors.card :=
      Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩)
    simpa only [w', ite_eq_right hm] using (hw m).trans (by exact_mod_cast hpos)
  have hcoef (n : ℕ) :
      (∑ m ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), w' m) =
      ∑ m ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), w m := by
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [w', (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1).ne']
  have hh := h x y hx hy hyx α q a hcop hqL hqU happ M hM hMU w' hw'
  unfold quadraticEnergy at hh
  simpa only [hcoef] using hh

/-- P0088 page 11 display 42, Case 1 of Lemma 3.4.
The rough cutoff supplies the logarithmic margin for the corrected
Type I estimate. The Möbius coefficient has norm at most one. -/
theorem lemma34_case_one_clean : type_of% @Prep1122KLLemma34Cases.case_one := by
  intro A hA
  obtain ⟨B1, hB1, h⟩ := upper_half_type_one_corrected_clean A hA
  refine ⟨B1, hB1, fun B hB => ?_⟩
  obtain ⟨C, x1, hC, hx1, k⟩ := h B hB
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (2 * B) (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨C, max x1 (max T 3), hC, hx1.trans (le_max_left _ _), ?_⟩
  intro x y hx hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz D hD1 hDL
  have hxa : x1 ≤ x := (le_max_left _ _).trans hx
  have hxT : T ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx3 : 3 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hL : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  have hPB : 0 < Real.log x ^ B := Real.rpow_pos_of_pos hL B
  have hB0 : 0 < B := lt_of_lt_of_le hB1 hB
  have hP1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB0.le
  have hPP : Real.log x ^ (2 * B) = Real.log x ^ B * Real.log x ^ B := by
    rw [show (2 : ℝ) * B = B + B by ring, Real.rpow_add hL]
  have h2B : Real.log x ^ (2 * B) ≤ x ^ (1 / 4 : ℝ) := by
    have h := hT x hxT
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL (2 * B)),
      abs_of_pos (Real.rpow_pos_of_pos hx0 (1 / 4 : ℝ)), one_mul] at h
    exact h
  have hDM : D ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B := by
    rw [le_div_iff₀ hPB]
    calc
      D * Real.log x ^ B ≤ Real.log x ^ B * Real.log x ^ B :=
        mul_le_mul_of_nonneg_right hDL hPB.le
      _ = Real.log x ^ (2 * B) := hPP.symm
      _ ≤ x ^ (1 / 4 : ℝ) := h2B
  have hsq : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hyP : Real.sqrt x * Real.log x ^ B ≤ y := by
    have h1 : z * Real.log x ^ (2 * B) ≤ y / Real.sqrt x := by
      rwa [le_div_iff₀ (Real.rpow_pos_of_pos hL _)] at hz
    rw [le_div_iff₀ hsq] at h1
    have h2 : 2 * Real.log x ^ (2 * B) ≤ z * Real.log x ^ (2 * B) :=
      mul_le_mul_of_nonneg_right hz2 (Real.rpow_pos_of_pos hL _).le
    rw [hPP] at h1 h2
    nlinarith [mul_pos hPB hPB, mul_pos hsq hPB]
  have hk := k x y hxa hyP hy2 α q a hcop hqP hqQ happ
    (fun m => if Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z then
        ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0)
    (fun m => by simpa using Eq33RouteD.LargeRight1122.moebius_coeff_norm_le z m) D hD1 hDM
  refine le_of_eq_of_le ?_ hk
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine congrArg (fun f : ℂ => ‖f‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
  rw [Eq33RouteD.LargeRight1122.moebius_block_eq z D n]

/-- P0088 page 11 display 42, Case 2 of Lemma 3.4.
Take the first Type II coefficient to be the restricted Möbius
weight and the second to be one. -/
theorem lemma34_case_two_clean : type_of% @Prep1122KLLemma34Cases.case_two := by
  intro A hA
  obtain ⟨B0, hB0, h⟩ := lower_half_type_two A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, by linarith, ?_⟩
  intro x y hx hyL hyU α q a hcop hqL hqU happ z _hz2 _hz D hDL hDU
  let μz (m : ℕ) : ℂ := if Squarefree m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) < z then
      ((ArithmeticFunction.moebius m : ℤ) : ℂ) else 0
  have hμz (m : ℕ) : ‖μz m‖ ≤ 1 := Eq33RouteD.LargeRight1122.moebius_coeff_norm_le z m
  have hone (k : ℕ) (hk : k ≠ 0) : ‖(1 : ℂ)‖ ≤ (k.divisors.card : ℝ) := by
    rw [norm_one]
    exact_mod_cast (show 1 ≤ k.divisors.card from
      Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hk⟩)
  have hh := h x y hx hyL hyU α q a hcop hqL hqU happ μz (fun _ => 1) hμz hone D hDL hDU
  refine le_of_eq_of_le ?_ hh
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine congrArg (fun f : ℂ => ‖f‖ ^ 2) (Finset.sum_congr rfl fun n _ => ?_)
  simp only [mul_one]
  exact congrArg (fun c : ℂ => c * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
    (Eq33RouteD.LargeRight1122.moebius_block_eq z D n)

/-- P0088 pages 11 and 12 display 42, Case 3 of Lemma 3.4.
Factor at the first crossing and remove the finite product conditions.
A Type II bound with twenty additional logarithms absorbs the separation cost. -/
theorem lemma34_case_three_clean : type_of% @Prep1122KLLemma34Cases.case_three := by
  intro A hA
  obtain ⟨B0, hB0, h⟩ := upper_half_type_two (A + 20) (by linarith)
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  let X0 := max x0 (max 6 (Real.exp 3))
  refine ⟨C, X0, hC, hx0.trans (le_max_left _ _), ?_⟩
  intro x y hx hyL hyU α q a hcop hqL hqU happ z hz2 hz D hD
  have hx0' : x0 ≤ x := (le_max_left _ _).trans hx
  have hx6 : 6 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxE : Real.exp 3 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hxpos : 0 < x := by linarith
  have hL3 : 3 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxE
  have hL : 0 < Real.log x := by linarith
  have hBpos : 0 < B := hB0.trans_le hB
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let V := y / Real.sqrt x / Real.log x ^ B
  let χ (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let block (n : ℕ) : ℂ :=
    ∑ d ∈ (n.divisors.filter
      (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
      (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), ((ArithmeticFunction.moebius d : ℤ) : ℂ)
  change (∫ t in x..2*x, ‖∑ n ∈ S.filter
      (fun n : ℕ => t < (n : ℝ)^2 ∧ (n : ℝ)^2 ≤ t + y), block n * χ n‖ ^ 2) ≤ _
  have hV : 1 < V := by
    let P := Real.log x ^ B
    have hP : 1 < P := Real.one_lt_rpow (by linarith) hBpos
    have hP0 : 0 < P := zero_lt_one.trans hP
    have hz' : z * (P * P) ≤ y / Real.sqrt x := by
      apply (le_div_iff₀ (mul_pos hP0 hP0)).mp
      simpa only [P, ← Real.rpow_add hL, ← two_mul] using hz
    have hPV : z * P ≤ V := by
      apply (le_div_iff₀ hP0).mpr
      simpa only [mul_assoc] using hz'
    exact lt_of_lt_of_le (by nlinarith [mul_nonneg (show 0 ≤ z - 1 by linarith) hP0.le]) hPV
  have hEq (n : ℕ) : block n =
      ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
        if (Squarefree e ∧ Squarefree f ∧
            (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
            (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
            D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
            (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
        then ((ArithmeticFunction.moebius e : ℤ) : ℂ) *
          ((ArithmeticFunction.moebius f : ℤ) : ℂ) else 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [block]
    · exact Eq33RouteD.Case3Core1122.moebius_block_case3_factor z V D hV hD n hn.ne'
  simp_rw [hEq]
  obtain ⟨M, hMP, hMV, u, v, hu, hv, hsep⟩ :=
    upper_half_case_three_general B x y z D α hBpos hx6 hL3 hyU hz2 hz
  have hbound := h x y hx0' hyL hyU α q a hcop hqL hqU happ u v hu hv M hMP hMV
  refine hsep.trans ((mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hL.le _)).trans_eq ?_)
  rw [Real.rpow_add hL]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hL (20 : ℝ))]

open Task556a

/-- P0088 page 11 Lemma 3.4 with M one and coefficient one.
Apply the three dyadic block estimates after the Möbius expansion.
Two extra log powers absorb the number of blocks in Cauchy Schwarz. -/
theorem lemma34_unit_clean : type_of% @Prep1122KLRoughLemma34.lemma34_unit := by
  intro A hA
  obtain ⟨B1, hB1, h1⟩ := lemma34_case_one_clean (A + 2) (by linarith)
  obtain ⟨B2, hB2, h2⟩ := lemma34_case_two_clean (A + 2) (by linarith)
  obtain ⟨B3, hB3, h3⟩ := lemma34_case_three_clean (A + 2) (by linarith)
  refine ⟨max B1 (max B2 B3), lt_max_of_lt_left hB1, fun B hB => ?_⟩
  obtain ⟨C1, x1, hC1, hx1, k1⟩ := h1 B ((le_max_left _ _).trans hB)
  obtain ⟨C2, x2, hC2, hx2, k2⟩ :=
    h2 B (((le_max_left _ _).trans (le_max_right _ _)).trans hB)
  obtain ⟨C3, x3, hC3, hx3, k3⟩ :=
    h3 B (((le_max_right _ _).trans (le_max_right _ _)).trans hB)
  refine ⟨9 * max C1 (max C2 C3), max (max x1 (max x2 x3)) 3,
    by positivity, hx1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x y hx hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz
  have hxa : x1 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxb : x2 ≤ x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hxc : x3 ≤ x :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    linarith [Real.exp_one_lt_d9]
  have hL : 0 < Real.log x := lt_of_lt_of_le one_pos hL1
  obtain ⟨J, hJ1, hJ2⟩ := Prep1122KLLemma34Cases.dyadic_count hx3
  have hrw : (∫ t in x..2 * x,
      ‖∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun k : ℕ => t < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ t + y),
        roughWeight z k * fourier ((k ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
      ∫ t in x..2 * x,
      ‖∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun k : ℕ => t < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ t + y),
        (∑ j ∈ Finset.range J, ∑ d ∈ (k.divisors.filter
            (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
            (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ)) *
        fourier ((k ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith)] at ht
    refine congrArg (fun s : ℂ => ‖s‖ ^ 2) (Finset.sum_congr rfl fun k hk => ?_)
    obtain ⟨hkr, hkt, _⟩ := Finset.mem_filter.mp hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      have : (0 : ℝ) < t := lt_of_lt_of_le hx0 ht.1
      norm_num at hkt
      linarith
    rw [Prep1122KLLemma34Cases.moebius_rough z hk0, Eq33RouteD.dyadic_partition _ J _ fun d hd =>
      Prep1122KLLemma34Cases.divisor_lt_pow hx3 hJ1 (Finset.mem_range.mp hkr) hk0 (Finset.mem_filter.mp hd).1]
  rw [hrw]
  have hLA2 : 0 < Real.log x ^ (A + 2) := Real.rpow_pos_of_pos hL _
  have hmax : ∀ c : ℝ, c ≤ max C1 (max C2 C3) →
      c * y ^ 2 / Real.log x ^ (A + 2) ≤ max C1 (max C2 C3) * y ^ 2 / Real.log x ^ (A + 2) :=
    fun c hc => (div_le_div_iff_of_pos_right hLA2).mpr
      (mul_le_mul_of_nonneg_right hc (sq_nonneg y))
  refine (Eq33RouteD.dyadic_mean_square_le ((Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1))) J
    (fun j k => ∑ d ∈ (k.divisors.filter
        (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)).filter
        (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j),
      ((ArithmeticFunction.moebius d : ℤ) : ℂ))
    (fun k : ℕ => (fourier ((k ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) : ℂ))
    y x (2 * x) (max C1 (max C2 C3) * y ^ 2 / Real.log x ^ (A + 2)) (by linarith)
    (fun j _ => ?_)).trans ?_
  · have hD : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    by_cases c1 : (2 : ℝ) ^ j ≤ Real.log x ^ B
    · exact (k1 x y hxa hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz _ hD c1).trans
        (hmax C1 (le_max_left _ _))
    by_cases c2 : (2 : ℝ) ^ j ≤ y / Real.sqrt x / Real.log x ^ B
    · exact (k2 x y hxb hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz _
        (le_of_lt (not_le.mp c1)) c2).trans
        (hmax C2 ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (k3 x y hxc hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz _
        (le_of_lt (not_le.mp c2))).trans
        (hmax C3 ((le_max_right _ _).trans (le_max_right _ _)))
  · have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL A
    have hpow : Real.log x ^ (A + 2) = Real.log x ^ A * Real.log x ^ 2 := by
      rw [Real.rpow_add hL, Real.rpow_two]
    rw [hpow]
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hJsq : (J : ℝ) ^ 2 ≤ 9 * Real.log x ^ 2 := by nlinarith
    have hK : 0 ≤ max C1 (max C2 C3) * y ^ 2 / (Real.log x ^ A * Real.log x ^ 2) :=
      div_nonneg (mul_nonneg (hC1.le.trans (le_max_left _ _)) (sq_nonneg y))
        (mul_pos hLA (pow_pos hL 2)).le
    calc
      _ ≤ 9 * Real.log x ^ 2 *
          (max C1 (max C2 C3) * y ^ 2 / (Real.log x ^ A * Real.log x ^ 2)) :=
        mul_le_mul_of_nonneg_right hJsq hK
      _ = 9 * max C1 (max C2 C3) * y ^ 2 / Real.log x ^ A := by
        field_simp

end LeanLab.KumchevLiu2007.Task791
