/-
Kumchev and Liu 2007, arXiv 0801.0130, pages 11 and 12 Lemma 3.4 and page 15 display 52.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Lemma34SmallMiddle787
import LeanLab.KumchevLiu2007.Lemma34CaseThree787
import LeanLab.KumchevLiu2007.SPLIT_block_rough_upper_half_corrected

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- Pages 11 and 12 Lemma 3.4 with outer scale one. The Möbius expansion
is partitioned into dyadic blocks. Apply the proved estimate in each of
the three divisor ranges and pay for the number of blocks by Cauchy. -/
theorem lemma34_unit_clean : type_of% @Prep1122KLRoughLemma34.lemma34_unit := by
  intro A hA
  obtain ⟨B1, hB1, h1⟩ := case_one_energy_clean (A + 2) (by linarith)
  obtain ⟨B2, hB2, h2⟩ := case_two_energy_clean (A + 2) (by linarith)
  obtain ⟨B3, hB3, h3⟩ := case_three_energy_clean (A + 2) (by linarith)
  refine ⟨max B1 (max B2 B3), lt_max_of_lt_left hB1, fun B hB => ?_⟩
  obtain ⟨C1, x1, hC1, hx1, k1⟩ := h1 B ((le_max_left _ _).trans hB)
  obtain ⟨C2, x2, hC2, hx2, k2⟩ :=
    h2 B (((le_max_left _ _).trans (le_max_right _ _)).trans hB)
  obtain ⟨C3, x3, hC3, hx3, k3⟩ :=
    h3 B (((le_max_right _ _).trans (le_max_right _ _)).trans hB)
  let C := max C1 (max C2 C3)
  have hC : 0 < C := hC1.trans_le (le_max_left _ _)
  refine ⟨9 * C, max (max x1 (max x2 x3)) 3, by positivity,
    hx1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro x y hx hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz
  have hxa : x1 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hxb : x2 ≤ x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hxc : x3 ≤ x :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans hx
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  obtain ⟨J, hJx, hJL⟩ := Prep1122KLLemma34Cases.dyadic_count hx3
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let W (t : ℝ) (k : ℕ) := t < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ t + y
  let χ (k : ℕ) := fourier ((k ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let F (k : ℕ) := k.divisors.filter
    (fun d : ℕ => Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z)
  let μ (d : ℕ) := ((ArithmeticFunction.moebius d : ℤ) : ℂ)
  let block (j k : ℕ) :=
    ∑ d ∈ (F k).filter (fun d : ℕ => (2 : ℝ) ^ j ≤ (d : ℝ) ∧ (d : ℝ) < 2 * 2 ^ j), μ d
  let bound := C * y ^ 2 / Real.log x ^ (A + 2)
  have hab : x ≤ 2 * x := by linarith
  have hpartition :
      (∫ t in x..2 * x, ‖∑ k ∈ S.filter (W t), roughWeight z k * χ k‖ ^ 2) =
      ∫ t in x..2 * x, ‖∑ k ∈ S.filter (W t), (∑ j ∈ Finset.range J, block j k) * χ k‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    apply congrArg (fun v : ℂ => ‖v‖ ^ (2 : ℕ))
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hkS, hkt, _⟩ := Finset.mem_filter.mp hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      norm_num at hkt
      linarith [ht.1]
    congr 1
    rw [Prep1122KLLemma34Cases.moebius_rough z hk0]
    exact dyadic_partition (F k) J μ fun d hd =>
      Prep1122KLLemma34Cases.divisor_lt_pow hx3 hJx (Finset.mem_range.mp hkS) hk0
        (Finset.mem_filter.mp hd).1
  have hmax (c : ℝ) (hc : c ≤ C) : c * y ^ 2 / Real.log x ^ (A + 2) ≤ bound :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (sq_nonneg y))
      (Real.rpow_nonneg hL.le _)
  have hblock (j : ℕ) (_hj : j ∈ Finset.range J) :
      (∫ t in x..2 * x, ‖∑ k ∈ S.filter (W t), block j k * χ k‖ ^ 2) ≤ bound := by
    have hD : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    by_cases hsmall : (2 : ℝ) ^ j ≤ Real.log x ^ B
    · exact (k1 x y hxa hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz _ hD hsmall).trans
        (hmax C1 (le_max_left _ _))
    by_cases hmid : (2 : ℝ) ^ j ≤ y / Real.sqrt x / Real.log x ^ B
    · exact (k2 x y hxb hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz _
        (le_of_not_ge hsmall) hmid).trans (hmax C2 ((le_max_left _ _).trans (le_max_right _ _)))
    · exact (k3 x y hxc hy1 hy2 α q a hcop hqP hqQ happ z hz2 hz _
        (le_of_not_ge hmid)).trans (hmax C3 ((le_max_right _ _).trans (le_max_right _ _)))
  rw [hpartition]
  refine (dyadic_mean_square_le S J block χ y x (2 * x) bound hab hblock).trans ?_
  have hJ2 : (J : ℝ) ^ 2 ≤ 9 * Real.log x ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg J) hJL 2]
  calc
    _ ≤ (9 * Real.log x ^ 2) * bound :=
      mul_le_mul_of_nonneg_right hJ2 (by dsimp [bound]; positivity)
    _ = _ := by
      dsimp only [bound]
      rw [Real.rpow_add hL, Real.rpow_two]
      field_simp

/-- Page 15 display 52, upper part of the square window. Apply the
proved unit form of Lemma 3.4 with base point Y over two and transfer
its integral to the sealed block window. -/
theorem block_rough_upper_half_clean : type_of% @block_rough_upper_half_corrected := by
  intro A hA
  obtain ⟨B0, hB0, hlemma⟩ := lemma34_unit_clean A hA
  refine ⟨B0, hB0, fun B hB ε hε hεhi => ?_⟩
  have hBpos := hB0.trans_le hB
  obtain ⟨C, x0, hC, _, hbound⟩ := hlemma B hB
  obtain ⟨X0, hX0, hrange⟩ := upper_half_window_parameters B ε x0 hBpos hε hεhi
  refine ⟨C * 2 ^ A, X0, by positivity, hX0, ?_⟩
  intro X H hX hHlo hHhi α q a hcop hqP hqQ hclose z hz2 hz
  let x := windowY X ε / 2
  obtain ⟨hx0, _, hlogx, hlogs, hlog, hsx, hHx, hcut⟩ := hrange X H hX hHlo hHhi
  have hP0 : 0 < Real.log X ^ B := Real.rpow_pos_of_pos (hlogx.trans_le hlogs) _
  have hq0 : 0 < q := by exact_mod_cast hP0.trans hqP
  have hPlo : Real.log x ^ B ≤ Real.log X ^ B := Real.rpow_le_rpow hlogx.le hlogs hBpos.le
  have hH0 : 0 ≤ H := (Real.sqrt_nonneg x).trans hsx
  have hq1 := hPlo.trans hqP.le
  have hq2 := hqQ.trans (div_le_div_of_nonneg_left hH0 (Real.rpow_pos_of_pos hlogx _) hPlo)
  have hdir := display41_of_minor hq0 hqQ hclose
  have hmain := hbound x H hx0 hsx hHx α q a hcop hq1 hq2 hdir z hz2.le (hz.trans hcut)
  dsimp only [x] at hmain
  rw [show 2 * (windowY X ε / 2) = windowY X ε by ring] at hmain
  refine (upper_half_square_window_integral_le (windowY X ε) H hH0 hHx _).trans (hmain.trans ?_)
  exact upper_half_log_saving C H x (Real.log X) A hC.le hA (hlogx.trans_le hlogs) hlog

end LeanLab.KumchevLiu2007.BlockSplit628
