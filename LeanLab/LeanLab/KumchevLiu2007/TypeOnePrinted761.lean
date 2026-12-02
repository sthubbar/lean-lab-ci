/-
The length endpoint in P0088 page 10 Lemma 3.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.TypeOneDiagonal761
import LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a
open scoped BigOperators Topology Classical

set_option maxHeartbeats 800000 in
/-- P0088 page 10 Lemma 3.1 as printed allows length equal to square root x.
Take the outer dyadic block at one. The exact diagonal lower bound outgrows
the asserted logarithmic saving. The rational frequency is one over the
natural ceiling of the lower denominator cutoff. -/
theorem type_one_printed_false :
    ¬ type_of% (Prep1122KLLemma31Cases.lemma31 1 1 zero_lt_one zero_lt_one) := by
  intro h
  obtain ⟨B, hB, hBound⟩ := h
  obtain ⟨C, x0, hC, hx0, h⟩ := hBound B le_rfl
  obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1 / 2))
  let K := max 3 (max U (max x0 (Real.exp (4 * C + 1))))
  let N := ⌈K⌉₊ + 1
  have hN : 0 < N := by dsimp [N]; omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let y : ℝ := 4 * (N : ℝ)
  let x : ℝ := y ^ 2
  have hy : 0 < y := by dsimp [y]; positivity
  have hx : 0 < x := sq_pos_of_pos hy
  have hK : K ≤ x := by
    have hNK : K ≤ (N : ℝ) := by
      calc
        _ ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ _ := by dsimp [N]; push_cast; linarith
    have hNx : (N : ℝ) ≤ x := by dsimp [x, y]; nlinarith
    exact hNK.trans hNx
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hK
  have hxU : U ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hx0' : x0 ≤ x :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hK
  have hxl : Real.exp (4 * C + 1) ≤ x :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hK
  have hLgt : 4 * C < Real.log x := by
    have h := (Real.le_log_iff_exp_le hx).mpr hxl
    linarith
  have hL1 : 1 ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx).mpr (Real.exp_one_lt_three.le.trans hx3)
  let P := Real.log x ^ B
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  have hP : 0 < P := by linarith
  have hPow : 2 * P ≤ x ^ (1 / 4 : ℝ) := by
    have hu := hU x hxU
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx.le _)] at hu
    dsimp [P]
    linarith
  have hroot : Real.sqrt x = y := Real.sqrt_sq hy.le
  have hP2 : 4 * P ^ 2 ≤ y := by
    have hm := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * P) hPow 2
    have hs : (x ^ (1 / 4 : ℝ)) ^ (2 : ℕ) = y := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx.le]
      have he : (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 := by norm_num
      rw [he, ← Real.sqrt_eq_rpow, hroot]
    rw [hs] at hm
    nlinarith
  let q := ⌈P⌉₊
  let α : ℝ := 1 / (q : ℝ)
  have hq1 : P ≤ (q : ℝ) := Nat.le_ceil _
  have hqpos : 0 < (q : ℝ) := hP.trans_le hq1
  have hq2 : (q : ℝ) ≤ y / P := by
    rw [le_div_iff₀ hP]
    have hq := Nat.ceil_lt_add_one hP.le
    change (q : ℝ) < P + 1 at hq
    nlinarith [mul_le_mul_of_nonneg_right hq.le hP.le]
  have hα : |α - (1 : ℤ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 := by
    simp only [α, Int.cast_one, sub_self, abs_zero]
    positivity
  have hyx : y ≤ x := by dsimp [x, y]; nlinarith
  have hM : (1 : ℝ) ≤ x ^ (1 / 4 : ℝ) / P := by
    rw [le_div_iff₀ hP, one_mul]
    linarith
  have hAm (m : ℕ) (hm : m ≠ 0) : ‖(1 : ℂ)‖ ≤ (m.divisors.card : ℝ) ^ (1 : ℝ) := by
    rw [norm_one, Real.rpow_one]
    exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩
  have hMset : ((Finset.range (⌊2 * (1 : ℝ)⌋₊ + 1)).filter
      (fun m : ℕ => (1 : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) < 2 * (1 : ℝ))) =
      ({1} : Finset ℕ) := by
    ext m
    simp only [mul_one, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hm1, hm2⟩
      have ha : 1 ≤ m := by exact_mod_cast hm1
      have hb : m < 2 := by exact_mod_cast hm2
      omega
    · rintro rfl
      norm_num [Finset.mem_range]
  have hb := h x y hx0' (by rw [hroot]) hyx α q 1 isCoprime_one_left hq1 hq2 hα
    (fun _ => 1) hAm 1 le_rfl hM
  rw [hMset] at hb
  simp only [Finset.sum_singleton, one_mul, Real.rpow_one] at hb
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  have hS : Finset.Ioc (4 * N) (5 * N) ⊆ S := by
    intro n hn
    have hm : (n : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Real.le_sqrt_of_sq_le ?_)))
    dsimp [x, y]
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg n) hm 2]
  have hd := type_one_diagonal_lower N hN α S hS
  have hcontr : y ^ 2 / 4 ≤ C * y ^ 2 / Real.log x := hd.trans hb
  have hy2 : 0 < y ^ 2 := sq_pos_of_pos hy
  have hlog : 0 < Real.log x := by linarith
  have hwrong : y ^ 2 * (Real.log x / 4) ≤ y ^ 2 * C := by
    have he := (le_div_iff₀ hlog).mp hcontr
    simpa only [div_mul_eq_mul_div, mul_div_assoc, mul_comm C] using he
  have := le_of_mul_le_mul_left hwrong hy2
  linarith

end LeanLab.KumchevLiu2007.BlockSplit628
