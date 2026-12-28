/-
An averaged Vaughan decomposition for the stronger bound associated with
P0029 page 16, Proposition 4.1 and display 4.8.
The paper prints logarithm power four. This route targets power two.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BhowmikGrimmelt2026.Minor84

namespace LeanLab.BhowmikGrimmelt2026

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open LeanLab.PNTPort.LargeSieve (e)
open LeanLab.PNTPort.Vinogradov

/-- The finite exponential sum of an arithmetic function with the phase on P0029 page 14. -/
noncomputable def vaughanWeightedSum930 (N : ℕ) (α : ℝ) (f : ArithmeticFunction ℝ) : ℂ :=
  ∑ n ∈ Icc 1 N, (f n : ℂ) * e (n * α)

/-- The logarithmically averaged cutoff weight. Graham 1978 page 84 display 4
with the upper cutoff equal to twice the lower one, before multiplication by Möbius. -/
noncomputable def vaughanCutoffWeight930 (U : ℝ) (d : ℕ) : ℝ :=
  min 1 (max 0 (Real.log (2 * U / d) / Real.log 2))

/-- The Möbius coefficient averaged over cutoffs from U to twice U with logarithmic measure.
This is the coefficient for the alternate proof of the estimate on P0029 page 16. -/
noncomputable def vaughanAverageMoebius930 (U : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun d => (μ d : ℝ) * vaughanCutoffWeight930 U d, by simp⟩

/-- Graham 1978 page 84 display 4. The clipped weight lies in the unit interval
and takes the endpoint values on the two constant ranges. -/
theorem vaughan_cutoff_weight_ranges930 {U : ℝ} (hU : 0 < U) (d : ℕ) :
    (0 ≤ vaughanCutoffWeight930 U d ∧ vaughanCutoffWeight930 U d ≤ 1) ∧
    (0 < d → (d : ℝ) ≤ U → vaughanCutoffWeight930 U d = 1) ∧
    (2 * U ≤ (d : ℝ) → vaughanCutoffWeight930 U d = 0) := by
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, ?_, ?_⟩
  · intro hd hdU
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have hquot : 2 ≤ 2 * U / (d : ℝ) := (le_div_iff₀ hdpos).mpr (by linarith)
    have hle : 1 ≤ Real.log (2 * U / (d : ℝ)) / Real.log 2 := by
      rw [le_div_iff₀ hlogTwo, one_mul]
      exact Real.log_le_log (by norm_num) hquot
    exact min_eq_left (hle.trans (le_max_right _ _))
  · intro hd
    have hdpos : (0 : ℝ) < d := by linarith
    have hnonpos : Real.log (2 * U / (d : ℝ)) ≤ 0 :=
      Real.log_nonpos (by positivity) ((div_le_iff₀ hdpos).mpr (by linarith))
    unfold vaughanCutoffWeight930
    rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg hnonpos hlogTwo.le), min_eq_right zero_le_one]

/-- LEAF: P0029 page 16, display 4.8. The averaged coefficient has modulus at most one,
agrees with Möbius below the inner cutoff and vanishes beyond the outer cutoff. -/
theorem leaf_vaughan_average_support930 {U : ℝ} (hU : 1 ≤ U) :
    (∀ d, |vaughanAverageMoebius930 U d| ≤ 1) ∧
    (∀ d : ℕ, (d : ℝ) ≤ U → vaughanAverageMoebius930 U d = (μ d : ℝ)) ∧
    (∀ d : ℕ, 2 * U < (d : ℝ) → vaughanAverageMoebius930 U d = 0) := by
  have hU0 : 0 < U := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro d
    change |(μ d : ℝ) * vaughanCutoffWeight930 U d| ≤ 1
    have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
    obtain ⟨⟨hw0, hw1⟩, _, _⟩ := vaughan_cutoff_weight_ranges930 hU0 d
    rw [abs_mul, abs_of_nonneg hw0]
    exact (mul_le_mul hμ hw1 hw0 zero_le_one).trans_eq (one_mul 1)
  · intro d hd
    by_cases hd0 : d = 0
    · subst d
      simp [vaughanAverageMoebius930]
    change (μ d : ℝ) * vaughanCutoffWeight930 U d = _
    rw [(vaughan_cutoff_weight_ranges930 hU0 d).2.1 (Nat.pos_of_ne_zero hd0) hd, mul_one]
  · intro d hd
    change (μ d : ℝ) * vaughanCutoffWeight930 U d = 0
    rw [(vaughan_cutoff_weight_ranges930 hU0 d).2.2 hd.le, mul_zero]

/-- Graham 1978 page 84 display 4. Each decrease in the logarithmic cutoff weight
is bounded by the corresponding step in logarithmic measure. -/
theorem vaughan_cutoff_weight_step930 {U : ℝ} (hU : 0 < U) {d : ℕ} (hd : 0 < d) :
    let δ := vaughanCutoffWeight930 U d - vaughanCutoffWeight930 U (d + 1)
    0 ≤ δ ∧ δ ≤ (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) / Real.log 2 := by
  let x := Real.log (2 * U / (d : ℝ)) / Real.log 2
  let y := Real.log (2 * U / ((d + 1 : ℕ) : ℝ)) / Real.log 2
  change 0 ≤ min 1 (max 0 x) - min 1 (max 0 y) ∧
    min 1 (max 0 x) - min 1 (max 0 y) ≤
      (Real.log ((d + 1 : ℕ) : ℝ) - Real.log (d : ℝ)) / Real.log 2
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d + 1 : ℕ) := by exact_mod_cast Nat.succ_pos d
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hxy : y ≤ x := by
    apply div_le_div_of_nonneg_right _ hlogTwo.le
    apply Real.log_le_log (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) hd0 (by exact_mod_cast Nat.le_succ d)
  have hmax : max 0 y ≤ max 0 x := max_le_max le_rfl hxy
  have hmin : min 1 (max 0 y) ≤ min 1 (max 0 x) := min_le_min le_rfl hmax
  refine ⟨sub_nonneg.mpr hmin, ?_⟩
  calc
    _ ≤ max 0 x - max 0 y := by
      have h := abs_min_sub_min_le_max (1 : ℝ) (max 0 x) 1 (max 0 y)
      rwa [abs_of_nonneg (sub_nonneg.mpr hmin), sub_self, abs_zero,
        abs_of_nonneg (sub_nonneg.mpr hmax), max_eq_right (sub_nonneg.mpr hmax)] at h
    _ ≤ x - y := by
      have h := max_sub_max_le_max (0 : ℝ) x 0 y
      rwa [sub_self, max_eq_right (sub_nonneg.mpr hxy)] at h
    _ = _ := by
      dsimp [x, y]
      rw [Real.log_div (by positivity : (2 * U) ≠ 0) hd0.ne',
        Real.log_div (by positivity : (2 * U) ≠ 0) hd1.ne']
      ring

/-- Graham 1978 page 84 display 4. Complementary divisors have complementary weights
after reflecting the lower cutoff at half their product. -/
theorem vaughan_cutoff_weight_reflect930 {U : ℝ} (hU : 0 < U) {d k : ℕ}
    (hd : 0 < d) (hk : 0 < k) :
    vaughanCutoffWeight930 U d +
        vaughanCutoffWeight930 (((d * k : ℕ) : ℝ) / (2 * U)) k = 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hquot : 2 * (((d * k : ℕ) : ℝ) / (2 * U)) / (k : ℝ) =
      2 / (2 * U / (d : ℝ)) := by
    push_cast
    field_simp
  let x := Real.log (2 * U / (d : ℝ)) / Real.log 2
  have hlog : Real.log (2 * (((d * k : ℕ) : ℝ) / (2 * U)) / k) / Real.log 2 = 1 - x := by
    rw [hquot, Real.log_div (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    dsimp [x]
    field_simp
  unfold vaughanCutoffWeight930
  rw [hlog]
  change min 1 (max 0 x) + min 1 (max 0 (1 - x)) = 1
  rcases le_total x 0 with hx | hx
  · have h : 1 ≤ 1 - x := by linarith
    rw [max_eq_left hx, min_eq_right zero_le_one, min_eq_left (h.trans (le_max_right _ _)), zero_add]
  · rcases le_total x 1 with hx1 | hx1
    · rw [max_eq_right hx, min_eq_right hx1, max_eq_right (sub_nonneg.mpr hx1),
        min_eq_right (by linarith : 1 - x ≤ 1)]
      ring
    · rw [min_eq_left (hx1.trans (le_max_right _ _)), max_eq_left (by linarith : 1 - x ≤ 0),
        min_eq_right zero_le_one, add_zero]

/-- LEAF: P0029 page 16, display 4.8. The exact convolution decomposition works for an
arbitrary Möbius cutoff coefficient and an arbitrary choice of the short Mangoldt term. -/
theorem leaf_vaughan_weighted_decomposition930 (N : ℕ) (α : ℝ)
    (f g : ArithmeticFunction ℝ) :
    Ssum N α =
      vaughanWeightedSum930 N α (g + f * log - f * g * ζ) +
      vaughanWeightedSum930 N α ((1 - f * ζ) * (vonMangoldt - g)) := by
  have h :
      vonMangoldt = (g + f * log - f * g * ζ) + (1 - f * ζ) * (vonMangoldt - g) := by
    rw [← zeta_mul_vonMangoldt]
    ring
  rw [ssum_eq_library84]
  change vaughanWeightedSum930 N α vonMangoldt = _
  calc
    _ = vaughanWeightedSum930 N α
        ((g + f * log - f * g * ζ) + (1 - f * ζ) * (vonMangoldt - g)) :=
      congrArg (vaughanWeightedSum930 N α) h
    _ = _ := by
      simp only [vaughanWeightedSum930, ArithmeticFunction.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib]


/-- P0029 page 16, display 4.8. The averaged Vaughan remainder coefficient. -/
noncomputable def vaughanRemainder930 (U : ℝ) : ArithmeticFunction ℝ :=
  1 - vaughanAverageMoebius930 U * ζ

/-- P0029 page 16, display 4.8. The Type II coefficient vanishes below the inner cutoff. -/
theorem vaughanRemainder_eq_zero930 {U : ℝ} (hU : 1 ≤ U)
    {n : ℕ} (hn : (n : ℝ) ≤ U) : vaughanRemainder930 U n = 0 := by
  have hEq : (vaughanAverageMoebius930 U * (ζ : ArithmeticFunction ℝ)) n =
      ((μ : ArithmeticFunction ℝ) * ζ) n := by
    simp only [coe_mul_zeta_apply, intCoe_apply]
    apply sum_congr rfl
    intro d hd
    have hdn : d ≤ n := Nat.le_of_dvd
      (Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisors hd)) (Nat.dvd_of_mem_divisors hd)
    exact (leaf_vaughan_average_support930 hU).2.1 d ((Nat.cast_le.mpr hdn).trans hn)
  simp only [vaughanRemainder930, sub_eq_add_neg, ArithmeticFunction.add_apply,
    ArithmeticFunction.neg_apply, hEq, coe_moebius_mul_coe_zeta, add_neg_cancel]

/-- The logarithmic powers in P0029 page 16 cannot be compared by an absolute constant.
This rules out the uniform scalar comparison of powers four and two. -/
theorem vaughan_log_four_not_two930 :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N → Real.log (N : ℝ) ^ 4 ≤ C * Real.log (N : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  let x : ℝ := max 2 (C + 2)
  let N : ℕ := ⌈Real.exp x⌉₊
  have hx : 2 ≤ x := le_max_left _ _
  have hCx : C + 2 ≤ x := le_max_right _ _
  have hceil : Real.exp x ≤ (N : ℝ) := Nat.le_ceil _
  have hN : 2 ≤ N := by
    have hExp := Real.add_one_le_exp x
    have hCast : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast hCast
  have hlog : x ≤ Real.log (N : ℝ) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos x) hceil
  have hlog2 : 2 ≤ Real.log (N : ℝ) := hx.trans hlog
  have hLgSq : 0 < Real.log (N : ℝ) ^ 2 := by positivity
  have hle : Real.log (N : ℝ) ^ 2 ≤ C := by
    apply (mul_le_mul_iff_of_pos_right hLgSq).mp
    calc
      _ = Real.log (N : ℝ) ^ 4 := by ring
      _ ≤ _ := hC N hN
  have hprod := mul_nonneg (show 0 ≤ Real.log (N : ℝ) by linarith)
    (show 0 ≤ Real.log (N : ℝ) - 1 by linarith)
  nlinarith only [hCx.trans hlog, hle, hprod]


/-- Ramaré 2023 page 1, display 1. The least common multiple form of the sharp Möbius cutoff. -/
noncomputable def vaughanLcmKernel930 (z : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 z, ∑ f ∈ Ioc 0 z, (μ d : ℝ) * (μ f : ℝ) / (d.lcm f : ℝ)

/-- The sharp cutoff divisor sum in the argument for Ramaré 2023 page 1, Theorem 1.1. -/
noncomputable def vaughanSharpCut930 (z n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors.filter (fun d => d ≤ z), (μ d : ℝ)

/-- LEAF: The finite counting step for Ramaré 2023 page 1, display 1.
Expanding the square counts multiples of each least common multiple.
Replacing each count by its corresponding real quotient costs at most the cutoff squared. -/
theorem leaf_vaughan_sharp_energy930 (z X : ℕ) :
    (∑ n ∈ Ioc 0 X, vaughanSharpCut930 z n ^ 2) ≤
      (X : ℝ) * vaughanLcmKernel930 z + (z : ℝ) ^ 2 := by
  let A : ℕ → ℝ := fun d => (μ d : ℝ)
  have hcut (n : ℕ) (hn : n ∈ Ioc 0 X) :
      vaughanSharpCut930 z n = ∑ d ∈ Ioc 0 z, if d ∣ n then A d else 0 := by
    rw [vaughanSharpCut930, ← sum_filter]
    have hn0 := (mem_Ioc.mp hn).1
    have hsets : n.divisors.filter (fun d => d ≤ z) =
        (Ioc 0 z).filter (fun d => d ∣ n) := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, mem_Ioc]
      exact ⟨fun ⟨⟨hd, _⟩, hz⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hn0, hz⟩, hd⟩,
        fun ⟨⟨_, hz⟩, hd⟩ => ⟨⟨hd, hn0.ne'⟩, hz⟩⟩
    rw [hsets]
  have hpair (d f : ℕ) :
      (∑ n ∈ Ioc 0 X, (if d ∣ n then A d else 0) * (if f ∣ n then A f else 0)) =
        A d * A f * (X / d.lcm f : ℕ) := by
    have hterm (n : ℕ) : (if d ∣ n then A d else 0) * (if f ∣ n then A f else 0) =
        if d.lcm f ∣ n then A d * A f else 0 := by
      by_cases hd : d ∣ n <;> by_cases hf : f ∣ n <;> simp [Nat.lcm_dvd_iff, hd, hf]
    simp_rw [hterm]
    rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
    ring
  have hexp :
      (∑ n ∈ Ioc 0 X, vaughanSharpCut930 z n ^ 2) =
        ∑ d ∈ Ioc 0 z, ∑ f ∈ Ioc 0 z, A d * A f * (X / d.lcm f : ℕ) := by
    rw [sum_congr rfl (fun n hn => by rw [hcut n hn, pow_two, sum_mul_sum]), sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    exact sum_congr rfl fun f _ => hpair d f
  have hA (d : ℕ) : |A d| ≤ 1 := by
    change |(μ d : ℝ)| ≤ 1
    exact_mod_cast abs_moebius_le_one (n := d)
  have herr (d f : ℕ) (hd : d ∈ Ioc 0 z) (hf : f ∈ Ioc 0 z) :
      A d * A f * (X / d.lcm f : ℕ) ≤
        (X : ℝ) * (A d * A f / (d.lcm f : ℝ)) + 1 := by
    let l := d.lcm f
    have hl : 0 < l := Nat.lcm_pos (mem_Ioc.mp hd).1 (mem_Ioc.mp hf).1
    have hlR : (0 : ℝ) < l := by exact_mod_cast hl
    have hLower : ((X / l : ℕ) : ℝ) ≤ (X : ℝ) / l := Nat.cast_div_le
    have hUpper : (X : ℝ) / l < (X / l : ℕ) + 1 := by
      rw [div_lt_iff₀ hlR]
      exact_mod_cast (show X < (X / l + 1) * l by
        have hMod := Nat.mod_lt X hl
        have hDiv := Nat.div_add_mod X l
        rw [Nat.add_mul, one_mul, Nat.mul_comm (X / l) l]
        omega)
    have habs : |((X / l : ℕ) : ℝ) - (X : ℝ) / l| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hLower)]
      linarith
    have hprod : |A d * A f * (((X / l : ℕ) : ℝ) - (X : ℝ) / l)| ≤ 1 := by
      rw [abs_mul, abs_mul]
      calc
        _ ≤ (1 * 1) * 1 :=
          mul_le_mul (mul_le_mul (hA d) (hA f) (abs_nonneg _) zero_le_one)
            habs (abs_nonneg _) (by positivity)
        _ = 1 := by norm_num
    change A d * A f * (X / l : ℕ) ≤ (X : ℝ) * (A d * A f / (l : ℝ)) + 1
    calc
      _ = (X : ℝ) * (A d * A f / (l : ℝ)) +
          A d * A f * (((X / l : ℕ) : ℝ) - (X : ℝ) / l) := by ring
      _ ≤ _ := add_le_add (le_refl _) ((le_abs_self _).trans hprod)
  rw [hexp]
  calc
    _ ≤ ∑ d ∈ Ioc 0 z, ∑ f ∈ Ioc 0 z, ((X : ℝ) * (A d * A f / (d.lcm f : ℝ)) + 1) :=
      sum_le_sum fun d hd => sum_le_sum fun f hf => herr d f hd hf
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, Nat.card_Ioc, Nat.sub_zero,
        nsmul_eq_mul, mul_one, vaughanLcmKernel930, A, pow_two]


/-- The scale for the two terms of Vaughan's identity in the estimate on P0029 page 16. -/
noncomputable def vaughanScale930 (N q : ℕ) : ℝ :=
  N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)

/-- The common cutoff for the two coefficients in the estimate on P0029 page 16. -/
noncomputable def vaughanCutoff930 (N : ℕ) : ℕ := ⌊(N : ℝ) ^ (2 / 5 : ℝ)⌋₊

/-- P0029 page 16, display 4.8. Bounds for the floor in the common Vaughan cutoff. -/
theorem vaughanCutoff_bounds930 {N : ℕ} (hN : 2 ≤ N) :
    let u := vaughanCutoff930 N
    1 ≤ u ∧ (N : ℝ) ^ (2 / 5 : ℝ) ≤ 2 * u ∧
      (u : ℝ) ^ 2 ≤ (N : ℝ) ^ (4 / 5 : ℝ) ∧ u * u ≤ N := by
  let u := vaughanCutoff930 N
  change 1 ≤ u ∧ (N : ℝ) ^ (2 / 5 : ℝ) ≤ 2 * u ∧
    (u : ℝ) ^ 2 ≤ (N : ℝ) ^ (4 / 5 : ℝ) ∧ u * u ≤ N
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hpos : (0 : ℝ) < N := by linarith
  have hu : 1 ≤ u := Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow hNr (by norm_num : (0 : ℝ) ≤ 2 / 5))
  have huf : (u : ℝ) ≤ (N : ℝ) ^ (2 / 5 : ℝ) := Nat.floor_le (by positivity)
  have hfu : (N : ℝ) ^ (2 / 5 : ℝ) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  have hur : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hp : ((N : ℝ) ^ (2 / 5 : ℝ)) ^ 2 = (N : ℝ) ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_mul_natCast hpos.le]
    norm_num
  have hs : (u : ℝ) ^ 2 ≤ (N : ℝ) ^ (4 / 5 : ℝ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg u) huf 2).trans_eq hp
  have hscale : (N : ℝ) ^ (4 / 5 : ℝ) ≤ N := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hNr (by norm_num : (4 / 5 : ℝ) ≤ 1)
  refine ⟨hu, by linarith, hs, ?_⟩
  have : (u : ℝ) * u ≤ N := by simpa only [pow_two] using hs.trans hscale
  exact_mod_cast this

/-- P0029 page 16, display 4.8. A convolution sum bounded by its inner exponential-sum
majorant and an outer coefficient supported up to D. -/
theorem vaughan_weighted_convolution_bound930 (f g : ArithmeticFunction ℝ)
    (N D : ℕ) (α : ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hSupp : ∀ t ∈ Icc 1 N, D < t → f t = 0)
    (hf : ∀ t ∈ Icc 1 N, |f t| ≤ A)
    (hg : ∀ t ∈ Icc 1 N,
      ‖∑ r ∈ Icc 1 (N / t), (g r : ℂ) * e ((t * r : ℕ) * α)‖ ≤
        B * G ((N : ℝ) / t) (α * t)) :
    ‖vaughanWeightedSum930 N α (f * g)‖ ≤
      A * B * ∑ t ∈ Icc 1 D, G ((N : ℝ) / t) (α * t) := by
  simp only [vaughanWeightedSum930, ArithmeticFunction.mul_apply]
  rw [conv_e (F := fun p => f p.1 * g p.2)]
  have hterm (t : ℕ) (ht : t ∈ Icc 1 N) :
      ‖∑ r ∈ Icc 1 (N / t), ((f t * g r : ℝ) : ℂ) * e ((t * r : ℕ) * α)‖ ≤
        if t ≤ D then A * B * G ((N : ℝ) / t) (α * t) else 0 := by
    simp only [Complex.ofReal_mul, mul_assoc, ← mul_sum]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : t ≤ D
    · rw [ite_eq_left h]
      exact mul_le_mul (hf t ht) (hg t ht) (norm_nonneg _) hA
    · simp [h, hSupp t ht (lt_of_not_ge h)]
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← sum_filter, mul_sum]
  exact sum_le_sum_of_subset_of_nonneg (fun t ht => by
    simp only [mem_filter, mem_Icc] at ht ⊢
    exact ⟨ht.1.1, ht.2⟩)
    (fun t _ _ => mul_nonneg (mul_nonneg hA hB) (G_nonneg (by positivity) _))


/-- LEAF: P0029 page 16, display 4.8. The short Mangoldt term and the two Type I terms
for the averaged Vaughan identity satisfy the logarithm power two bound. -/
theorem leaf_vaughan_typeI930 {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N)
    {a : ℤ} (ha : Int.gcd a q = 1) {α : ℝ} (hα : |α - a / q| < 1 / (q : ℝ) ^ 2)
    (g : ArithmeticFunction ℝ)
    (hg : ∀ n, 0 ≤ g n ∧ g n ≤ vonMangoldt n)
    (hgSupp : ∀ n, vaughanCutoff930 N < n → g n = 0)
    (hgShort : ‖vaughanWeightedSum930 N α g‖ ≤ 6 * vaughanCutoff930 N) :
    let f := vaughanAverageMoebius930 (vaughanCutoff930 N)
    ‖vaughanWeightedSum930 N α (g + f * log - f * g * ζ)‖ ≤
      150 * vaughanScale930 N q * (1 + Real.log N) ^ 2 := by
  let u := vaughanCutoff930 N
  let f := vaughanAverageMoebius930 u
  let D := min N (2 * u * u)
  let L := 1 + Real.log (N : ℝ)
  let S := vaughanScale930 N q
  change ‖vaughanWeightedSum930 N α (g + f * log - f * g * ζ)‖ ≤ 150 * S * L ^ 2
  obtain ⟨hu, _, huSq, _⟩ := vaughanCutoff_bounds930 hN
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hlog := Real.log_natCast_nonneg N
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hS : 0 ≤ S := by dsimp [S, vaughanScale930]; positivity
  have huScale : (u : ℝ) ≤ S := by
    have hu' : (u : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith [mul_nonneg (Nat.cast_nonneg u) (sub_nonneg.mpr huR)]
    have h1 : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
    have h2 : 0 ≤ Real.sqrt ((N : ℝ) * q) := Real.sqrt_nonneg _
    have h := hu'.trans huSq
    dsimp [S, vaughanScale930]
    linarith
  have hf := leaf_vaughan_average_support930 huR
  have hfSupp (t : ℕ) (ht : t ∈ Icc 1 N) (htD : D < t) : f t = 0 := by
    have ht' : 2 * u * u < t := by
      have hNt := (mem_Icc.mp ht).2
      dsimp [D] at htD
      omega
    have hu' := Nat.le_mul_of_pos_right (2 * u) (show 0 < u by omega)
    exact hf.2.2 t (by exact_mod_cast hu'.trans_lt ht')
  have hfgSupp (t : ℕ) (ht : t ∈ Icc 1 N) (htD : D < t) : (f * g) t = 0 := by
    have ht' : 2 * u * u < t := by
      have hNt := (mem_Icc.mp ht).2
      dsimp [D] at htD
      omega
    rw [ArithmeticFunction.mul_apply]
    apply sum_eq_zero
    intro p hp
    by_cases hp1 : 2 * u < p.1
    · rw [show f p.1 = 0 from hf.2.2 p.1 (by exact_mod_cast hp1), zero_mul]
    · have hp2 : u < p.2 := by
        by_contra! h
        have hmul := Nat.mul_le_mul (le_of_not_gt hp1) h
        rw [(Nat.mem_divisorsAntidiagonal.mp hp).1] at hmul
        exact (not_le_of_gt ht') hmul
      rw [hgSupp p.2 hp2, mul_zero]
  have hfg (t : ℕ) (ht : t ∈ Icc 1 N) : |(f * g) t| ≤ Real.log N := by
    rw [mul_comm f g, ArithmeticFunction.mul_apply]
    calc
      _ ≤ ∑ p ∈ t.divisorsAntidiagonal, |g p.1 * f p.2| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ t.divisorsAntidiagonal, vonMangoldt p.1 := by
        apply sum_le_sum
        intro p _
        rw [abs_mul, abs_of_nonneg (hg p.1).1]
        simpa only [mul_one] using
          mul_le_mul (hg p.1).2 (hf.1 p.2) (abs_nonneg _) vonMangoldt_nonneg
      _ = Real.log t := by
        rw [Nat.sum_divisorsAntidiagonal (fun n _ => vonMangoldt n), vonMangoldt_sum]
      _ ≤ Real.log N := log_le_of_le (mem_Icc.mp ht).2
  have hseries :
      ∑ t ∈ Icc 1 D, G ((N : ℝ) / t) (α * t) ≤ 48 * S * L := by
    have hD : D ≤ N := min_le_left _ _
    have hDpow : (D : ℝ) ≤ 2 * (N : ℝ) ^ (4 / 5 : ℝ) := by
      have hDm : (D : ℝ) ≤ ((2 * u * u : ℕ) : ℝ) := by exact_mod_cast min_le_right N (2 * u * u)
      push_cast at hDm
      linarith [show (2 : ℝ) * u * u = 2 * (u : ℝ) ^ 2 by ring]
    have hqsqrt : Real.sqrt q ≤ q := Real.sqrt_le_iff.mpr
      ⟨hq0.le, by nlinarith [mul_nonneg hq0.le (sub_nonneg.mpr hqR)]⟩
    have hdiv : (N : ℝ) / q ≤ N / Real.sqrt q :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) (Real.sqrt_pos.mpr hq0) hqsqrt
    have hroot : (q : ℝ) ≤ Real.sqrt ((N : ℝ) * q) := Real.le_sqrt_of_sq_le (by
      have hqN' : (q : ℝ) ≤ N := by exact_mod_cast hqN
      simpa only [pow_two] using mul_le_mul_of_nonneg_right hqN' hq0.le)
    have hscale : (N : ℝ) / q + D + q ≤ 2 * S := by
      have h1 : 0 ≤ (N : ℝ) / Real.sqrt q := by positivity
      have h2 : 0 ≤ Real.sqrt ((N : ℝ) * q) := Real.sqrt_nonneg _
      dsimp [S, vaughanScale930]
      linarith
    have hlogs : 1 + Real.log q + Real.log D ≤ 2 * L := by
      dsimp [L]
      linarith [log_le_of_le hqN, log_le_of_le hD]
    have hlogs0 : 0 ≤ 1 + Real.log q + Real.log D := by
      linarith [Real.log_natCast_nonneg q, Real.log_natCast_nonneg D]
    calc
      _ ≤ 12 * ((N : ℝ) / q + D + q) * (1 + Real.log q + Real.log D) :=
        sum_G_div_le hq (Int.isCoprime_iff_gcd_eq_one.mpr ha) hα.le D (Nat.cast_nonneg N)
      _ ≤ 12 * (2 * S) * (2 * L) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hscale (by norm_num)) hlogs hlogs0 (by positivity)
      _ = _ := by ring
  have hlogSum (t : ℕ) (_ht : t ∈ Icc 1 N) :
      ‖∑ r ∈ Icc 1 (N / t), (log r : ℂ) * e ((t * r : ℕ) * α)‖ ≤
        (2 * Real.log N) * G ((N : ℝ) / t) (α * t) := by
    have hp (k : ℕ) (hk : k ≤ N / t) :
        ‖∑ r ∈ Icc 1 k, e ((t * r : ℕ) * α)‖ ≤ G ((N : ℝ) / t) (α * t) :=
      (norm_sum_e_Icc_le k t α).trans (G_mono ((Nat.cast_le.mpr hk).trans Nat.cast_div_le) _)
    have hh := norm_sum_log_le' (fun r => e ((t * r : ℕ) * α)) _ (N / t) hp
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (log_le_of_le (Nat.div_le_self N t)) (by norm_num))
      (G_nonneg (by positivity) _))
  have hzetaSum (t : ℕ) (_ht : t ∈ Icc 1 N) :
      ‖∑ r ∈ Icc 1 (N / t), (((ζ : ArithmeticFunction ℝ) r : ℝ) : ℂ) *
          e ((t * r : ℕ) * α)‖ ≤ (1 : ℝ) * G ((N : ℝ) / t) (α * t) := by
    rw [one_mul]
    have he (r : ℕ) (hr : r ∈ Icc 1 (N / t)) :
        (((ζ : ArithmeticFunction ℝ) r : ℝ) : ℂ) * e ((t * r : ℕ) * α) = e ((t * r : ℕ) * α) := by
      have hr0 : r ≠ 0 := by have := (mem_Icc.mp hr).1; omega
      simp [natCoe_apply, zeta_apply_ne hr0]
    rw [sum_congr rfl he]
    exact (norm_sum_e_Icc_le (N / t) t α).trans (G_floor_le N t _)
  have hshort : ‖vaughanWeightedSum930 N α g‖ ≤ 6 * S :=
    hgShort.trans (mul_le_mul_of_nonneg_left huScale (by norm_num))
  have hlogBound : ‖vaughanWeightedSum930 N α (f * log)‖ ≤ 96 * S * L ^ 2 := by
    refine (vaughan_weighted_convolution_bound930 f log N D α (A := 1) (B := 2 * Real.log N)
      zero_le_one (by positivity) hfSupp (fun t _ => hf.1 t) hlogSum).trans ?_
    calc
      _ ≤ (1 * (2 * Real.log N)) * (48 * S * L) :=
        mul_le_mul_of_nonneg_left hseries (by positivity)
      _ ≤ (2 * L) * (48 * S * L) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [L]
        linarith
      _ = _ := by ring
  have hzetaBound : ‖vaughanWeightedSum930 N α (f * g * ζ)‖ ≤ 48 * S * L ^ 2 := by
    refine (vaughan_weighted_convolution_bound930 (f * g) ζ N D α
      (A := Real.log N) (B := 1) hlog zero_le_one hfgSupp hfg hzetaSum).trans ?_
    calc
      _ ≤ (Real.log N * 1) * (48 * S * L) := mul_le_mul_of_nonneg_left hseries (by positivity)
      _ ≤ L * (48 * S * L) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        dsimp [L]
        linarith
      _ = _ := by ring
  have hsums : vaughanWeightedSum930 N α (g + f * log - f * g * ζ) =
      (vaughanWeightedSum930 N α g + vaughanWeightedSum930 N α (f * log)) -
        vaughanWeightedSum930 N α (f * g * ζ) := by
    simp only [vaughanWeightedSum930, sub_eq_add_neg, ArithmeticFunction.add_apply,
      ArithmeticFunction.neg_apply, Complex.ofReal_add, Complex.ofReal_neg, add_mul,
      neg_mul, sum_add_distrib, sum_neg_distrib]
  rw [hsums]
  calc
    _ ≤ ‖vaughanWeightedSum930 N α g‖ + ‖vaughanWeightedSum930 N α (f * log)‖ +
        ‖vaughanWeightedSum930 N α (f * g * ζ)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))
    _ ≤ 6 * S + 96 * S * L ^ 2 + 48 * S * L ^ 2 :=
      add_le_add (add_le_add hshort hlogBound) hzetaBound
    _ ≤ _ := by
      have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hL 2)
        (show 0 ≤ 6 * S by positivity)
      nlinarith


/-- A Type II block from the proof of the estimate on P0029 page 16. -/
noncomputable def vaughanBilinearBlock930 (N M : ℕ) (α : ℝ) (A b : ℕ → ℝ) : ℂ :=
  ∑ m ∈ Ioc M (M + M), ∑ k ∈ Icc 1 (N / m),
    ((A m * b k : ℝ) : ℂ) * e ((m * k : ℕ) * α)

/-- P0029 page 16, display 4.8. The square bound on one Type II block with the
averaged Möbius energy supplied as a hypothesis. -/
theorem vaughan_typeII_block_square930 {N M q : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N)
    {a : ℤ} (ha : Int.gcd a q = 1) {α : ℝ} (hα : |α - a / q| < 1 / (q : ℝ) ^ 2)
    (A b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ vonMangoldt k)
    {B : ℝ} (hB : 0 ≤ B) (hEnergy : ∑ m ∈ Ioc M (M + M), A m ^ 2 ≤ B * M) :
    let L := 1 + Real.log (N : ℝ)
    ‖vaughanBilinearBlock930 N M α A b‖ ^ 2 ≤
      54 * B * N * L * (M + (N : ℝ) / q + ((N : ℝ) / M) * L + q * L) := by
  let K := N / M
  let L := 1 + Real.log (N : ℝ)
  let W : ℝ := M + 2 * (((K : ℝ) / q + 1) * (4 * M + q * L))
  change ‖vaughanBilinearBlock930 N M α A b‖ ^ 2 ≤
    54 * B * N * L * (M + (N : ℝ) / q + ((N : ℝ) / M) * L + q * L)
  have hL : 0 ≤ L := by
    dsimp [L]
    linarith [Real.log_natCast_nonneg N]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hLogq : 1 + Real.log q ≤ L := by dsimp [L]; linarith [log_le_of_le hqN]
  have hRow (k₁ : ℕ) (hk₁ : k₁ ∈ Icc 1 (N / M)) :
      ∑ k₂ ∈ Icc 1 (N / M), G M (α * ((k₁ : ℝ) - k₂)) ≤ W := by
    refine (sum_G_diff_le (Nat.cast_nonneg M) α hk₁).trans ?_
    have hh := sum_G_le hq (Int.isCoprime_iff_gcd_eq_one.mpr ha) hα.le K (Nat.cast_nonneg M)
    dsimp [W]
    gcongr
    exact hh.trans (by gcongr)
  have hMangoldt : ∑ k ∈ Icc 1 K, b k ^ 2 ≤ 6 * K * L := by
    have hlogK : Real.log K ≤ L := by
      dsimp [L]
      linarith [log_le_of_le (Nat.div_le_self N M)]
    calc
      _ ≤ ∑ k ∈ Icc 1 K, vonMangoldt k ^ 2 :=
        sum_le_sum fun k _ => pow_le_pow_left₀ (hb k).1 (hb k).2 2
      _ ≤ 6 * K * Real.log K := mangoldt_energy84 K
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogK (by positivity)
  have hKM : (K : ℝ) * M ≤ N := by exact_mod_cast Nat.div_mul_le_self N M
  have hKdiv : (K : ℝ) ≤ (N : ℝ) / M := Nat.cast_div_le
  have hKq : (K : ℝ) / q * M ≤ (N : ℝ) / q := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hKM hq0.le
  have hKqL : (K : ℝ) / q * (q * L) = K * L := by field_simp
  have hWle : W ≤ 9 * (M + (N : ℝ) / q + ((N : ℝ) / M) * L + q * L) := by
    have hKL := mul_le_mul_of_nonneg_right hKdiv hL
    have hWexp : W = 9 * M + 8 * ((K : ℝ) / q * M) + 2 * (K / q * (q * L)) +
        2 * q * L := by dsimp [W]; ring
    rw [hWexp, hKqL]
    linarith [show 0 ≤ (N : ℝ) / q by positivity,
      show 0 ≤ ((N : ℝ) / M) * L by positivity, show 0 ≤ (q : ℝ) * L by positivity]
  calc
    _ ≤ (∑ m ∈ Ioc M (M + M), A m ^ 2) * (∑ k ∈ Icc 1 K, b k ^ 2) * W :=
      bilinear_block A b N M α hRow
    _ ≤ (B * M) * (6 * K * L) * W := by
      apply mul_le_mul_of_nonneg_right _ hW
      exact mul_le_mul hEnergy hMangoldt (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = (6 * B * L * W) * ((K : ℝ) * M) := by ring
    _ ≤ (6 * B * L * W) * N := mul_le_mul_of_nonneg_left hKM (by positivity)
    _ = (6 * B * N * L) * W := by ring
    _ ≤ (6 * B * N * L) * (9 * (M + (N : ℝ) / q + ((N : ℝ) / M) * L + q * L)) :=
      mul_le_mul_of_nonneg_left hWle (by positivity)
    _ = _ := by ring


/-- P0029 page 16, display 4.8. The four contributions to a single Type II block.
The block length occurs both to the power one half and to the power minus one half. -/
theorem vaughan_typeII_block930 {N M q : ℕ} (hq : 1 ≤ q) (hqN : q ≤ N)
    {a : ℤ} (ha : Int.gcd a q = 1) {α : ℝ} (hα : |α - a / q| < 1 / (q : ℝ) ^ 2)
    (A b : ℕ → ℝ) (hb : ∀ k, 0 ≤ b k ∧ b k ≤ vonMangoldt k)
    {B : ℝ} (hB : 0 ≤ B) (hEnergy : ∑ m ∈ Ioc M (M + M), A m ^ 2 ≤ B * M) :
    ‖vaughanBilinearBlock930 N M α A b‖ ≤ Real.sqrt (54 * B) * (1 + Real.log N) *
      (Real.sqrt N * Real.sqrt M + (N : ℝ) / Real.sqrt q + (N : ℝ) / Real.sqrt M +
        Real.sqrt (N * q)) := by
  let L := 1 + Real.log (N : ℝ)
  let X₁ := Real.sqrt (N : ℝ) * Real.sqrt (M : ℝ)
  let X₂ := (N : ℝ) / Real.sqrt (q : ℝ)
  let X₃ := (N : ℝ) / Real.sqrt (M : ℝ)
  let X₄ := Real.sqrt ((N : ℝ) * q)
  let R := X₁ + X₂ + X₃ + X₄
  change ‖vaughanBilinearBlock930 N M α A b‖ ≤ Real.sqrt (54 * B) * L * R
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_natCast_nonneg N]
  have hL0 : 0 ≤ L := by linarith
  have h₁ : 0 ≤ X₁ := by dsimp [X₁]; positivity
  have h₂ : 0 ≤ X₂ := by dsimp [X₂]; positivity
  have h₃ : 0 ≤ X₃ := by dsimp [X₃]; positivity
  have h₄ : 0 ≤ X₄ := by dsimp [X₄]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hsum : X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2 + X₄ ^ 2 ≤ R ^ 2 := by
    dsimp [R]
    nlinarith only [mul_nonneg h₁ h₂, mul_nonneg h₁ h₃, mul_nonneg h₁ h₄,
      mul_nonneg h₂ h₃, mul_nonneg h₂ h₄, mul_nonneg h₃ h₄]
  have hX₁ : X₁ ^ 2 = (N : ℝ) * M := by
    dsimp [X₁]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), Real.sq_sqrt (Nat.cast_nonneg M)]
  have hX₂ : X₂ ^ 2 = (N : ℝ) * (N / (q : ℝ)) := by
    dsimp [X₂]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
    ring
  have hX₃ : X₃ ^ 2 = (N : ℝ) * (N / (M : ℝ)) := by
    dsimp [X₃]
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]
    ring
  have hX₄ : X₄ ^ 2 = (N : ℝ) * q := Real.sq_sqrt (by positivity)
  have hTerm : (N : ℝ) * (M + (N : ℝ) / q + ((N : ℝ) / M) * L + q * L) ≤ L * R ^ 2 := by
    calc
      _ = X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2 * L + X₄ ^ 2 * L := by
        rw [hX₁, hX₂, hX₃, hX₄]
        ring
      _ ≤ L * (X₁ ^ 2 + X₂ ^ 2 + X₃ ^ 2 + X₄ ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left hL (sq_nonneg X₁)
        have h2 := mul_le_mul_of_nonneg_left hL (sq_nonneg X₂)
        nlinarith only [h1, h2]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum hL0
  have hBound :
      ‖vaughanBilinearBlock930 N M α A b‖ ^ 2 ≤ (Real.sqrt (54 * B) * L * R) ^ 2 := by
    calc
      _ ≤ 54 * B * N * L * (M + (N : ℝ) / q + ((N : ℝ) / M) * L + q * L) :=
        vaughan_typeII_block_square930 hq hqN ha hα A b hb hB hEnergy
      _ = (54 * B * L) * ((N : ℝ) * (M + (N : ℝ) / q + ((N : ℝ) / M) * L + q * L)) := by ring
      _ ≤ (54 * B * L) * (L * R ^ 2) := mul_le_mul_of_nonneg_left hTerm (by positivity)
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 54 * B)]
        ring
  exact (Real.le_sqrt_of_sq_le hBound).trans_eq (Real.sqrt_sq (by positivity))

/-- P0029 page 16, display 4.8. The Type II convolution is the sum over the dyadic
blocks starting at u through the last block before the stated coverage cutoff. -/
theorem vaughan_typeII_dyadic930 (N u J : ℕ) (α : ℝ) (A b : ArithmeticFunction ℝ)
    (hu : 1 ≤ u) (hA : ∀ m ≤ u, A m = 0) (hb : ∀ k ≤ u, b k = 0)
    (hCover : N / u ≤ u * 2 ^ J) :
    vaughanWeightedSum930 N α (A * b) =
      ∑ j ∈ range J, vaughanBilinearBlock930 N (u * 2 ^ j) α A b := by
  let F : ℕ → ℂ := fun m =>
    ∑ k ∈ Icc 1 (N / m), ((A m * b k : ℝ) : ℂ) * e ((m * k : ℕ) * α)
  have hEq : vaughanWeightedSum930 N α (A * b) = ∑ m ∈ Ioc u N, F m := by
    simp only [vaughanWeightedSum930, ArithmeticFunction.mul_apply]
    rw [conv_e (F := fun p => A p.1 * b p.2)]
    change (∑ m ∈ Icc 1 N, F m) = _
    have hI : (Icc 1 N).filter (fun m => u < m) = Ioc u N := by
      ext m
      simp only [mem_filter, mem_Icc, mem_Ioc]
      omega
    rw [← hI]
    symm
    apply sum_subset (filter_subset _ _)
    intro m hm hm'
    have hmle : m ≤ u := by
      by_contra! h
      exact hm' (mem_filter.mpr ⟨hm, h⟩)
    simp [F, hA m hmle]
  have htruncate (T : ℕ) (hT : N / u ≤ T) :
      (∑ m ∈ Ioc u (N / u), F m) = ∑ m ∈ Ioc u T, F m := by
    apply sum_subset (Ioc_subset_Ioc le_rfl hT)
    intro m hm hm'
    have hmGt : N / u < m := by
      by_contra! h
      exact hm' (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1, h⟩)
    have hm0 : 0 < m := by have := (mem_Ioc.mp hm).1; omega
    have hkLe : N / m ≤ u := by
      by_contra! h
      have hmul := (Nat.le_div_iff_mul_le hm0).mp h.le
      rw [Nat.mul_comm u m] at hmul
      exact (not_le_of_gt hmGt) ((Nat.le_div_iff_mul_le hu).mpr hmul)
    dsimp only [F]
    apply sum_eq_zero
    intro k hk
    simp [hb k ((mem_Icc.mp hk).2.trans hkLe)]
  rw [hEq, ← htruncate N (Nat.div_le_self N u), htruncate _ hCover,
    LeanLab.PNTPort.BV.sum_Ioc_dyadic]
  rfl


/-- P0029 page 16, display 4.8. Summing the square roots and inverse square roots
of the dyadic block lengths. -/
theorem vaughan_dyadic_sqrt_sums930 (u J : ℕ) :
    (∑ j ∈ range (J + 1), Real.sqrt ((u * 2 ^ j : ℕ) : ℝ)) ≤
        4 * Real.sqrt ((u * 2 ^ J : ℕ) : ℝ) ∧
      (∑ j ∈ range (J + 1), 1 / Real.sqrt ((u * 2 ^ j : ℕ) : ℝ)) ≤ 4 / Real.sqrt u := by
  let r := Real.sqrt (2 : ℝ)
  have hr : (4 / 3 : ℝ) ≤ r := Real.le_sqrt_of_sq_le (by norm_num)
  have hr1 : 1 < r := by linarith
  have hr0 : 0 < r := by linarith
  have hInv : r⁻¹ ≤ (3 / 4 : ℝ) := by
    rw [← one_div, div_le_iff₀ hr0]
    linarith
  have hpos : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
  have hPow (j : ℕ) : Real.sqrt ((2 : ℝ) ^ j) = r ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
  have hSqrt (j : ℕ) : Real.sqrt ((u * 2 ^ j : ℕ) : ℝ) = Real.sqrt u * r ^ j := by
    push_cast
    rw [Real.sqrt_mul (Nat.cast_nonneg u), hPow]
  have hgrow : ∑ j ∈ range (J + 1), r ^ j ≤ 4 * r ^ J := by
    apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hr1)).mp
    rw [geom_sum_mul_of_one_le hr1.le, pow_succ]
    have h := mul_le_mul_of_nonneg_left (show r ≤ 4 * (r - 1) by linarith) (pow_nonneg hr0.le J)
    nlinarith only [h]
  have hInv1 : r⁻¹ < 1 := hInv.trans_lt (by norm_num)
  have hdec : ∑ j ∈ range (J + 1), (r⁻¹) ^ j ≤ 4 := by
    apply (mul_le_mul_iff_of_pos_right (sub_pos.mpr hInv1)).mp
    rw [geom_sum_mul_of_le_one hInv1.le]
    linarith [pow_nonneg hpos (J + 1)]
  constructor
  · simp_rw [hSqrt]
    rw [← mul_sum]
    calc
      _ ≤ Real.sqrt u * (4 * r ^ J) := mul_le_mul_of_nonneg_left hgrow (Real.sqrt_nonneg _)
      _ = _ := by ring
  · have hinvTerm (j : ℕ) :
        1 / Real.sqrt ((u * 2 ^ j : ℕ) : ℝ) = (1 / Real.sqrt u) * (r⁻¹) ^ j := by
      simp only [hSqrt, inv_pow, one_div, mul_inv]
    simp_rw [hinvTerm]
    rw [← mul_sum]
    calc
      _ ≤ (1 / Real.sqrt u) * 4 := mul_le_mul_of_nonneg_left hdec (by positivity)
      _ = _ := by ring

/-- LEAF: P0029 page 16, display 4.8. The Type II sum from uniform linear
energy for the averaged coefficients. The two square-root length terms use
geometric sums, and the two denominator terms use the block count. -/
theorem leaf_vaughan_typeII930 {N q : ℕ} (hN : 2 ≤ N) (hq : 1 ≤ q) (hqN : q ≤ N)
    {a : ℤ} (ha : Int.gcd a q = 1) {α : ℝ} (hα : |α - a / q| < 1 / (q : ℝ) ^ 2)
    (A b : ArithmeticFunction ℝ)
    (hA : ∀ m ≤ vaughanCutoff930 N, A m = 0)
    (hbSupp : ∀ k ≤ vaughanCutoff930 N, b k = 0)
    (hb : ∀ k, 0 ≤ b k ∧ b k ≤ vonMangoldt k)
    {B : ℝ} (hB : 0 ≤ B)
    (hEnergy : ∀ M : ℕ, 1 ≤ M → (∑ m ∈ Ioc M (M + M), A m ^ 2) ≤ B * M) :
    ‖vaughanWeightedSum930 N α (A * b)‖ ≤
      (16 * Real.sqrt (54 * B)) * vaughanScale930 N q * (1 + Real.log N) ^ 2 := by
  let u := vaughanCutoff930 N
  let J := Nat.log 2 (N / (u * u))
  let L := 1 + Real.log (N : ℝ)
  let P := (N : ℝ) ^ (4 / 5 : ℝ)
  let S := vaughanScale930 N q
  let c := Real.sqrt (54 * B)
  obtain ⟨hu, huLow, _, huSq⟩ := vaughanCutoff_bounds930 hN
  have hu0 : 0 < u := hu
  have huR : (0 : ℝ) < u := by exact_mod_cast hu0
  have hsqrt : 0 < Real.sqrt u := Real.sqrt_pos.mpr huR
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 1 ≤ L := by dsimp [L]; linarith [Real.log_natCast_nonneg N]
  have hL0 : 0 ≤ L := by linarith
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hscaleInv : (N : ℝ) / Real.sqrt u ≤ 2 * P := by
    have hpow : ((N : ℝ) ^ (1 / 5 : ℝ)) ^ 2 = (N : ℝ) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_mul_natCast hN0.le]
      norm_num
    have hhalf : (N : ℝ) ^ (1 / 5 : ℝ) ≤ 2 * Real.sqrt u := by
      have h := (Real.sqrt_le_sqrt huLow)
      rw [← hpow, Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    apply (div_le_iff₀ hsqrt).mpr
    calc
      _ = P * (N : ℝ) ^ (1 / 5 : ℝ) := by
        dsimp [P]
        rw [← Real.rpow_add hN0]
        norm_num
      _ ≤ P * (2 * Real.sqrt u) := mul_le_mul_of_nonneg_left hhalf hP
      _ = _ := by ring
  have hDivPos : 1 ≤ N / (u * u) := (Nat.le_div_iff_mul_le (Nat.mul_pos hu0 hu0)).mpr
    (by simpa only [one_mul] using huSq)
  have htop : u * 2 ^ J ≤ N / u := by
    apply (Nat.le_div_iff_mul_le hu0).mpr
    have hp := Nat.pow_log_le_self 2 (show N / (u * u) ≠ 0 by omega)
    have hh := (Nat.le_div_iff_mul_le (Nat.mul_pos hu0 hu0)).mp hp
    convert hh using 1
    ring
  have hcover : N / u ≤ u * 2 ^ (J + 1) := by
    by_contra! h
    have hh : 2 ^ (J + 1) ≤ (N / u) / u :=
      (Nat.le_div_iff_mul_le hu0).mpr (by simpa only [Nat.mul_comm] using h.le)
    rw [Nat.div_div_eq_div_mul] at hh
    exact (not_le_of_gt (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (N / (u * u)))) hh
  have hcount : ((J + 1 : ℕ) : ℝ) ≤ 2 * L := by
    have hJ := natLog_le (N / (u * u))
    have hlog := log_le_of_le (Nat.div_le_self N (u * u))
    dsimp [J, L]
    push_cast
    linarith
  have hsumRoot :
      Real.sqrt N * ∑ j ∈ range (J + 1), Real.sqrt ((u * 2 ^ j : ℕ) : ℝ) ≤ 8 * P := by
    have htopR : ((u * 2 ^ J : ℕ) : ℝ) ≤ (N : ℝ) / u :=
      (Nat.cast_le.mpr htop).trans Nat.cast_div_le
    have h := (vaughan_dyadic_sqrt_sums930 u J).1.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htopR) (by norm_num : (0 : ℝ) ≤ 4))
    calc
      _ ≤ Real.sqrt N * (4 * Real.sqrt ((N : ℝ) / u)) :=
        mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)
      _ = 4 * ((N : ℝ) / Real.sqrt u) := by
        rw [Real.sqrt_div hN0.le]
        have hsq : Real.sqrt (N : ℝ) * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
        calc
          _ = 4 * ((Real.sqrt (N : ℝ) * Real.sqrt N) / Real.sqrt u) := by ring
          _ = _ := by rw [hsq]
      _ ≤ _ := by linarith
  have hsumInv :
      (∑ j ∈ range (J + 1), (N : ℝ) / Real.sqrt ((u * 2 ^ j : ℕ) : ℝ)) ≤ 8 * P := by
    calc
      _ = (N : ℝ) * ∑ j ∈ range (J + 1), 1 / Real.sqrt ((u * 2 ^ j : ℕ) : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ ≤ (N : ℝ) * (4 / Real.sqrt u) :=
        mul_le_mul_of_nonneg_left (vaughan_dyadic_sqrt_sums930 u J).2 hN0.le
      _ = 4 * ((N : ℝ) / Real.sqrt u) := by ring
      _ ≤ _ := by linarith
  have hsum :
      (∑ j ∈ range (J + 1), (Real.sqrt N * Real.sqrt ((u * 2 ^ j : ℕ) : ℝ) +
        (N : ℝ) / Real.sqrt q + (N : ℝ) / Real.sqrt ((u * 2 ^ j : ℕ) : ℝ) +
        Real.sqrt (N * q))) ≤ 16 * L * S := by
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    have hqterm := mul_le_mul_of_nonneg_right hcount
      (show 0 ≤ (N : ℝ) / Real.sqrt q by positivity)
    have hNqterm := mul_le_mul_of_nonneg_right hcount (Real.sqrt_nonneg ((N : ℝ) * q))
    have hLP := mul_le_mul_of_nonneg_right hL hP
    dsimp [S, vaughanScale930]
    change _ ≤ 16 * L * ((N : ℝ) / Real.sqrt q + P + Real.sqrt ((N : ℝ) * q))
    nlinarith only [hsumRoot, hsumInv, hqterm, hNqterm, hLP,
      mul_nonneg hL0 (show 0 ≤ (N : ℝ) / Real.sqrt q by positivity),
      mul_nonneg hL0 (Real.sqrt_nonneg ((N : ℝ) * q))]
  change ‖vaughanWeightedSum930 N α (A * b)‖ ≤ (16 * c) * S * L ^ 2
  rw [vaughan_typeII_dyadic930 N u (J + 1) α A b hu hA hbSupp hcover]
  refine (norm_sum_le _ _).trans ?_
  have hpoint (j : ℕ) :
      ‖vaughanBilinearBlock930 N (u * 2 ^ j) α A b‖ ≤ c * L *
        (Real.sqrt N * Real.sqrt ((u * 2 ^ j : ℕ) : ℝ) + (N : ℝ) / Real.sqrt q +
          (N : ℝ) / Real.sqrt ((u * 2 ^ j : ℕ) : ℝ) + Real.sqrt (N * q)) :=
    vaughan_typeII_block930 hq hqN ha hα A b hb hB
      (hEnergy _ (Nat.mul_pos hu0 (by positivity)))
  refine (sum_le_sum (fun j _ => hpoint j)).trans ?_
  rw [← mul_sum]
  calc
    _ ≤ (c * L) * (16 * L * S) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring


/-- The finite totient diagonal behind the opening identity of Ramaré 2023 page 12.
Each least common multiple term becomes a sum over common divisors. -/
theorem vaughan_lcm_kernel_diagonal930 (z : ℕ) :
    vaughanLcmKernel930 z =
      ∑ r ∈ Ioc 0 z, (r.totient : ℝ) *
        (∑ d ∈ Ioc 0 z, if r ∣ d then (μ d : ℝ) / d else 0) ^ 2 := by
  classical
  let S := Ioc 0 z
  let a (d : ℕ) : ℝ := (μ d : ℝ) / d
  let b (r d : ℕ) : ℝ := if r ∣ d then a d else 0
  have hpair (d f : ℕ) (hd : d ∈ S) (hf : f ∈ S) :
      (μ d : ℝ) * (μ f : ℝ) / (d.lcm f : ℝ) =
        ∑ r ∈ S, (r.totient : ℝ) * (b r d * b r f) := by
    have hd0 := (mem_Ioc.mp hd).1
    have hf0 := (mem_Ioc.mp hf).1
    have hset : (d.gcd f).divisors = S.filter (fun r => r ∣ d ∧ r ∣ f) := by
      ext r
      simp only [Nat.mem_divisors, Nat.dvd_gcd_iff, mem_filter, S, mem_Ioc]
      exact ⟨fun ⟨⟨hrd, hrf⟩, _⟩ =>
          ⟨⟨Nat.pos_of_dvd_of_pos hrd hd0,
            (Nat.le_of_dvd hd0 hrd).trans (mem_Ioc.mp hd).2⟩, hrd, hrf⟩,
        fun ⟨_, hrd, hrf⟩ => ⟨⟨hrd, hrf⟩, (Nat.gcd_pos_of_pos_left f hd0).ne'⟩⟩
    have hg : (∑ r ∈ (d.gcd f).divisors, (r.totient : ℝ)) = (d.gcd f : ℝ) := by
      exact_mod_cast Nat.sum_totient (d.gcd f)
    have hcast : (d.gcd f : ℝ) * (d.lcm f : ℝ) = (d : ℝ) * f := by
      exact_mod_cast Nat.gcd_mul_lcm d f
    have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hfr : (f : ℝ) ≠ 0 := by exact_mod_cast hf0.ne'
    have hlr : (d.lcm f : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos hd0 hf0).ne'
    have he : (d.gcd f : ℝ) / ((d : ℝ) * f) = 1 / (d.lcm f : ℝ) := by
      field_simp
      exact hcast
    calc
      _ = (d.gcd f : ℝ) * (a d * a f) := by
        change (μ d : ℝ) * (μ f : ℝ) / (d.lcm f : ℝ) =
          (d.gcd f : ℝ) * ((μ d : ℝ) / d * ((μ f : ℝ) / f))
        rw [show (d.gcd f : ℝ) * ((μ d : ℝ) / d * ((μ f : ℝ) / f)) =
          ((μ d : ℝ) * (μ f : ℝ)) * ((d.gcd f : ℝ) / ((d : ℝ) * f)) by ring, he]
        ring
      _ = ∑ r ∈ (d.gcd f).divisors, (r.totient : ℝ) * (a d * a f) := by
        rw [← sum_mul, hg]
      _ = _ := by
        rw [hset, sum_filter]
        apply sum_congr rfl
        intro r _
        by_cases hrd : r ∣ d <;> by_cases hrf : r ∣ f <;> simp [b, hrd, hrf]
  unfold vaughanLcmKernel930
  change (∑ d ∈ S, ∑ f ∈ S, _) = ∑ r ∈ S, (r.totient : ℝ) * (∑ d ∈ S, b r d) ^ 2
  calc
    _ = ∑ d ∈ S, ∑ f ∈ S, ∑ r ∈ S, (r.totient : ℝ) * (b r d * b r f) :=
      sum_congr rfl fun d hd => sum_congr rfl fun f hf => hpair d f hd hf
    _ = ∑ d ∈ S, ∑ r ∈ S, ∑ f ∈ S, (r.totient : ℝ) * (b r d * b r f) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ r ∈ S, ∑ d ∈ S, ∑ f ∈ S, (r.totient : ℝ) * (b r d * b r f) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro r _
      rw [pow_two, sum_mul_sum]
      simp_rw [mul_sum]

/-- Ramaré 2023 page 1 Theorem 1.1, lower estimate.
Nonnegativity of the finite kernel follows from the square sum at arbitrarily large lengths. -/
theorem vaughan_lcm_kernel_nonneg930 (z : ℕ) : 0 ≤ vaughanLcmKernel930 z := by
  by_contra! h
  have hpos : 0 < -vaughanLcmKernel930 z := neg_pos.mpr h
  obtain ⟨X, hX⟩ := exists_nat_gt ((z : ℝ) ^ 2 / -vaughanLcmKernel930 z)
  have hmul := (div_lt_iff₀ hpos).mp hX
  have henergy := leaf_vaughan_sharp_energy930 z X
  have hnonneg : 0 ≤ ∑ n ∈ Ioc 0 X, vaughanSharpCut930 z n ^ 2 :=
    sum_nonneg fun n _ => sq_nonneg _
  linarith only [henergy, hnonneg, hmul]

/-- LEAF: Ramaré 2023 page 1 Theorem 1.1 and display 1.
The least common multiple form is at most seventeen twenty-fifths for every integer
cutoff at least two. This is the cited upper estimate for P0029 page 16. -/
theorem leaf_ramare_moebius_lcm_upper930 (z : ℕ) (hz : 2 ≤ z) :
    vaughanLcmKernel930 z ≤ 17 / 25 := by
  sorry

/-- Ramaré 2023 page 1 Theorem 1.1 at integer cutoffs.
CONDITIONAL on the cited upper estimate. -/
theorem leaf_ramare_moebius_lcm930 (z : ℕ) (hz : 2 ≤ z) :
    0 ≤ vaughanLcmKernel930 z ∧ vaughanLcmKernel930 z ≤ 17 / 25 :=
  ⟨vaughan_lcm_kernel_nonneg930 z, leaf_ramare_moebius_lcm_upper930 z hz⟩

/-- CONDITIONAL on Ramaré 2023 page 1, Theorem 1.1.
The least common multiple form is at most one for all integer cutoffs. -/
theorem vaughan_lcm_kernel_le_one930 (z : ℕ) : vaughanLcmKernel930 z ≤ 1 := by
  by_cases hz : 2 ≤ z
  · exact (leaf_ramare_moebius_lcm930 z hz).2.trans (by norm_num)
  have hz01 : z = 0 ∨ z = 1 := by omega
  rcases hz01 with rfl | rfl
  · simp [vaughanLcmKernel930]
  · have hI : Ioc (0 : ℕ) 1 = {1} := by
      ext d
      simp only [mem_Ioc, mem_singleton]
      omega
    norm_num [vaughanLcmKernel930, hI, moebius_apply_one]


/-- Graham 1978 page 84 display 4. Finite summation by parts gives the
averaged divisor sum as a weighted sum of consecutive sharp divisor sums. -/
theorem vaughan_average_eq_sharp_sum930 {U : ℝ} (hU : 0 < U) {z n : ℕ}
    (hz : 2 * U ≤ ((z + 1 : ℕ) : ℝ)) (hn : n ≠ 0) :
    (vaughanAverageMoebius930 U * ζ) n =
      ∑ j ∈ Ioc 0 z, (vaughanCutoffWeight930 U j - vaughanCutoffWeight930 U (j + 1)) *
        vaughanSharpCut930 j n := by
  let w := vaughanCutoffWeight930 U
  let a : ℕ → ℝ := fun d => if d ∣ n then (μ d : ℝ) else 0
  have ha0 : a 0 = 0 := by simp [a]
  have hwz : w (z + 1) = 0 := (vaughan_cutoff_weight_ranges930 hU (z + 1)).2.2 hz
  have hSharp (j : ℕ) : ∑ d ∈ range (j + 1), a d = vaughanSharpCut930 j n := by
    change (∑ d ∈ range (j + 1), if d ∣ n then (μ d : ℝ) else 0) = _
    rw [← sum_filter]
    have hset : (range (j + 1)).filter (fun d => d ∣ n) = n.divisors.filter (fun d => d ≤ j) := by
      ext d
      simp only [mem_filter, mem_range, Nat.mem_divisors]
      omega
    rw [hset]
    rfl
  have hWeighted : (vaughanAverageMoebius930 U * ζ) n =
      ∑ d ∈ Ioc 0 (z + 1), w d * a d := by
    rw [coe_mul_zeta_apply]
    have hset : (Ioc 0 (z + 1)).filter (fun d => d ∣ n) =
        n.divisors.filter (fun d => d ≤ z + 1) := by
      ext d
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      exact ⟨fun ⟨⟨_, hdz⟩, hdn⟩ => ⟨⟨hdn, hn⟩, hdz⟩,
        fun ⟨⟨hdn, _⟩, hdz⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn), hdz⟩, hdn⟩⟩
    have hfilt :
        (∑ d ∈ n.divisors, vaughanAverageMoebius930 U d) =
          ∑ d ∈ n.divisors.filter (fun d => d ≤ z + 1), vaughanAverageMoebius930 U d := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro d _hd hd'
      have h : z + 1 < d := by
        by_contra! he
        exact hd' (mem_filter.mpr ⟨_hd, he⟩)
      have hUd : 2 * U ≤ d := hz.trans (by exact_mod_cast h.le)
      change (μ d : ℝ) * w d = 0
      rw [show w d = 0 from (vaughan_cutoff_weight_ranges930 hU d).2.2 hUd, mul_zero]
    rw [hfilt, ← hset, sum_filter]
    exact sum_congr rfl fun d _ => by
      by_cases hd : d ∣ n <;> simp [hd, a, vaughanAverageMoebius930, w, mul_comm]
  rw [hWeighted]
  have hParts := sum_Ioc_by_parts w a (m := 0) (n := z + 1) (by omega)
  simp only [smul_eq_mul, Nat.add_sub_cancel, Nat.zero_add, hwz, zero_mul, range_one,
    sum_singleton, ha0, mul_zero, sub_zero, zero_sub, hSharp] at hParts
  rw [hParts, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Graham 1978 page 84 display 4. The cutoff increments are nonnegative and
have total mass at most one. -/
theorem vaughan_weight_mass930 {U : ℝ} (hU : 0 < U) (z : ℕ) :
    (∀ j ∈ Ioc 0 z, 0 ≤ vaughanCutoffWeight930 U j - vaughanCutoffWeight930 U (j + 1)) ∧
    ∑ j ∈ Ioc 0 z, (vaughanCutoffWeight930 U j - vaughanCutoffWeight930 U (j + 1)) ≤ 1 := by
  let w := vaughanCutoffWeight930 U
  have hsum (k : ℕ) : ∑ j ∈ Ioc 0 k, (w j - w (j + 1)) = w 1 - w (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_Ioc_succ_top (by omega), ih]
      ring
  refine ⟨fun j hj => (vaughan_cutoff_weight_step930 hU (mem_Ioc.mp hj).1).1, ?_⟩
  change (∑ j ∈ Ioc 0 z, (w j - w (j + 1))) ≤ 1
  rw [hsum]
  exact (sub_le_self _ (vaughan_cutoff_weight_ranges930 hU (z + 1)).1.1).trans
    (vaughan_cutoff_weight_ranges930 hU 1).1.2

/-- Graham 1978 page 84 display 4. Cauchy Schwarz bounds the square of the
averaged coefficient by the weighted average of the sharp squares. -/
theorem vaughan_average_energy_point930 {U : ℝ} (hU : 0 < U) {z n : ℕ}
    (hz : 2 * U ≤ ((z + 1 : ℕ) : ℝ)) (hn : n ≠ 0) :
    ((vaughanAverageMoebius930 U * ζ) n) ^ 2 ≤
      ∑ j ∈ Ioc 0 z, (vaughanCutoffWeight930 U j - vaughanCutoffWeight930 U (j + 1)) *
        vaughanSharpCut930 j n ^ 2 := by
  let δ : ℕ → ℝ := fun j => vaughanCutoffWeight930 U j - vaughanCutoffWeight930 U (j + 1)
  let t : ℕ → ℝ := fun j => vaughanSharpCut930 j n
  obtain ⟨hδ, hMass⟩ := vaughan_weight_mass930 hU z
  have hCS := sum_mul_sq_le_sq_mul_sq (Ioc 0 z) (fun j => Real.sqrt (δ j))
    (fun j => Real.sqrt (δ j) * t j)
  have hleft :
      (∑ j ∈ Ioc 0 z, Real.sqrt (δ j) * (Real.sqrt (δ j) * t j)) =
        (vaughanAverageMoebius930 U * ζ) n := by
    rw [vaughan_average_eq_sharp_sum930 hU hz hn]
    apply sum_congr rfl
    intro j hj
    rw [← mul_assoc, Real.mul_self_sqrt (hδ j hj)]
  have hright :
      (∑ j ∈ Ioc 0 z, (Real.sqrt (δ j) * t j) ^ 2) =
        ∑ j ∈ Ioc 0 z, δ j * t j ^ 2 := by
    apply sum_congr rfl
    intro j hj
    rw [mul_pow, Real.sq_sqrt (hδ j hj)]
  rw [hleft, hright, sum_congr rfl (fun j hj => Real.sq_sqrt (hδ j hj))] at hCS
  refine hCS.trans ?_
  change (∑ j ∈ Ioc 0 z, δ j) * (∑ j ∈ Ioc 0 z, δ j * t j ^ 2) ≤ _
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hMass
    (sum_nonneg fun j hj => mul_nonneg (hδ j hj) (sq_nonneg _))

/-- P0029 page 16, display 4. Sharp energy and finite averaging give the linear
energy estimate when the lower cutoff is at most the square root of the block endpoint. -/
theorem vaughan_averaged_energy_small930
    (hSharp : ∀ z X : ℕ, (∑ n ∈ Ioc 0 X, vaughanSharpCut930 z n ^ 2) ≤ (X : ℝ) + (z : ℝ) ^ 2)
    {U M : ℕ} (hU : 1 ≤ U) (hM : 1 ≤ M) (hUM : U ^ 2 ≤ M + M) :
    (∑ m ∈ Ioc M (M + M), vaughanRemainder930 U m ^ 2) ≤ 10 * M := by
  let z := 2 * U
  let δ : ℕ → ℝ := fun j => vaughanCutoffWeight930 U j - vaughanCutoffWeight930 U (j + 1)
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hz : 2 * (U : ℝ) ≤ ((z + 1 : ℕ) : ℝ) := by dsimp [z]; push_cast; linarith
  obtain ⟨hδ, hMass⟩ := vaughan_weight_mass930 hU0 z
  have hpoint (m : ℕ) (hm : m ∈ Ioc M (M + M)) :
      vaughanRemainder930 U m ^ 2 ≤ ∑ j ∈ Ioc 0 z, δ j * vaughanSharpCut930 j m ^ 2 := by
    have hm1 := (mem_Ioc.mp hm).1
    have hmNe1 : m ≠ 1 := by omega
    have hmNe0 : m ≠ 0 := by omega
    have hrem : vaughanRemainder930 U m = -(vaughanAverageMoebius930 U * ζ) m := by
      simp only [vaughanRemainder930, sub_eq_add_neg, ArithmeticFunction.add_apply,
        ArithmeticFunction.neg_apply, one_apply_ne hmNe1, zero_add]
    rw [hrem, neg_sq]
    exact vaughan_average_energy_point930 hU0 hz hmNe0
  have hSharpLocal (j : ℕ) (hj : j ∈ Ioc 0 z) :
      (∑ m ∈ Ioc M (M + M), vaughanSharpCut930 j m ^ 2) ≤ 10 * M := by
    have hsubset := Ioc_subset_Ioc (Nat.zero_le M) (le_refl (M + M))
    have hjR : (j : ℝ) ≤ 2 * U := by exact_mod_cast (mem_Ioc.mp hj).2
    have hUSq : (U : ℝ) ^ 2 ≤ (M + M : ℕ) := by exact_mod_cast hUM
    have hjSq := pow_le_pow_left₀ (Nat.cast_nonneg j) hjR 2
    calc
      _ ≤ ∑ m ∈ Ioc 0 (M + M), vaughanSharpCut930 j m ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsubset (fun m _ _ => sq_nonneg _)
      _ ≤ ((M + M : ℕ) : ℝ) + (j : ℝ) ^ 2 := hSharp j (M + M)
      _ ≤ _ := by push_cast at *; nlinarith only [hUSq, hjSq]
  calc
    _ ≤ ∑ m ∈ Ioc M (M + M), ∑ j ∈ Ioc 0 z, δ j * vaughanSharpCut930 j m ^ 2 :=
      sum_le_sum hpoint
    _ = ∑ j ∈ Ioc 0 z, δ j * ∑ m ∈ Ioc M (M + M), vaughanSharpCut930 j m ^ 2 := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ j ∈ Ioc 0 z, δ j * (10 * M) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hSharpLocal j hj) (hδ j hj)
    _ ≤ _ := by
      rw [← sum_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hMass
        (by positivity : 0 ≤ 10 * (M : ℝ))


/-- The averaged divisor coefficient depends only on the product of distinct prime
divisors. Auxiliary to Graham 1978 page 84 display 4. -/
theorem vaughan_average_radical930 (U : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (vaughanAverageMoebius930 U * ζ) n =
      (vaughanAverageMoebius930 U * ζ) (∏ p ∈ n.primeFactors, p) := by
  let r := ∏ p ∈ n.primeFactors, p
  have hr : r ∣ n := Nat.prod_primeFactors_dvd n
  have hr0 : r ≠ 0 := by
    intro hrz
    rw [hrz, zero_dvd_iff] at hr
    exact hn hr
  simp only [coe_mul_zeta_apply]
  change (∑ d ∈ n.divisors, vaughanAverageMoebius930 U d) =
    ∑ d ∈ r.divisors, vaughanAverageMoebius930 U d
  symm
  refine sum_subset (Nat.divisors_subset_of_dvd hn hr) ?_
  intro d hd hd'
  have hdn := Nat.dvd_of_mem_divisors hd
  have hNotSquarefree : ¬Squarefree d := by
    intro h
    have hDiv : d ∣ r := by
      rw [← Nat.prod_primeFactors_of_squarefree h, Nat.prod_primeFactors_dvd_iff hr0]
      dsimp [r]
      rw [Nat.primeFactors_prod_primeFactors]
      exact Nat.primeFactors_mono hdn hn
    exact hd' (Nat.mem_divisors.mpr ⟨hDiv, hr0⟩)
  simp [vaughanAverageMoebius930, moebius_eq_zero_of_not_squarefree hNotSquarefree]

/-- For a squarefree argument above one, complementary divisors reflect the
averaged coefficient at half the argument divided by the cutoff.
Auxiliary to Graham 1978 page 84 display 4. -/
theorem vaughan_average_reflect_squarefree930 {U : ℝ} (hU : 0 < U)
    {n : ℕ} (hn : Squarefree n) (hn1 : n ≠ 1) :
    (vaughanAverageMoebius930 U * ζ) n =
      -(μ n : ℝ) * (vaughanAverageMoebius930 ((n : ℝ) / (2 * U)) * ζ) n := by
  let V := (n : ℝ) / (2 * U)
  let w := vaughanCutoffWeight930 U
  let v := vaughanCutoffWeight930 V
  let D (T : ℝ) := (vaughanAverageMoebius930 T * ζ) n
  change D U = -(μ n : ℝ) * D V
  have hD (T : ℝ) : D T = ∑ d ∈ n.divisors, (μ d : ℝ) * vaughanCutoffWeight930 T d := by
    simp only [D, coe_mul_zeta_apply]
    rfl
  have hPoint (p : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal) :
      (μ p.1 : ℝ) * w p.1 + (μ n : ℝ) * ((μ p.2 : ℝ) * v p.2) = (μ p.1 : ℝ) := by
    have hpEq := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hp1 := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp
    have hp2 := Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp
    have hpSq : Squarefree (p.1 * p.2) := hpEq.symm ▸ hn
    obtain ⟨hcop, _, hsq⟩ := Nat.squarefree_mul_iff.mp hpSq
    have hμ : (μ n : ℝ) = (μ p.1 : ℝ) * (μ p.2 : ℝ) := by
      exact_mod_cast (hpEq ▸ isMultiplicative_moebius.map_mul_of_coprime hcop)
    have hμSq : (μ p.2 : ℝ) * (μ p.2 : ℝ) = 1 := by
      rw [← pow_two]
      exact_mod_cast moebius_sq_eq_one_of_squarefree hsq
    have hWeights : w p.1 + v p.2 = 1 := by
      simpa only [w, v, V, hpEq] using
        vaughan_cutoff_weight_reflect930 hU (Nat.pos_of_ne_zero hp1) (Nat.pos_of_ne_zero hp2)
    calc
      _ = (μ p.1 : ℝ) * (w p.1 + v p.2) := by
        rw [hμ]
        calc
          _ = (μ p.1 : ℝ) * w p.1 + (μ p.1 : ℝ) * ((μ p.2 : ℝ) * (μ p.2 : ℝ)) * v p.2 := by ring
          _ = _ := by rw [hμSq]; ring
      _ = _ := by rw [hWeights, mul_one]
  have hZero : D U + (μ n : ℝ) * D V = 0 := by
    rw [hD U, hD V]
    change (∑ d ∈ n.divisors, (μ d : ℝ) * w d) +
      (μ n : ℝ) * (∑ d ∈ n.divisors, (μ d : ℝ) * v d) = 0
    rw [← Nat.sum_divisorsAntidiagonal (fun d _ => (μ d : ℝ) * w d),
      ← Nat.sum_divisorsAntidiagonal' (fun _ d => (μ d : ℝ) * v d),
      mul_sum, ← sum_add_distrib, sum_congr rfl hPoint,
      Nat.sum_divisorsAntidiagonal (fun d _ => (μ d : ℝ))]
    have h := congrArg (fun f : ArithmeticFunction ℝ => f n) (coe_moebius_mul_coe_zeta (R := ℝ))
    simpa only [coe_mul_zeta_apply, intCoe_apply, one_apply_ne hn1] using h
  linarith


/-- The logarithmic increments on the enlarged cutoff window have mass at most four.
Auxiliary to the averaged weights in Graham 1978 page 84 display 4. -/
theorem vaughan_log_window_mass930 {v : ℝ} (hv : 0 < v) :
    let lo := max 1 ⌊v / 2⌋₊
    let hi := ⌊2 * v⌋₊
    (∑ j ∈ Icc lo hi, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) / Real.log 2) ≤ 4 := by
  let lo := max 1 ⌊v / 2⌋₊
  let hi := ⌊2 * v⌋₊
  change (∑ j ∈ Icc lo hi, (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) / Real.log 2) ≤ 4
  have hlo : 1 ≤ lo := le_max_left _ _
  have hloR : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
  have hLo0 : (0 : ℝ) < lo := by linarith
  have hhi0 : (0 : ℝ) < (hi + 1 : ℕ) := by positivity
  have hLoHi : lo ≤ hi + 1 := max_le (by omega)
    ((Nat.floor_mono (by linarith : v / 2 ≤ 2 * v)).trans (Nat.le_succ hi))
  have hI : Icc lo hi = Ico lo (hi + 1) := by
    ext j
    simp only [mem_Icc, mem_Ico]
    omega
  have hlogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hvBound := Nat.lt_floor_add_one (v / 2)
  have hFloor : (⌊v / 2⌋₊ : ℝ) ≤ lo := by exact_mod_cast le_max_right 1 ⌊v / 2⌋₊
  have hHi : (hi : ℝ) ≤ 2 * v := Nat.floor_le (by positivity)
  have hRatio : ((hi + 1 : ℕ) : ℝ) / lo ≤ 16 := by
    rw [div_le_iff₀ hLo0]
    push_cast
    linarith
  rw [← sum_div, hI, sum_Ico_sub (fun j : ℕ => Real.log (j : ℝ)) hLoHi,
    ← Real.log_div hhi0.ne' hLo0.ne', div_le_iff₀ hlogTwo]
  calc
    _ ≤ Real.log 16 := Real.log_le_log (by positivity) hRatio
    _ = _ := by rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num

/-- A varying lower cutoff in a single factor-two window has linear averaged energy
when the largest sharp cutoff has square at most the summation length.
Auxiliary to Graham 1978 page 84 display 4. -/
theorem vaughan_average_variable_window930
    (hSharp : ∀ z X : ℕ, (∑ n ∈ Ioc 0 X, vaughanSharpCut930 z n ^ 2) ≤ (X : ℝ) + (z : ℝ) ^ 2)
    {Y : ℕ} {v : ℝ} (hv : 0 < v) (hY : (2 * v) ^ 2 ≤ Y)
    (s : Finset ℕ) (hs : s ⊆ Ioc 0 Y) (T : ℕ → ℝ)
    (hT : ∀ n ∈ s, v / 2 < T n ∧ T n ≤ v) :
    (∑ n ∈ s, ((vaughanAverageMoebius930 (T n) * ζ) n) ^ 2) ≤ 8 * Y := by
  let lo := max 1 ⌊v / 2⌋₊
  let hi := ⌊2 * v⌋₊
  let β : ℕ → ℝ := fun j => (Real.log ((j + 1 : ℕ) : ℝ) - Real.log (j : ℝ)) / Real.log 2
  have hβ (j : ℕ) : 0 ≤ β j :=
    div_nonneg (sub_nonneg.mpr (LeanLab.PNTPort.BV.log_nat_mono j)) (Real.log_nonneg (by norm_num))
  have hHi : (hi : ℝ) ≤ 2 * v := Nat.floor_le (by positivity)
  have hFloor : (⌊v / 2⌋₊ : ℝ) ≤ v / 2 := Nat.floor_le (by positivity)
  have hHiUp : 2 * v < ((hi + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one (2 * v)
  have hlo : 1 ≤ lo := le_max_left _ _
  have hsub : Icc lo hi ⊆ Ioc 0 hi := fun j hj => mem_Ioc.mpr
    ⟨lt_of_lt_of_le (by omega : 0 < lo) (mem_Icc.mp hj).1, (mem_Icc.mp hj).2⟩
  have hPoint (n : ℕ) (hn : n ∈ s) :
      ((vaughanAverageMoebius930 (T n) * ζ) n) ^ 2 ≤
        ∑ j ∈ Icc lo hi, β j * vaughanSharpCut930 j n ^ 2 := by
    obtain ⟨hLow, hHigh⟩ := hT n hn
    have hT0 : 0 < T n := by linarith
    let δ : ℕ → ℝ := fun j => vaughanCutoffWeight930 (T n) j -
      vaughanCutoffWeight930 (T n) (j + 1)
    have hδzero (j : ℕ) (hj : j ∈ Ioc 0 hi) (hj' : j ∉ Icc lo hi) : δ j = 0 := by
      have hj0 := (mem_Ioc.mp hj).1
      have hjhi := (mem_Ioc.mp hj).2
      have hjlo : j + 1 ≤ ⌊v / 2⌋₊ := by
        simp only [mem_Icc, not_and] at hj'
        have hnlo : j < lo := lt_of_not_ge fun h => hj' h hjhi
        dsimp [lo] at hnlo
        omega
      have hj1 : ((j + 1 : ℕ) : ℝ) ≤ T n := (Nat.cast_le.mpr hjlo).trans (hFloor.trans hLow.le)
      have hj0' : (j : ℝ) ≤ T n := (Nat.cast_le.mpr (Nat.le_succ j)).trans hj1
      simp only [δ, (vaughan_cutoff_weight_ranges930 hT0 j).2.1 hj0 hj0',
        (vaughan_cutoff_weight_ranges930 hT0 (j + 1)).2.1 (Nat.succ_pos j) hj1, sub_self]
    have hEq : (∑ j ∈ Icc lo hi, δ j * vaughanSharpCut930 j n ^ 2) =
        ∑ j ∈ Ioc 0 hi, δ j * vaughanSharpCut930 j n ^ 2 := by
      apply sum_subset hsub
      intro j hj hj'
      simp [hδzero j hj hj']
    refine (vaughan_average_energy_point930 hT0 (by linarith) (mem_Ioc.mp (hs hn)).1.ne').trans ?_
    rw [← hEq]
    apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right
      (vaughan_cutoff_weight_step930 hT0 (mem_Ioc.mp (hsub hj)).1).2 (sq_nonneg _)
  have hSharpLocal (j : ℕ) (hj : j ∈ Icc lo hi) :
      ∑ n ∈ s, vaughanSharpCut930 j n ^ 2 ≤ 2 * Y := by
    have hjR : (j : ℝ) ≤ 2 * v := (Nat.cast_le.mpr (mem_Icc.mp hj).2).trans hHi
    have hjSq := pow_le_pow_left₀ (Nat.cast_nonneg j) hjR 2
    calc
      _ ≤ ∑ n ∈ Ioc 0 Y, vaughanSharpCut930 j n ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)
      _ ≤ (Y : ℝ) + (j : ℝ) ^ 2 := hSharp j Y
      _ ≤ _ := by linarith
  calc
    _ ≤ ∑ n ∈ s, ∑ j ∈ Icc lo hi, β j * vaughanSharpCut930 j n ^ 2 := sum_le_sum hPoint
    _ = ∑ j ∈ Icc lo hi, β j * ∑ n ∈ s, vaughanSharpCut930 j n ^ 2 := by
      rw [sum_comm]
      simp only [mul_sum]
    _ ≤ ∑ j ∈ Icc lo hi, β j * (2 * Y) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hSharpLocal j hj) (hβ j)
    _ ≤ _ := by
      rw [← sum_mul]
      calc
        _ ≤ 4 * (2 * (Y : ℝ)) :=
          mul_le_mul_of_nonneg_right (vaughan_log_window_mass930 hv) (by positivity)
        _ = _ := by ring


/-- The product of the distinct prime divisors used to reflect the averaged cutoff.
Auxiliary to Graham 1978 page 84 display 4. -/
def vaughanRadical930 (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The radical used in the averaged cutoff is squarefree.
Auxiliary to Graham 1978 page 84 display 4. -/
theorem vaughan_radical_squarefree930 (n : ℕ) : Squarefree (vaughanRadical930 n) := by
  unfold vaughanRadical930
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hne
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  · exact fun p hp => (Nat.prime_of_mem_primeFactors hp).squarefree

/-- The product of all full prime powers with exponent at least two in the argument.
Auxiliary to the reflected averaged energy for P0029 page 16 display 4.8. -/
def vaughanSquarefullPart930 (n : ℕ) : ℕ :=
  let s := n / vaughanRadical930 n
  s * vaughanRadical930 s

/-- The canonical squarefull component leaves a coprime squarefree cofactor.
Its radical squared divides the component. Auxiliary to P0029 page 16 display 4.8. -/
theorem vaughan_squarefull_decomposition930 {n : ℕ} (hn : n ≠ 0) :
    let h := vaughanSquarefullPart930 n
    let k := n / h
    h ≠ 0 ∧ h * k = n ∧ h.Coprime k ∧ Squarefree k ∧
      vaughanRadical930 h ^ 2 ≤ h ∧ ∀ p ∈ h.primeFactors, p ^ 2 ∣ h := by
  let r := vaughanRadical930 n
  let s := n / r
  let a := vaughanRadical930 s
  let h := vaughanSquarefullPart930 n
  let k := r / a
  have hrSq : Squarefree r := vaughan_radical_squarefree930 n
  have haSq : Squarefree a := vaughan_radical_squarefree930 s
  have hsd : r ∣ n := Nat.prod_primeFactors_dvd n
  have hsr : s * r = n := Nat.div_mul_cancel hsd
  have hs0 : s ≠ 0 := by
    intro hz
    exact hn (by simpa [hz] using hsr.symm)
  have hsn : s ∣ n := ⟨r, hsr.symm⟩
  have haDvd : a ∣ s := Nat.prod_primeFactors_dvd s
  have haR : a ∣ r := by
    change (∏ p ∈ s.primeFactors, p) ∣ r
    rw [Nat.prod_primeFactors_dvd_iff hrSq.ne_zero]
    simpa only [r, vaughanRadical930, Nat.primeFactors_prod_primeFactors] using Nat.primeFactors_mono hsn hn
  have hkr : a * k = r := Nat.mul_div_cancel' haR
  have hh : h = s * a := rfl
  have hh0 : h ≠ 0 := by rw [hh]; exact Nat.mul_ne_zero hs0 haSq.ne_zero
  have hhk : h * k = n := by rw [hh, mul_assoc, hkr, hsr]
  have hkEq : n / h = k := by
    rw [← hhk]
    exact Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hh0)
  have hradK : a.Coprime k ∧ Squarefree a ∧ Squarefree k := Nat.squarefree_mul_iff.mp
    (hkr.symm ▸ hrSq)
  have hPs : a.primeFactors = s.primeFactors := Nat.primeFactors_prod_primeFactors s
  have hPh : h.primeFactors = s.primeFactors := by
    rw [hh, Nat.primeFactors_mul hs0 haSq.ne_zero, hPs, union_self]
  have hcop : h.Coprime k := by
    apply Nat.coprime_of_dvd
    intro p hp hph hpk
    have hpF : p ∈ h.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hph, hh0⟩
    rw [hPh, ← hPs] at hpF
    have hpA := Nat.dvd_of_mem_primeFactors hpF
    exact hp.not_dvd_one (by simpa only [hradK.1.gcd_eq_one] using Nat.dvd_gcd hpA hpk)
  have hRad : vaughanRadical930 h = a := by simp only [vaughanRadical930, hPh, a]
  have haLe : a ≤ s := Nat.le_of_dvd (Nat.pos_of_ne_zero hs0) haDvd
  change h ≠ 0 ∧ h * (n / h) = n ∧ h.Coprime (n / h) ∧ Squarefree (n / h) ∧
    vaughanRadical930 h ^ 2 ≤ h ∧ ∀ p ∈ h.primeFactors, p ^ 2 ∣ h
  rw [hkEq, hRad]
  refine ⟨hh0, hhk, hcop, hradK.2.2, ?_, ?_⟩
  · rw [pow_two, hh]
    exact Nat.mul_le_mul_right a haLe
  · intro p hp
    have hpS : p ∈ s.primeFactors := hPh ▸ hp
    have hpA : p ∈ a.primeFactors := hPs.symm ▸ hpS
    rw [pow_two, hh]
    exact Nat.mul_dvd_mul (Nat.dvd_of_mem_primeFactors hpS) (Nat.dvd_of_mem_primeFactors hpA)

/-- The averaged coefficient on a coprime product splits over the divisors
of the first factor with the cutoff divided by each divisor.
Auxiliary to Graham 1978 page 84 display 4. -/
theorem vaughan_average_coprime_product930 (T : ℝ) {h k : ℕ} (hcop : h.Coprime k) :
    (vaughanAverageMoebius930 T * ζ) (h * k) =
      ∑ d ∈ h.divisors, (μ d : ℝ) * (vaughanAverageMoebius930 (T / d) * ζ) k := by
  simp only [coe_mul_zeta_apply]
  rw [hcop.divisors_mul, sum_map]
  change (∑ p ∈ (h.divisors ×ˢ k.divisors).attach, vaughanAverageMoebius930 T (p.1.1 * p.1.2)) = _
  rw [sum_attach (f := fun p : ℕ × ℕ => vaughanAverageMoebius930 T (p.1 * p.2)), sum_product]
  apply sum_congr rfl
  intro d hd
  rw [mul_sum]
  apply sum_congr rfl
  intro e he
  have hde := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors he)
  have hμ : (μ (d * e) : ℝ) = (μ d : ℝ) * (μ e : ℝ) := by
    exact_mod_cast isMultiplicative_moebius.map_mul_of_coprime hde
  have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have heR : (0 : ℝ) < e := by exact_mod_cast Nat.pos_of_mem_divisors he
  have hArg : 2 * T / ((d * e : ℕ) : ℝ) = 2 * (T / (d : ℝ)) / (e : ℝ) := by
    push_cast
    field_simp
  change (μ (d * e) : ℝ) * vaughanCutoffWeight930 T (d * e) =
    (μ d : ℝ) * ((μ e : ℝ) * vaughanCutoffWeight930 (T / d) e)
  rw [hμ, vaughanCutoffWeight930, vaughanCutoffWeight930, hArg, mul_assoc]


/-- The local Euler factor coefficient for the weighted sum over squarefull components.
Auxiliary to the reflected energy for P0029 page 16 display 4.8. -/
noncomputable def vaughanSquarefullFactor930 (p j : ℕ) : ℝ :=
  if j = 0 then 1 else if j = 1 then 0 else 4 / (p : ℝ) ^ j

/-- The local finite sum for the squarefull weight is bounded by its infinite
geometric series. Auxiliary to P0029 page 16 display 4.8. -/
theorem vaughan_squarefull_factor_sum930 {p : ℕ} (hp : 2 ≤ p) (K : ℕ) :
    (∑ j ∈ range K, vaughanSquarefullFactor930 p j) ≤ 1 + 4 / ((p : ℝ) * (p - 1)) := by
  let r := 1 / (p : ℝ)
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_iff₀ hp0).mpr (by linarith)
  have hterm (j : ℕ) : vaughanSquarefullFactor930 p (j + 1 + 1) =
      (4 / (p : ℝ) ^ 2) * r ^ j := by
    have h0 : j + 1 + 1 ≠ 0 := by omega
    have h1 : j + 1 + 1 ≠ 1 := by omega
    simp only [vaughanSquarefullFactor930, h0, h1, ite_false, r, div_pow, one_pow]
    rw [show j + 1 + 1 = 2 + j by omega, pow_add]
    ring
  have hzero : vaughanSquarefullFactor930 p 0 = 1 := by simp [vaughanSquarefullFactor930]
  have hone : vaughanSquarefullFactor930 p 1 = 0 := by simp [vaughanSquarefullFactor930]
  have hgeom : ∑ j ∈ range K, r ^ j ≤ (1 - r)⁻¹ := by
    simpa only [← range_eq_Ico, pow_zero, one_div] using
      (geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hr0.le hr1)
  calc
    _ ≤ ∑ j ∈ range (K + 1 + 1), vaughanSquarefullFactor930 p j := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro j _ _
      unfold vaughanSquarefullFactor930
      split_ifs <;> positivity
    _ = 1 + (4 / (p : ℝ) ^ 2) * ∑ j ∈ range K, r ^ j := by
      rw [sum_range_succ', sum_range_succ']
      simp only [hterm, Nat.zero_add, hzero, hone, add_zero, ← mul_sum]
      ring
    _ ≤ 1 + (4 / (p : ℝ) ^ 2) * (1 - r)⁻¹ :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ = _ := by
      dsimp [r]
      have hden : 1 - 1 / (p : ℝ) ≠ 0 := (sub_pos.mpr hr1).ne'
      field_simp

/-- The squarefull contribution of the squared divisor count of the radical
has a uniform finite upper bound. Auxiliary to P0029 page 16 display 4.8. -/
theorem vaughan_squarefull_weight_sum930 (X : ℕ) :
    (∑ h ∈ (Icc 1 X).filter (fun h => ∀ p ∈ h.primeFactors, p ^ 2 ∣ h),
      ((vaughanRadical930 h).divisors.card : ℝ) ^ 2 / h) ≤ Real.exp 4 := by
  let s := (Icc 1 X).filter (fun h => ∀ p ∈ h.primeFactors, p ^ 2 ∣ h)
  let P := Icc 2 X
  let enc : ℕ → (P → ℕ) := fun h p => h.factorization p
  have hpos (h : ℕ) (hh : h ∈ s) : 0 < h := (mem_Icc.mp (mem_filter.mp hh).1).1
  have hPrimes (h : ℕ) (hh : h ∈ s) : h.primeFactors ⊆ P := by
    intro p hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
      (Nat.le_of_dvd (hpos h hh) (Nat.dvd_of_mem_primeFactors hp)).trans
        (mem_Icc.mp (mem_filter.mp hh).1).2⟩
  have hZero (h p : ℕ) (hh : h ∈ s) (hp : p ∉ P) : h.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    rw [Nat.support_factorization]
    exact fun hm => hp (hPrimes h hh hm)
  have hInj : Set.InjOn enc (s : Set ℕ) := by
    intro h₁ hh₁ h₂ hh₂ he
    have hfac : h₁.factorization = h₂.factorization := by
      ext p
      by_cases hp : p ∈ P
      · exact congrFun he ⟨p, hp⟩
      · rw [hZero h₁ p hh₁ hp, hZero h₂ p hh₂ hp]
    have he' := congrArg (fun f : ℕ →₀ ℕ => f.prod (fun p e => p ^ e)) hfac
    rwa [Nat.prod_factorization_pow_eq_self (hpos h₁ hh₁).ne',
      Nat.prod_factorization_pow_eq_self (hpos h₂ hh₂).ne'] at he'
  have hEncoded : s.image enc ⊆ Fintype.piFinset (fun _ : P => range (X + 1)) := by
    intro f hf
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hf
    apply Fintype.mem_piFinset.mpr
    intro p
    have hp := (mem_Icc.mp p.property).1
    have hp0 : 0 < (p : ℕ) := by omega
    have hb : h.factorization p ≤ h :=
      (Nat.le_mul_of_pos_left _ hp0).trans Nat.mul_factorization_le
    exact mem_range.mpr (Nat.lt_succ_of_le (hb.trans (mem_Icc.mp (mem_filter.mp hh).1).2))
  have hterm (h : ℕ) (hh : h ∈ s) :
      ((vaughanRadical930 h).divisors.card : ℝ) ^ 2 / h =
        ∏ p : P, vaughanSquarefullFactor930 p (enc h p) := by
    let r := vaughanRadical930 h
    have hrSq := vaughan_radical_squarefree930 h
    have hrF : r.primeFactors = h.primeFactors := Nat.primeFactors_prod_primeFactors h
    have hCard : r.divisors.card = 2 ^ h.primeFactors.card := by
      rw [Nat.card_divisors hrSq.ne_zero, ← hrF, ← prod_const]
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_eq_one_of_squarefree hrSq (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp)]
    have hnum : (r.divisors.card : ℝ) ^ 2 = ∏ p ∈ h.primeFactors, (4 : ℝ) := by
      rw [hCard, Nat.cast_pow, Nat.cast_ofNat, prod_const, ← pow_mul, mul_comm, pow_mul]
      norm_num
    have hden : (h : ℝ) = ∏ p ∈ h.primeFactors, (p : ℝ) ^ h.factorization p := by
      exact_mod_cast Nat.prod_primeFactors_pow_factorization (hpos h hh).ne'
    have hfac (p : ℕ) (hp : p ∈ h.primeFactors) : 2 ≤ h.factorization p := by
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hDiv := (mem_filter.mp hh).2 p hp
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hpp.ne_zero) (hpos h hh).ne').mpr hDiv p
      simpa only [hpp.factorization_pow, Finsupp.single_eq_same] using hle
    rw [Finset.prod_coe_sort P (fun p => vaughanSquarefullFactor930 p (h.factorization p))]
    rw [← prod_subset (hPrimes h hh)]
    · rw [hnum, hden, ← prod_div_distrib]
      apply prod_congr rfl
      intro p hp
      have hf := hfac p hp
      simp [vaughanSquarefullFactor930, show h.factorization p ≠ 0 by omega,
        show h.factorization p ≠ 1 by omega]
    · intro p _hp hp'
      have hZero' : h.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [vaughanSquarefullFactor930, hZero']
  have hEuler :
      (∏ p ∈ P, (1 + 4 / ((p : ℝ) * (p - 1)))) ≤ Real.exp 4 := by
    let a : ℕ → ℝ := fun p => 1 / ((p - 1 : ℕ) : ℝ)
    have hSum : ∑ p ∈ P, 4 / ((p : ℝ) * (p - 1)) ≤ 4 := by
      by_cases hX : 1 ≤ X
      · have hP : P = Ico 2 (X + 1) := by
          ext p
          simp only [P, mem_Icc, mem_Ico]
          omega
        rw [hP]
        have hterm' (p : ℕ) (hp : p ∈ Ico 2 (X + 1)) :
            4 / ((p : ℝ) * (p - 1)) = -4 * (a (p + 1) - a p) := by
          have hp2 := (mem_Ico.mp hp).1
          have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          simp only [a, Nat.add_sub_cancel, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
          field_simp
          ring
        rw [sum_congr rfl hterm', ← mul_sum, sum_Ico_sub a (by omega)]
        have h2 : a 2 = 1 := by norm_num [a]
        have hX0 : 0 ≤ a (X + 1) := by dsimp [a]; positivity
        rw [h2]
        linarith
      · have hP : P = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro p hp
          have := mem_Icc.mp hp
          omega
        simp [hP]
    calc
      _ ≤ ∏ p ∈ P, Real.exp (4 / ((p : ℝ) * (p - 1))) := by
        apply prod_le_prod₀
        · intro p hp
          have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp hp).1
          have hp1 : 0 ≤ (p : ℝ) - 1 := by linarith
          positivity
        · intro p _
          simpa only [add_comm] using Real.add_one_le_exp (4 / ((p : ℝ) * (p - 1)))
      _ = Real.exp (∑ p ∈ P, 4 / ((p : ℝ) * (p - 1))) := (Real.exp_sum _ _).symm
      _ ≤ _ := Real.exp_le_exp.mpr hSum
  change (∑ h ∈ s, ((vaughanRadical930 h).divisors.card : ℝ) ^ 2 / h) ≤ _
  calc
    _ = ∑ e ∈ s.image enc, ∏ p : P, vaughanSquarefullFactor930 p (e p) := by
      rw [sum_congr rfl hterm, sum_image hInj]
    _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : P => range (X + 1)),
        ∏ p : P, vaughanSquarefullFactor930 p (e p) := by
      apply sum_le_sum_of_subset_of_nonneg hEncoded
      intro e _ _
      apply prod_nonneg
      intro p _
      unfold vaughanSquarefullFactor930
      split_ifs <;> positivity
    _ = ∏ p : P, ∑ j ∈ range (X + 1), vaughanSquarefullFactor930 p j :=
      Finset.sum_prod_piFinset _ _
    _ ≤ ∏ p : P, (1 + 4 / ((p : ℝ) * (p - 1))) := by
      apply prod_le_prod₀
      · intro p _
        apply sum_nonneg
        intro j _
        unfold vaughanSquarefullFactor930
        split_ifs <;> positivity
      · exact fun p _ => vaughan_squarefull_factor_sum930 (mem_Icc.mp p.property).1 (X + 1)
    _ ≤ _ := (Finset.prod_coe_sort P (fun p => 1 + 4 / ((p : ℝ) * (p - 1)))).trans_le hEuler


/-- The reflected square on one squarefull times squarefree argument is bounded
by the divisor count of the radical of the squarefull component times a sum of
reflected squares. Auxiliary to P0029 page 16 display 4.8. -/
theorem vaughan_reflected_point930 {U : ℝ} (hU : 0 < U) {h k : ℕ}
    (hh : 0 < h) (hk : Squarefree k) (hcop : h.Coprime k) (hn1 : h * k ≠ 1) :
    let a := vaughanRadical930 h
    let V := ((a * k : ℕ) : ℝ) / (2 * U)
    vaughanRemainder930 U (h * k) ^ 2 ≤ (a.divisors.card : ℝ) *
      ∑ d ∈ a.divisors, ((vaughanAverageMoebius930 (V / d) * ζ) k) ^ 2 := by
  let a := vaughanRadical930 h
  let V := ((a * k : ℕ) : ℝ) / (2 * U)
  let D (T : ℝ) (j : ℕ) := (vaughanAverageMoebius930 T * ζ) j
  change vaughanRemainder930 U (h * k) ^ 2 ≤ (a.divisors.card : ℝ) *
    ∑ d ∈ a.divisors, (D (V / d) k) ^ 2
  have hn0 : h * k ≠ 0 := Nat.mul_ne_zero hh.ne' hk.ne_zero
  have hRad : vaughanRadical930 (h * k) = a * k := by
    have hDis : Disjoint h.primeFactors k.primeFactors := by
      apply disjoint_left.mpr
      intro p hp hpk
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one (by
        simpa only [hcop.gcd_eq_one] using
          Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hpk))
    rw [vaughanRadical930, Nat.primeFactors_mul hh.ne' hk.ne_zero,
      prod_union hDis, Nat.prod_primeFactors_of_squarefree hk]
    rfl
  have hr : Squarefree (a * k) := hRad ▸ vaughan_radical_squarefree930 (h * k)
  have hr1 : a * k ≠ 1 := by
    intro hak1
    have hp := Nat.primeFactors_prod_primeFactors (h * k)
    change (vaughanRadical930 (h * k)).primeFactors = (h * k).primeFactors at hp
    rw [hRad, hak1, Nat.primeFactors_one] at hp
    exact (Nat.primeFactors_eq_empty.mp hp.symm).elim hn0 hn1
  have hA : a.Coprime k := Nat.coprime_of_squarefree_mul hr
  have hReflect : D U (h * k) = -(μ (a * k) : ℝ) * D V (a * k) := by
    have hEq := vaughan_average_radical930 U hn0
    change D U (h * k) = D U (vaughanRadical930 (h * k)) at hEq
    rw [hRad] at hEq
    exact hEq.trans (vaughan_average_reflect_squarefree930 hU hr hr1)
  have hRem : vaughanRemainder930 U (h * k) = -D U (h * k) := by
    simp only [vaughanRemainder930, sub_eq_add_neg, ArithmeticFunction.add_apply,
      ArithmeticFunction.neg_apply, one_apply_ne hn1, zero_add, D]
  have hμ : (μ (a * k) : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hr
  rw [hRem, hReflect, neg_sq, mul_pow, neg_sq, hμ, one_mul]
  change (D V (a * k)) ^ 2 ≤ _
  rw [show D V (a * k) = ∑ d ∈ a.divisors, (μ d : ℝ) * D (V / d) k
    from vaughan_average_coprime_product930 V hA]
  refine (sum_mul_sq_le_sq_mul_sq a.divisors (fun d => (μ d : ℝ)) (fun d => D (V / d) k)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ _ ∈ a.divisors, (1 : ℝ) := by
      apply sum_le_sum
      intro d _
      rw [← sq_abs]
      have hhμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)
      simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) hhμ 2
    _ = _ := by simp

/-- At a fixed squarefull component, the reflected cutoffs run through one
logarithmic window per divisor. Auxiliary to P0029 page 16 display 4.8. -/
theorem vaughan_reflected_group930
    (hSharp : ∀ z X : ℕ, (∑ n ∈ Ioc 0 X, vaughanSharpCut930 z n ^ 2) ≤ (X : ℝ) + (z : ℝ) ^ 2)
    {U M h : ℕ} (hU : 1 ≤ U) (hM : 1 ≤ M) (hUM : M + M < U ^ 2)
    (hh : 0 < h) (hhX : h ≤ M + M) (haSq : vaughanRadical930 h ^ 2 ≤ h)
    (s : Finset ℕ) (hs : ∀ k ∈ s, h.Coprime k ∧ Squarefree k ∧ h * k ∈ Ioc M (M + M)) :
    (∑ k ∈ s, vaughanRemainder930 U (h * k) ^ 2) ≤
      8 * ((M + M : ℕ) : ℝ) * ((vaughanRadical930 h).divisors.card : ℝ) ^ 2 / h := by
  let X := M + M
  let Y := X / h
  let a := vaughanRadical930 h
  let D (T : ℝ) (k : ℕ) := (vaughanAverageMoebius930 T * ζ) k
  let T (d k : ℕ) : ℝ := (((a * k : ℕ) : ℝ) / (2 * U)) / d
  let c : ℝ := a.divisors.card
  have hU0 : (0 : ℝ) < U := by exact_mod_cast hU
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  have ha0 : (0 : ℝ) < a := by
    exact_mod_cast (Nat.pos_of_ne_zero (vaughan_radical_squarefree930 h).ne_zero)
  have hY0 : 0 < Y := Nat.div_pos hhX hh
  have hY0R : (0 : ℝ) < Y := by exact_mod_cast hY0
  have hYX : (Y : ℝ) * h ≤ X := by exact_mod_cast Nat.div_mul_le_self X h
  have hYr : (Y : ℝ) ≤ (X : ℝ) / h := Nat.cast_div_le
  have haSqR : (a : ℝ) ^ 2 ≤ h := by exact_mod_cast haSq
  have hUMR : (X : ℝ) < (U : ℝ) ^ 2 := by exact_mod_cast hUM
  have hIndex (k : ℕ) (hk : k ∈ s) : vaughanRemainder930 U (h * k) ^ 2 ≤
      c * ∑ d ∈ a.divisors, (D (T d k) k) ^ 2 := by
    obtain ⟨hcop, hkSq, hkMem⟩ := hs k hk
    have hgt := (mem_Ioc.mp hkMem).1
    exact vaughan_reflected_point930 hU0 hh hkSq hcop (by omega)
  have hLower (k : ℕ) (hk : k ∈ s) : (Y : ℝ) / 2 < k := by
    have hkM := (mem_Ioc.mp (hs k hk).2.2).1
    have hCast : (M : ℝ) < (h : ℝ) * k := by exact_mod_cast hkM
    apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    apply (mul_lt_mul_iff_of_pos_right hh0).mp
    dsimp [X] at hYX
    push_cast at hYX
    nlinarith only [hCast, hYX]
  have hSub : s ⊆ Ioc 0 Y := by
    intro k hk
    obtain ⟨_, hkSq, hkMem⟩ := hs k hk
    refine mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hkSq.ne_zero, ?_⟩
    apply (Nat.le_div_iff_mul_le hh).mpr
    simpa only [Nat.mul_comm] using (mem_Ioc.mp hkMem).2
  have hPerDivisor (d : ℕ) (hd : d ∈ a.divisors) :
      ∑ k ∈ s, (D (T d k) k) ^ 2 ≤ 8 * Y := by
    let b : ℝ := a / (2 * (U : ℝ) * d)
    let v := b * Y
    have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hb : 0 < b := by dsimp [b]; positivity
    have hv : 0 < v := mul_pos hb hY0R
    have hTEq (k : ℕ) : T d k = b * k := by
      dsimp [T, b]
      push_cast
      field_simp
    have hv_bound : (2 * v) ^ 2 ≤ Y := by
      have hle : 2 * v ≤ (a : ℝ) * Y / U := by
        have he : 2 * v = ((a : ℝ) * Y / U) / d := by
          dsimp [v, b]
          field_simp
        rw [he]
        exact div_le_self (by positivity) hd1
      refine (pow_le_pow_left₀ (by positivity) hle 2).trans ?_
      rw [div_pow, mul_pow, div_le_iff₀ (by positivity : 0 < (U : ℝ) ^ 2)]
      calc
        _ ≤ (h : ℝ) * (Y : ℝ) ^ 2 := mul_le_mul_of_nonneg_right haSqR (sq_nonneg _)
        _ = ((Y : ℝ) * h) * Y := by ring
        _ ≤ (X : ℝ) * Y := mul_le_mul_of_nonneg_right hYX hY0R.le
        _ ≤ (U : ℝ) ^ 2 * Y := mul_le_mul_of_nonneg_right hUMR.le hY0R.le
        _ = (Y : ℝ) * (U : ℝ) ^ 2 := by ring
    refine vaughan_average_variable_window930 hSharp hv hv_bound s hSub (T d) ?_
    intro k hk
    rw [hTEq]
    refine ⟨?_, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp (hSub hk)).2) hb.le⟩
    change b * (Y : ℝ) / 2 < b * k
    rw [mul_div_assoc]
    exact mul_lt_mul_of_pos_left (hLower k hk) hb
  calc
    _ ≤ ∑ k ∈ s, c * ∑ d ∈ a.divisors, (D (T d k) k) ^ 2 := sum_le_sum hIndex
    _ = c * ∑ d ∈ a.divisors, ∑ k ∈ s, (D (T d k) k) ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ c * ∑ _ ∈ a.divisors, (8 * (Y : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hPerDivisor) (Nat.cast_nonneg _)
    _ = 8 * c ^ 2 * Y := by simp only [sum_const, nsmul_eq_mul, c]; ring
    _ ≤ 8 * c ^ 2 * ((X : ℝ) / h) := mul_le_mul_of_nonneg_left hYr (by positivity)
    _ = _ := by ring


/-- The reflected cutoff energy in the large-cutoff regime follows by summing
over squarefull components. Auxiliary to P0029 page 16 display 4.8. -/
theorem vaughan_averaged_energy_large930
    (hSharp : ∀ z X : ℕ, (∑ n ∈ Ioc 0 X, vaughanSharpCut930 z n ^ 2) ≤ (X : ℝ) + (z : ℝ) ^ 2)
    {U M : ℕ} (hU : 1 ≤ U) (hM : 1 ≤ M) (hUM : M + M < U ^ 2) :
    (∑ m ∈ Ioc M (M + M), vaughanRemainder930 U m ^ 2) ≤ 16 * Real.exp 4 * M := by
  let X := M + M
  let t := (Icc 1 X).filter (fun h => ∀ p ∈ h.primeFactors, p ^ 2 ∣ h)
  let H := vaughanSquarefullPart930
  let w (h : ℕ) : ℝ := ((vaughanRadical930 h).divisors.card : ℝ) ^ 2 / h
  have hMaps (m : ℕ) (hm : m ∈ Ioc M (M + M)) : H m ∈ t := by
    have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hm).1
    have hD := vaughan_squarefull_decomposition930 hm0.ne'
    dsimp only at hD
    have hHDiv : H m ∣ m := ⟨m / H m, hD.2.1.symm⟩
    have hHX : H m ≤ X := (Nat.le_of_dvd hm0 hHDiv).trans (mem_Ioc.mp hm).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hD.1, hHX⟩, hD.2.2.2.2.2⟩
  have hFiber (h : ℕ) (hh : h ∈ t) :
      (∑ m ∈ (Ioc M (M + M)).filter (fun m => H m = h), vaughanRemainder930 U m ^ 2) ≤
        8 * (X : ℝ) * w h := by
    let F := (Ioc M (M + M)).filter (fun m => H m = h)
    let K := F.image (fun m => m / h)
    change (∑ m ∈ F, vaughanRemainder930 U m ^ 2) ≤ 8 * (X : ℝ) * w h
    have hhMem := mem_Icc.mp (mem_filter.mp hh).1
    have hh0 : 0 < h := hhMem.1
    have hData (m : ℕ) (hm : m ∈ F) :
        h * (m / h) = m ∧ h.Coprime (m / h) ∧ Squarefree (m / h) ∧
          vaughanRadical930 h ^ 2 ≤ h := by
      obtain ⟨hmMem, hmEq⟩ := mem_filter.mp hm
      have hm0 : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hmMem).1
      have hD := vaughan_squarefull_decomposition930 hm0.ne'
      dsimp only at hD
      change vaughanSquarefullPart930 m = h at hmEq
      rw [hmEq] at hD
      exact ⟨hD.2.1, hD.2.2.1, hD.2.2.2.1, hD.2.2.2.2.1⟩
    by_cases hF : F.Nonempty
    · obtain ⟨m₀, hm₀⟩ := hF
      have hs (k : ℕ) (hk : k ∈ K) : h.Coprime k ∧ Squarefree k ∧ h * k ∈ Ioc M (M + M) := by
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
        have hD := hData m hm
        refine ⟨hD.2.1, hD.2.2.1, ?_⟩
        rw [hD.1]
        exact (mem_filter.mp hm).1
      have hinj : Set.InjOn (fun m : ℕ => m / h) (F : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ he
        calc
          _ = h * (m₁ / h) := (hData m₁ hm₁).1.symm
          _ = h * (m₂ / h) := congrArg (h * ·) he
          _ = _ := (hData m₂ hm₂).1
      have hre : (∑ m ∈ F, vaughanRemainder930 U m ^ 2) =
          ∑ k ∈ K, vaughanRemainder930 U (h * k) ^ 2 := by
        rw [sum_image hinj]
        exact sum_congr rfl fun m hm => by rw [(hData m hm).1]
      rw [hre]
      calc
        _ ≤ 8 * ((M + M : ℕ) : ℝ) * ((vaughanRadical930 h).divisors.card : ℝ) ^ 2 / h :=
          vaughan_reflected_group930 hSharp hU hM hUM hh0 hhMem.2 (hData m₀ hm₀).2.2.2 K hs
        _ = _ := by dsimp [X, w]; ring
    · rw [not_nonempty_iff_eq_empty.mp hF, sum_empty]
      dsimp [w]
      positivity
  have hGrouped :
      (∑ m ∈ Ioc M (M + M), vaughanRemainder930 U m ^ 2) =
        ∑ h ∈ t, ∑ m ∈ (Ioc M (M + M)).filter (fun m => H m = h), vaughanRemainder930 U m ^ 2 :=
    (sum_fiberwise_of_maps_to hMaps (fun m => vaughanRemainder930 U m ^ 2)).symm
  rw [hGrouped]
  calc
    _ ≤ ∑ h ∈ t, 8 * (X : ℝ) * w h := sum_le_sum hFiber
    _ = 8 * (X : ℝ) * ∑ h ∈ t, w h := (mul_sum _ _ _).symm
    _ ≤ 8 * (X : ℝ) * Real.exp 4 :=
      mul_le_mul_of_nonneg_left (vaughan_squarefull_weight_sum930 X) (by positivity)
    _ = _ := by dsimp [X]; push_cast; ring

/-- LEAF: P0029 page 16, display 4.8. The reflected average of the Möbius cutoff
has a uniform linear second moment on every dyadic block.
The sharp-cutoff energy estimate is the supplied input for this step. -/
theorem leaf_vaughan_averaged_energy930
    (hSharp : ∀ z X : ℕ, (∑ n ∈ Ioc 0 X, vaughanSharpCut930 z n ^ 2) ≤ (X : ℝ) + (z : ℝ) ^ 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ U M : ℕ, 1 ≤ U → 1 ≤ M →
      (∑ m ∈ Ioc M (M + M), vaughanRemainder930 U m ^ 2) ≤ B * M := by
  refine ⟨10 + 16 * Real.exp 4, by positivity, ?_⟩
  intro U M hU hM
  rcases le_or_gt (U ^ 2) (M + M) with hUM | hUM
  · exact (vaughan_averaged_energy_small930 hSharp hU hM hUM).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos 4] : 10 ≤ 10 + 16 * Real.exp 4) (Nat.cast_nonneg M))
  · exact (vaughan_averaged_energy_large930 hSharp hU hM hUM).trans
      (mul_le_mul_of_nonneg_right (by linarith : 16 * Real.exp 4 ≤ 10 + 16 * Real.exp 4)
        (Nat.cast_nonneg M))

/-- CONDITIONAL on the sharp Möbius divisor energy bound.
This is the exact power two estimate at the scale of P0029 page 16 display 4.8. -/
theorem vaughan_log_squared_of_sharp_energy930
    (hSharp : ∀ z X : ℕ, (∑ n ∈ Ioc 0 X, vaughanSharpCut930 z n ^ 2) ≤ (X : ℝ) + (z : ℝ) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N q : ℕ), 2 ≤ N → 1 ≤ q → q ≤ N → ∀ (a : ℤ), Int.gcd a q = 1 →
      ∀ α : ℝ, |α - a / q| < 1 / (q : ℝ) ^ 2 →
        ‖Ssum N α‖ ≤ C * (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)) *
          Real.log N ^ 2 := by
  obtain ⟨B, hB, hEnergy⟩ := leaf_vaughan_averaged_energy930 hSharp
  let C := 150 + 16 * Real.sqrt (54 * B)
  refine ⟨9 * C, by dsimp [C]; positivity, ?_⟩
  intro N q hN hq hqN a ha α hα
  let u := vaughanCutoff930 N
  let f := vaughanAverageMoebius930 u
  let g : ArithmeticFunction ℝ := ⟨fun k => if k ≤ u then vonMangoldt k else 0, by simp⟩
  let b := vonMangoldt - g
  let A := vaughanRemainder930 u
  let S := vaughanScale930 N q
  obtain ⟨hu, _, _, _⟩ := vaughanCutoff_bounds930 hN
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hg (n : ℕ) : 0 ≤ g n ∧ g n ≤ vonMangoldt n := by
    change 0 ≤ (if n ≤ u then vonMangoldt n else 0) ∧
      (if n ≤ u then vonMangoldt n else 0) ≤ vonMangoldt n
    by_cases hn : n ≤ u <;> simp [hn, vonMangoldt_nonneg]
  have hgSupp (n : ℕ) (hn : u < n) : g n = 0 := by
    change (if n ≤ u then vonMangoldt n else 0) = 0
    exact ite_eq_right (not_le_of_gt hn)
  have hgb : ∀ n : ℕ, b n = vonMangoldt n - g n := by
    intro n
    simp only [b, sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply]
  have hb (n : ℕ) : 0 ≤ b n ∧ b n ≤ vonMangoldt n := by
    rw [hgb]
    exact ⟨sub_nonneg.mpr (hg n).2, sub_le_self _ (hg n).1⟩
  have hbSupp (n : ℕ) (hn : n ≤ u) : b n = 0 := by
    rw [hgb]
    change vonMangoldt n - (if n ≤ u then vonMangoldt n else 0) = 0
    simp [hn]
  have hASupp (m : ℕ) (hm : m ≤ u) : A m = 0 :=
    vaughanRemainder_eq_zero930 huR (by exact_mod_cast hm)
  have hgShort : ‖vaughanWeightedSum930 N α g‖ ≤ 6 * u := by
    change ‖T1 N u α‖ ≤ _
    have h4 := log4_bounds.2
    exact (norm_T1_le N u α).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg u))
  have hI := leaf_vaughan_typeI930 hN hq hqN ha hα g hg hgSupp hgShort
  have hII := leaf_vaughan_typeII930 hN hq hqN ha hα A b hASupp hbSupp hb hB
    (hEnergy u · hu ·)
  have hDecomp : Ssum N α =
      vaughanWeightedSum930 N α (g + f * log - f * g * ζ) +
      vaughanWeightedSum930 N α (A * b) := leaf_vaughan_weighted_decomposition930 N α f g
  have hLog : 1 + Real.log (N : ℝ) ≤ 3 * Real.log N := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ N by exact_mod_cast hN)
    linarith [Real.log_two_gt_d9]
  change ‖Ssum N α‖ ≤ (9 * C) * S * Real.log N ^ 2
  rw [hDecomp]
  calc
    _ ≤ ‖vaughanWeightedSum930 N α (g + f * log - f * g * ζ)‖ +
        ‖vaughanWeightedSum930 N α (A * b)‖ := norm_add_le _ _
    _ ≤ 150 * S * (1 + Real.log N) ^ 2 +
        (16 * Real.sqrt (54 * B)) * S * (1 + Real.log N) ^ 2 := add_le_add hI hII
    _ = C * S * (1 + Real.log N) ^ 2 := by dsimp [C]; ring
    _ ≤ C * S * (3 * Real.log N) ^ 2 := by
      have hL : 0 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_natCast_nonneg N]
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL hLog 2)
      dsimp [C, S, vaughanScale930]
      positivity
    _ = _ := by ring

/-- CONDITIONAL on Ramaré 2023 page 1 Theorem 1.1.
Exact assembly of the leaf associated with P0029 page 16 display 4.8 at logarithm power two. -/
theorem leaf_vaughan_log2_feed1124_from_split930 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N q : ℕ), 2 ≤ N → 1 ≤ q → q ≤ N → ∀ (a : ℤ), Int.gcd a q = 1 →
      ∀ α : ℝ, |α - a / q| < 1 / (q : ℝ) ^ 2 →
        ‖Ssum N α‖ ≤ C * (N / Real.sqrt q + (N : ℝ) ^ (4 / 5 : ℝ) + Real.sqrt (N * q)) *
          Real.log N ^ 2 := by
  apply vaughan_log_squared_of_sharp_energy930
  intro z X
  refine (leaf_vaughan_sharp_energy930 z X).trans (add_le_add ?_ (le_refl _))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (vaughan_lcm_kernel_le_one930 z)
    (Nat.cast_nonneg X)

end LeanLab.BhowmikGrimmelt2026

#print axioms LeanLab.BhowmikGrimmelt2026.leaf_vaughan_average_support930
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_vaughan_weighted_decomposition930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughanRemainder_eq_zero930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_log_four_not_two930
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_vaughan_sharp_energy930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughanCutoff_bounds930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_weighted_convolution_bound930
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_vaughan_typeI930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_typeII_block_square930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_typeII_block930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_typeII_dyadic930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_dyadic_sqrt_sums930
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_vaughan_typeII930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_lcm_kernel_diagonal930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_lcm_kernel_nonneg930
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_ramare_moebius_lcm_upper930
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_ramare_moebius_lcm930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_lcm_kernel_le_one930
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_vaughan_averaged_energy930
#print axioms LeanLab.BhowmikGrimmelt2026.leaf_vaughan_log2_feed1124_from_split930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_cutoff_weight_ranges930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_cutoff_weight_step930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_cutoff_weight_reflect930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_average_eq_sharp_sum930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_weight_mass930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_average_energy_point930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_averaged_energy_small930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_average_radical930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_average_reflect_squarefree930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_log_window_mass930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_average_variable_window930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_radical_squarefree930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_squarefull_decomposition930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_average_coprime_product930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_squarefull_factor_sum930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_squarefull_weight_sum930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_reflected_point930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_reflected_group930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_averaged_energy_large930
#print axioms LeanLab.BhowmikGrimmelt2026.vaughan_log_squared_of_sharp_energy930
