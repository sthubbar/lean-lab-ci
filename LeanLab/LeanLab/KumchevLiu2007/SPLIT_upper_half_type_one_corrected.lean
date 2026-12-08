/-
P0088 page 10 Lemma 3.1 with the range y at least x to the one half times log x to the B,
burst-20261208 S2-01. The printed range x to the one half at most y is too weak, see
notes/burst-20261208/KumchevLiu2007-S2-01.md.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.QuadraticEnergy674
import LeanLab.KumchevLiu2007.LiuZhanDivisorMoments762
import LeanLab.KumchevLiu2007.SPLIT_type_one_offdiagonal

namespace LeanLab.KumchevLiu2007.BlockSplit628

open MeasureTheory
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- The coefficient of the Type I sum has norm at most the divisor count. -/
theorem type_one_coeff_norm_le (w : ℕ → ℂ) (hw : ∀ d, ‖w d‖ ≤ 1) (M : ℝ) (α : ℝ) (m : ℕ) :
    ‖(∑ d ∈ m.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), w d) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ≤ (m.divisors.card : ℝ) := by
  have hnorm : ‖fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ = 1 := by
    rw [fourier_apply]
    exact Circle.norm_coe _
  rw [norm_mul, hnorm, mul_one]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ d ∈ m.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), ‖w d‖
      ≤ ∑ d ∈ m.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), (1 : ℝ) :=
        Finset.sum_le_sum (fun d _ => hw d)
    _ = ((m.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M)).card : ℝ) := by simp
    _ ≤ (m.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

/-- The diagonal of the exact overlap expansion of the Type I mean square.
Each kernel value is at most y and the coefficient has norm at most the divisor count,
so the divisor moment of Liu and Zhan 1997 page 381 display 10 with c equal to two applies. -/
theorem type_one_diagonal_le (x y : ℝ) (w : ℕ → ℂ) (hw : ∀ d, ‖w d‖ ≤ 1)
    (M : ℝ) (α : ℝ) (c : ℕ → ℂ)
    (hc : ∀ n : ℕ, c n =
      (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), w d) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) (hy : 0 ≤ y) :
    ∑ m ∈ Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1),
        max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((m : ℝ) ^ 2)) -
          max x (max ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) - y)) *
          (c m * (starRingEnd ℂ) (c m)).re ≤
      y * ((⌊Real.sqrt (3 * x)⌋₊ : ℝ) * (1 + Real.log (⌊Real.sqrt (3 * x)⌋₊ : ℝ)) ^ 3) := by
  set N := ⌊Real.sqrt (3 * x)⌋₊ with hN
  have hmom := liu_zhan_divisor_moment762 2 N
  have h23 : (2 ^ 2 - 1 : ℕ) = 3 := by norm_num
  rw [h23] at hmom
  have hterm (m : ℕ) :
      max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((m : ℝ) ^ 2)) -
          max x (max ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) - y)) *
          (c m * (starRingEnd ℂ) (c m)).re ≤ y * ((m.divisors.card : ℝ) ^ 2) := by
    have hK0 : 0 ≤ max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((m : ℝ) ^ 2)) -
          max x (max ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) - y)) := le_max_left _ _
    have hK1 : max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((m : ℝ) ^ 2)) -
          max x (max ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) - y)) ≤ y := by
      rw [max_le_iff]
      refine ⟨hy, ?_⟩
      have h1 : min (2 * x) (min ((m : ℝ) ^ 2) ((m : ℝ) ^ 2)) ≤ (m : ℝ) ^ 2 :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : (m : ℝ) ^ 2 - y ≤ max x (max ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) - y) :=
        (by simp : (m : ℝ) ^ 2 - y ≤ max ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) - y).trans (le_max_right _ _)
      linarith
    have hre : (c m * (starRingEnd ℂ) (c m)).re = ‖c m‖ ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hcn : ‖c m‖ ≤ (m.divisors.card : ℝ) := by
      rw [hc m]; exact type_one_coeff_norm_le w hw M α m
    rw [hre]
    have hsq : ‖c m‖ ^ 2 ≤ (m.divisors.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hcn 2
    exact mul_le_mul hK1 hsq (by positivity) hy
  refine (Finset.sum_le_sum (fun m _ => hterm m)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hy
  have hsub : (∑ m ∈ Finset.range (N + 1), ((m.divisors.card : ℝ) ^ 2)) =
      ∑ m ∈ Finset.Icc 1 N, ((m.divisors.card : ℝ) ^ 2) := by
    symm
    apply Finset.sum_subset
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]; omega
    · intro m hm hm'
      have : m = 0 := by
        rw [Finset.mem_range] at hm
        rw [Finset.mem_Icc] at hm'
        omega
      subst this
      simp
  rw [hsub]
  exact hmom

/-- P0088 page 10 Lemma 3.1 with the range y at least x to the one half times log x to the B.
The printed range x to the one half at most y is refuted by upper_half_type_one_refuted.
The diagonal pairs of the exact overlap expansion are proved from the divisor moment, and the
pairs m not equal n are the single LEAF type_one_offdiagonal. CONDITIONAL ON type_one_offdiagonal.
The extra hypothesis holds in the use in upper_half_lemma34_unit, where V is greater than one. -/
theorem upper_half_type_one_corrected (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x * Real.log x ^ B ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ w : ℕ → ℂ, (∀ d, ‖w d‖ ≤ 1) →
        ∀ M : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
            (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
            (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M),
              w d) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨B1, hB1, hoff⟩ := type_one_offdiagonal A hA
  refine ⟨max B1 (A + 3), lt_max_of_lt_left hB1, fun B hB => ?_⟩
  have hBA : A + 3 ≤ B := (le_max_right _ _).trans hB
  obtain ⟨C1, x1, hC1, hx1, hoffB⟩ := hoff B ((le_max_left _ _).trans hB)
  refine ⟨16 + C1, max x1 4, by positivity, hx1.trans (le_max_left _ _), ?_⟩
  intro x y hx hy hyx α q a hcop hqLo hqHi hα w hw M hM1 hMup
  have hx1' : x1 ≤ x := (le_max_left _ _).trans hx
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hx3 : 3 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    have : Real.exp 1 ≤ x := by
      have := Real.exp_one_lt_d9
      linarith
    exact (Real.le_log_iff_exp_le hxpos).mpr this
  have hL : 0 < Real.log x := by linarith
  have hP1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 (by linarith [hB1.le, (le_max_right B1 (A+3)).trans hB, hA])
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hyL : Real.sqrt x ≤ y := by nlinarith
  -- exact expansion
  set S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1) with hS
  set c : ℕ → ℂ := fun n =>
    (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), w d) *
      fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) with hcdef
  have hc : ∀ n : ℕ, c n =
      (∑ d ∈ n.divisors.filter (fun d : ℕ => M ≤ (d : ℝ) ∧ (d : ℝ) < 2 * M), w d) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := fun n => rfl
  have hI := Task674.short_sum_energy_eq_pairs S c y x (2 * x) (by linarith)
  set P := Real.log x ^ B with hPdef
  set Q := Real.log x ^ A with hQdef
  have hQ0 : 0 < Q := Real.rpow_pos_of_pos hL _
  have hP0 : 0 < P := by linarith
  have hPQT : Q * Real.log x ^ 3 ≤ P := by
    have h1 : Real.log x ^ (A + 3) ≤ Real.log x ^ B := Real.rpow_le_rpow_of_exponent_le hL1 hBA
    have h2 : Real.log x ^ (A + 3) = Q * Real.log x ^ 3 := by
      rw [Real.rpow_add hL, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    linarith
  have hy0 : 0 ≤ y := by linarith
  have hsqx : Real.sqrt x ≤ y / P := by rw [le_div_iff₀ hP0]; exact hy
  -- the diagonal bound
  set N := ⌊Real.sqrt (3 * x)⌋₊ with hN
  have hN1 : (N : ℝ) ≤ Real.sqrt (3 * x) := Nat.floor_le (Real.sqrt_nonneg _)
  have h3x : Real.sqrt (3 * x) ≤ 2 * Real.sqrt x := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hxpos.le]
  have h2sx : 2 * Real.sqrt x ≤ x := by
    have h2 : (2 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt hxpos.le]
  have hNx : (N : ℝ) ≤ x := by linarith
  have hNy : (N : ℝ) ≤ 2 * (y / P) := by linarith
  have hlogN : Real.log (N : ℝ) ≤ Real.log x := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0]; simp; exact hL.le
    · exact Real.log_le_log (by exact_mod_cast hpos) hNx
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  have hcube : (1 + Real.log (N : ℝ)) ^ 3 ≤ 8 * Real.log x ^ 3 := by
    calc (1 + Real.log (N : ℝ)) ^ 3 ≤ (2 * Real.log x) ^ 3 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 3
      _ = 8 * Real.log x ^ 3 := by ring
  have hdiag := type_one_diagonal_le x y w hw M α c hc hy0
  have hdiagfin : y * ((N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) ≤ 16 * y ^ 2 / Q := by
    have h1 : y * ((N : ℝ) * (1 + Real.log (N : ℝ)) ^ 3) ≤
        y * (2 * (y / P) * (8 * Real.log x ^ 3)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hNy hcube (by positivity) (by positivity)) hy0
    have h2 : y * (2 * (y / P) * (8 * Real.log x ^ 3)) = 16 * y ^ 2 * Real.log x ^ 3 / P := by
      field_simp; ring
    have h3 : 16 * y ^ 2 * Real.log x ^ 3 / P ≤ 16 * y ^ 2 / Q := by
      rw [div_le_div_iff₀ hP0 hQ0]
      have := mul_le_mul_of_nonneg_left hPQT (by positivity : (0 : ℝ) ≤ 16 * y ^ 2)
      nlinarith
    linarith
  -- the off diagonal bound
  have hoffbd := hoffB x y hx1' hyL hyx α q a hcop hqLo hqHi hα w hw M hM1 hMup c hc
  -- split the exact expansion
  have hsplit : (∑ m ∈ S, ∑ n ∈ S,
      max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
        max x (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - y)) *
        (c m * (starRingEnd ℂ) (c n)).re) =
      (∑ m ∈ S,
        max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((m : ℝ) ^ 2)) -
          max x (max ((m : ℝ) ^ 2) ((m : ℝ) ^ 2) - y)) *
          (c m * (starRingEnd ℂ) (c m)).re) +
      ∑ m ∈ S, ∑ n ∈ S.erase m,
        max 0 (min (2 * x) (min ((m : ℝ) ^ 2) ((n : ℝ) ^ 2)) -
          max x (max ((m : ℝ) ^ 2) ((n : ℝ) ^ 2) - y)) *
          (c m * (starRingEnd ℂ) (c n)).re := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    exact (Finset.add_sum_erase S _ hm).symm
  have hint : (∫ t in x..2 * x,
      ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y), c n‖ ^ 2) ≤
      (C1 + 16) * y ^ 2 / Q := by
    rw [hI, hsplit]
    have h1 := (le_abs_self _).trans hoffbd
    have h2 : (16 + C1) * y ^ 2 / Q = 16 * y ^ 2 / Q + C1 * y ^ 2 / Q := by ring
    have h3 : (C1 + 16) * y ^ 2 / Q = 16 * y ^ 2 / Q + C1 * y ^ 2 / Q := by ring
    rw [h3]
    linarith
  rw [show (16 + C1) = C1 + 16 by ring]
  exact hint

#print axioms type_one_diagonal_le
#print axioms upper_half_type_one_corrected

end LeanLab.KumchevLiu2007.BlockSplit628
