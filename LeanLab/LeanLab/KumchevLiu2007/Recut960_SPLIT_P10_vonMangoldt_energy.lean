import LeanLab.KumchevLiu2007.P15ZeroCount947
import LeanLab.KumchevLiu2007.SPLIT_leaf_montgomery_high_density

/-!
Kumchev and Liu, arXiv 0801.0130, pages 5 and 15. The fixed window square
energy route uses Liu and Zhan, Archiv der Mathematik 69, 1997, pages 388
and 389, Lemma 5.1. Here the total count pays for the whole height whenever
it fits the density budget. Otherwise it pays for the shorter initial
height and leaves only the remaining ordinates to the density estimate.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.P10.Recut960

open scoped Classical

/-- LEAF: EASY. Davenport, Multiplicative Number Theory, second edition,
chapter 16, pages 101 and 102, displays 1 and 3. Apply the total zero count
at the lesser of T and the cutoff. The cutoff uses the density power and
reserves one logarithm factor for the count at that height. -/
theorem leaf_total_count_through_density_cutoff :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ≤ 1 →
        let U := (q : ℝ) * T
        let R := U ^ ((12 / 5) * (1 - σ))
        let cutoff := 2 * (max 1 (Real.log U)) ^ (21 : ℕ) * R
        (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => |ρ.im| ≤ cutoff),
          (mult χ ρ : ℝ)) ≤ D * (Real.log U ^ (22 : ℝ) * R) := by
  obtain ⟨C, hC, hcount⟩ := Task556a.p15_L_zero_count
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 * C * (Real.log 2)⁻¹ ^ (21 : ℕ), by positivity, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  let U := (q : ℝ) * T
  let L := Real.log U
  let R := U ^ ((12 / 5) * (1 - σ))
  let cutoff := 2 * (max 1 L) ^ (21 : ℕ) * R
  let H := min T cutoff
  let W := (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => |ρ.im| ≤ cutoff)
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hU : 2 ≤ U := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hU
  have hL0 : 0 ≤ L := hlog2.le.trans hL
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) (by linarith)
  have hCut : 2 ≤ cutoff := by
    have hp : 1 ≤ (max 1 L) ^ (21 : ℕ) := one_le_pow₀ (le_max_left _ _)
    calc
      (2 : ℝ) = 2 * 1 * 1 := by norm_num
      _ ≤ cutoff := mul_le_mul (mul_le_mul_of_nonneg_left hp (by norm_num)) hR
        (by norm_num) (by positivity)
  have hH : 2 ≤ H := le_min hT hCut
  have hlogH : Real.log ((q : ℝ) * H) ≤ L :=
    Real.log_le_log (mul_pos (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg q))
  have hmax : max 1 L ≤ (Real.log 2)⁻¹ * L := by
    refine max_le ?_ ?_
    · rw [inv_mul_eq_div]
      exact (one_le_div hlog2).2 hL
    · have hlog2le : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
      exact le_mul_of_one_le_left hL0 ((one_le_inv₀ hlog2).2 hlog2le)
  have hmax0 : 0 ≤ max 1 L := zero_le_one.trans (le_max_left _ _)
  have hheight : H ≤ 2 * ((Real.log 2)⁻¹ * L) ^ (21 : ℕ) * R := by
    refine (min_le_right _ _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmax0 hmax 21) (by norm_num))
      (zero_le_one.trans hR)
  have hzeros (ρ : ℂ) (hρ : ρ ∈ W) :
      χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ H := by
    obtain ⟨hρW, hρcut⟩ := Finset.mem_filter.mp hρ
    obtain ⟨hz, hlo, hhi, hρT⟩ := (hZ ρ).1 (Finset.mem_filter.mp hρW).1
    exact ⟨hz, hlo, hhi, le_min hρT hρcut⟩
  change (∑ ρ ∈ W, (mult χ ρ : ℝ)) ≤
    (2 * C * (Real.log 2)⁻¹ ^ (21 : ℕ)) * (L ^ (22 : ℝ) * R)
  calc
    _ ≤ C * H * Real.log ((q : ℝ) * H) := hcount q χ hχ H hH W hzeros
    _ ≤ C * ((2 * ((Real.log 2)⁻¹ * L) ^ (21 : ℕ) * R) * L) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hheight hlogH
        (Real.log_nonneg (one_le_mul_of_one_le_of_one_le hq (by linarith)))
        (by positivity)) hC.le
    _ = _ := by
      rw [Real.rpow_ofNat, mul_pow, pow_succ L 21]
      ring

/-- LEAF: EASY. Ramachandra, Journal of the Indian Mathematical Society 37,
1973, pages 169 and 170, Remark 1. Below five sixths, failure of the height
budget forces the threshold above seven twelfths and the conductor below
T to the three halves. This places it inside the fixed modulus range. -/
theorem leaf_active_density_range {q T σ : ℝ} (hq : 1 ≤ q) (hT : 2 ≤ T)
    (hσ : σ < 5 / 6) (hR : (q * T) ^ ((12 / 5) * (1 - σ)) < T) :
    7 / 12 < σ ∧ q < T ^ (3 / 2 : ℝ) := by
  have hT0 : 0 < T := by linarith
  have hTqT : T ≤ q * T := le_mul_of_one_le_left hT0.le hq
  have hbase : 1 ≤ q * T := (by linarith : 1 ≤ T).trans hTqT
  constructor
  · by_contra! h
    have hpow := Real.rpow_le_rpow_of_exponent_le hbase
      (show (1 : ℝ) ≤ (12 / 5) * (1 - σ) by linarith)
    rw [Real.rpow_one] at hpow
    exact hR.not_ge (hTqT.trans hpow)
  · by_contra! h
    have hpower : T ^ (5 / 2 : ℝ) ≤ q * T := calc
      T ^ (5 / 2 : ℝ) = T ^ (3 / 2 : ℝ) * T := by
        rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add hT0, Real.rpow_one]
      _ ≤ q * T := mul_le_mul_of_nonneg_right h hT0.le
    apply hR.not_ge
    calc
      T = (T ^ (5 / 2 : ℝ)) ^ (2 / 5 : ℝ) := by
        rw [← Real.rpow_mul hT0.le, show (5 / 2 : ℝ) * (2 / 5) = 1 by norm_num,
          Real.rpow_one]
      _ ≤ (q * T) ^ (2 / 5 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hpower (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hbase (by linarith)

/-- LEAF: HARD, CITED. K. Ramachandra, On the number of Goldbach numbers in
small intervals, Journal of the Indian Mathematical Society 37, 1973,
pages 157 to 170, Remark 1 on pages 169 and 170. Fix the gap from conductor
exponent four at one half. The three-halves range lies inside it. Restrict
the sum to one primitive character and the ordinates above the cutoff.
Use conjugation and the inverse character for strictly negative ordinates.
https://zbmath.org/3510411 -/
theorem leaf_ramachandra_above_density_cutoff :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → (q : ℝ) < T ^ (3 / 2 : ℝ) →
      ∀ Z : Finset ℂ, IsZeroSet χ T Z → ∀ σ : ℝ, 7 / 12 < σ → σ < 5 / 6 →
        let U := (q : ℝ) * T
        let R := U ^ ((12 / 5) * (1 - σ))
        let cutoff := 2 * (max 1 (Real.log U)) ^ (21 : ℕ) * R
        cutoff < T →
        (∑ ρ ∈ (Z.filter (fun ρ => σ ≤ ρ.re)).filter (fun ρ => cutoff < |ρ.im|),
          (mult χ ρ : ℝ)) ≤ D * (Real.log U ^ (22 : ℝ) * R) := by
  sorry

/-- LEAF: MEDIUM. H. L. Montgomery, Topics in Multiplicative Number Theory,
Lecture Notes in Mathematics 227, Springer, 1971, page 98, Theorem 12.1
display 12.10. Apply the existing separated-zero assembly. On this band
its power is at most the twelve fifths power of the gap. CONDITIONAL on
the positive-ordinate separated inputs. https://doi.org/10.1007/BFb0060851 -/
theorem leaf_montgomery_top_band :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (5 / 6 : ℝ) 1 →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * (Real.log ((q : ℝ) * T) ^ (22 : ℝ) *
            ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ))) := by
  obtain ⟨M, hM, hcount⟩ := Task916.leaf_montgomery_high_density_split
  refine ⟨M * Real.log 2 ^ (14 - 22 : ℝ), by positivity, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  let U := (q : ℝ) * T
  let L := Real.log U
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hU : 2 ≤ U := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hU
  have hσpos : 0 < σ := by linarith [hσ.1]
  have hgap : 0 ≤ 1 - σ := sub_nonneg.mpr hσ.2
  have hexp : 2 * (1 - σ) / σ ≤ (12 / 5) * (1 - σ) := by
    rw [div_le_iff₀ hσpos]
    nlinarith [mul_nonneg hgap (show 0 ≤ (12 / 5) * σ - 2 by linarith [hσ.1])]
  have hlogs := Task916.log_power_le_with_constant (a := 14) (b := 22) hL (by norm_num)
  have hpows := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ U) hexp
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  calc
    _ ≤ M * (L ^ (14 : ℝ) * U ^ (2 * (1 - σ) / σ)) :=
      hcount q χ hχ T hT Z hZ σ hσ
    _ ≤ M * ((Real.log 2 ^ (14 - 22 : ℝ) * L ^ (22 : ℝ)) *
        U ^ ((12 / 5) * (1 - σ))) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hlogs hpows (Real.rpow_nonneg (by linarith) _)
          (by positivity)) hM
    _ = _ := by ring

/-- The sealed P10 density statement. CONDITIONAL on the cited Ramachandra
tail and the positive-ordinate Montgomery inputs. -/
theorem leaf_P10_huxley_density :
    ∃ D d : ℝ, 0 ≤ D ∧ 0 ≤ d ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ T : ℝ, 2 ≤ T → ∀ Z : Finset ℂ, IsZeroSet χ T Z →
      ∀ σ : ℝ, σ ∈ Set.Icc (0 : ℝ) 1 →
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (mult χ ρ : ℝ)) ≤
          D * Real.log ((q : ℝ) * T) ^ d * ((q : ℝ) * T) ^ ((12 / 5) * (1 - σ)) := by
  obtain ⟨A, hA, hhead⟩ := leaf_total_count_through_density_cutoff
  obtain ⟨B, hB, htail⟩ := leaf_ramachandra_above_density_cutoff
  obtain ⟨M, hM, htop⟩ := leaf_montgomery_top_band
  refine ⟨A + B + M, 22, by positivity, by norm_num, ?_⟩
  intro q _ χ hχ T hT Z hZ σ hσ
  let U := (q : ℝ) * T
  let L := Real.log U
  let R := U ^ ((12 / 5) * (1 - σ))
  let cutoff := 2 * (max 1 L) ^ (21 : ℕ) * R
  let W := Z.filter (fun ρ => σ ≤ ρ.re)
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hU : 2 ≤ U := hT.trans (le_mul_of_one_le_left (by linarith) hq)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hR : 1 ≤ R := Real.one_le_rpow (by linarith) (by linarith [hσ.2])
  have hweight : 0 ≤ L ^ (22 : ℝ) * R :=
    mul_nonneg (Real.rpow_nonneg hL0 _) (zero_le_one.trans hR)
  have finish {D : ℝ} (hD : D ≤ A + B + M)
      (hbound : (∑ ρ ∈ W, (mult χ ρ : ℝ)) ≤ D * (L ^ (22 : ℝ) * R)) :
      (∑ ρ ∈ W, (mult χ ρ : ℝ)) ≤ (A + B + M) * L ^ (22 : ℝ) * R := by
    rw [mul_assoc]
    exact hbound.trans (mul_le_mul_of_nonneg_right hD hweight)
  change (∑ ρ ∈ W, (mult χ ρ : ℝ)) ≤ (A + B + M) * L ^ (22 : ℝ) * R
  by_cases hhigh : 5 / 6 ≤ σ
  · exact finish (by linarith) (htop q χ hχ T hT Z hZ σ ⟨hhigh, hσ.2⟩)
  have hrest :
      (∑ ρ ∈ W.filter (fun ρ => cutoff < |ρ.im|), (mult χ ρ : ℝ)) ≤
        B * (L ^ (22 : ℝ) * R) := by
    by_cases hcut : cutoff < T
    · have hone : 1 ≤ 2 * (max 1 L) ^ (21 : ℕ) := by
        have hp : 1 ≤ (max 1 L) ^ (21 : ℕ) := one_le_pow₀ (le_max_left _ _)
        linarith
      have hRT : R < T :=
        (le_mul_of_one_le_left (zero_le_one.trans hR) hone).trans_lt hcut
      obtain ⟨hσlower, hqupper⟩ := leaf_active_density_range hq hT (lt_of_not_ge hhigh) hRT
      exact htail q χ hχ T hT hqupper Z hZ σ hσlower (lt_of_not_ge hhigh) hcut
    · have hempty : W.filter (fun ρ => cutoff < |ρ.im|) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro ρ hρ
        obtain ⟨hρW, hρcut⟩ := Finset.mem_filter.mp hρ
        have hρT := ((hZ ρ).1 (Finset.mem_filter.mp hρW).1).2.2.2
        exact hρcut.not_ge (hρT.trans (le_of_not_gt hcut))
      rw [hempty, Finset.sum_empty]
      exact mul_nonneg hB hweight
  have hsplit :
      (∑ ρ ∈ W.filter (fun ρ => |ρ.im| ≤ cutoff), (mult χ ρ : ℝ)) +
      (∑ ρ ∈ W.filter (fun ρ => cutoff < |ρ.im|), (mult χ ρ : ℝ)) =
      (∑ ρ ∈ W, (mult χ ρ : ℝ)) := by
    simpa only [not_le] using Finset.sum_filter_add_sum_filter_not W
      (fun ρ => |ρ.im| ≤ cutoff) (fun ρ => (mult χ ρ : ℝ))
  apply finish (D := A + B) (by linarith)
  rw [← hsplit, add_mul]
  exact add_le_add (hhead q χ hχ T hT Z hZ σ hσ.2) hrest

end LeanLab.KumchevLiu2007.BlockSplit628.P10.Recut960
