/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_scaled_phase_energy

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD Task674
open scoped BigOperators Topology Classical

/-- P0088 page 11 display 42, the mean square of a single divisor
progression in Case 1. Substitute n equal to d times k and divide
both t and the short interval length by d squared. -/
theorem lower_half_progression_energy (x y α : ℝ) (d : ℕ)
    (hx : 0 < x) (hy : y ≤ x) (hd : 0 < d)
    (hR : 1 ≤ 4 * x / (d : ℝ) ^ 2)
    (hLength : Real.sqrt (4 * x / (d : ℝ) ^ 2) ≤ y / (d : ℝ) ^ 2)
    {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : IsCoprime a (q : ℤ))
    (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) :
    let r := Real.sqrt (4 * x / (d : ℝ) ^ 2)
    (∫ t in x..2 * x,
      ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun n : ℕ => d ∣ n ∧ t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
      18 * y * r + 32 * y ^ 2 / q + 4 * y ^ 2 * (1 + Real.log q) / r +
        2 * y * q * (1 + Real.log q) := by
  let s := (d : ℝ) ^ 2
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < s := sq_pos_of_pos hd0
  let W := 4 * x / s
  let α' := s * α
  let F (u : ℝ) := ‖∑ k ∈ (squareWindow W).filter
      (fun k : ℕ => u < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ u + y / s),
        fourier ((k ^ 2 : ℕ) : ℤ) (α' : AddCircle (1 : ℝ))‖ ^ 2
  have hInt := scaled_phase_energy_bound d hd W (y / s) α (x / s) (2 * x / s)
    hR hLength (by positivity) (by gcongr; linarith) (by dsimp [W]; exact div_le_div_of_nonneg_right (by linarith) hs.le) hq hcop hα
  change (∫ u in x / s..2 * x / s, F u) ≤ _ at hInt
  have hMem (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc x (2 * x)) :
      (k ∈ (squareWindow W).filter
        (fun k : ℕ => t / s < (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 ≤ t / s + y / s)) ↔
      t < ((d * k : ℕ) : ℝ) ^ 2 ∧ ((d * k : ℕ) : ℝ) ^ 2 ≤ t + y := by
    have he : ((d * k : ℕ) : ℝ) ^ 2 = (k : ℝ) ^ 2 * s := by
      dsimp [s]
      push_cast
      ring
    rw [he, Finset.mem_filter]
    simp only [div_lt_iff₀ hs, ← add_div, le_div_iff₀ hs]
    refine and_iff_right_of_imp fun h => ?_
    have hk1 : (Real.sqrt W / 2) ^ 2 ≤ (k : ℝ) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by dsimp [W]; positivity)]
      have hl : x / s ≤ (k : ℝ) ^ 2 := (div_le_iff₀ hs).mpr (ht.1.trans h.1.le)
      calc
        (4 * x / s) / (2 : ℝ) ^ 2 = x / s := by ring
        _ ≤ _ := hl
    have hk2 : (k : ℝ) ^ 2 < W := by
      dsimp [W]
      rw [lt_div_iff₀ hs]
      linarith [ht.2, h.2]
    have hkLower : Real.sqrt W / 2 ≤ (k : ℝ) := by
      simpa only [Real.sqrt_sq (Nat.cast_nonneg k)] using Real.le_sqrt_of_sq_le hk1
    have hkUpper : (k : ℝ) < Real.sqrt W := by
      have h := Real.sqrt_lt_sqrt (sq_nonneg (k : ℝ)) hk2
      rwa [Real.sqrt_sq (Nat.cast_nonneg k)] at h
    unfold squareWindow
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor hkUpper.le)), hkLower, hkUpper⟩
  have hEq : (∫ t in x..2 * x,
      ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
          (fun n : ℕ => d ∣ n ∧ t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) =
      ∫ t in x..2 * x, F (t / s) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by linarith)] at ht
    dsimp only [F]
    refine congrArg (fun u : ℂ => ‖u‖ ^ 2) ?_
    symm
    refine Finset.sum_nbij' (fun k => d * k) (fun n => n / d) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have he := (hMem k t ht).mp hk
      have hm : ((d * k : ℕ) : ℝ) ≤ Real.sqrt (3 * x) :=
        Real.le_sqrt_of_sq_le (by linarith [ht.2, he.2])
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor hm)), dvd_mul_right _ _, he⟩
    · intro n hn
      have hn' := (Finset.mem_filter.mp hn).2
      apply (hMem (n / d) t ht).mpr
      rw [Nat.mul_div_cancel' hn'.1]
      exact hn'.2
    · intro k _
      exact Nat.mul_div_cancel_left k hd
    · intro n hn
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2.1
    · intro k _
      change (fourier ((k ^ 2 : ℕ) : ℤ) (α' : AddCircle (1 : ℝ)) : ℂ) =
        (fourier (((d * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) : ℂ)
      rw [Task556d.fourier_nat_eq_e (k ^ 2) α', Task556d.fourier_nat_eq_e ((d * k) ^ 2) α]
      congr 1
      dsimp [α', s]
      push_cast
      ring
  rw [hEq, intervalIntegral.integral_comp_div F hs.ne', smul_eq_mul]
  apply (mul_le_mul_of_nonneg_left hInt hs.le).trans
  change s * (18 * (y / s) * Real.sqrt W + 32 * s * (y / s) ^ 2 / q +
    4 * s * (y / s) ^ 2 * (1 + Real.log q) / Real.sqrt W +
      2 * (y / s) * q * (1 + Real.log q)) ≤ _
  apply le_of_eq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hW : 0 < Real.sqrt W := Real.sqrt_pos.mpr (by linarith [hR])
  field_simp [hs.ne', hq0.ne', hW.ne']
  ring

end LeanLab.KumchevLiu2007.BlockSplit628
