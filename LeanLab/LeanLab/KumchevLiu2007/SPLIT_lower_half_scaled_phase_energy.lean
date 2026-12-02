/-
Kumchev and Liu 2007, arXiv 0801.0130.
The overlap and differencing steps follow the earlier Task674 proof.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.QuadraticEnergy674

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD Task674
open scoped BigOperators Topology Classical

/-- P0088 page 11 display 42, Case 1 with an individual fixed divisor.
The rational count for the original phase bounds the sum over the
subset of multipliers divisible by twice the square of the divisor. -/
private theorem sum_G_multiples_le {q : ℕ} (hq : 1 ≤ q) {a : ℤ} (hcop : IsCoprime a (q : ℤ))
    {α : ℝ} (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) (d D N : ℕ) (hd : 0 < d) :
    (∑ j ∈ Finset.Icc 1 D, LeanLab.PNTPort.Vinogradov.G N ((2 * (d : ℝ) ^ 2 * j) * α)) ≤
      ((2 * (d : ℝ) ^ 2 * (D : ℝ)) / q + 1) * (4 * N + q * (1 + Real.log q)) := by
  let m : ℕ := 2 * d ^ 2
  have hmPos : 0 < m := by dsimp [m]; positivity
  let S := (Finset.Icc 1 D).image (fun j => m * j)
  have hsub : S ⊆ Finset.Icc 1 (m * D) := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hj0, hjD⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hmPos (by omega), Nat.mul_le_mul_left m hjD⟩
  have heq : (∑ j ∈ Finset.Icc 1 D, LeanLab.PNTPort.Vinogradov.G N ((2 * (d : ℝ) ^ 2 * j) * α)) =
      ∑ m ∈ S, LeanLab.PNTPort.Vinogradov.G N (α * m) := by
    rw [Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro d hd
      congr 1
      dsimp [m]
      push_cast
      ring
    · intro i hi j hj hij
      exact Nat.eq_of_mul_eq_mul_left hmPos hij
  rw [heq]
  apply (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ =>
    LeanLab.PNTPort.Vinogradov.G_nonneg (Nat.cast_nonneg N) (α * m))).trans
  simpa only [m, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using
    LeanLab.PNTPort.Vinogradov.sum_G_le hq hcop hα (m * D) (Nat.cast_nonneg N)

/-- P0088 page 11 display 42, the bound before logarithmic absorption
for the rescaled unweighted phase in Case 1. -/
theorem scaled_phase_energy_bound (d : ℕ) (hd : 0 < d) (Y H α a b : ℝ) (hY : 1 ≤ Y)
    (hH : Real.sqrt Y ≤ H) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Y)
    {q : ℕ} (hq : 1 ≤ q) {v : ℤ} (hcop : IsCoprime v (q : ℤ))
    (hα : |α - v / q| ≤ 1 / (q : ℝ) ^ 2) :
    (∫ t in a..b,
      ‖∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        fourier ((m ^ 2 : ℕ) : ℤ) (((d : ℝ) ^ 2 * α : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) ≤
      18 * H * Real.sqrt Y + 32 * (d : ℝ) ^ 2 * H ^ 2 / q +
        4 * (d : ℝ) ^ 2 * H ^ 2 * (1 + Real.log q) / Real.sqrt Y +
          2 * H * q * (1 + Real.log q) := by
  let r := Real.sqrt Y
  let L : ℕ := ⌈r / 2⌉₊
  let U : ℕ := ⌈r⌉₊
  let N : ℕ := U - L
  let D : ℕ := ⌊H / r⌋₊
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr hY
  have hH0 : 0 ≤ H := hr.le.trans hH
  have hL : r / 2 ≤ (L : ℝ) := Nat.le_ceil _
  have hU : r ≤ (U : ℝ) := Nat.le_ceil _
  have hN : (N : ℝ) ≤ 2 * r := by
    have hNU : N ≤ U := Nat.sub_le _ _
    have hNUr : (N : ℝ) ≤ U := by exact_mod_cast hNU
    have hUupper : (U : ℝ) < r + 1 := Nat.ceil_lt_add_one hr.le
    linarith
  have hDupper : (D : ℝ) ≤ H / r := Nat.floor_le (div_nonneg hH0 hr.le)
  have hDcut : H ≤ ((D + 1 : ℕ) : ℝ) * (2 * L + (D + 1 : ℕ)) := by
    have hfloor : H / r < (D : ℝ) + 1 := Nat.lt_floor_add_one (H / r)
    have h1 : H ≤ ((D : ℝ) + 1) * r := ((div_lt_iff₀ hr).mp hfloor).le
    have h2 : r ≤ 2 * L + (D + 1 : ℕ) := by
      have hpos : (0 : ℝ) ≤ (D + 1 : ℕ) := Nat.cast_nonneg _
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (D : ℝ) + 1)
    simpa only [Nat.cast_add, Nat.cast_one] using h1.trans h3
  have hSU : ∀ m ∈ squareWindow Y, m ≤ U := by
    intro m hm
    rw [squareWindow_eq_Ico] at hm
    exact (Finset.mem_Ico.mp hm).2.le
  have hYU : Y ≤ (U : ℝ) ^ 2 := by
    have hs := pow_le_pow_left₀ hr.le hU 2
    simpa only [r, Real.sq_sqrt (by linarith : 0 ≤ Y)] using hs
  let β := (d : ℝ) ^ 2 * α
  let c : ℕ → ℂ := fun m => fourier ((m ^ 2 : ℕ) : ℤ) (((d : ℝ) ^ 2 * α : ℝ) : AddCircle (1 : ℝ))
  have hint := Eq33RouteD.short_sum_sq_intervalIntegrable (squareWindow Y) c H (-H) ((U : ℝ) ^ 2)
  have hmono := intervalIntegral.integral_mono_interval (a := a) (b := b)
    (by linarith : -H ≤ a) hab (hb.trans hYU)
    (Filter.Eventually.of_forall (fun t => sq_nonneg
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H), c m‖)) hint
  rw [short_sum_energy_eq_triangle (squareWindow Y) c U hSU H hH0] at hmono
  have hphase (x y : ℝ) :
      (LeanLab.PNTPort.LargeSieve.e (x * β) *
        (starRingEnd ℂ) (LeanLab.PNTPort.LargeSieve.e (y * β))).re =
      (LeanLab.PNTPort.LargeSieve.e (β * |x - y|)).re := by
    rw [← LeanLab.PNTPort.LargeSieve.e_neg, ← LeanLab.PNTPort.LargeSieve.e_add]
    by_cases h : 0 ≤ x - y
    · rw [abs_of_nonneg h]
      congr 2
      ring
    · rw [abs_of_nonpos (le_of_not_ge h)]
      have he : x * β + -(y * β) = -(β * -(x - y)) := by ring
      rw [he, LeanLab.PNTPort.LargeSieve.e_neg]
      simp
  dsimp [β] at hphase
  conv at hmono =>
    rhs
    simp only [c, Task556d.fourier_nat_eq_e]
    simp only [Nat.cast_pow, hphase, squareWindow_eq_Ico, Finset.sum_Ico_eq_sum_range]
  have htri := quadratic_triangle_sum_le L N D H β hH0 hDcut
  have hfirst : (∫ t in a..b,
      ‖∑ m ∈ (squareWindow Y).filter
          (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
        fourier ((m ^ 2 : ℕ) : ℤ) (((d : ℝ) ^ 2 * α : ℝ) : AddCircle (1 : ℝ))‖ ^ 2) ≤
      H * N + 2 * H * ∑ d ∈ Finset.Icc 1 D,
        LeanLab.PNTPort.Vinogradov.G N (2 * d * β) := by
    exact hmono.trans htri
  have hcount := sum_G_multiples_le hq hcop hα d D N hd
  have hphase_eq (j : ℕ) : 2 * (j : ℝ) * β = (2 * (d : ℝ) ^ 2 * j) * α := by
    dsimp [β]
    ring
  simp_rw [hphase_eq] at hfirst
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  calc
    _ ≤ H * N + 2 * H * (((2 * (d : ℝ) ^ 2 * (D : ℝ)) / q + 1) *
        (4 * N + q * (1 + Real.log q))) :=
      hfirst.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcount
        (show 0 ≤ 2 * H by positivity)))
    _ ≤ H * (2 * r) + 2 * H * (((2 * (d : ℝ) ^ 2 * (H / r)) / q + 1) *
        (4 * (2 * r) + q * (1 + Real.log q))) := by
      gcongr
    _ = _ := by
      dsimp [r]
      field_simp [ne_of_gt hr, ne_of_gt hq0]
      ring

#print axioms sum_G_multiples_le

end LeanLab.KumchevLiu2007.BlockSplit628
