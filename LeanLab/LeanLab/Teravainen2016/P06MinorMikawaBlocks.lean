/-
Teräväinen, arXiv:1611.08585v2, page 33, application of display 8.2.
Mikawa, DOI 10.21099/tkbjm/1496164156, pages 356 and 358 to 360.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorMikawaDyadic

open Finset LeanLab.PNTPort.Vinogradov

namespace LeanLab.Teravainen2016.P06

/-- Sum the dyadic bound over the difference index with coefficients
dominated by a divisor power. The primary modulus interval stays fixed. -/
theorem typeII_mikawa_full_kernel_le (D J m : ℕ) (hD : 0 < D) (hJ : 0 < J)
    {X : ℝ} (hX : 1 ≤ X) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (htau : ∀ j ∈ Icc 1 J, w j ≤ (j.divisors.card : ℝ) ^ m)
    {α : ℝ} {a : ℤ} {q : ℕ} (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X)
    (ha : IsCoprime a (q : ℤ)) (hα : |α - a / q| ≤ 1 / (q : ℝ) ^ 2) :
    let L := 1 + Real.log (2 * (J : ℝ))
    let t := 1 + Real.log (4 * X)
    let Q := 1 / (q : ℝ) + 1 / (D : ℝ) + (q : ℝ) / X
    (D : ℝ) * (∑ j ∈ Icc 1 J, w j *
      ∑ d ∈ Ioc ((D : ℤ) - 1) (2 * (D : ℤ) - 1),
        G (X / ((d : ℝ) ^ 2 * j)) (α * j * (d : ℝ) ^ 2)) ≤
      (64 * Real.pi * (Nat.log 2 ⌊X⌋₊ + 1 : ℕ) * (Nat.log 2 J + 1 : ℕ)) *
        (2 * L ^ (2 ^ m : ℕ) * (D : ℝ) ^ 2 * J +
          12 * X * Real.sqrt (2 * L ^ (2 ^ (m * 2) : ℕ)) * t ^ 5 * Real.sqrt (Real.sqrt Q)) := by
  intro L t Q
  let S := Icc 1 J
  let P := Ioc ((D : ℤ) - 1) (2 * (D : ℤ) - 1)
  let U := range (Nat.log 2 J + 1)
  let F (j : ℕ) := ∑ d ∈ P, G (X / ((d : ℝ) ^ 2 * j)) (α * j * (d : ℝ) ^ 2)
  let W (k j : ℕ) := if j ∈ S ∧ Nat.log 2 j = k then w j else 0
  let M₁ := 2 * L ^ (2 ^ m : ℕ)
  let M₂ := 2 * L ^ (2 ^ (m * 2) : ℕ)
  let C := 64 * Real.pi * (Nat.log 2 ⌊X⌋₊ + 1 : ℕ) *
    (M₁ * (D : ℝ) ^ 2 * J + 12 * X * Real.sqrt M₂ * t ^ 5 * Real.sqrt (Real.sqrt Q))
  have hD₁ : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hL : 1 ≤ L := le_add_of_nonneg_right (by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using Real.log_natCast_nonneg (2 * J))
  have hM₁ : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hM₂ : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have ht : 1 ≤ t := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hW (k j : ℕ) : 0 ≤ W k j := by dsimp [W]; split_ifs <;> first | exact hw j | exact le_rfl
  have hB (k : ℕ) (hk : k ∈ U) : (2 ^ k : ℕ) ≤ J := by
    have hk' : k ≤ Nat.log 2 J := by have := mem_range.mp hk; omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hk').trans (Nat.pow_log_le_self 2 hJ.ne')
  have hsupport (k j : ℕ) (hj : j < 2 ^ k) : W k j = 0 := by
    unfold W
    rw [ite_eq_right]
    rintro ⟨hjS, hjlog⟩
    have hj₀ := (mem_Icc.mp hjS).1
    exact (not_le_of_gt hj) (hjlog ▸ Nat.pow_log_le_self 2 (by omega : j ≠ 0))
  have hmoment (B p : ℕ) (hB₀ : 0 < B) (hBJ : B ≤ J) :
      (∑ j ∈ Icc 1 (2 * B), (j.divisors.card : ℝ) ^ p) ≤
        2 * L ^ (2 ^ p : ℕ) * B := by
    have hL' : 1 + Real.log (2 * B : ℕ) ≤ L := by
      dsimp [L]
      push_cast
      exact add_le_add le_rfl (Real.log_le_log (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 2 hBJ))
    calc
      _ ≤ ∑ j ∈ Icc 1 (2 * B), ((2 * B : ℕ) : ℝ) * ((j.divisors.card : ℝ) ^ p / j) := by
        refine sum_le_sum fun j hj => ?_
        have hj₀ : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
        have hjB : (j : ℝ) ≤ (2 * B : ℕ) := by exact_mod_cast (mem_Icc.mp hj).2
        calc
          _ = (j : ℝ) * ((j.divisors.card : ℝ) ^ p / j) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right hjB (by positivity)
      _ = ((2 * B : ℕ) : ℝ) * LeanLab.Akeno2026.DecompJ267.divisorHarmonic221 p (2 * B) := by
        rw [← mul_sum]
        rfl
      _ ≤ ((2 * B : ℕ) : ℝ) * (1 + Real.log (2 * B : ℕ)) ^ (2 ^ p : ℕ) :=
        mul_le_mul_of_nonneg_left (LeanLab.Akeno2026.DecompJ267.divisorHarmonic_log_bound221 p (2 * B))
          (Nat.cast_nonneg _)
      _ ≤ ((2 * B : ℕ) : ℝ) * L ^ (2 ^ p : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀
          (add_nonneg zero_le_one (Real.log_natCast_nonneg (2 * B))) hL' _) (Nat.cast_nonneg _)
      _ = _ := by push_cast; ring
  have hblock (k : ℕ) (hk : k ∈ U) :
      (D : ℝ) * ∑ j ∈ Icc 1 (2 * 2 ^ k), W k j * F j ≤ C := by
    let B := 2 ^ k
    have hB₀ : 0 < B := by positivity
    have hBJ := hB k hk
    have hM (p : ℕ) (hp : 0 < p) :
        (∑ j ∈ Icc 1 (2 * B), (W k j) ^ p) ≤ 2 * L ^ (2 ^ (m * p) : ℕ) * B := by
      refine (sum_le_sum fun j _ => ?_).trans (hmoment B (m * p) hB₀ hBJ)
      rw [pow_mul]
      apply pow_le_pow_left₀ (hW k j)
      dsimp [W]
      split_ifs with hj
      · exact htau j hj.1
      · positivity
    have h1 : (∑ j ∈ Icc 1 (2 * B), W k j) ≤ M₁ * B := by
      simpa only [pow_one, mul_one, M₁] using hM 1 (by decide)
    have h2 : (∑ j ∈ Icc 1 (2 * B), (W k j) ^ 2) ≤ M₂ * B := hM 2 (by decide)
    have he := typeII_mikawa_dyadic_saving_le D B hD hB₀ hX hM₂ (W k) (hW k)
      (hsupport k) h1 h2 hq hqX ha hα
    let H := ⌊max 1 (X / ((D : ℝ) ^ 2 * B))⌋₊
    have hg : (1 : ℝ) ≤ (D : ℝ) ^ 2 * B := by
      have hBr : (1 : ℝ) ≤ B := by exact_mod_cast hB₀
      calc
        _ = (1 : ℝ) * 1 := by norm_num
        _ ≤ _ := mul_le_mul (one_le_pow₀ hD₁) hBr (by norm_num) (by positivity)
    have hHX : H ≤ ⌊X⌋₊ := Nat.floor_le_floor (max_le hX (div_le_self (zero_le_one.trans hX) hg))
    have hlogs : Nat.log 2 H + 1 ≤ Nat.log 2 ⌊X⌋₊ + 1 := Nat.succ_le_succ (Nat.log_mono_right hHX)
    have hlogr : ((Nat.log 2 H + 1 : ℕ) : ℝ) ≤ (Nat.log 2 ⌊X⌋₊ + 1 : ℕ) := by exact_mod_cast hlogs
    have hBr : (B : ℝ) ≤ J := by exact_mod_cast hBJ
    change _ ≤ C
    refine he.trans ?_
    dsimp [C]
    gcongr
  have hrow (k : ℕ) : (∑ j ∈ S.filter (fun j => Nat.log 2 j = k), w j * F j) =
      ∑ j ∈ Icc 1 (2 * 2 ^ k), W k j * F j := by
    have hset : S.filter (fun j => Nat.log 2 j = k) =
        (Icc 1 (2 * 2 ^ k)).filter (fun j => j ∈ S ∧ Nat.log 2 j = k) := by
      ext j
      simp only [mem_filter, mem_Icc]
      constructor
      · intro h
        have hj₁ := (mem_Icc.mp h.1).1
        have hj₂ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
        rw [h.2, pow_succ, mul_comm] at hj₂
        exact ⟨⟨hj₁, hj₂.le⟩, h⟩
      · exact And.right
    rw [hset, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    simp only [W, ite_mul, zero_mul]
  have hmaps (j : ℕ) (hj : j ∈ S) : Nat.log 2 j ∈ U :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hj).2))
  calc
    _ = ∑ k ∈ U, (D : ℝ) * ∑ j ∈ Icc 1 (2 * 2 ^ k), W k j * F j := by
      change (D : ℝ) * (∑ j ∈ S, w j * F j) = _
      rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
      exact sum_congr rfl fun k _ => congrArg ((D : ℝ) * ·) (hrow k)
    _ ≤ ∑ _k ∈ U, C := sum_le_sum hblock
    _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul, U, C, M₁, M₂]; ring

end LeanLab.Teravainen2016.P06
