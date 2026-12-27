import LeanLab.KumchevLiu2007.Recut880_SPLIT_block_square_prime_vonMangoldt_ene
import LeanLab.KumchevLiu2007.LiuZhanDensity904

/-!
Split of the short primitive dyadic square mean estimate. Each leaf is one
inequality or one analytic input. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628.Recut880

open Task556a
open scoped Classical

/-- LEAF: the height margin step. In the short range, the square of the
modulus times the explicit formula cutoff height has twelfth power at most
y to the 119 over 120 power. -/
theorem leaf_liu_zhan_hybrid_height (B A : ℝ) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (u : ℝ) (q : ℕ),
      y ^ (71 / 120 : ℝ) < u → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ((q : ℝ) ^ 2 * (y / u * Real.log y ^ A)) ^ (12 / 5 : ℝ) ≤
        y ^ (119 / 120 : ℝ) := by
  exact _root_.LeanLab.KumchevLiu2007.BlockSplit628.liu_zhan_hybrid_height B A

/-- LEAF: the total count budget step. Under the height margin, the square of
the modulus times the cutoff height is at most y, and the global zero count
majorant is at most y to the 5 over 12 power. -/
theorem leaf_liu_zhan_total_count_budget (C : ℝ) (hC : 0 < C) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ Q : ℝ, 1 ≤ Q →
      Q ^ (12 / 5 : ℝ) ≤ y ^ (119 / 120 : ℝ) →
      Q ≤ y ∧ C * Q * Real.log Q ≤ y ^ (5 / 12 : ℝ) := by
  exact _root_.LeanLab.KumchevLiu2007.BlockSplit628.liu_zhan_total_count_budget C hC

/-- LEAF: the remainder scale step. In the short range the explicit formula
remainder bound fits the short dyadic scale. -/
theorem leaf_liu_zhan_remainder_scale (B : ℝ) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u →
      Real.log y + Real.sqrt y / (y / u * Real.log y ^ (2 * B + 2)) * Real.log y ^ 2 ≤
        2 * (u / (Real.sqrt y * Real.log y ^ (2 * B))) := by
  exact _root_.LeanLab.KumchevLiu2007.BlockSplit628.liu_zhan_remainder_scale B

/-- LEAF: the weighted zero mass step. A logarithmic zero-free power below
one, a total count below y to the 5 over 12 power, and the two density bounds
give every fixed logarithmic saving for the weighted zero sum. -/
theorem leaf_liu_zhan_weighted_zero_mass (A B d c γ : ℝ)
    (hd : 0 ≤ d) (hc : 0 < c) (hγ : γ < 1) :
    ∀ᶠ y : ℝ in Filter.atTop, ∀ (u : ℝ) (q : ℕ),
      y ^ (71 / 120 : ℝ) < u → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      let Q := (q : ℝ) ^ 2 * (y / u * Real.log y ^ (2 * B + 2))
      ∀ (Z : Finset ℂ) (m : ℂ → ℕ), 1 ≤ Q →
      (∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log y ^ γ) →
      (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ y ^ (5 / 12 : ℝ) →
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 6),
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
          Real.log y ^ d * Q ^ ((12 / 5) * (1 - σ) + (1 / 1000 : ℝ))) →
      (∀ σ ∈ Set.Icc (5 / 6 : ℝ) 1,
        (∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ)) ≤
          Real.log y ^ d * Q ^ (2 * (1 - σ) / σ)) →
      ∑ ρ ∈ Z, (m ρ : ℝ) * y ^ (ρ.re - 1) ≤ Real.log y ^ (-A) := by
  exact _root_.LeanLab.KumchevLiu2007.BlockSplit628.liu_zhan_weighted_zero_mass A B d c γ hd hc hγ

/-- LEAF: the mean square step. A uniform pointwise bound on the centered
prefix plus its zero increments, together with a local count bound for the
zero ordinates, bounds the dyadic square energy by the remainder square plus
the weighted zero moment. -/
theorem leaf_liu_zhan_dyadic_energy_le_zero_moment {y u T K R : ℝ}
    (hy : 0 < y) (hu : 0 ≤ u) (huy : u ≤ y) (hK : 0 ≤ K)
    (c : ℕ → ℂ) (Z : Finset ℂ) (m : ℂ → ℕ)
    (hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T)
    (hunit : ∀ τ : ℝ,
      ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ K)
    (happrox : ∀ t ∈ Set.Icc y (2 * y),
      ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u), c n) +
        ∑ ρ ∈ Z, (m ρ : ℂ) * ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤ R) :
    dyadicSquareEnergy y u c ≤ 2 * y * R ^ 2 +
      256 * u ^ 2 * K * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
        ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1) := by
  exact _root_.LeanLab.KumchevLiu2007.BlockSplit628.dyadicSquareEnergy_le_zero_moment_and_remainder hy hu huy hK c Z m hZ hunit happrox

/-- LEAF: the zero data step for primitive characters. For the centered
von Mangoldt coefficient twisted by a primitive character in the short range,
there is a finite zero list with strip gap, local and total counts, the two
density bounds, and a uniform pointwise explicit formula approximation. -/
theorem leaf_liu_zhan_primitive_zero_data (B : ℝ) (hB : 0 < B) :
    ∃ d r c γ C y0 : ℝ,
      0 ≤ d ∧ 0 ≤ r ∧ 0 < c ∧ γ < 1 ∧ 0 < C ∧
      ∀ y : ℝ, y0 ≤ y → 2 ≤ y →
      ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        u < y / Real.log y ^ (4 * B + 1) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        let T : ℝ := y / u * Real.log y ^ (2 * B + 2)
        let Q : ℝ := (q : ℝ) ^ 2 * T
        ∃ (K : ℝ) (Z : Finset ℂ) (m : ℂ → ℕ),
          1 ≤ Q ∧ 0 ≤ K ∧
          (∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 - c / Real.log y ^ γ ∧ |ρ.im| ≤ T) ∧
          (∀ τ : ℝ,
            ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤
              Real.log y ^ d) ∧
          (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ C * Q * Real.log Q ∧
          (∀ σ ∈ Set.Icc (1 / 2 : ℝ) (5 / 6),
            ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) ≤
              Real.log y ^ d * Q ^ ((12 / 5) * (1 - σ) + (1 / 1000 : ℝ))) ∧
          (∀ σ ∈ Set.Icc (5 / 6 : ℝ) 1,
            ∑ ρ ∈ Z.filter (fun ρ => σ ≤ ρ.re), (m ρ : ℝ) ≤
              Real.log y ^ d * Q ^ (2 * (1 - σ) / σ)) ∧
          (∀ t ∈ Set.Icc y (2 * y),
            ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
                (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u),
                (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
                  (if χ = 1 then 1 else 0)) * χ n) +
              ∑ ρ ∈ Z, (m ρ : ℂ) *
                ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤
              r * (Real.log y + Real.sqrt y / T * Real.log y ^ 2)) := by
  sorry

theorem leaf_liu_zhan_short_primitive_dyadic_mean_split (B : ℝ) (hB : 0 < B) :
    ∃ K y0 : ℝ, 0 < K ∧ ∀ y : ℝ, y0 ≤ y → 2 ≤ y →
      ∀ u : ℝ, y ^ (71 / 120 : ℝ) < u → u ≤ y →
        u < y / Real.log y ^ (4 * B + 1) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log y ^ (B + 1) →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
        dyadicSquareEnergy y u
          (fun m => (((ArithmeticFunction.vonMangoldt m : ℝ) : ℂ) -
            (if χ = 1 then 1 else 0)) * χ m) ≤ K * u ^ 2 / Real.log y ^ (4 * B) := by
  obtain ⟨d, r, c, γ, C, y0d, hd, hr, hc, hγ, hC, hdata⟩ :=
    leaf_liu_zhan_primitive_zero_data B hB
  have hev_hyb := leaf_liu_zhan_hybrid_height B (2 * B + 2)
  have hev_bud := leaf_liu_zhan_total_count_budget C hC
  have hev_rem := leaf_liu_zhan_remainder_scale B
  have hev_mass := leaf_liu_zhan_weighted_zero_mass (4 * B + d + 1) B d c γ hd hc hγ
  have hev_log := Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)
  have hev := hev_hyb.and (hev_bud.and (hev_rem.and (hev_mass.and hev_log)))
  obtain ⟨y0a, hy0a⟩ := Filter.eventually_atTop.mp hev
  refine ⟨8 * r ^ 2 + 768, max (max y0d y0a) 4, by positivity, ?_⟩
  intro y hy hy2 u hu huy hwidth q hq hqL χ hχ
  have hyd : y0d ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hya : y0a ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy4 : (4 : ℝ) ≤ y := le_trans (le_max_right _ _) hy
  obtain ⟨hhyb, hbud, hrem, hmass, hlog1⟩ := hy0a y hya
  have hypos : 0 < y := by linarith
  have hL : 0 < Real.log y := Real.log_pos (by linarith)
  have hL1 : 1 ≤ Real.log y := hlog1
  have hu0 : 0 ≤ u := (Real.rpow_nonneg hypos.le _).trans hu.le
  have hu_pos : 0 < u := (Real.rpow_pos_of_pos hypos _).trans hu
  let T : ℝ := y / u * Real.log y ^ (2 * B + 2)
  let Q : ℝ := (q : ℝ) ^ 2 * T
  have hT0 : 0 ≤ T := by
    dsimp only [T]
    exact mul_nonneg (div_nonneg hypos.le hu_pos.le) (Real.rpow_nonneg hL.le _)
  have hQdef : Q = (q : ℝ) ^ 2 * (y / u * Real.log y ^ (2 * B + 2)) := by
    dsimp only [Q, T]
  have hdata_y := hdata y hyd hy2 u hu huy hwidth q hq hqL χ hχ
  dsimp only at hdata_y
  obtain ⟨K0, Z, m, hQ1, hK0, hstrip, hunit, htotal, hlow, hhigh, happrox⟩ := hdata_y
  have hmargin : ((q : ℝ) ^ 2 * (y / u * Real.log y ^ (2 * B + 2))) ^ (12 / 5 : ℝ) ≤
      y ^ (119 / 120 : ℝ) := hhyb u q hu hqL
  have hmargin' : Q ^ (12 / 5 : ℝ) ≤ y ^ (119 / 120 : ℝ) := by
    rwa [hQdef]
  obtain ⟨hQle, hcount⟩ := hbud Q (by simpa [hQdef] using hQ1) hmargin'
  have hstrip' : ∀ ρ ∈ Z, 0 ≤ ρ.re ∧ ρ.re ≤ 1 - c / Real.log y ^ γ :=
    fun ρ hρ => ⟨(hstrip ρ hρ).1.le, (hstrip ρ hρ).2.1⟩
  have htotal' : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ y ^ (5 / 12 : ℝ) := htotal.trans hcount
  have hlow' := hlow
  have hhigh' := hhigh
  have hmass_y : (∑ ρ ∈ Z, (m ρ : ℝ) * y ^ (ρ.re - 1)) ≤
      Real.log y ^ (-(4 * B + d + 1)) :=
    hmass u q hu hqL Z m (by simpa [hQdef] using hQ1) hstrip' htotal' hlow' hhigh'
  have hRe1 : ∀ ρ ∈ Z, ρ.re ≤ 1 := by
    intro ρ hρ
    have hcpos : 0 ≤ c / Real.log y ^ γ := by positivity
    linarith [(hstrip ρ hρ).2.1]
  have hsum2 : (∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1)) ≤
      Real.log y ^ (-(4 * B + d + 1)) := by
    refine (Finset.sum_le_sum (fun ρ hρ => ?_)).trans hmass_y
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hypos (by linarith) (sub_nonpos.mpr (hRe1 ρ hρ)))
      (Nat.cast_nonneg _)
  have hscale : Real.log y +
      Real.sqrt y / (y / u * Real.log y ^ (2 * B + 2)) * Real.log y ^ 2 ≤
      2 * (u / (Real.sqrt y * Real.log y ^ (2 * B))) := hrem u hu
  let R : ℝ := 2 * r * (u / (Real.sqrt y * Real.log y ^ (2 * B)))
  have happrox' : ∀ t ∈ Set.Icc y (2 * y),
      ‖(∑ n ∈ (Finset.range (⌊Real.sqrt (3 * y)⌋₊ + 1)).filter
          (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + u),
          (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
            (if χ = 1 then 1 else 0)) * χ n) +
        ∑ ρ ∈ Z, (m ρ : ℂ) *
          ((((t + u : ℝ) : ℂ) ^ (ρ / 2) - (t : ℂ) ^ (ρ / 2)) / ρ)‖ ≤ R := by
    intro t ht
    have h := (happrox t ht).trans (mul_le_mul_of_nonneg_left hscale hr)
    dsimp only [R]
    linarith only [h]
  have hZ : ∀ ρ ∈ Z, 0 < ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T :=
    fun ρ hρ => ⟨(hstrip ρ hρ).1, hRe1 ρ hρ, (hstrip ρ hρ).2.2⟩
  have hunit' : ∀ τ : ℝ,
      ∑ ρ ∈ Z.filter (fun ρ => |ρ.im - τ| ≤ 1 / 2), (m ρ : ℝ) ≤ Real.log y ^ d :=
    hunit
  have henergy := leaf_liu_zhan_dyadic_energy_le_zero_moment hypos hu0 huy
    (Real.rpow_nonneg hL.le d)
    (fun n => (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) -
      (if χ = 1 then 1 else 0)) * χ n) Z m hZ hunit' happrox'
  have hTy : T ≤ y := by
    have hqpow : 1 ≤ (q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hq)
    have hTQ : T ≤ Q := by
      dsimp only [Q]
      exact le_mul_of_one_le_left hT0 hqpow
    exact hTQ.trans hQle
  have hceil : (⌈2 * T⌉₊ + 1 : ℝ) ≤ y ^ 2 := by
    have hc := Nat.ceil_lt_add_one (show 0 ≤ 2 * T by positivity)
    have hT := hTy
    nlinarith [sq_nonneg (y - 4)]
  have hlogT : 1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ) ≤ 3 * Real.log y := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ⌈2 * T⌉₊ + 1) hceil
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h, hL1]
  have hR : 2 * y * R ^ 2 = 8 * r ^ 2 * u ^ 2 / Real.log y ^ (4 * B) := by
    have hpow : (Real.log y ^ (2 * B)) ^ 2 = Real.log y ^ (4 * B) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hL.le]
      congr 1
      ring
    simp only [R, div_pow, mul_pow, Real.sq_sqrt hypos.le, hpow]
    field_simp [hypos.ne']
    ring
  have hfactor : Real.log y ^ d * Real.log y * Real.log y ^ (-(4 * B + d + 1)) =
      (Real.log y ^ (4 * B))⁻¹ := calc
    _ = Real.log y ^ d * Real.log y ^ (1 : ℝ) * Real.log y ^ (-(4 * B + d + 1)) := by
      rw [Real.rpow_one]
    _ = Real.log y ^ (-(4 * B)) := by
      rw [← Real.rpow_add hL, ← Real.rpow_add hL]
      congr 1
      ring
    _ = _ := Real.rpow_neg hL.le _
  refine henergy.trans ?_
  rw [hR]
  calc
    8 * r ^ 2 * u ^ 2 / Real.log y ^ (4 * B) +
        256 * u ^ 2 * Real.log y ^ d * (1 + Real.log (⌈2 * T⌉₊ + 1 : ℝ)) *
          ∑ ρ ∈ Z, (m ρ : ℝ) * (2 * y) ^ (ρ.re - 1)
        ≤ 8 * r ^ 2 * u ^ 2 / Real.log y ^ (4 * B) +
          256 * u ^ 2 * Real.log y ^ d * (3 * Real.log y) *
            Real.log y ^ (-(4 * B + d + 1)) := by
      gcongr
    _ = 8 * r ^ 2 * u ^ 2 / Real.log y ^ (4 * B) +
          768 * u ^ 2 * (Real.log y ^ d * Real.log y *
            Real.log y ^ (-(4 * B + d + 1))) := by ring
    _ = (8 * r ^ 2 + 768) * u ^ 2 / Real.log y ^ (4 * B) := by
      rw [hfactor, div_eq_mul_inv, div_eq_mul_inv]
      ring

end LeanLab.KumchevLiu2007.BlockSplit628.Recut880
