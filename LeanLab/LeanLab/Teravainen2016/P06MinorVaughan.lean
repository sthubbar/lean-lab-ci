/-
Teräväinen, arXiv:1611.08585v2, Section 10.4, pages 41 to 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorPrefix
import LeanLab.Teravainen2016.TypeIIProgression
import LeanLab.HeathBrown1985.Vaughan

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace LeanLab.Teravainen2016.P06

/-- A half-open prefix becomes two residue conditions and one unit phase. -/
theorem semArcMangoldtPrefix_eq_residue_twist {K b : ℤ} (hK : 0 < K)
    (hb : 0 ≤ b) (hbK : b < K) (X d j : ℕ) (ξ : ℝ) :
    semArcMangoldtPrefix K b X (fun n => eC (ξ * n)) d j =
      eC (-ξ * (b : ℝ) / (K : ℝ)) *
        ∑ p ∈ (Ioc (K * (X : ℤ) - 1) (K * ((X + j : ℕ) : ℤ) - 1)).filter
            (fun p => p ≡ b [ZMOD K] ∧ (d : ℤ) ∣ p - 1),
          (↑(vonMangoldt p.toNat) : ℂ) * eC (ξ / (K : ℝ) * (p : ℝ)) := by
  have hend (m : ℤ) : (K * m - 1 - b) / K = m - 1 := by
    have h₁ := (Int.le_ediv_iff_mul_le hK).mpr
      (show (m - 1) * K ≤ K * m - 1 - b by
        have : b + 1 ≤ K := by omega
        nlinarith only [this])
    have h₂ := (Int.ediv_lt_iff_lt_mul hK).mpr
      (show K * m - 1 - b < m * K by nlinarith only [hb])
    omega
  conv_rhs =>
    rw [← Finset.filter_filter, Finset.sum_filter, sum_affine_residue_reindex hK,
      hend, hend]
  rw [semArcMangoldtPrefix, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hn
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro n _ m _ h
    exact_mod_cast h
  · intro m hm
    have hm' := Finset.mem_Ioc.mp hm
    have hm0 : 0 ≤ m := by omega
    refine ⟨m.toNat, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Int.toNat_of_nonneg hm0⟩
  · intro n _
    have ht : K * (n : ℤ) + b = b + (n : ℤ) * K := by ring
    rw [ht]
    split_ifs
    · have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
      have hphase :
          ξ * (n : ℝ) = -ξ * (b : ℝ) / (K : ℝ) +
            ξ / (K : ℝ) * ((b + (n : ℤ) * K : ℤ) : ℝ) := by
        push_cast
        field_simp
        ring
      rw [hphase, efs_eC_add]
      ring
    · simp

/-- Vaughan's three convolutions on any finite sum above the short Mangoldt cutoff. -/
theorem sum_vonMangoldt_eq_vaughan_of_lt (U V : ℕ) (hU : 1 ≤ U)
    {ι : Type*} (S : Finset ι) (t : ι → ℕ) (u : ι → ℂ) (ht : ∀ n ∈ S, V < t n) :
    ∑ n ∈ S, (↑(vonMangoldt (t n)) : ℂ) * u n =
      (∑ n ∈ S, (↑((HeathBrown1985.muLe U * ArithmeticFunction.log) (t n)) : ℂ) * u n) -
      (∑ n ∈ S, (↑((HeathBrown1985.muLe U * (ζ : ArithmeticFunction ℝ) *
        HeathBrown1985.lamLe V) (t n)) : ℂ) * u n) -
      (∑ n ∈ S, (↑((HeathBrown1985.dGt U * HeathBrown1985.lamGt V) (t n)) : ℂ) * u n) := by
  have hv := HeathBrown1985.vaughan_conv U V hU
  conv_rhs =>
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have h := congrArg (fun a : ArithmeticFunction ℝ => a (t n)) hv
  simp only [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply] at h
  have hshort : HeathBrown1985.lamGt V (t n) = vonMangoldt (t n) := by
    simp [HeathBrown1985.lamGt, ht n hn]
  simp only [hshort, ← sub_eq_add_neg] at h
  rw [h]
  push_cast
  ring

/-- The short convolution in the second Vaughan term has a bounded coefficient
and vanishes beyond the product of the two cutoffs. -/
theorem vaughan_middle_coefficient (U V k : ℕ) :
    |(HeathBrown1985.muLe U * HeathBrown1985.lamLe V) k| ≤ Real.log k ∧
      (U * V < k → (HeathBrown1985.muLe U * HeathBrown1985.lamLe V) k = 0) := by
  rw [ArithmeticFunction.mul_apply]
  constructor
  · calc
      _ ≤ ∑ x ∈ k.divisorsAntidiagonal,
          |HeathBrown1985.muLe U x.1 * HeathBrown1985.lamLe V x.2| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ k.divisorsAntidiagonal, vonMangoldt x.2 := by
        refine Finset.sum_le_sum fun x _ => ?_
        simp only [HeathBrown1985.muLe, HeathBrown1985.lamLe, ArithmeticFunction.coe_mk]
        split_ifs
        · rw [abs_mul, abs_of_nonneg vonMangoldt_nonneg]
          exact mul_le_of_le_one_left vonMangoldt_nonneg (by exact_mod_cast (abs_moebius_le_one (n := x.1)))
        all_goals simp [vonMangoldt_nonneg]
      _ = _ := by rw [← Nat.map_div_left_divisors, Finset.sum_map]; exact vonMangoldt_sum
  · intro h
    refine Finset.sum_eq_zero fun x hx => ?_
    simp only [HeathBrown1985.muLe, HeathBrown1985.lamLe, ArithmeticFunction.coe_mk]
    split_ifs with hx₁ hx₂
    · have hm := (Nat.mem_divisorsAntidiagonal.mp hx).1
      exact (not_le_of_gt h (hm ▸ Nat.mul_le_mul hx₁ hx₂)).elim
    all_goals simp

/-- The real arithmetic convolution identity also holds with an additive
complex weight. Apply the existing identity to both components. -/
theorem sum_real_convolution_mul_complex (g h : ArithmeticFunction ℝ) (F : ℕ → ℂ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, (↑((g * h) n) : ℂ) * F n) =
      ∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N / m), (↑(g m * h n) : ℂ) * F (m * n) := by
  apply Complex.ext
  · simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using HeathBrown1985.sum_conv g h (fun n => (F n).re) N
  · simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero] using HeathBrown1985.sum_conv g h (fun n => (F n).im) N

/-- All three sums in display 10.12 over the original product cut.
The complex weight can encode both residue conditions and the common endpoint. -/
theorem sum_mangoldt_eq_vaughan_products (U V N : ℕ) (hU : 1 ≤ U) (F : ℕ → ℂ)
    (hV : ∀ n ∈ Icc 1 N, n ≤ V → F n = 0) :
    (∑ n ∈ Icc 1 N, (↑(vonMangoldt n) : ℂ) * F n) =
      (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N / m),
        (↑(HeathBrown1985.muLe U m * Real.log n) : ℂ) * F (m * n)) -
      (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N / m),
        (↑((HeathBrown1985.muLe U * HeathBrown1985.lamLe V) m *
          (ζ : ArithmeticFunction ℝ) n) : ℂ) * F (m * n)) -
      (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N / m),
        (↑(HeathBrown1985.dGt U m * HeathBrown1985.lamGt V n) : ℂ) * F (m * n)) := by
  have hclip (f : ℕ → ℂ) :
      (∑ n ∈ (Icc 1 N).filter (V < ·), f n * F n) =
        ∑ n ∈ Icc 1 N, f n * F n := by
    rw [sum_filter]
    refine sum_congr rfl fun n hn => ?_
    split_ifs with h
    · rfl
    · rw [hV n hn (le_of_not_gt h), mul_zero]
  have ht := sum_vonMangoldt_eq_vaughan_of_lt U V hU ((Icc 1 N).filter (V < ·)) id F
    (fun n hn => (mem_filter.mp hn).2)
  simp only [id_eq, hclip] at ht
  rw [ht, show HeathBrown1985.muLe U * (ζ : ArithmeticFunction ℝ) * HeathBrown1985.lamLe V =
    HeathBrown1985.muLe U * HeathBrown1985.lamLe V * (ζ : ArithmeticFunction ℝ) by ring]
  rw [sum_real_convolution_mul_complex, sum_real_convolution_mul_complex,
    sum_real_convolution_mul_complex]
  simp only [ArithmeticFunction.log_apply]

/-- The long Vaughan coefficients vanish at their short cutoffs.
The Möbius divisor sum is bounded by the divisor count and Mangoldt by the logarithm. -/
theorem vaughan_long_coefficients (U V n : ℕ) :
    |HeathBrown1985.dGt U n| ≤ (n.divisors.card : ℝ) ∧
      |HeathBrown1985.lamGt V n| ≤ Real.log n ∧
      (n ≤ U → HeathBrown1985.dGt U n = 0) ∧
      (n ≤ V → HeathBrown1985.lamGt V n = 0) := by
  rw [HeathBrown1985.dGt_apply]
  simp only [HeathBrown1985.lamGt, ArithmeticFunction.coe_mk]
  refine ⟨?_, ?_, fun h => ite_eq_right (not_lt_of_ge h), fun h => ite_eq_right (not_lt_of_ge h)⟩
  · split_ifs
    · unfold HeathBrown1985.dr
      calc
        _ ≤ ∑ d ∈ n.divisors.filter (fun d => d ≤ U), |(μ d : ℝ)| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ n.divisors.filter (fun d => d ≤ U), (1 : ℝ) := by
          refine sum_le_sum fun d _ => ?_
          exact_mod_cast (abs_moebius_le_one (n := d))
        _ ≤ _ := by
          simp only [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_filter_le _ _
    · simp
  · split_ifs
    · rw [abs_of_nonneg vonMangoldt_nonneg]
      exact vonMangoldt_le_log
    · rw [abs_zero]
      exact Real.log_natCast_nonneg n

/-- The common endpoint and both residue conditions are retained in each
of the three product sums at the affine prime prefix. -/
theorem semArcMangoldtPrefix_eq_vaughan_products {K b : ℤ} (hK : 0 < K)
    (hb : 0 ≤ b) (hbK : b < K) (X d j U V : ℕ) (hU : 1 ≤ U)
    (hV : (V : ℤ) < K * (X : ℤ)) (ξ : ℝ) :
    let N := (K * ((X + j : ℕ) : ℤ) - 1).toNat
    let F (n : ℕ) :=
      if K * (X : ℤ) ≤ (n : ℤ) ∧ (n : ℤ) < K * ((X + j : ℕ) : ℤ) ∧
          (n : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ (n : ℤ) - 1 then
        eC (ξ / (K : ℝ) * (n : ℝ))
      else 0
    semArcMangoldtPrefix K b X (fun n => eC (ξ * n)) d j =
      eC (-ξ * (b : ℝ) / (K : ℝ)) *
        ((∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N / m),
            (↑(HeathBrown1985.muLe U m * Real.log n) : ℂ) * F (m * n)) -
          (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N / m),
            (↑((HeathBrown1985.muLe U * HeathBrown1985.lamLe V) m *
              (ζ : ArithmeticFunction ℝ) n) : ℂ) * F (m * n)) -
          (∑ m ∈ Icc 1 N, ∑ n ∈ Icc 1 (N / m),
            (↑(HeathBrown1985.dGt U m * HeathBrown1985.lamGt V n) : ℂ) * F (m * n))) := by
  intro N F
  let A := K * (X : ℤ)
  let B := K * ((X + j : ℕ) : ℤ)
  have hA : 1 ≤ A := by dsimp [A]; omega
  have hAB : A ≤ B := by
    dsimp [A, B]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_right X j) hK.le
  have hB : 0 ≤ B - 1 := by omega
  have hNB : (N : ℤ) = B - 1 := Int.toNat_of_nonneg hB
  let P (n : ℤ) := A ≤ n ∧ n < B ∧ n ≡ b [ZMOD K] ∧ (d : ℤ) ∣ n - 1
  have hclip (n : ℕ) (_ : n ∈ Icc 1 N) (hnV : n ≤ V) : F n = 0 := by
    have hnV' : (n : ℤ) ≤ V := by exact_mod_cast hnV
    have h : ¬ A ≤ (n : ℤ) := by dsimp [A]; omega
    simp [F, A, h]
  have he :
      (∑ p ∈ (Ioc (A - 1) (B - 1)).filter
        (fun p : ℤ => p ≡ b [ZMOD K] ∧ (d : ℤ) ∣ p - 1),
        (↑(vonMangoldt p.toNat) : ℂ) * eC (ξ / (K : ℝ) * (p : ℝ))) =
      ∑ n ∈ Icc 1 N, (↑(vonMangoldt n) : ℂ) * F n := by
    change _ = ∑ n ∈ Icc 1 N, (↑(vonMangoldt n) : ℂ) *
      (if P n then eC (ξ / (K : ℝ) * (n : ℝ)) else 0)
    simp only [mul_ite, mul_zero]
    have hsum := sum_filter (p := fun n : ℕ => P n)
      (s := Icc 1 N) (fun n => (↑(vonMangoldt n) : ℂ) * eC (ξ / (K : ℝ) * (n : ℝ)))
    rw [← hsum]
    refine sum_bij (fun p _ => p.toNat) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpI, hpmod⟩ := mem_filter.mp hp
      obtain ⟨hpA, hpB⟩ := mem_Ioc.mp hpI
      have hp₀ : 0 ≤ p := by omega
      have hcast : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp₀
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      rw [hcast]
      exact ⟨by omega, by omega, hpmod⟩
    · intro p hp r hr he
      have hpA := (mem_Ioc.mp (mem_filter.mp hp).1).1
      have hrA := (mem_Ioc.mp (mem_filter.mp hr).1).1
      omega
    · intro n hn
      obtain ⟨_, hnP⟩ := mem_filter.mp hn
      refine ⟨(n : ℤ), mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hnP.2.2⟩, by simp⟩
      · have := hnP.1
        omega
      · have := hnP.2.1
        omega
    · intro p hp
      have hpA := (mem_Ioc.mp (mem_filter.mp hp).1).1
      have hcast : ((p.toNat : ℕ) : ℝ) = p := by
        exact_mod_cast Int.toNat_of_nonneg (show 0 ≤ p by omega)
      rw [hcast]
  rw [semArcMangoldtPrefix_eq_residue_twist hK hb hbK, he]
  rw [sum_mangoldt_eq_vaughan_products U V N hU F hclip]

/-- The middle Vaughan product belongs to the bilinear range once
its short convolution index exceeds the cube-root cutoff. -/
theorem vaughan_middle_typeII_lower {U m n : ℕ} (hU : 1 ≤ U) (hm₁ : U < m)
    (hm₂ : m ≤ U ^ 2) (hprod : U ^ 3 ≤ m * n) : U ≤ min m n := by
  refine le_min hm₁.le ?_
  by_contra! h
  have hlt := Nat.mul_lt_mul_of_pos_left h (show 0 < U ^ 2 by positivity)
  have h₁ : m * n ≤ U ^ 2 * n := Nat.mul_le_mul_right _ hm₂
  have h₂ : U ^ 2 * U = U ^ 3 := by ring
  omega

/-- The longer Vaughan variable starts at the square root of the product
scale and remains below four times its two-thirds power. -/
theorem vaughan_typeII_large_factor_bounds {X m n : ℝ} (hX : 0 < X)
    (hm : X ^ (1 / 3 : ℝ) / 2 ≤ m) (hn : X ^ (1 / 3 : ℝ) / 2 ≤ n)
    (hlo : X ≤ m * n) (hhi : m * n ≤ 2 * X) :
    X ^ (1 / 2 : ℝ) ≤ max m n ∧ max m n ≤ 4 * X ^ (2 / 3 : ℝ) := by
  have hpow : 0 < X ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hX _
  have hm₀ : 0 ≤ m := (by positivity : 0 ≤ X ^ (1 / 3 : ℝ) / 2).trans hm
  have hn₀ : 0 ≤ n := (by positivity : 0 ≤ X ^ (1 / 3 : ℝ) / 2).trans hn
  constructor
  · rw [← Real.sqrt_eq_rpow]
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (hm₀.trans (le_max_left _ _))
    rw [Real.sq_sqrt (by positivity), pow_two]
    exact hlo.trans (mul_le_mul (le_max_left _ _) (le_max_right _ _) hn₀
      (hm₀.trans (le_max_left _ _)))
  · have hroot : X ^ (2 / 3 : ℝ) * X ^ (1 / 3 : ℝ) = X := by
      rw [← Real.rpow_add hX, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
    apply max_le
    · apply le_of_mul_le_mul_right ?_ hpow
      calc
        _ = 2 * (m * (X ^ (1 / 3 : ℝ) / 2)) := by ring
        _ ≤ 2 * (m * n) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hm₀) (by norm_num)
        _ ≤ 4 * X := by linarith
        _ = _ := by rw [mul_assoc, hroot]
    · apply le_of_mul_le_mul_right ?_ hpow
      calc
        _ = 2 * (n * (X ^ (1 / 3 : ℝ) / 2)) := by ring
        _ ≤ 2 * (m * n) := by rw [mul_comm m n]; exact
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm hn₀) (by norm_num)
        _ ≤ 4 * X := by linarith
        _ = _ := by rw [mul_assoc, hroot]

end LeanLab.Teravainen2016.P06
