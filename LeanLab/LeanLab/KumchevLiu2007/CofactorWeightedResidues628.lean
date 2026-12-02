/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Tolev2009.DivisorMoment
import LeanLab.PNTPort.Vinogradov.Count

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Finset LeanLab.HeathBrown1985 LeanLab.PNTPort.Vinogradov
open scoped BigOperators

/-- Liu and Zhan 1997 page 381 display 10. The ordinary and reciprocal
divisor moments follow together by repeatedly expanding one divisor factor. -/
theorem cofactor_divisor_moments (k N : ℕ) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ k) ≤ (N : ℝ) * Hn N ^ (2 ^ k - 1) ∧
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ k / n) ≤ Hn N ^ (2 ^ k) := by
  induction k generalizing N with
  | zero => simp [Hn, nsmul_eq_mul, one_div]
  | succ k ih =>
    have hR := LeanLab.Tolev2009.DivisorMoment.reciprocal_step N k (2 ^ k) (fun M _ => (ih M).2)
    have hM := LeanLab.Tolev2009.DivisorMoment.moment_step N k (2 ^ k - 1) (2 ^ k)
      (fun M _ => (ih M).1) (ih N).2
    have hk : 0 < (2 : ℕ) ^ k := by positivity
    have he : 2 ^ k - 1 + 2 ^ k = (2 : ℕ) ^ (k + 1) - 1 := by
      rw [pow_succ]
      omega
    have he' : 2 * 2 ^ k = (2 : ℕ) ^ (k + 1) := by rw [pow_succ, mul_comm]
    exact ⟨he ▸ hM, he' ▸ hR⟩

/-- Liu and Zhan 1997 page 381 displays 11 and 12. A squared bound for
the divisor-weighted sum of geometric caps. The cap G uses half the
reciprocal distance to the nearest integer. -/
theorem cofactor_weighted_residue_square (k N q : ℕ) (a : ℤ) (J α : ℝ)
    (hJ : 0 ≤ J) (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ k * G J (α * n)) ^ 2 ≤
      ((N : ℝ) * Hn N ^ (2 ^ (2 * k) - 1)) *
        (J * (((N : ℝ) / q + 1) * (4 * J + q * (1 + Real.log q)))) := by
  have h1 : (∑ n ∈ Icc 1 N, ((n.divisors.card : ℝ) ^ k) ^ 2) ≤
      (N : ℝ) * Hn N ^ (2 ^ (2 * k) - 1) := by
    simp only [← pow_mul, mul_comm k 2]
    exact (cofactor_divisor_moments (2 * k) N).1
  have h2 : (∑ n ∈ Icc 1 N, G J (α * n) ^ 2) ≤
      J * (((N : ℝ) / q + 1) * (4 * J + q * (1 + Real.log q))) := by
    calc
      _ ≤ ∑ n ∈ Icc 1 N, J * G J (α * n) := Finset.sum_le_sum (fun n _ => by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (G_le _ _) (G_nonneg hJ _))
      _ = J * ∑ n ∈ Icc 1 N, G J (α * n) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_G_le hq hcop hα N hJ) hJ
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ (fun n : ℕ => (n.divisors.card : ℝ) ^ k)
    (fun n => G J (α * n))).trans ?_
  exact mul_le_mul h1 h2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by
    have := Hn_nonneg N
    positivity)

/-- Liu and Zhan 1997 page 385 display 20. Cauchy Schwarz with reciprocal
divisor weights treats the varying geometric cap H over n. The doubled
phase is bounded by taking the even indices in the full residue sum. -/
theorem cofactor_weighted_reciprocal_residue_square (k N q : ℕ) (a : ℤ) (H α : ℝ)
    (hH : 0 ≤ H) (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ k * G (H / n) (α * (2 * n))) ^ 2 ≤
      Hn N ^ (2 ^ (2 * k)) *
        (12 * H * (2 * H / q + (2 * N : ℕ) + q) * (1 + Real.log q + Real.log (2 * N : ℕ))) := by
  let S := Finset.Icc 1 N
  let g (n : ℕ) : ℝ := G (H / n) (α * (2 * n))
  have hgn (n : ℕ) : 0 ≤ g n := G_nonneg (div_nonneg hH (Nat.cast_nonneg _)) _
  have hG : (∑ n ∈ S, g n) ≤
      12 * (2 * H / q + (2 * N : ℕ) + q) * (1 + Real.log q + Real.log (2 * N : ℕ)) := by
    let w (n : ℕ) : ℝ := G (2 * H / n) (α * n)
    have hmap (n : ℕ) : g n = w (2 * n) := by
      unfold g w
      push_cast
      rw [mul_div_mul_left H (n : ℝ) (by norm_num : (2 : ℝ) ≠ 0)]
    have hinj : Set.InjOn (fun n : ℕ => 2 * n) ↑S := by
      intro m _ n _ h
      change 2 * m = 2 * n at h
      omega
    have hsub : S.image (fun n : ℕ => 2 * n) ⊆ Finset.Icc 1 (2 * N) := by
      intro m hm
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
      have hn' := Finset.mem_Icc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc
      _ = ∑ n ∈ S.image (fun n : ℕ => 2 * n), w n := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl (fun n _ => hmap n)
      _ ≤ ∑ n ∈ Finset.Icc 1 (2 * N), w n := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun n _ _ => G_nonneg (by positivity) _)
      _ ≤ _ := sum_G_div_le hq hcop hα (2 * N) (by positivity)
  have hs : (∑ n ∈ S, (n : ℝ) * g n ^ 2) ≤
      12 * H * (2 * H / q + (2 * N : ℕ) + q) * (1 + Real.log q + Real.log (2 * N : ℕ)) := by
    calc
      _ ≤ ∑ n ∈ S, H * g n := Finset.sum_le_sum (fun n hn => by
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hgn' : g n ≤ H / n := G_le _ _
        have hmul := (le_div_iff₀ hn0).1 hgn'
        nlinarith [mul_le_mul_of_nonneg_right hmul (hgn n)])
      _ = H * (∑ n ∈ S, g n) := (Finset.mul_sum ..).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left hG hH).trans_eq (by ring)
  have hc := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun n => (n.divisors.card : ℝ) ^ k * g n)
    (f := fun n => (n.divisors.card : ℝ) ^ (2 * k) / n)
    (g := fun n => (n : ℝ) * g n ^ 2)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun n hn => by
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      apply le_of_eq
      rw [mul_pow, ← pow_mul, mul_comm k 2]
      field_simp)
  refine hc.trans ?_
  exact mul_le_mul (cofactor_divisor_moments (2 * k) N).2 hs
    (Finset.sum_nonneg (fun _ _ => by positivity)) (by have := Hn_nonneg N; positivity)

/-- Liu and Zhan 1997 page 385 display 20. The varying-cap estimate has
an arbitrary logarithmic saving on the full short frequency range. -/
theorem cofactor_weighted_reciprocal_residue_saving (k N q : ℕ) (a : ℤ) (A B x H α : ℝ)
    (hA : 0 ≤ A) (hB : 2 * A + (2 ^ (2 * k) : ℕ) + 1 ≤ B)
    (hlog : 1 ≤ Real.log x) (hH : 0 ≤ H) (hHx : H ≤ x)
    (hN : (N : ℝ) ≤ H / Real.log x ^ B)
    (hqlo : Real.log x ^ B ≤ (q : ℝ)) (hqhi : (q : ℝ) ≤ H / Real.log x ^ B)
    (hcop : IsCoprime a (q : ℤ)) (hα : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ) ^ k * G (H / n) (α * (2 * n))) ^ 2 ≤
      240 * (2 : ℝ) ^ (2 ^ (2 * k) : ℕ) * H ^ 2 / (Real.log x ^ A) ^ 2 := by
  let L := Real.log x
  let d : ℕ := 2 ^ (2 * k)
  have hL : 0 < L := zero_lt_one.trans_le hlog
  change 2 * A + (d : ℝ) + 1 ≤ B at hB
  change (N : ℝ) ≤ H / L ^ B at hN
  change (q : ℝ) ≤ H / L ^ B at hqhi
  have hB0 : 0 ≤ B := by linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]
  have hLB : 1 ≤ L ^ B := Real.one_le_rpow hlog hB0
  have hLB0 : 0 < L ^ B := zero_lt_one.trans_le hLB
  have hq : 1 ≤ q := by exact_mod_cast hLB.trans hqlo
  have hcap : H / L ^ B ≤ x := (div_le_self hH hLB).trans hHx
  have hlogN : Real.log (N : ℝ) ≤ L := by
    by_cases hN0 : N = 0
    · simp only [hN0, Nat.cast_zero, Real.log_zero]
      exact hL.le
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hN0) (hN.trans hcap)
  have hlogD : Real.log ((2 * N : ℕ) : ℝ) ≤ 2 * L := by
    by_cases hN0 : N = 0
    · simp [hN0, hL.le]
    · push_cast
      rw [Real.log_mul (by norm_num) (by exact_mod_cast hN0 : (N : ℝ) ≠ 0)]
      linarith [Real.log_two_lt_d9]
  have hlogq : Real.log (q : ℝ) ≤ L :=
    Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (by omega : q ≠ 0)) (hqhi.trans hcap)
  have hn : Hn N ^ d ≤ (2 * L) ^ d :=
    pow_le_pow_left₀ (Hn_nonneg _) ((Hn_le N).trans (by linarith)) _
  have hg : 2 * H / (q : ℝ) + ((2 * N : ℕ) : ℝ) + q ≤ 5 * (H / L ^ B) := by
    have hh := div_le_div_of_nonneg_left (show 0 ≤ 2 * H by positivity) hLB0 hqlo
    push_cast
    simp only [mul_div_assoc] at hh ⊢
    linarith
  have ht : 1 + Real.log (q : ℝ) + Real.log ((2 * N : ℕ) : ℝ) ≤ 4 * L := by linarith
  have hbudget : L ^ d * L * (L ^ A) ^ 2 ≤ L ^ B := by
    calc
      _ = L ^ ((d : ℝ) + 1 + A * ((2 : ℕ) : ℝ)) := by
        rw [Real.rpow_add hL, Real.rpow_add hL, Real.rpow_natCast, Real.rpow_one, Real.rpow_mul_natCast hL.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlog (by push_cast; linarith)
  calc
    _ ≤ Hn N ^ d *
          (12 * H * (2 * H / (q : ℝ) + ((2 * N : ℕ) : ℝ) + q) *
            (1 + Real.log (q : ℝ) + Real.log ((2 * N : ℕ) : ℝ))) :=
      cofactor_weighted_reciprocal_residue_square k N q a H α hH hq hcop hα
    _ ≤ (2 * L) ^ d * (12 * H * (5 * (H / L ^ B)) * (4 * L)) := by
      have hlognon : 0 ≤ 1 + Real.log (q : ℝ) + Real.log ((2 * N : ℕ) : ℝ) := by
        linarith [Real.log_natCast_nonneg q, Real.log_natCast_nonneg (2 * N)]
      have hg0 : 0 ≤ 2 * H / (q : ℝ) + ((2 * N : ℕ) : ℝ) + q := by positivity
      gcongr
    _ ≤ _ := by
      change (2 * L) ^ d * (12 * H * (5 * (H / L ^ B)) * (4 * L)) ≤
        240 * (2 : ℝ) ^ d * H ^ 2 / (L ^ A) ^ 2
      apply (le_div_iff₀ (sq_pos_of_pos (Real.rpow_pos_of_pos hL A))).2
      have he : (2 * L) ^ d * (12 * H * (5 * (H / L ^ B)) * (4 * L)) * (L ^ A) ^ 2 =
          (240 * (2 : ℝ) ^ d * H ^ 2) * (L ^ d * L * (L ^ A) ^ 2) / L ^ B := by
        rw [mul_pow]
        ring
      rw [he]
      exact (div_le_iff₀ hLB0).2 (mul_le_mul_of_nonneg_left hbudget (by positivity))

end LeanLab.KumchevLiu2007.BlockSplit628
