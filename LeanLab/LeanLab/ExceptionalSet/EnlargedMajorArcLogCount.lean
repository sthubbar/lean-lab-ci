import LeanLab.ExceptionalSet.MVEstermann
import LeanLab.HeathBrown1985.RightOrderSharp
import LeanLab.HeathBrown1985.Sigma3Weighted
import LeanLab.PNTPort.PsiChi.SiegelWalfisz

/-!
A logarithmic count for small weighted Goldbach coefficients in a dyadic window.
The proof uses Heath-Brown 1985 Theorem 1.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026

open Finset ZMod
open LeanLab.ExceptionalSet.MV LeanLab.HeathBrown1985

/-- The cyclic weighted prime convolution equals the ordinary weighted prime pair count
at every index at most the cutoff. Source: Heath-Brown 1985 page 45, Theorem 1. -/
theorem norm_logPrimes_convolution_eq_N2 {x n : ℕ} (hnx : n ≤ x) :
    ‖∑ j : ZMod (Mx x), logPrimes x j * logPrimes x ((n : ZMod (Mx x)) - j)‖ =
      N2 x n := by
  classical
  let v (j : ZMod (Mx x)) : ℝ :=
    if j.val.Prime ∧ j.val ≤ x then Real.log j.val else 0
  have hv (j : ZMod (Mx x)) : 0 ≤ v j := by
    unfold v
    split_ifs
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  have hcast (j : ZMod (Mx x)) : logPrimes x j = (v j : ℂ) := by
    unfold logPrimes v
    split_ifs <;> simp
  let z (p : ℕ) : ZMod (Mx x) := p
  have hzval (p : ℕ) (hp : p ≤ x) : (z p).val = p :=
    ZMod.val_natCast_of_lt (by unfold Mx; omega)
  have hzinj : Set.InjOn z ↑(range (n + 1)) := by
    intro a ha b hb hab
    have ha' := mem_range.mp (mem_coe.mp ha)
    have hb' := mem_range.mp (mem_coe.mp hb)
    simpa only [hzval a (by omega), hzval b (by omega)] using congrArg ZMod.val hab
  have hw (p : ℕ) (hp : p ∈ range (n + 1)) :
      v (z p) * v ((n : ZMod (Mx x)) - z p) =
        if p.Prime ∧ (n - p).Prime ∧ (p : ℝ) ≤ x then Real.log p * Real.log (n - p : ℕ) else 0 := by
    have hpn := Nat.lt_succ_iff.mp (mem_range.mp hp)
    have hzsub : (n : ZMod (Mx x)) - z p = z (n - p) := (Nat.cast_sub hpn).symm
    rw [hzsub]
    unfold v
    rw [hzval p (by omega), hzval (n - p) (by omega)]
    have hpx : p ≤ x := hpn.trans hnx
    have hpxr : (p : ℝ) ≤ x := by exact_mod_cast hpx
    by_cases hp' : p.Prime <;> by_cases hq' : (n - p).Prime <;>
      simp [hp', hq', hpx, show n - p ≤ x by omega, hpxr]
  have hout (j : ZMod (Mx x)) (hj : j ∉ (range (n + 1)).image z) :
      v j * v ((n : ZMod (Mx x)) - j) = 0 := by
    have hjn : n < j.val := by
      by_contra! hle
      exact hj (mem_image.mpr
        ⟨j.val, mem_range.mpr (Nat.lt_succ_of_le hle), ZMod.natCast_zmod_val j⟩)
    by_contra hne
    let k := (n : ZMod (Mx x)) - j
    have hle (a : ZMod (Mx x)) (ha : v a ≠ 0) : a.val ≤ x := by
      unfold v at ha
      split_ifs at ha with h
      · exact h.2
      · exact (ha rfl).elim
    have hjx := hle j (left_ne_zero_of_mul hne)
    have hkx := hle k (right_ne_zero_of_mul hne)
    have hsum : ((j.val + k.val : ℕ) : ZMod (Mx x)) = (n : ZMod (Mx x)) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, show k = (n : ZMod (Mx x)) - j from rfl]
      abel
    have hmod := (ZMod.natCast_eq_natCast_iff' (j.val + k.val) n (Mx x)).mp hsum
    have hM : Mx x = 2 * x + 1 := rfl
    have hjkM : j.val + k.val < Mx x := by omega
    have hnM : n < Mx x := by omega
    rw [Nat.mod_eq_of_lt hjkM, Nat.mod_eq_of_lt hnM] at hmod
    omega
  have hnonneg : 0 ≤ ∑ j : ZMod (Mx x), v j * v ((n : ZMod (Mx x)) - j) :=
    sum_nonneg (fun j _ => mul_nonneg (hv _) (hv _))
  have hconv : ∑ j : ZMod (Mx x), logPrimes x j * logPrimes x ((n : ZMod (Mx x)) - j)
      = ((∑ j : ZMod (Mx x), v j * v ((n : ZMod (Mx x)) - j) : ℝ) : ℂ) := by
    push_cast
    simp only [hcast]
  rw [hconv, Complex.norm_real, Real.norm_of_nonneg hnonneg]
  calc
    _ = ∑ j ∈ (range (n + 1)).image z, v j * v ((n : ZMod (Mx x)) - j) :=
      (sum_subset (subset_univ _) (fun j _ => hout j)).symm
    _ = ∑ p ∈ range (n + 1), v (z p) * v ((n : ZMod (Mx x)) - z p) := sum_image hzinj
    _ = N2 x n := by
      rw [N2, sum_filter]
      exact sum_congr rfl hw

/-- In Heath-Brown's Theorem 1 on page 45, the pairs with first prime at most y
have a disjoint set of reversed pairs when the index exceeds twice y.
Both sets occur in the full count at cutoff x when the index is at most x. -/
theorem twice_N2_le_N2 {x n : ℕ} {y : ℝ} (hnx : n ≤ x) (hny : 2 * y < n) :
    2 * N2 y n ≤ N2 x n := by
  classical
  let w (p : ℕ) : ℝ :=
    if p.Prime ∧ (n - p).Prime then Real.log p * Real.log (n - p : ℕ) else 0
  have hweight (p : ℕ) : 0 ≤ w p := by
    unfold w
    split_ifs
    · exact mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    · exact le_rfl
  have hN2 (t : ℝ) : N2 t n = ∑ p ∈ range (n + 1), if (p : ℝ) ≤ t then w p else 0 := by
    rw [N2, sum_filter]
    apply sum_congr rfl
    intro p _
    by_cases hp : p.Prime ∧ (n - p).Prime <;>
      by_cases hpt : (p : ℝ) ≤ t <;> simp [w, hp, hpt]
  have hswap : (∑ p ∈ range (n + 1), if ((n - p : ℕ) : ℝ) ≤ y then w p else 0) = N2 y n := by
    rw [hN2, ← sum_range_reflect]
    apply sum_congr rfl
    intro p hp
    have hpn := Nat.lt_succ_iff.mp (mem_range.mp hp)
    rw [Nat.add_sub_cancel, Nat.sub_sub_self hpn]
    simp [w, and_comm, mul_comm, Nat.sub_sub_self hpn]
  have hfull : N2 x n = ∑ p ∈ range (n + 1), w p := by
    rw [hN2]
    apply sum_congr rfl
    intro p hp
    have hpx := (Nat.lt_succ_iff.mp (mem_range.mp hp)).trans hnx
    simp [show (p : ℝ) ≤ x by exact_mod_cast hpx]
  rw [hfull]
  nth_rw 1 [two_mul, hN2 y]
  rw [← hswap, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpn := Nat.lt_succ_iff.mp (mem_range.mp hp)
  by_cases hpy : (p : ℝ) ≤ y <;> by_cases hqy : ((n - p : ℕ) : ℝ) ≤ y
  · have := Nat.cast_sub (R := ℝ) hpn
    linarith
  · simp [hpy, hqy]
  · simp [hpy, hqy]
  · simpa [hpy, hqy] using hweight p

/-- The Hardy-Littlewood mean estimate for restricted prime pairs bounds the number
of small full weighted coefficients on the dyadic window. Source: Heath-Brown
1985 pages 45 and 46, Theorem 1. -/
theorem weighted_convolution_small_count :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℕ, 16 ≤ x →
      ((((Finset.Icc (x / 2 + 1) x).filter (fun n : ℕ => Even n ∧
              ‖∑ j : ZMod (Mx x), logPrimes x j * logPrimes x ((n : ZMod (Mx x)) - j)‖
                ≤ 3 * (x : ℝ) / 8)).card : ℕ) : ℝ)
          ≤ C * (x : ℝ) / Real.log x ^ A := by
  classical
  intro A hA
  obtain ⟨K, hK⟩ := theorem1_of_siegelWalfisz LeanLab.PNTPort.PsiChi.siegelWalfisz A hA
  refine ⟨16 * max K 0 * (2 : ℝ) ^ A, by positivity, ?_⟩
  intro x hx
  have hx16 : (16 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  let W := (Icc (x / 2 + 1) x).filter (fun n : ℕ => Even n ∧
    ‖∑ j : ZMod (Mx x), logPrimes x j * logPrimes x ((n : ZMod (Mx x)) - j)‖
      ≤ 3 * (x : ℝ) / 8)
  let block (y : ℝ) := W.filter (fun n : ℕ => 2 * y < n ∧ (n : ℝ) ≤ 3 * y)
  have hblock (y : ℝ) (hylo : (x : ℝ) / 4 ≤ y) (hyhi : y ≤ x) :
      ((block y).card : ℝ) ≤ 8 * max K 0 * (2 : ℝ) ^ A * x / Real.log x ^ A := by
    let B := (range (⌊3 * y⌋₊ + 1)).filter (fun m : ℕ => 2 * y < (m : ℝ))
    have hy2 : 2 ≤ y := by linarith
    have hy0 : 0 < y := by linarith
    have hsub : block y ⊆ B := by
      intro n hn
      obtain ⟨_, hlo, hhi⟩ := mem_filter.mp hn
      exact mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hhi)), hlo⟩
    have hpoint : ∀ n ∈ block y, (x : ℝ) / 8 ≤ |N2 y n - y * singular n| := by
      intro n hn
      obtain ⟨hnW, hny, _⟩ := mem_filter.mp hn
      obtain ⟨hnI, heven, hsmall⟩ := mem_filter.mp hnW
      have hnx := (mem_Icc.mp hnI).2
      have hconv := twice_N2_le_N2 hnx hny
      rw [norm_logPrimes_convolution_eq_N2 hnx] at hsmall
      have hmain : (13 / 10 : ℝ) * ((x : ℝ) / 4) ≤ y * singular n :=
        calc
          _ = ((x : ℝ) / 4) * (13 / 10) := mul_comm _ _
          _ ≤ _ := mul_le_mul hylo (singular_ge_13 heven) (by norm_num) hy0.le
      linarith [neg_le_abs (N2 y n - y * singular n)]
    have hsum : ((block y).card : ℝ) * ((x : ℝ) / 8) ≤
        ∑ n ∈ B, |N2 y n - y * singular n| := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum hpoint).trans
        (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _)
    have hsqrt : Real.sqrt (x : ℝ) ≤ y := by
      apply (Real.sqrt_le_iff).2
      exact ⟨hy0.le, by nlinarith [sq_nonneg (y - 4)]⟩
    have hl := Real.log_le_log (Real.sqrt_pos_of_pos hx0) hsqrt
    rw [Real.sqrt_eq_rpow, Real.log_rpow hx0] at hl
    have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
    have hloghalf : Real.log (x : ℝ) / 2 ≤ Real.log y := by linarith
    have hlogpow :
        Real.log y ^ (-A) ≤ (2 : ℝ) ^ A / Real.log (x : ℝ) ^ A := by
      rw [Real.rpow_neg hlogy.le, ← one_div,
        div_le_div_iff₀ (Real.rpow_pos_of_pos hlogy _) (Real.rpow_pos_of_pos hlog _),
        one_mul, ← Real.mul_rpow (by norm_num) hlogy.le]
      apply Real.rpow_le_rpow hlog.le _ hA.le
      linarith
    have hbound : ∑ n ∈ B, |N2 y n - y * singular n| ≤
        max K 0 * (x : ℝ) ^ 2 * ((2 : ℝ) ^ A / Real.log (x : ℝ) ^ A) := by
      refine (hK y hy2).trans ?_
      gcongr
      exact le_max_left _ _
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < x / 8 by positivity)
    calc
      _ ≤ max K 0 * (x : ℝ) ^ 2 * ((2 : ℝ) ^ A / Real.log (x : ℝ) ^ A) :=
        hsum.trans hbound
      _ = (8 * max K 0 * (2 : ℝ) ^ A * x / Real.log x ^ A) * (x / 8) := by ring
  have hcover : W ⊆ block ((x : ℝ) / 4) ∪ block ((x : ℝ) / 3) := by
    intro n hn
    have hnI := mem_Icc.mp (mem_filter.mp hn).1
    have hnhi : (n : ℝ) ≤ x := by exact_mod_cast hnI.2
    have hnlo : (x : ℝ) < 2 * (n : ℝ) := by
      exact_mod_cast (show x < 2 * n by omega)
    rcases le_or_gt (n : ℝ) (3 * (x : ℝ) / 4) with hlo | hhi
    · exact mem_union_left _ (mem_filter.mpr ⟨hn, by linarith, by linarith⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn, by linarith, by linarith⟩)
  change (W.card : ℝ) ≤ _
  calc
    (W.card : ℝ) ≤ ((block ((x : ℝ) / 4) ∪ block ((x : ℝ) / 3)).card : ℝ) := by
      exact_mod_cast card_le_card hcover
    _ ≤ ((block ((x : ℝ) / 4)).card : ℝ) + ((block ((x : ℝ) / 3)).card : ℝ) := by
      exact_mod_cast card_union_le _ _
    _ ≤ _ := by
      have h4 := hblock ((x : ℝ) / 4) le_rfl (by linarith)
      have h3 := hblock ((x : ℝ) / 3) (by linarith) (by linarith)
      calc
        _ ≤ _ := add_le_add h4 h3
        _ = _ := by ring

end LeanLab.ExceptionalSet.BG2026
