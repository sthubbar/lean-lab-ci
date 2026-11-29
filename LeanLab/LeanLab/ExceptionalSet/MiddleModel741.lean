/-
Pintz and Althöfer page 8, displays 4.14 through 4.16. Middle frequency error energy.
AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.MiddleCoefficient741
import LeanLab.ExceptionalSet.SquaredCutoff741

namespace LeanLab.ExceptionalSet.MiddleModel741

open Finset Real AddCircle BG2026 BG2026.Decomp522a PintzAlthofer2026Model LeanLab.Routes.R5060

/-- Summing the two cutoff bounds gives the reconstruction energy through the square cutoff. -/
theorem middle_model (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ) then
        ‖((((if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ) *
            Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ) -
          fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n)‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 + ε) := by
  classical
  obtain ⟨C, hC, hc⟩ := MiddleCoefficient741.middle_coefficient (ε / 2) (by positivity)
  refine ⟨10 * C ^ 2, by positivity, 4, ?_⟩
  intro X hX
  have hx : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  let R := (X : ℝ) ^ (1 / 4 : ℝ)
  let Z := C * (X : ℝ) ^ (ε / 2)
  have hR : 1 ≤ R := Real.one_le_rpow h1 (by norm_num)
  have hRp : 0 < R := by linarith
  have hR4 : R ^ 4 = X := by dsimp [R]; rw [← Real.rpow_mul_natCast hx.le]; norm_num
  let L := X ^ 2 + 1
  let S := Ioc (X : ℤ) ((X ^ 2 : ℕ) : ℤ)
  let g (m : ℕ) := 2 * Z ^ 2 * (R ^ 4 * min 1 ((R ^ 6 / m) ^ 2) +
      R ^ 14 * (if X < m then 1 / (m : ℝ) ^ 2 else 0))
  have hg (m : ℕ) : 0 ≤ g m := by dsimp [g]; split_ifs <;> positivity
  rw [tsum_eq_sum (s := S) (fun n hn => by
    rw [if_neg (show ¬ ((X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ)) from fun h => hn (mem_Ioc.mpr h))])]
  have hinj : Set.InjOn Int.toNat S := by
    intro a ha b hb he
    have := (mem_Ioc.mp ha).1
    have := (mem_Ioc.mp hb).1
    omega
  have hmap : S.image Int.toNat ⊆ range L := by
    rintro _ hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    have := (mem_Ioc.mp hn).2
    dsimp [L]; apply mem_range.mpr; omega
  have hpt (n : ℤ) (hn : n ∈ S) :
      (if (X : ℤ) < n ∧ n ≤ ((X ^ 2 : ℕ) : ℤ) then
        ‖((((if Even n.toNat then Sing n.toNat else 0) * (n.toNat : ℝ) *
            Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ) - fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n)‖ ^ 2 else 0)
        ≤ g n.toNat := by
    have hnI := mem_Ioc.mp hn
    rw [if_pos hnI, norm_sub_rev]
    let m := n.toNat
    have hm0 : 1 ≤ m := by dsimp [m]; omega
    have hmX : X < m := by dsimp [m]; omega
    have hm2 : m ≤ X ^ 2 := by dsimp [m]; omega
    have he : (m : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hseries : (∑' q : ℕ, bS m q) = if Even m then Sing m else 0 := by
      by_cases h : Even m
      · simpa [h] using singular_series_eq m hm0 h
      · simpa [h] using OddSeries741.odd_singular_series_zero m (Nat.not_even_iff_odd.mp h)
    have hh := hc X m hX hm0 hm2
    let A := if Even m then Sing m else 0
    have hmainEq : Real.exp (-(m : ℝ) / X) * (m : ℝ) * A = A * (m : ℝ) * Real.exp (-(m : ℝ) / X) := by ring
    rw [hseries, he, hmainEq] at hh
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hh 2
    apply hpow.trans
    let u := min (R ^ 2) (R ^ 8 / m)
    let v := R ^ 7 / m
    have hu : u ^ 2 ≤ R ^ 4 * min 1 ((R ^ 6 / m) ^ 2) := by
      rw [mul_min_of_nonneg _ _ (by positivity)]
      have hu0 : 0 ≤ u := by dsimp [u]; positivity
      apply le_min
      · exact (pow_le_pow_left₀ hu0 (min_le_left _ _) 2).trans_eq (by ring)
      · exact (pow_le_pow_left₀ hu0 (min_le_right _ _) 2).trans_eq (by ring)
    have hv : v ^ 2 = R ^ 14 * (1 / (m : ℝ) ^ 2) := by dsimp [v]; ring
    change (Z * (u + v)) ^ 2 ≤ g m
    dsimp only [g]; rw [if_pos hmX]
    have hs : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
    calc _ = Z ^ 2 * (u + v) ^ 2 := mul_pow ..
      _ ≤ Z ^ 2 * (2 * (u ^ 2 + v ^ 2)) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ ≤ _ := by rw [hv]; nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg Z)]
  apply (sum_le_sum_of_injOn Int.toNat hinj hmap hpt (fun m _ _ => hg m)).trans
  have hmin := SquaredCutoff741.squared_cutoff_sum L (one_le_pow₀ hR : 1 ≤ R ^ 6)
  have htail := (DQLemma9.partial_inv_sq_l9 X L).trans (one_div_le_one_div_of_le hx (by linarith : (X : ℝ) ≤ X + 1 / 2))
  have hcalc : R ^ 14 * (1 / (X : ℝ)) = R ^ 10 := by rw [← hR4]; field_simp <;> ring
  have hZ : Z ^ 2 = C ^ 2 * (X : ℝ) ^ ε := by
    dsimp [Z]; rw [mul_pow, ← Real.rpow_mul_natCast hx.le]; push_cast; congr 2; ring
  have hx10 : R ^ 10 = (X : ℝ) ^ (5 / 2 : ℝ) := by
    dsimp [R]; rw [← Real.rpow_mul_natCast hx.le]; norm_num
  dsimp only [g]
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
  calc _ ≤ 2 * Z ^ 2 * (R ^ 4 * (4 * R ^ 6) + R ^ 14 * (1 / (X : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hmin (by positivity))
            (mul_le_mul_of_nonneg_left htail (by positivity))) (by positivity)
    _ = 10 * Z ^ 2 * R ^ 10 := by rw [hcalc]; ring
    _ = _ := by rw [hZ, hx10, Real.rpow_add hx]; ring

#print axioms middle_model

end LeanLab.ExceptionalSet.MiddleModel741
