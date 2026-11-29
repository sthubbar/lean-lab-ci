import LeanLab.ExceptionalSet.PintzAlthofer2026Major

namespace LeanLab.ExceptionalSet

open Finset ArithmeticFunction
open LeanLab.ExceptionalSet.PintzAlthofer2026 (RΛ)

/-- The odd frequency case in Bhowmik and Grimmelt 2026 page 4, display 2.2.
In the von Mangoldt convolution one even input contributes only at a power of two.
AI wrote the Lean code. Goldbach is open. -/
theorem odd_prime_power_energy732 :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0) ≤ C * (X : ℝ) ^ (2 : ℝ) := by
  classical
  have hRnonneg (n : ℕ) : 0 ≤ RΛ n :=
    sum_nonneg fun _ _ => mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  have hodd (n : ℕ) (hn : ¬ Even n) : RΛ n ≤ 2 * Real.log n ^ 2 := by
    have hn0 : 0 < n := by
      by_contra! h
      have hz : n = 0 := by omega
      subst n
      exact hn (by decide)
    have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hL (u : ℕ) (hu : u ≤ n) : Λ u ≤ Real.log n := by
      rcases Nat.eq_zero_or_pos u with rfl | h
      · simpa using hlog0
      exact vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hu))
    let g : ℕ → ℝ := fun u => if Even u then Λ u else 0
    let S := (range (n + 1)).filter fun u => Even u ∧ Λ u ≠ 0
    have hS : S ⊆ (2 ^ Nat.log 2 n : ℕ).divisors := by
      intro u hu
      obtain ⟨hun, heu, hΛ⟩ := mem_filter.mp hu
      obtain ⟨p, k, hp, _, rfl⟩ := (isPrimePow_nat_iff u).1 (vonMangoldt_ne_zero_iff.1 hΛ)
      have h2p : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.1 heu)
      have hp2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2p
      subst p
      have hk := Nat.le_log_of_pow_le (by decide : 1 < 2)
        (Nat.lt_succ_iff.mp (mem_range.mp hun))
      exact Nat.mem_divisors.mpr ⟨pow_dvd_pow 2 hk, by positivity⟩
    have hgsum : ∑ u ∈ range (n + 1), g u ≤ Real.log n := by
      calc _ = ∑ u ∈ S, Λ u := by
             dsimp only [S]
             rw [sum_filter]
             refine sum_congr rfl fun u _ => ?_
             by_cases h : Even u <;> by_cases hz : Λ u = 0 <;> simp [g, h, hz]
        _ ≤ ∑ u ∈ (2 ^ Nat.log 2 n : ℕ).divisors, Λ u :=
             sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => vonMangoldt_nonneg
        _ = Real.log ((2 ^ Nat.log 2 n : ℕ) : ℝ) := vonMangoldt_sum
        _ ≤ Real.log n := Real.log_le_log (by positivity)
             (by exact_mod_cast Nat.pow_log_le_self 2 hn0.ne')
    have hpoint : ∀ u ∈ range (n + 1), Λ u * Λ (n - u) ≤ Real.log n * g u + Real.log n * g (n - u) := by
      intro u hu
      have hu' := Nat.lt_succ_iff.mp (mem_range.mp hu)
      have hg v : 0 ≤ g v := by by_cases h : Even v <;> simp [g, h]
      by_cases h : Even u
      · have hmul := mul_le_mul_of_nonneg_left (hL (n - u) (Nat.sub_le _ _)) (vonMangoldt_nonneg (n := u))
        rw [show g u = Λ u by simp [g, h]]
        nlinarith [mul_nonneg hlog0 (hg (n - u))]
      · have h' : Even (n - u) := by
          simp only [Nat.even_iff] at hn h ⊢
          omega
        have hmul := mul_le_mul_of_nonneg_right (hL u hu') (vonMangoldt_nonneg (n := n - u))
        rw [show g (n - u) = Λ (n - u) by simp [g, h']]
        nlinarith [mul_nonneg hlog0 (hg u)]
    unfold RΛ
    refine (sum_le_sum hpoint).trans ?_
    have href : ∑ u ∈ range (n + 1), g (n - u) = ∑ u ∈ range (n + 1), g u := by
      simpa only [Nat.add_sub_cancel] using sum_range_reflect g (n + 1)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, href]
    nlinarith [mul_le_mul_of_nonneg_left hgsum hlog0]
  refine ⟨2048, by norm_num, 1, ?_⟩
  intro X hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  let w : ℤ → ℝ := fun n => if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
      n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
    (RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X)) ^ 2 else 0
  change (∑' n : ℤ, w n) ≤ _
  have hout (n : ℤ) (hn : n ∉ Icc (0 : ℤ) X) : w n = 0 := by
    dsimp [w]
    apply ite_eq_right
    exact fun h => hn (mem_Icc.mpr ⟨h.1, h.2.1⟩)
  rw [tsum_eq_sum hout]
  have hterm (n : ℤ) : w n ≤ 1024 * (X : ℝ) := by
    simp only [w]
    split_ifs with hn
    · have hnt : n.toNat ≤ X := by omega
      have hnot : ¬ Even n.toNat := by
        intro he
        apply hn.2.2
        exact mem_image.mpr ⟨n.toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩, Int.toNat_of_nonneg hn.1⟩
      have hnpos : (0 : ℝ) < n.toNat := by
        exact_mod_cast (show 0 < n.toNat from Nat.pos_of_ne_zero fun hz => hnot (by rw [hz]; decide))
      have hlog0 : 0 ≤ Real.log n.toNat := Real.log_natCast_nonneg _
      have hl : Real.log n.toNat ≤ Real.log X := Real.log_le_log hnpos (by exact_mod_cast hnt)
      have hR : RΛ n.toNat ≤ 2 * Real.log X ^ 2 := (hodd _ hnot).trans (by nlinarith)
      have he : Real.exp (-(n.toNat : ℝ) / X) ≤ 1 := Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hX0.le)
      have hlX : Real.log X ≤ 4 * (X : ℝ) ^ (1 / 4 : ℝ) := by
        have h := Real.log_natCast_le_rpow_div X (show (0 : ℝ) < 1 / 4 by norm_num)
        convert h using 1; ring
      have hp : ((X : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = X := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
        norm_num
      calc _ ≤ (RΛ n.toNat) ^ 2 := by
             have h := mul_le_mul_of_nonneg_left he (hRnonneg n.toNat)
             rw [mul_one] at h
             exact pow_le_pow_left₀ (mul_nonneg (hRnonneg _) (Real.exp_pos _).le) h 2
        _ ≤ (2 * Real.log X ^ 2) ^ 2 := pow_le_pow_left₀ (hRnonneg _) hR _
        _ = 4 * Real.log X ^ 4 := by ring
        _ ≤ 4 * (4 * (X : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
             mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlX _) (by norm_num)
        _ = 1024 * X := by rw [mul_pow, hp]; norm_num; ring
    · positivity
  calc _ ≤ ∑ _ ∈ Icc (0 : ℤ) X, 1024 * (X : ℝ) := sum_le_sum fun n _ => hterm n
    _ = (X + 1 : ℝ) * (1024 * (X : ℝ)) := by
         rw [sum_const, Int.card_Icc, sub_zero, nsmul_eq_mul]
         norm_cast
    _ ≤ _ := by rw [Real.rpow_two]; nlinarith

end LeanLab.ExceptionalSet
