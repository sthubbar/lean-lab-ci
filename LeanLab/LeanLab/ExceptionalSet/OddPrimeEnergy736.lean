import LeanLab.ExceptionalSet.PintzAlthofer2026Major

/-!
The odd prime energy leaf for the off-window estimate.
The coefficient model is from Pintz 2026 and the short odd range is
the deduction used in ExceptionalSet SPLIT_s6_leaf_ofw_short.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Filter Finset ArithmeticFunction Asymptotics
open scoped ArithmeticFunction
open LeanLab.ExceptionalSet.PintzAlthofer2026 (RΛ)

/-- For odd n at most X, the power-of-two summand gives a quadratic logarithmic bound. -/
theorem odd_RΛ_le (X n : ℕ) (hX : 1 ≤ X) (hn : n ≤ X) (hodd : Odd n) :
    RΛ n ≤ 2 * Real.log (X : ℝ) ^ 2 := by
  let T := (Icc 1 (Nat.log 2 X)).image (fun k : ℕ => (2 : ℕ) ^ k)
  let L := Real.log (X : ℝ)
  have hL : 0 ≤ L := Real.log_natCast_nonneg X
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΛ (a : ℕ) (ha : a ≤ X) : Λ a ≤ L := by
    rcases Nat.eq_zero_or_pos a with rfl | hpos
    · simpa using hL
    · exact vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast ha))
  have hp2 (a : ℕ) (ha : a ≤ X) (he : Even a) (h₀ : Λ a ≠ 0) :
      a ∈ T ∧ Λ a = Real.log 2 := by
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff a).mp (vonMangoldt_ne_zero_iff.mp h₀)
    have htwo : p = 2 := (Nat.prime_eq_prime_of_dvd_pow Nat.prime_two hp he.two_dvd).symm
    subst htwo
    constructor
    · exact mem_image_of_mem _ (mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le (by decide) ha⟩)
    · rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime Nat.prime_two]
      norm_num
  let A : ℕ → ℝ := fun a => if a ∈ T then Real.log 2 * L else 0
  have hA (a : ℕ) : 0 ≤ A a := by dsimp [A]; split <;> positivity
  have hterm (u : ℕ) (hu : u ∈ range (n + 1)) :
      Λ u * Λ (n - u) ≤ A u + A (n - u) := by
    have hu' : u ≤ n := by simpa [Nat.lt_succ_iff] using mem_range.mp hu
    by_cases hz : Λ u * Λ (n - u) = 0
    · rw [hz]; positivity
    have hu0 : Λ u ≠ 0 := left_ne_zero_of_mul hz
    have hv0 : Λ (n - u) ≠ 0 := right_ne_zero_of_mul hz
    have hsum : u + (n - u) = n := by omega
    by_cases he : Even u
    · obtain ⟨hm, hl⟩ := hp2 u (hu'.trans hn) he hu0
      have hmul : Λ u * Λ (n - u) ≤ Real.log 2 * L := by
        rw [hl]
        exact mul_le_mul_of_nonneg_left (hΛ _ ((Nat.sub_le n u).trans hn)) hlog2.le
      exact hmul.trans (by simp only [A, ite_eq_left hm]; linarith [hA (n - u)])
    · have hv : Even (n - u) := by
        exact (Nat.odd_add.mp (by simpa only [hsum] using hodd)).mp ((Nat.not_even_iff_odd).mp he)
      obtain ⟨hm, hl⟩ := hp2 (n - u) ((Nat.sub_le n u).trans hn) hv hv0
      have hmul : Λ u * Λ (n - u) ≤ Real.log 2 * L := by
        rw [hl, mul_comm (Real.log 2)]
        exact mul_le_mul_of_nonneg_right (hΛ u (hu'.trans hn)) hlog2.le
      exact hmul.trans (by simp only [A, ite_eq_left hm]; linarith [hA u])
  have hreflect : (∑ u ∈ range (n + 1), A (n - u)) = ∑ u ∈ range (n + 1), A u := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect A (n + 1)
  have hvalid : ((range (n + 1)).filter (fun u => u ∈ T)).card ≤ Nat.log 2 X :=
    (card_le_card (fun u h => (mem_filter.mp h).2)).trans
      (card_image_le.trans (by simp))
  have hlog : ((Nat.log 2 X : ℕ) : ℝ) * Real.log 2 ≤ L := by
    have hp : (2 : ℝ) ^ Nat.log 2 X ≤ X := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
    have := Real.log_le_log (by positivity) hp
    simpa [Real.log_pow, L] using this
  have hAsum : (∑ u ∈ range (n + 1), A u) ≤ L ^ 2 := by
    have hcast : (((range (n + 1)).filter (fun u => u ∈ T)).card : ℝ) ≤ Nat.log 2 X := by
      exact_mod_cast hvalid
    calc
      _ = (((range (n + 1)).filter (fun u => u ∈ T)).card : ℝ) * (Real.log 2 * L) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.log 2 X : ℝ) * (Real.log 2 * L) :=
        mul_le_mul_of_nonneg_right hcast (by positivity)
      _ = ((Nat.log 2 X : ℝ) * Real.log 2) * L := by ring
      _ ≤ L ^ 2 := by simpa only [pow_two] using mul_le_mul_of_nonneg_right hlog hL
  calc
    RΛ n ≤ ∑ u ∈ range (n + 1), (A u + A (n - u)) := Finset.sum_le_sum hterm
    _ = 2 * (∑ u ∈ range (n + 1), A u) := by rw [sum_add_distrib, hreflect]; ring
    _ ≤ _ := by gcongr

/-- The damped odd coefficient energy on the short window is bounded by a quadratic power. -/
theorem leaf_ofw_short_primes_exact :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (2 : ℝ) := by
  classical
  have hlog_asym : (fun x : ℝ => Real.log x ^ 4) =o[atTop] fun x => x := by
    simpa [Real.rpow_natCast] using
      (isLittleO_log_rpow_rpow_atTop (r := ((4 : ℕ) : ℝ)) (s := (1 : ℝ)) (by norm_num))
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ X : ℕ in atTop, Real.log (X : ℝ) ^ 4 ≤ X := by
    filter_upwards [hn.eventually hlog_asym.eventuallyLE] with X hX
    simpa only [Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ X by positivity),
      abs_of_nonneg (by positivity : 0 ≤ Real.log (X : ℝ) ^ 4)] using hX
  obtain ⟨X₁,h₁⟩ := eventually_atTop.mp hev
  refine ⟨8, by norm_num, max X₁ 1, fun X hX => ?_⟩
  have hX1 : 1 ≤ X := by omega
  have hXl : Real.log (X : ℝ) ^ 4 ≤ X := h₁ X (by omega)
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  let s := (range (X + 1)).image (fun k : ℕ => (k : ℤ))
  let f : ℤ → ℝ := fun n => if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
      n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
      (RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X)) ^ 2 else 0
  change (∑' n, f n) ≤ _
  have hs (n : ℤ) (hn₀ : 0 ≤ n) (hnX : n ≤ (X : ℤ)) : n ∈ s := by
    have hcast := Int.toNat_of_nonneg hn₀
    have hle : n.toNat ≤ X := by omega
    exact mem_image.mpr ⟨n.toNat, mem_range.mpr (by omega), hcast⟩
  have hz (n : ℤ) (hns : n ∉ s) : f n = 0 := by
    dsimp only [f]
    split
    · rename_i hh
      exact (hns (hs n hh.1 hh.2.1)).elim
    · rfl
  rw [tsum_eq_sum hz, Real.rpow_two]
  have hf (n : ℤ) : f n ≤ 4 * Real.log (X : ℝ) ^ 4 := by
    dsimp only [f]
    split
    · rename_i hh
      obtain ⟨hn0, hnX, hnodd⟩ := hh
      have hcast := Int.toNat_of_nonneg hn0
      have hnX' : n.toNat ≤ X := by omega
      have he : Odd n.toNat := by
        apply Nat.not_even_iff_odd.mp
        intro h
        exact hnodd (mem_image.mpr ⟨_, mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩, hcast⟩)
      have hR := odd_RΛ_le X n.toNat hX1 hnX' he
      have hR0 : 0 ≤ RΛ n.toNat := Finset.sum_nonneg (fun _ _ =>
        mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)
      have hexp : Real.exp (-(n.toNat : ℝ) / X) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
      calc
        _ ≤ (2 * Real.log (X : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity)
            ((mul_le_of_le_one_right hR0 hexp).trans hR) 2
        _ = _ := by ring
    · positivity
  have hcard : (s.card : ℝ) ≤ 2 * X := by
    have h : s.card ≤ X + 1 := Finset.card_image_le.trans (by simp)
    have h' : (s.card : ℝ) ≤ X + 1 := by exact_mod_cast h
    linarith
  calc
    _ ≤ ∑ n ∈ s, 4 * Real.log (X : ℝ) ^ 4 := sum_le_sum (fun n _ => hf n)
    _ = (s.card : ℝ) * (4 * Real.log (X : ℝ) ^ 4) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * (X : ℝ)) * (4 * X) := by gcongr
    _ = _ := by ring

example : RΛ 9 ≤ 2 * Real.log (10 : ℝ) ^ 2 :=
  odd_RΛ_le 10 9 (by decide) (by decide) (by decide)

end LeanLab.ExceptionalSet.Task736
