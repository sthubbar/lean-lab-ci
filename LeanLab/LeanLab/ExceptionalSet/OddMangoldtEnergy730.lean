import LeanLab.ExceptionalSet.PintzAlthofer2026Major

/-!
The elementary odd part of the off window energy estimate.
The counting argument uses the prime power method of Pintz and Althöfer,
page 9, display 4.19, https://arxiv.org/abs/2610.15559.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort

open ArithmeticFunction Finset
open LeanLab.ExceptionalSet.PintzAlthofer2026 (RΛ)

/-- A uniform bound for the energy of the damped Mangoldt convolution at odd frequencies.
This supplies the off window short prime input. -/
theorem odd_mangoldt_energy :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (2 : ℝ) := by
  classical
  let K : ℝ := 432 / Real.log 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨2 * K ^ 2, by positivity, 2, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hX0 : (0 : ℝ) < X := by linarith
  let L := Real.log (X : ℝ)
  let U : ℝ := (X : ℝ) ^ (1 / 6 : ℝ)
  have hL0 : 0 ≤ L := Real.log_nonneg hX1
  have hU0 : 0 ≤ U := Real.rpow_nonneg hX0.le _
  have hlogU : L ≤ 6 * U := by
    have hl := Real.log_le_rpow_div hX0.le (by norm_num : 0 < (1 / 6 : ℝ))
    dsimp [L, U]
    linarith
  have hU3 : U ^ 3 = (X : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp [U]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    norm_num
  have hlog_over (n : ℕ) (hn : n ≤ X) : Λ n ≤ L := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simpa using hL0
    · exact vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hn))
  have hR_bound (n : ℕ) (hn : n ≤ X) (hodd : Odd n) :
      RΛ n ≤ K * (X : ℝ) ^ (1 / 2 : ℝ) := by
    have hn0 : 0 < n := by
      cases n with
      | zero => simp at hodd
      | succ k => exact Nat.succ_pos k
    let p : ℕ → Prop := fun u => Even u ∧ Λ u ≠ 0
    let s := (range (n + 1)).filter p
    let t := (range (n + 1)).filter (fun u => p (n - u))
    have hs_card : s.card ≤ Nat.log 2 n := by
      have hsub : s ⊆ (Icc 1 (Nat.log 2 n)).image (fun k => 2 ^ k) := by
        intro u hu
        obtain ⟨hun, hue, hΛ⟩ := mem_filter.mp hu
        have hu_le : u ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hun)
        obtain ⟨r, k, hr, hk, rfl⟩ := (isPrimePow_nat_iff u).mp
          (vonMangoldt_ne_zero_iff.mp hΛ)
        have h₂ : 2 ∣ r := Nat.prime_two.dvd_of_dvd_pow hue.two_dvd
        have hr₂ : 2 = r := (Nat.dvd_prime_two_le hr (by norm_num)).mp h₂
        subst r
        exact mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le (by norm_num) hu_le⟩, rfl⟩
      exact (card_le_card hsub).trans (card_image_le.trans (by rw [Nat.card_Icc]; omega))
    have ht_card : t.card = s.card := by
      apply card_bij (fun u _ => n - u)
      · intro u hu
        obtain ⟨hur, hup⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.sub_le n u; omega), hup⟩
      · intro u hu v hv huv
        have hu' := mem_range.mp ((mem_filter.mp hu).1)
        have hv' := mem_range.mp ((mem_filter.mp hv).1)
        omega
      · intro u hu
        obtain ⟨hur, hup⟩ := mem_filter.mp hu
        have hur' := mem_range.mp hur
        refine ⟨n - u, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
        simpa only [show n - (n - u) = u by omega] using hup
    have hterms : RΛ n ≤ 2 * (Nat.log 2 n : ℝ) * L ^ 2 := by
      unfold RΛ
      have hpt : ∀ u ∈ range (n + 1), Λ u * Λ (n - u) ≤
          (if p u then L ^ 2 else 0) + (if p (n - u) then L ^ 2 else 0) := by
        intro u hu
        have hun : u ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hu)
        by_cases hz : Λ u * Λ (n - u) = 0
        · rw [hz]
          positivity
        · have hb : Λ u * Λ (n - u) ≤ L ^ 2 := by
            rw [sq]
            exact mul_le_mul (hlog_over u (hun.trans hn))
              (hlog_over (n - u) ((Nat.sub_le n u).trans hn)) vonMangoldt_nonneg hL0
          have hparity : Even u ∨ Even (n - u) :=
            (Nat.even_or_odd u).elim Or.inl (fun hu => Or.inr (Nat.Odd.sub_odd hodd hu))
          rcases hparity with huv | huv
          · rw [ite_eq_left (show p u from ⟨huv, left_ne_zero_of_mul hz⟩)]
            split_ifs <;> linarith [sq_nonneg L]
          · rw [ite_eq_left (show p (n - u) from ⟨huv, right_ne_zero_of_mul hz⟩)]
            split_ifs <;> linarith [sq_nonneg L]
      have h := sum_le_sum hpt
      rw [sum_add_distrib, sum_ite, sum_ite] at h
      simp only [sum_const_zero, add_zero, sum_const, nsmul_eq_mul] at h
      change _ ≤ (s.card : ℝ) * L ^ 2 + (t.card : ℝ) * L ^ 2 at h
      rw [ht_card] at h
      have hc : (s.card : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hs_card
      nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg L)]
    have hlogN : (Nat.log 2 n : ℝ) ≤ L / Real.log 2 := by
      apply (le_div_iff₀ hlog2).2
      have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ X := by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega : n ≠ 0)).trans hn
      simpa only [Real.log_pow] using Real.log_le_log (by positivity) hpow
    calc
      _ ≤ 2 * (Nat.log 2 n : ℝ) * L ^ 2 := hterms
      _ ≤ 2 * (L / Real.log 2) * L ^ 2 := by gcongr
      _ = 2 / Real.log 2 * L ^ 3 := by ring
      _ ≤ 2 / Real.log 2 * (6 * U) ^ 3 := by gcongr
      _ = _ := by rw [mul_pow, hU3]; dsimp [K]; ring
  let E : ℤ → Prop := fun n => 0 ≤ n ∧ n ≤ (X : ℤ) ∧
    n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ))
  let v : ℤ → ℝ := fun n => (RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X)) ^ 2
  change (∑' n : ℤ, if E n then v n else 0) ≤ 2 * K ^ 2 * (X : ℝ) ^ (2 : ℝ)
  rw [Real.rpow_two]
  refine tsum_le_of_sum_le' (by positivity) fun S => ?_
  rw [← sum_filter]
  have hb (n : ℤ) (hn : n ∈ S.filter E) : v n ≤ K ^ 2 * (X : ℝ) := by
    obtain ⟨-, h0, hle, hpar⟩ := mem_filter.mp hn
    have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg h0
    have hnX : n.toNat ≤ X := by exact_mod_cast (show (n.toNat : ℤ) ≤ X by rwa [hcast])
    have hodd : Odd n.toNat := by
      apply Nat.not_even_iff_odd.1
      intro he
      exact hpar (mem_image.mpr ⟨n.toNat, mem_filter.mpr ⟨mem_range.mpr (by omega), he⟩, hcast⟩)
    have hr0 : 0 ≤ RΛ n.toNat := sum_nonneg fun _ _ =>
      mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
    have hE : Real.exp (-(n.toNat : ℝ) / X) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hX0.le
    have hr := (mul_le_of_le_one_right hr0 hE).trans (hR_bound n.toNat hnX hodd)
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ RΛ n.toNat * Real.exp (-(n.toNat : ℝ) / X)) hr 2
    have he : ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
      norm_num
    dsimp [v]
    simpa only [mul_pow, he] using hs
  have hc : (S.filter E).card ≤ X + 1 := by
    have hsub : S.filter E ⊆ Icc (0 : ℤ) (X : ℤ) := fun n hn =>
      mem_Icc.mpr ⟨(mem_filter.mp hn).2.1, (mem_filter.mp hn).2.2.1⟩
    refine (card_le_card hsub).trans ?_
    simp [Int.card_Icc]
  have hcR : ((S.filter E).card : ℝ) ≤ (X : ℝ) + 1 := by exact_mod_cast hc
  calc
    _ ≤ ∑ n ∈ S.filter E, K ^ 2 * (X : ℝ) := sum_le_sum hb
    _ = ((S.filter E).card : ℝ) * (K ^ 2 * (X : ℝ)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * (X : ℝ)) * (K ^ 2 * (X : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort
