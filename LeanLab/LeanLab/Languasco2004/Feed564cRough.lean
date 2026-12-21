/-
Jia 1996 Lemma 27, pages 281 and 282, with Lemma 21 on page 262 and display 40 on page 261.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
Split of Decomp564c.rough12_to_integral into cited LEAF steps, burst-20261122.
The Buchstab leaves and the generic assembly are shared from Feed564bRough.
The parent statement is proved below from the leaves, CONDITIONAL ON the open leaves
and on nothing else.
-/
import LeanLab.Languasco2004.Feed564bRough
import LeanLab.Languasco2004.ModelCount583

namespace LeanLab.Languasco2004.Feed564cRough
open Finset Real Decomp279a Decomp316c Model564 RemainderData564 Feed564bRough
noncomputable section
attribute [local instance] Classical.propDecidable

private lemma roughCount_eq_sum_roughIndicator (Y : ℝ) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p) :
    (roughCount Y (p * q) q : ℝ) =
      ∑ m ∈ Ioc ⌊Y / ((p : ℝ) * q)⌋₊ ⌊2 * Y / ((p : ℝ) * q)⌋₊,
        LeanLab.BHP1997.Task308.roughIndicator m q := by
  have hd0 : 0 < p * q := Nat.mul_pos hp.pos hq.pos
  have hrough : ∀ r : ℕ, r.Prime → (r : ℝ) < (q : ℝ) → ¬ r ∣ p * q := by
    intro r hr hrq hrd
    have hrq' : r < q := by exact_mod_cast hrq
    rcases hr.dvd_mul.mp hrd with hrp | hrq2
    · have he : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      omega
    · have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq2
      omega
  let L := ⌊Y⌋₊
  let U := ⌊2 * Y⌋₊
  have hcard : roughCount Y (p * q) q =
      ((Ioc (L / (p * q)) (U / (p * q))).filter
        (fun m => ∀ r : ℕ, r.Prime → (r : ℝ) < (q : ℕ) → ¬ r ∣ m)).card := by
    unfold roughCount
    -- bijection a = m * (p*q)
    symm
    apply Finset.card_bij (fun m _ => m * (p * q))
    · intro m hm
      obtain ⟨hmI, hmR⟩ := mem_filter.mp hm
      obtain ⟨hL, hU⟩ := mem_Ioc.mp hmI
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd0).mp hL,
        (Nat.le_div_iff_mul_le hd0).mp hU⟩, dvd_mul_left (p * q) m, ?_⟩
      intro r hr hrz hrd
      rcases hr.dvd_mul.mp hrd with hrm | hrd'
      · exact hmR r hr hrz hrm
      · exact hrough r hr hrz hrd'
    · intro m hm k hk hmk
      exact Nat.eq_of_mul_eq_mul_right hd0 hmk
    · intro a ha
      obtain ⟨haI, hda, haR⟩ := mem_filter.mp ha
      obtain ⟨m, rfl⟩ := hda
      refine ⟨m, mem_filter.mpr ⟨?_, ?_⟩, Nat.mul_comm m (p * q)⟩
      · apply mem_Ioc.mpr
        constructor
        · apply (Nat.div_lt_iff_lt_mul hd0).mpr
          simpa only [Nat.mul_comm] using (mem_Ioc.mp haI).1
        · apply (Nat.le_div_iff_mul_le hd0).mpr
          simpa only [Nat.mul_comm] using (mem_Ioc.mp haI).2
      · intro r hr hrz hrm
        exact haR r hr hrz (dvd_mul_of_dvd_right hrm (p * q))
  have hfloor1 : L / (p * q) = ⌊Y / ((p : ℝ) * q)⌋₊ := by
    dsimp [L]
    have hcast : ((p * q : ℕ) : ℝ) = (p : ℝ) * q := by push_cast; ring
    rw [← hcast]
    exact (Nat.floor_div_natCast Y (p * q)).symm
  have hfloor2 : U / (p * q) = ⌊2 * Y / ((p : ℝ) * q)⌋₊ := by
    dsimp [U]
    have hcast : ((p * q : ℕ) : ℝ) = (p : ℝ) * q := by push_cast; ring
    rw [← hcast]
    exact (Nat.floor_div_natCast (2 * Y) (p * q)).symm
  rw [hcard, hfloor1, hfloor2]
  have hset : ((Ioc ⌊Y / ((p : ℝ) * q)⌋₊ ⌊2 * Y / ((p : ℝ) * q)⌋₊).filter
      (fun m => ∀ r : ℕ, r.Prime → (r : ℝ) < (q : ℕ) → ¬ r ∣ m)) =
      Sieve565.sieved (Ioc ⌊Y / ((p : ℝ) * q)⌋₊ ⌊2 * Y / ((p : ℝ) * q)⌋₊) 1 (q : ℝ) := by
    ext m
    simp only [Sieve565.sieved, mem_filter]
    constructor
    · rintro ⟨hm, hR⟩
      refine ⟨hm, ?_⟩
      intro r hr hrz hr1 hrm
      exact hR r hr hrz hrm
    · rintro ⟨hm, hR⟩
      refine ⟨hm, ?_⟩
      intro r hr hrz hrm
      exact hR r hr hrz (by exact hr.not_dvd_one) hrm
  rw [hset]
  rw [ModelCount583.rough_indicator_sum_eq_sieved_card]

private lemma regionIndex_prop {Y : ℝ} {p q : ℕ} (h : regionIndex Y p q ≠ 0) :
    regionIndex Y p q ∈ Icc 1 69 ∧
      Y ^ (regionData (regionIndex Y p q) 0 : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ Y ^ (regionData (regionIndex Y p q) 1 : ℝ) ∧
      (p : ℝ) ^ (regionData (regionIndex Y p q) 2 : ℝ) *
          Y ^ (regionData (regionIndex Y p q) 3 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < (p : ℝ) ^ (regionData (regionIndex Y p q) 4 : ℝ) *
          Y ^ (regionData (regionIndex Y p q) 5 : ℝ) := by
  have hpos : regionIndex Y p q ≠ 0 := h
  unfold regionIndex at hpos
  split_ifs at hpos with hh
  · have hval : regionIndex Y p q = Nat.find hh := by
      unfold regionIndex
      exact dif_pos hh
    rw [hval]
    simpa using Nat.find_spec hh
  · exact absurd rfl hpos

private lemma rpow_lt_of_log_lt {Y x a : ℝ} (hY : 0 < Y) (hx : 0 < x)
    (h : a * Real.log Y < Real.log x) : Y ^ a < x := by
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hY a) hx, Real.log_rpow hY]
  exact h

private lemma le_rpow_of_log_le {Y x a : ℝ} (hY : 0 < Y) (hx : 0 < x)
    (h : Real.log x ≤ a * Real.log Y) : x ≤ Y ^ a := by
  rw [← Real.log_le_log_iff hx (Real.rpow_pos_of_pos hY a), Real.log_rpow hY]
  exact h


private lemma region_bounds_53 {Y : ℝ} (hY : 1 < Y) {p q : ℕ}
    (h53 : regionIndex Y p q = 53) :
        0 < (p : ℝ) ∧ 0 < (q : ℝ) ∧
      (2 / 5 : ℝ) * Real.log Y < Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ (281 / 570 : ℝ) * Real.log Y ∧
      (1 / 10 : ℝ) * Real.log Y < Real.log (q : ℝ) ∧
      Real.log (q : ℝ) ≤ (1 / 6 : ℝ) * Real.log Y ∧
      (97 / 285 : ℝ) * Real.log Y ≤ Real.log (Y / ((p : ℝ) * q)) ∧
      (2 : ℝ) < Real.log (Y / ((p : ℝ) * q)) / Real.log (q : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hne : regionIndex Y p q ≠ 0 := by rw [h53]; norm_num
  have hspec := regionIndex_prop hne
  rw [h53] at hspec
  have hspec' : Y ^ (3397 / 7830 : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ Y ^ (4 / 9 : ℝ) ∧
      (p : ℝ) ^ (-35 / 12 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < (p : ℝ) ^ (-29 / 10 : ℝ) * Y ^ (17 / 12 : ℝ) := by
    simpa [regionData] using hspec
  obtain ⟨hpLo, hpHi, hqLo, hqHi⟩ := hspec'
  have hp0 : 0 < (p : ℝ) := lt_trans (Real.rpow_pos_of_pos hY0 _) hpLo
  have hpRpow0 : 0 < (p : ℝ) ^ (-35 / 12 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hYp0 : 0 < Y ^ (17 / 12 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hq0 : 0 < (q : ℝ) := lt_trans (mul_pos hpRpow0 hYp0) hqLo
  have hpl : (3397 / 7830 : ℝ) * Real.log Y < Real.log (p : ℝ) := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) hpLo
    rwa [Real.log_rpow hY0] at h
  have hpu : Real.log (p : ℝ) ≤ (4 / 9 : ℝ) * Real.log Y := by
    have h := Real.log_le_log hp0 hpHi
    rwa [Real.log_rpow hY0] at h
  have hql : (-35 / 12 : ℝ) * Real.log (p : ℝ) + (17 / 12 : ℝ) * Real.log Y <
      Real.log (q : ℝ) := by
    have h := Real.log_lt_log (mul_pos hpRpow0 hYp0) hqLo
    rw [Real.log_mul hpRpow0.ne' hYp0.ne', Real.log_rpow hp0, Real.log_rpow hY0] at h
    linarith
  have hqu : Real.log (q : ℝ) <
      (-29 / 10 : ℝ) * Real.log (p : ℝ) + (17 / 12 : ℝ) * Real.log Y := by
    have hq'0 : 0 < (p : ℝ) ^ (-29 / 10 : ℝ) * Y ^ (17 / 12 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hp0 _) hYp0
    have h := Real.log_lt_log hq0 hqHi
    rw [Real.log_mul (Real.rpow_pos_of_pos hp0 _).ne' hYp0.ne',
      Real.log_rpow hp0, Real.log_rpow hY0] at h
    linarith
  have hpl2 : (2 / 5 : ℝ) * Real.log Y < Real.log (p : ℝ) := by
    have hc : (2 / 5 : ℝ) < (3397 / 7830 : ℝ) := by norm_num
    have := mul_lt_mul_of_pos_right hc hL
    linarith
  have hpu2 : Real.log (p : ℝ) ≤ (281 / 570 : ℝ) * Real.log Y := by
    have hc : (4 / 9 : ℝ) ≤ (281 / 570 : ℝ) := by norm_num
    have := mul_le_mul_of_nonneg_right hc hL.le
    linarith
  have hql2 : (1 / 10 : ℝ) * Real.log Y < Real.log (q : ℝ) := by
    have h1 : (-35 / 12 : ℝ) * Real.log (p : ℝ) ≥
        (-35 / 12 : ℝ) * ((4 / 9 : ℝ) * Real.log Y) :=
      mul_le_mul_of_nonpos_left hpu (by norm_num)
    have h2 : (-35 / 12 : ℝ) * ((4 / 9 : ℝ) * Real.log Y) +
        (17 / 12 : ℝ) * Real.log Y = (13 / 108 : ℝ) * Real.log Y := by ring
    have hc : (1 / 10 : ℝ) < (13 / 108 : ℝ) := by norm_num
    have h3 : (1 / 10 : ℝ) * Real.log Y < (13 / 108 : ℝ) * Real.log Y :=
      mul_lt_mul_of_pos_right hc hL
    linarith
  have hqu2 : Real.log (q : ℝ) ≤ (1 / 6 : ℝ) * Real.log Y := by
    have h1 : (-29 / 10 : ℝ) * Real.log (p : ℝ) ≤
        (-29 / 10 : ℝ) * ((3397 / 7830 : ℝ) * Real.log Y) := by
      have h := mul_le_mul_of_nonpos_left hpl.le (by norm_num : (-29 / 10 : ℝ) ≤ 0)
      simpa [mul_comm] using h
    have h2 : (-29 / 10 : ℝ) * ((3397 / 7830 : ℝ) * Real.log Y) +
        (17 / 12 : ℝ) * Real.log Y = (107 / 675 : ℝ) * Real.log Y := by ring
    have hc : (107 / 675 : ℝ) ≤ (1 / 6 : ℝ) := by norm_num
    have h3 : (107 / 675 : ℝ) * Real.log Y ≤ (1 / 6 : ℝ) * Real.log Y :=
      mul_le_mul_of_nonneg_right hc hL.le
    linarith
  have hqpos : 0 < Real.log (q : ℝ) := by linarith
  have htlog : Real.log (Y / ((p : ℝ) * q)) =
      Real.log Y - Real.log (p : ℝ) - Real.log (q : ℝ) := by
    rw [Real.log_div hY0.ne' (mul_pos hp0 hq0).ne',
      Real.log_mul hp0.ne' hq0.ne']
    ring
  have htlow : (97 / 285 : ℝ) * Real.log Y ≤
      Real.log (Y / ((p : ℝ) * q)) := by
    rw [htlog]
    linarith
  have hupper : (2 : ℝ) <
      Real.log (Y / ((p : ℝ) * q)) / Real.log (q : ℝ) := by
    rw [lt_div_iff₀ hqpos]
    have h1 : (1 / 3 : ℝ) * Real.log Y < (97 / 285 : ℝ) * Real.log Y := by
      have hc : (1 / 3 : ℝ) < (97 / 285 : ℝ) := by norm_num
      exact mul_lt_mul_of_pos_right hc hL
    have h2 : 2 * Real.log (q : ℝ) ≤ (1 / 3 : ℝ) * Real.log Y := by linarith
    linarith
  exact ⟨hp0, hq0, hpl2, hpu2, hql2, hqu2, htlow, hupper⟩

private lemma region_bounds_66 {Y : ℝ} (hY : 1 < Y) {p q : ℕ}
    (h66 : regionIndex Y p q = 66) :
        0 < (p : ℝ) ∧ 0 < (q : ℝ) ∧
      (2 / 5 : ℝ) * Real.log Y < Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ (281 / 570 : ℝ) * Real.log Y ∧
      (1 / 10 : ℝ) * Real.log Y < Real.log (q : ℝ) ∧
      Real.log (q : ℝ) ≤ (1 / 6 : ℝ) * Real.log Y ∧
      (97 / 285 : ℝ) * Real.log Y ≤ Real.log (Y / ((p : ℝ) * q)) ∧
      (2 : ℝ) < Real.log (Y / ((p : ℝ) * q)) / Real.log (q : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hne : regionIndex Y p q ≠ 0 := by rw [h66]; norm_num
  have hspec := regionIndex_prop hne
  rw [h66] at hspec
  have hspec' : Y ^ (211 / 432 : ℝ) < (p : ℝ) ∧
      (p : ℝ) ≤ Y ^ (281 / 570 : ℝ) ∧
      (p : ℝ) ^ (-58 / 9 : ℝ) * Y ^ (89 / 27 : ℝ) < (q : ℝ) ∧
      (q : ℝ) < (p : ℝ) ^ (-70 / 11 : ℝ) * Y ^ (36 / 11 : ℝ) := by
    simpa [regionData] using hspec
  obtain ⟨hpLo, hpHi, hqLo, hqHi⟩ := hspec'
  have hp0 : 0 < (p : ℝ) := lt_trans (Real.rpow_pos_of_pos hY0 _) hpLo
  have hpRpow0 : 0 < (p : ℝ) ^ (-58 / 9 : ℝ) := Real.rpow_pos_of_pos hp0 _
  have hYp0 : 0 < Y ^ (89 / 27 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hYp36 : 0 < Y ^ (36 / 11 : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hq0 : 0 < (q : ℝ) := lt_trans (mul_pos hpRpow0 hYp0) hqLo
  have hpl : (211 / 432 : ℝ) * Real.log Y < Real.log (p : ℝ) := by
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) hpLo
    rwa [Real.log_rpow hY0] at h
  have hpu : Real.log (p : ℝ) ≤ (281 / 570 : ℝ) * Real.log Y := by
    have h := Real.log_le_log hp0 hpHi
    rwa [Real.log_rpow hY0] at h
  have hql : (-58 / 9 : ℝ) * Real.log (p : ℝ) + (89 / 27 : ℝ) * Real.log Y <
      Real.log (q : ℝ) := by
    have h := Real.log_lt_log (mul_pos hpRpow0 hYp0) hqLo
    rw [Real.log_mul hpRpow0.ne' hYp0.ne', Real.log_rpow hp0, Real.log_rpow hY0] at h
    linarith
  have hqu : Real.log (q : ℝ) <
      (-70 / 11 : ℝ) * Real.log (p : ℝ) + (36 / 11 : ℝ) * Real.log Y := by
    have hq'0 : 0 < (p : ℝ) ^ (-70 / 11 : ℝ) * Y ^ (36 / 11 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos hp0 _) hYp36
    have h := Real.log_lt_log hq0 hqHi
    rw [Real.log_mul (Real.rpow_pos_of_pos hp0 _).ne' hYp36.ne',
      Real.log_rpow hp0, Real.log_rpow hY0] at h
    linarith
  have hpl2 : (2 / 5 : ℝ) * Real.log Y < Real.log (p : ℝ) := by
    have hc : (2 / 5 : ℝ) < (211 / 432 : ℝ) := by norm_num
    have := mul_lt_mul_of_pos_right hc hL
    linarith
  have hpu2 : Real.log (p : ℝ) ≤ (281 / 570 : ℝ) * Real.log Y := hpu
  have hql2 : (1 / 10 : ℝ) * Real.log Y < Real.log (q : ℝ) := by
    have h1 : (-58 / 9 : ℝ) * Real.log (p : ℝ) ≥
        (-58 / 9 : ℝ) * ((281 / 570 : ℝ) * Real.log Y) :=
      mul_le_mul_of_nonpos_left hpu (by norm_num)
    have h2 : (-58 / 9 : ℝ) * ((281 / 570 : ℝ) * Real.log Y) +
        (89 / 27 : ℝ) * Real.log Y = (34 / 285 : ℝ) * Real.log Y := by ring
    have hc : (1 / 10 : ℝ) < (34 / 285 : ℝ) := by norm_num
    have h3 : (1 / 10 : ℝ) * Real.log Y < (34 / 285 : ℝ) * Real.log Y :=
      mul_lt_mul_of_pos_right hc hL
    linarith
  have hqu2 : Real.log (q : ℝ) ≤ (1 / 6 : ℝ) * Real.log Y := by
    have h1 : (-70 / 11 : ℝ) * Real.log (p : ℝ) ≤
        (-70 / 11 : ℝ) * ((211 / 432 : ℝ) * Real.log Y) := by
      have h := mul_le_mul_of_nonpos_left hpl.le (by norm_num : (-70 / 11 : ℝ) ≤ 0)
      simpa [mul_comm] using h
    have h2 : (-70 / 11 : ℝ) * ((211 / 432 : ℝ) * Real.log Y) +
        (36 / 11 : ℝ) * Real.log Y = (391 / 2376 : ℝ) * Real.log Y := by ring
    have hc : (391 / 2376 : ℝ) ≤ (1 / 6 : ℝ) := by norm_num
    have h3 : (391 / 2376 : ℝ) * Real.log Y ≤ (1 / 6 : ℝ) * Real.log Y :=
      mul_le_mul_of_nonneg_right hc hL.le
    linarith
  have hqpos : 0 < Real.log (q : ℝ) := by linarith
  have htlog : Real.log (Y / ((p : ℝ) * q)) =
      Real.log Y - Real.log (p : ℝ) - Real.log (q : ℝ) := by
    rw [Real.log_div hY0.ne' (mul_pos hp0 hq0).ne',
      Real.log_mul hp0.ne' hq0.ne']
    ring
  have htlow : (97 / 285 : ℝ) * Real.log Y ≤
      Real.log (Y / ((p : ℝ) * q)) := by
    rw [htlog]
    linarith
  have hupper : (2 : ℝ) <
      Real.log (Y / ((p : ℝ) * q)) / Real.log (q : ℝ) := by
    rw [lt_div_iff₀ hqpos]
    have h1 : (1 / 3 : ℝ) * Real.log Y < (97 / 285 : ℝ) * Real.log Y := by
      have hc : (1 / 3 : ℝ) < (97 / 285 : ℝ) := by norm_num
      exact mul_lt_mul_of_pos_right hc hL
    have h2 : 2 * Real.log (q : ℝ) ≤ (1 / 3 : ℝ) * Real.log Y := by linarith
    linarith
  exact ⟨hp0, hq0, hpl2, hpu2, hql2, hqu2, htlow, hupper⟩

private lemma region_bounds_labels12 {Y : ℝ} (hY : 1 < Y) {p q : ℕ}
    (hreg : regionIndex Y p q ∈ labels12) :
        0 < (p : ℝ) ∧ 0 < (q : ℝ) ∧
      (2 / 5 : ℝ) * Real.log Y < Real.log (p : ℝ) ∧
      Real.log (p : ℝ) ≤ (281 / 570 : ℝ) * Real.log Y ∧
      (1 / 10 : ℝ) * Real.log Y < Real.log (q : ℝ) ∧
      Real.log (q : ℝ) ≤ (1 / 6 : ℝ) * Real.log Y ∧
      (97 / 285 : ℝ) * Real.log Y ≤ Real.log (Y / ((p : ℝ) * q)) ∧
      (2 : ℝ) < Real.log (Y / ((p : ℝ) * q)) / Real.log (q : ℝ) := by
  have hreg' : regionIndex Y p q = 53 ∨ regionIndex Y p q = 66 := by
    simpa [labels12] using hreg
  rcases hreg' with h53 | h66
  · exact region_bounds_53 hY h53
  · exact region_bounds_66 hY h66


private lemma w_eq_sourceBuchstab {w : ℝ → ℝ} (hw : IsBuchstab w) {u : ℝ} (hu : 1 ≤ u) :
    w u = ModelCount583.sourceBuchstab u := by
  rw [LeanLab.Languasco2004.Buchstab578.solution_eq_buchstab w hw.2.1 hw.2.2 u hu]
  simp [ModelCount583.sourceBuchstab, not_lt.mpr hu]

private lemma w_bounds {w : ℝ → ℝ} (hw : IsBuchstab w) {u : ℝ} (hu : 1 ≤ u) :
    (0.5 : ℝ) ≤ w u ∧ w u ≤ 1 := by
  rw [LeanLab.Languasco2004.Buchstab578.solution_eq_buchstab w hw.2.1 hw.2.2 u hu]
  exact LeanLab.Languasco2004.Bounds578.buchstab_basic_bounds u hu

private lemma buchstab_lipschitz_quarter {u v : ℝ} (hu : 2 ≤ u) (huv : u ≤ v) :
    |LeanLab.Languasco2004.Buchstab578.buchstab u -
        LeanLab.Languasco2004.Buchstab578.buchstab v| ≤ (1 / 4 : ℝ) * (v - u) := by
  rcases lt_or_eq_of_le huv with hlt | heq
  · obtain ⟨c, hc, hcder⟩ := exists_deriv_eq_slope
      LeanLab.Languasco2004.Buchstab578.buchstab hlt
      LeanLab.Languasco2004.Buchstab578.buchstab_continuous.continuousOn
      (fun x hx => ((LeanLab.Languasco2004.Buchstab578.buchstab_derivative x
        (by linarith [hx.1] : 2 < x)).differentiableAt).differentiableWithinAt)
    have hdc := LeanLab.Languasco2004.Bounds578.buchstab_derivative_quarter c
      (by linarith [hc.1])
    have he : LeanLab.Languasco2004.Buchstab578.buchstab v -
        LeanLab.Languasco2004.Buchstab578.buchstab u =
        deriv LeanLab.Languasco2004.Buchstab578.buchstab c * (v - u) := by
      rw [hcder]
      field_simp
    rw [abs_sub_comm, he, abs_mul, abs_of_pos (by linarith : 0 < v - u)]
    exact mul_le_mul_of_nonneg_right hdc (by linarith)
  · subst v
    simp

private lemma w_lipschitz {w : ℝ → ℝ} (hw : IsBuchstab w) {u v : ℝ}
    (hu : 2 ≤ u) (hv : 2 ≤ v) :
    |w u - w v| ≤ (1 / 4 : ℝ) * |u - v| := by
  have heq : ∀ x : ℝ, 1 ≤ x → w x = LeanLab.Languasco2004.Buchstab578.buchstab x :=
    fun x hx => LeanLab.Languasco2004.Buchstab578.solution_eq_buchstab w hw.2.1 hw.2.2 x hx
  rw [heq u (by linarith), heq v (by linarith)]
  rcases le_total u v with huv | hvu
  · rw [show |u - v| = v - u by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]]
    exact buchstab_lipschitz_quarter hu huv
  · rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ u - v)]
    exact buchstab_lipschitz_quarter hv hvu

private lemma log_exp_facts {Y : ℝ} (hY : Real.exp 10000 ≤ Y) :
    0 < Y ∧ 1 < Y ∧ 10000 ≤ Real.log Y := by
  have hExp1 : (1 : ℝ) < Real.exp 10000 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos 10000) hY
  have hY1 : 1 < Y := lt_of_lt_of_le hExp1 hY
  have hL : 10000 ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos 10000) hY
    simpa [Real.log_exp] using h
  exact ⟨hY0, hY1, hL⟩

private lemma rpow_floor_log_lower {Y : ℝ} (hY : 1 < Y) (hLbig : 10000 ≤ Real.log Y)
    {a : ℝ} (ha : 1 / 10 ≤ a) :
    a * Real.log Y - 1 ≤ Real.log (⌊Y ^ a⌋₊ : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hXpos : 0 < Y ^ a := Real.rpow_pos_of_pos hY0 a
  have hlogX : Real.log (Y ^ a) = a * Real.log Y := Real.log_rpow hY0 a
  have hX2 : (2 : ℝ) ≤ Y ^ a := by
    apply le_rpow_of_log_le hY0 (by norm_num : (0 : ℝ) < 2)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    nlinarith
  have hfl : Y ^ a - 1 < (⌊Y ^ a⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (Y ^ a)
    linarith
  have hhalf : Y ^ a / 2 ≤ (⌊Y ^ a⌋₊ : ℝ) := by linarith
  have hpos : 0 < Y ^ a / 2 := by positivity
  have h1 := Real.log_le_log hpos hhalf
  rw [Real.log_div hXpos.ne' (by norm_num), hlogX] at h1
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  linarith

private lemma prime_recip_p_le_one {Y : ℝ} (hY : Real.exp 10000 ≤ Y) :
    (∑ p ∈ (Ioc ⌊Y ^ (2 / 5 : ℝ)⌋₊ ⌊Y ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime,
        (1 : ℝ) / p) ≤ 1 := by
  obtain ⟨hY0, hY1, hL⟩ := log_exp_facts hY
  let y := ⌊Y ^ (2 / 5 : ℝ)⌋₊
  let w := ⌊Y ^ (1 / 2 : ℝ)⌋₊
  have hy2 : 2 ≤ y := by
    apply Nat.le_floor
    apply le_rpow_of_log_le hY0 (by norm_num : (0 : ℝ) < 2)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    nlinarith
  have hyw : y ≤ w := by
    dsimp [y, w]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num))
  have hblock := LeanLab.PNTSieve.Mertens.sum_inv_primes_block y w hy2 hyw
  refine hblock.trans ?_
  have hlogy_pos : 0 < Real.log (y : ℝ) := by
    have hlow := rpow_floor_log_lower hY1 hL (by norm_num : (1 / 10 : ℝ) ≤ 2 / 5)
    have : 0 < (2 / 5 : ℝ) * Real.log Y - 1 := by nlinarith
    linarith
  have hlogy_le : Real.log (y : ℝ) ≤ (2 / 5 : ℝ) * Real.log Y := by
    have hy_le : (y : ℝ) ≤ Y ^ (2 / 5 : ℝ) := Nat.floor_le (Real.rpow_pos_of_pos hY0 _).le
    have hy_pos : (0 : ℝ) < y := by
      have : (2 : ℝ) ≤ y := by exact_mod_cast hy2
      linarith
    have := Real.log_le_log hy_pos hy_le
    rwa [Real.log_rpow hY0] at this
  have hlogy_ge : (2 / 5 : ℝ) * Real.log Y - 1 ≤ Real.log (y : ℝ) := by
    simpa [y] using rpow_floor_log_lower hY1 hL (by norm_num : (1 / 10 : ℝ) ≤ 2 / 5)
  have hlogw_le : Real.log (w : ℝ) ≤ (1 / 2 : ℝ) * Real.log Y := by
    have hw_le : (w : ℝ) ≤ Y ^ (1 / 2 : ℝ) := Nat.floor_le (Real.rpow_pos_of_pos hY0 _).le
    have hw_pos : (0 : ℝ) < w := by
      have : (2 : ℝ) ≤ w := by exact_mod_cast (le_trans hy2 hyw)
      linarith
    have := Real.log_le_log hw_pos hw_le
    rwa [Real.log_rpow hY0] at this
  rw [div_le_iff₀ hlogy_pos]
  nlinarith

private lemma prime_recip_q_le_one {Y : ℝ} (hY : Real.exp 10000 ≤ Y) :
    (∑ q ∈ (Ioc ⌊Y ^ (1 / 10 : ℝ)⌋₊ ⌊Y ^ (1 / 6 : ℝ)⌋₊).filter Nat.Prime,
        (1 : ℝ) / q) ≤ 1 := by
  obtain ⟨hY0, hY1, hL⟩ := log_exp_facts hY
  let y := ⌊Y ^ (1 / 10 : ℝ)⌋₊
  let w := ⌊Y ^ (1 / 6 : ℝ)⌋₊
  have hy2 : 2 ≤ y := by
    apply Nat.le_floor
    apply le_rpow_of_log_le hY0 (by norm_num : (0 : ℝ) < 2)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    nlinarith
  have hyw : y ≤ w := by
    dsimp [y, w]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num))
  have hblock := LeanLab.PNTSieve.Mertens.sum_inv_primes_block y w hy2 hyw
  refine hblock.trans ?_
  have hlogy_pos : 0 < Real.log (y : ℝ) := by
    have hlow := rpow_floor_log_lower hY1 hL (by norm_num : (1 / 10 : ℝ) ≤ 1 / 10)
    have : 0 < (1 / 10 : ℝ) * Real.log Y - 1 := by nlinarith
    linarith
  have hlogy_le : Real.log (y : ℝ) ≤ (1 / 10 : ℝ) * Real.log Y := by
    have hy_le : (y : ℝ) ≤ Y ^ (1 / 10 : ℝ) := Nat.floor_le (Real.rpow_pos_of_pos hY0 _).le
    have hy_pos : (0 : ℝ) < y := by
      have : (2 : ℝ) ≤ y := by exact_mod_cast hy2
      linarith
    have := Real.log_le_log hy_pos hy_le
    rwa [Real.log_rpow hY0] at this
  have hlogy_ge : (1 / 10 : ℝ) * Real.log Y - 1 ≤ Real.log (y : ℝ) := by
    simpa [y] using rpow_floor_log_lower hY1 hL (by norm_num : (1 / 10 : ℝ) ≤ 1 / 10)
  have hlogw_le : Real.log (w : ℝ) ≤ (1 / 6 : ℝ) * Real.log Y := by
    have hw_le : (w : ℝ) ≤ Y ^ (1 / 6 : ℝ) := Nat.floor_le (Real.rpow_pos_of_pos hY0 _).le
    have hw_pos : (0 : ℝ) < w := by
      have : (2 : ℝ) ≤ w := by exact_mod_cast (le_trans hy2 hyw)
      linarith
    have := Real.log_le_log hw_pos hw_le
    rwa [Real.log_rpow hY0] at this
  rw [div_le_iff₀ hlogy_pos]
  nlinarith


private lemma pair_source_compare {w : ℝ → ℝ} (hw : IsBuchstab w)
    {Y : ℝ} (hY : Real.exp 10000 ≤ Y) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpl : (2 / 5 : ℝ) * Real.log Y < Real.log (p : ℝ))
    (hpu : Real.log (p : ℝ) ≤ (281 / 570 : ℝ) * Real.log Y)
    (hql : (1 / 10 : ℝ) * Real.log Y < Real.log (q : ℝ))
    (hqu : Real.log (q : ℝ) ≤ (1 / 6 : ℝ) * Real.log Y)
    (htl : (97 / 285 : ℝ) * Real.log Y ≤ Real.log (Y / ((p : ℝ) * q))) :
    w (Real.log (Y / ((p : ℝ) * q)) / Real.log (q : ℝ)) *
        ((Y / ((p : ℝ) * q)) / Real.log (q : ℝ)) -
      (50 * ((Y / ((p : ℝ) * q)) / (Real.log Y) ^ 2) + 10 / Real.log Y) ≤
      ∑ n ∈ Ioc ⌊Y / ((p : ℝ) * q)⌋₊ ⌊2 * Y / ((p : ℝ) * q)⌋₊,
        ModelCount583.sourceBuchstab (Real.log (n : ℝ) / Real.log (q : ℝ)) /
          Real.log (q : ℝ) := by
  obtain ⟨hY0, hY1, hLbig⟩ := log_exp_facts hY
  set L : ℝ := Real.log Y with hLdef
  have hL : 10000 ≤ L := by simpa [L] using hLbig
  have hLpos : 0 < L := by linarith
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  set t : ℝ := Y / ((p : ℝ) * q) with htdef
  have htpos : 0 < t := by rw [htdef]; positivity
  have htl' : (97 / 285 : ℝ) * L ≤ Real.log t := by simpa [L, t] using htl
  have hqlog_pos : 0 < Real.log (q : ℝ) := by
    linarith [hql, hLpos]
  have hqlog_le : Real.log (q : ℝ) ≤ (1 / 6 : ℝ) * L := by simpa [L] using hqu
  have ht_ge2 : (2 : ℝ) ≤ t := by
    have h := Real.add_one_le_exp (Real.log t)
    rw [Real.exp_log htpos] at h
    have hlog1 : (1 : ℝ) ≤ Real.log t := by
      have h1000 : (97 / 285 : ℝ) * 10000 ≤ (97 / 285 : ℝ) * L :=
        mul_le_mul_of_nonneg_left hL (by norm_num)
      linarith
    linarith
  set a : ℕ := ⌊t⌋₊ with hadef
  set b : ℕ := ⌊2 * t⌋₊ with hbdef
  have ha_le_b : a ≤ b := by
    rw [hadef, hbdef]
    exact Nat.floor_le_floor (by linarith)
  have hb_le_2t : (b : ℝ) ≤ 2 * t := by
    rw [hbdef]
    exact Nat.floor_le (by positivity)
  have hb_ge : 2 * t - 1 < (b : ℝ) := by
    rw [hbdef]
    have := Nat.lt_floor_add_one (2 * t)
    have hcast : 2 * t < ((⌊2 * t⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have ha_le_t : (a : ℝ) ≤ t := by
    rw [hadef]
    exact Nat.floor_le htpos.le
  have ha_gt : t - 1 < (a : ℝ) := by
    rw [hadef]
    have := Nat.lt_floor_add_one t
    have hcast : t < ((⌊t⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hmem2 : ∀ n ∈ Ioc a b,
      (2 : ℝ) < Real.log (n : ℝ) / Real.log (q : ℝ) ∧
        |Real.log (n : ℝ) - Real.log t| ≤ Real.log 2 := by
    intro n hn
    obtain ⟨han, hnb⟩ := mem_Ioc.mp hn
    have hanR : (a : ℝ) < (n : ℝ) := by exact_mod_cast han
    have hnleR : (n : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnb
    have hnpos : (0 : ℝ) < n := by
      have ha1' : (1 : ℕ) ≤ a := by
        have h1R : (1 : ℝ) ≤ (a : ℝ) := by linarith
        exact_mod_cast h1R
      have ha0 : (0 : ℝ) < (a : ℝ) := by
        have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1'
        linarith
      linarith
    have hratio_lo : (1 / 2 : ℝ) < (n : ℝ) / t := by
      rw [lt_div_iff₀ htpos]
      linarith
    have hratio_hi : (n : ℝ) / t ≤ 2 := by
      rw [div_le_iff₀ htpos]
      linarith
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2le1 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlogdiff : |Real.log (n : ℝ) - Real.log t| ≤ Real.log 2 := by
      rw [← Real.log_div hnpos.ne' htpos.ne', abs_le]
      constructor
      · have h1 : Real.log (1 / 2) ≤ Real.log ((n : ℝ) / t) :=
          Real.log_le_log (by norm_num) (by linarith)
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h1
        linarith
      · exact Real.log_le_log (by positivity) hratio_hi
    have hv2 : (2 : ℝ) < Real.log (n : ℝ) / Real.log (q : ℝ) := by
      rw [lt_div_iff₀ hqlog_pos]
      have hln : (97 / 285 : ℝ) * L - Real.log 2 ≤ Real.log (n : ℝ) := by
        have := (abs_le.mp hlogdiff).1
        linarith
      have hmargin : L / 3 + Real.log 2 < (97 / 285 : ℝ) * L := by
        have h1 : (2 / 285 : ℝ) * 10000 ≤ (2 / 285 : ℝ) * L :=
          mul_le_mul_of_nonneg_left hL (by norm_num)
        have heq : (97 / 285 : ℝ) * L - L / 3 = (2 / 285 : ℝ) * L := by ring
        linarith
      have h2q : 2 * Real.log (q : ℝ) ≤ L / 3 := by linarith
      linarith
    exact ⟨hv2, hlogdiff⟩
  have hu2 : (2 : ℝ) ≤ Real.log t / Real.log (q : ℝ) := by
    rw [le_div_iff₀ hqlog_pos]
    have hmargin : L / 3 + (0 : ℝ) < (97 / 285 : ℝ) * L := by
      have h1 : (2 / 285 : ℝ) * 10000 ≤ (2 / 285 : ℝ) * L :=
        mul_le_mul_of_nonneg_left hL (by norm_num)
      have heq : (97 / 285 : ℝ) * L - L / 3 = (2 / 285 : ℝ) * L := by ring
      linarith
    have h2q : 2 * Real.log (q : ℝ) ≤ L / 3 := by linarith
    linarith
  have hsource_sum : (∑ n ∈ Ioc a b,
        ModelCount583.sourceBuchstab (Real.log (n : ℝ) / Real.log (q : ℝ)) /
          Real.log (q : ℝ)) =
      ∑ n ∈ Ioc a b, w (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ) := by
    apply Finset.sum_congr rfl
    intro n hn
    have hv1 : (1 : ℝ) ≤ Real.log (n : ℝ) / Real.log (q : ℝ) :=
      le_of_lt (by linarith [(hmem2 n hn).1])
    rw [← w_eq_sourceBuchstab hw hv1]
  have hcard : ((Ioc a b).card : ℝ) = (b : ℝ) - (a : ℝ) := by
    rw [Nat.card_Ioc, Nat.cast_sub ha_le_b]
  have hbshift : |((b : ℝ) - (a : ℝ)) - t| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hterm : ∀ n ∈ Ioc a b,
      |w (Real.log (n : ℝ) / Real.log (q : ℝ)) -
          w (Real.log t / Real.log (q : ℝ))| ≤
        (1 / 4 : ℝ) * (Real.log 2 / Real.log (q : ℝ)) := by
    intro n hn
    have hv2 := (hmem2 n hn).1
    have hlip := w_lipschitz hw (le_of_lt hv2) hu2
    have hlogdiff := (hmem2 n hn).2
    have hv_eq : Real.log (n : ℝ) / Real.log (q : ℝ) -
        Real.log t / Real.log (q : ℝ) =
        (Real.log (n : ℝ) - Real.log t) / Real.log (q : ℝ) := by ring
    rw [hv_eq, abs_div, abs_of_pos hqlog_pos] at hlip
    have h1 : |Real.log (n : ℝ) - Real.log t| / Real.log (q : ℝ) ≤
        Real.log 2 / Real.log (q : ℝ) := div_le_div_of_nonneg_right hlogdiff hqlog_pos.le
    have h2 := hlip.trans (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4))
    simpa [mul_div_assoc] using h2
  set u : ℝ := Real.log t / Real.log (q : ℝ) with hudef
  have hu1 : (1 : ℝ) ≤ u := by rw [hudef]; linarith
  have hwu_bounds := w_bounds hw hu1
  have hsum_abs : |(∑ n ∈ Ioc a b,
        w (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ)) -
      (t / Real.log (q : ℝ)) * w u| ≤
      t * Real.log 2 / (2 * (Real.log (q : ℝ)) ^ 2) + 1 / Real.log (q : ℝ) := by
    have hpart : (∑ n ∈ Ioc a b,
        (w (Real.log (n : ℝ) / Real.log (q : ℝ)) - w u) / Real.log (q : ℝ)) =
        (∑ n ∈ Ioc a b, w (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ)) -
          ((Ioc a b).card : ℝ) * w u / Real.log (q : ℝ) := by
      calc ∑ n ∈ Ioc a b,
            (w (Real.log (n : ℝ) / Real.log (q : ℝ)) - w u) / Real.log (q : ℝ)
          = (∑ n ∈ Ioc a b, (w (Real.log (n : ℝ) / Real.log (q : ℝ)) - w u)) /
              Real.log (q : ℝ) := by rw [Finset.sum_div]
        _ = ((∑ n ∈ Ioc a b, w (Real.log (n : ℝ) / Real.log (q : ℝ))) -
              ((Ioc a b).card : ℝ) * w u) / Real.log (q : ℝ) := by
              rw [Finset.sum_sub_distrib]
              simp only [Finset.sum_const, nsmul_eq_mul]
        _ = (∑ n ∈ Ioc a b, w (Real.log (n : ℝ) / Real.log (q : ℝ))) / Real.log (q : ℝ) -
              ((Ioc a b).card : ℝ) * w u / Real.log (q : ℝ) := by rw [sub_div]
        _ = (∑ n ∈ Ioc a b, w (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ)) -
              ((Ioc a b).card : ℝ) * w u / Real.log (q : ℝ) := by
              rw [Finset.sum_div]
    have hsplit : (∑ n ∈ Ioc a b,
          w (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ)) -
        (t / Real.log (q : ℝ)) * w u =
        (∑ n ∈ Ioc a b, (w (Real.log (n : ℝ) / Real.log (q : ℝ)) - w u) /
            Real.log (q : ℝ)) +
          (((b : ℝ) - (a : ℝ)) - t) * (w u / Real.log (q : ℝ)) := by
      rw [hpart, hcard]
      field_simp [hqlog_pos.ne']
      ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    have hfirst : |∑ n ∈ Ioc a b,
        (w (Real.log (n : ℝ) / Real.log (q : ℝ)) - w u) / Real.log (q : ℝ)| ≤
        t * Real.log 2 / (2 * (Real.log (q : ℝ)) ^ 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∑ n ∈ Ioc a b,
          |(w (Real.log (n : ℝ) / Real.log (q : ℝ)) - w u) / Real.log (q : ℝ)| ≤
          ∑ _n ∈ Ioc a b, Real.log 2 / (4 * (Real.log (q : ℝ)) ^ 2) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [abs_div, abs_of_pos hqlog_pos]
        have h := hterm n hn
        have hu_eq : w (Real.log t / Real.log (q : ℝ)) = w u := by rw [hudef]
        rw [← hu_eq]
        calc |w (Real.log (n : ℝ) / Real.log (q : ℝ)) -
              w (Real.log t / Real.log (q : ℝ))| / Real.log (q : ℝ)
            ≤ ((1 / 4 : ℝ) * (Real.log 2 / Real.log (q : ℝ))) / Real.log (q : ℝ) :=
                div_le_div_of_nonneg_right h hqlog_pos.le
          _ = Real.log 2 / (4 * (Real.log (q : ℝ)) ^ 2) := by
                field_simp [hqlog_pos.ne']
      refine h1.trans ?_
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [hcard]
      have hba_le : (b : ℝ) - (a : ℝ) ≤ 2 * t := by linarith
      have hlog2nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
      calc ((b : ℝ) - (a : ℝ)) * (Real.log 2 / (4 * (Real.log (q : ℝ)) ^ 2))
          ≤ (2 * t) * (Real.log 2 / (4 * (Real.log (q : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_right hba_le (by positivity)
        _ = t * Real.log 2 / (2 * (Real.log (q : ℝ)) ^ 2) := by
              field_simp [hqlog_pos.ne']; ring
    have hsecond : |(((b : ℝ) - (a : ℝ)) - t) * (w u / Real.log (q : ℝ))| ≤
        1 / Real.log (q : ℝ) := by
      rw [abs_mul, abs_div, abs_of_pos hqlog_pos]
      have hwu : |w u| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hwu_bounds.1])]
        exact hwu_bounds.2
      have h1 : |w u| / Real.log (q : ℝ) ≤ 1 / Real.log (q : ℝ) :=
        div_le_div_of_nonneg_right hwu hqlog_pos.le
      calc |((b : ℝ) - (a : ℝ)) - t| * (|w u| / Real.log (q : ℝ))
          ≤ 1 * (|w u| / Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hbshift (by positivity)
        _ ≤ 1 * (1 / Real.log (q : ℝ)) := by gcongr
        _ = 1 / Real.log (q : ℝ) := by ring
    exact add_le_add hfirst hsecond
  have hS_lower : (t / Real.log (q : ℝ)) * w u -
      (t * Real.log 2 / (2 * (Real.log (q : ℝ)) ^ 2) + 1 / Real.log (q : ℝ)) ≤
      ∑ n ∈ Ioc a b, w (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ) := by
    have := (abs_le.mp hsum_abs).1
    linarith
  have hlogq_geL : L / 10 ≤ Real.log (q : ℝ) := le_of_lt (by linarith [hql])
  have hlog2le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hE1 : t * Real.log 2 / (2 * (Real.log (q : ℝ)) ^ 2) ≤ 50 * t / L ^ 2 := by
    have hlogq_sq : L ^ 2 / 100 ≤ (Real.log (q : ℝ)) ^ 2 := by
      have h1 : L / 10 ≤ Real.log (q : ℝ) := hlogq_geL
      have := mul_le_mul h1 h1 (by positivity) (by positivity)
      nlinarith
    have h1 : Real.log 2 / (2 * (Real.log (q : ℝ)) ^ 2) ≤ 50 / L ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt htpos)
    have he : t * (Real.log 2 / (2 * (Real.log (q : ℝ)) ^ 2)) =
        t * Real.log 2 / (2 * (Real.log (q : ℝ)) ^ 2) := by ring
    have he2 : t * (50 / L ^ 2) = 50 * t / L ^ 2 := by ring
    rw [he, he2] at h2
    exact h2
  have hE2 : 1 / Real.log (q : ℝ) ≤ 10 / L := by
    rw [div_le_div_iff₀ hqlog_pos hLpos]
    linarith
  have hrewrite : (t / Real.log (q : ℝ)) * w u -
      (50 * (t / L ^ 2) + 10 / L) ≤
      ∑ n ∈ Ioc a b, w (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ) := by
    have hE1' : t * Real.log 2 / (2 * (Real.log (q : ℝ)) ^ 2) ≤ 50 * (t / L ^ 2) := by
      have heq : 50 * t / L ^ 2 = 50 * (t / L ^ 2) := by ring
      linarith [hE1]
    have hE := add_le_add hE1' hE2
    linarith [hS_lower, hE]
  have hsum_floors : (∑ n ∈ Ioc a b,
        w (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ)) =
      ∑ n ∈ Ioc ⌊Y / ((p : ℝ) * q)⌋₊ ⌊2 * Y / ((p : ℝ) * q)⌋₊,
        w (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ) := by
    have h1 : a = ⌊Y / ((p : ℝ) * q)⌋₊ := by rw [hadef, htdef]
    have h2 : b = ⌊2 * Y / ((p : ℝ) * q)⌋₊ := by
      rw [hbdef, htdef]
      congr 1
      ring
    rw [h1, h2]
  have hw_floor := hrewrite
  rw [hsum_floors] at hw_floor
  have hsource_floor : (∑ n ∈ Ioc ⌊Y / ((p : ℝ) * q)⌋₊ ⌊2 * Y / ((p : ℝ) * q)⌋₊,
        ModelCount583.sourceBuchstab (Real.log (n : ℝ) / Real.log (q : ℝ)) /
          Real.log (q : ℝ)) =
      ∑ n ∈ Ioc ⌊Y / ((p : ℝ) * q)⌋₊ ⌊2 * Y / ((p : ℝ) * q)⌋₊,
        w (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ) := by
    have h1 : a = ⌊Y / ((p : ℝ) * q)⌋₊ := by rw [hadef, htdef]
    have h2 : b = ⌊2 * Y / ((p : ℝ) * q)⌋₊ := by
      rw [hbdef, htdef]
      congr 1
      ring
    simpa [h1, h2] using hsource_sum
  have ha_floor : a = ⌊Y / ((p : ℝ) * q)⌋₊ := by rw [hadef, htdef]
  rw [ha_floor, hsource_floor]
  simpa [t, L, u, htdef, hLdef, hudef, mul_comm, mul_left_comm, mul_assoc] using hw_floor

private lemma pair_roughCount_lower {C : ℝ}
    (hdens : ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ (1 / 20 : ℝ) ≤ (z : ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X →
        |∑ n ∈ Ioc a b, (LeanLab.BHP1997.Task308.roughIndicator n z -
            ModelCount583.sourceBuchstab (Real.log n / Real.log z) / Real.log z)| ≤
          C * b * Real.log X ^ (-(2 : ℝ)))
    {Y : ℝ} (hY : Real.exp 10000 ≤ Y) (hCY : C ≤ Y)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpl : (2 / 5 : ℝ) * Real.log Y < Real.log (p : ℝ))
    (hpu : Real.log (p : ℝ) ≤ (281 / 570 : ℝ) * Real.log Y)
    (hql : (1 / 10 : ℝ) * Real.log Y < Real.log (q : ℝ))
    (hqu : Real.log (q : ℝ) ≤ (1 / 6 : ℝ) * Real.log Y)
    (htl : (97 / 285 : ℝ) * Real.log Y ≤ Real.log (Y / ((p : ℝ) * q))) :
    (∑ n ∈ Ioc ⌊Y / ((p : ℝ) * q)⌋₊ ⌊2 * Y / ((p : ℝ) * q)⌋₊,
        ModelCount583.sourceBuchstab (Real.log (n : ℝ) / Real.log (q : ℝ)) /
          Real.log (q : ℝ)) -
      C * (⌊2 * Y / ((p : ℝ) * q)⌋₊ : ℝ) * (Real.log Y) ^ (-(2 : ℝ)) ≤
      (roughCount Y (p * q) q : ℝ) := by
  obtain ⟨hY0, hY1, hL⟩ := log_exp_facts hY
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hqp : q < p := by
    have hp_gt : Y ^ (1 / 6 : ℝ) < (p : ℝ) := by
      apply rpow_lt_of_log_lt hY0 hp0
      have hc : (1 / 6 : ℝ) < (2 / 5 : ℝ) := by norm_num
      have := mul_lt_mul_of_pos_right hc (Real.log_pos hY1)
      linarith
    have hq_le : (q : ℝ) ≤ Y ^ (1 / 6 : ℝ) := le_rpow_of_log_le hY0 hq0 hqu
    exact_mod_cast (lt_of_le_of_lt hq_le hp_gt)
  have h20 : Y ^ (1 / 20 : ℝ) ≤ (q : ℝ) := by
    have hlt : Y ^ (1 / 20 : ℝ) < Y ^ (1 / 10 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hY1 (by norm_num)
    have hqgt : Y ^ (1 / 10 : ℝ) < (q : ℝ) := rpow_lt_of_log_lt hY0 hq0 hql
    linarith
  set t : ℝ := Y / ((p : ℝ) * q) with htdef
  have htpos : 0 < t := by rw [htdef]; positivity
  have ht_ge2 : (2 : ℝ) ≤ t := by
    have h := Real.add_one_le_exp (Real.log t)
    rw [Real.exp_log htpos] at h
    have hlog1 : (1 : ℝ) ≤ Real.log t := by
      have h1000 : (97 / 285 : ℝ) * 10000 ≤ (97 / 285 : ℝ) * Real.log Y :=
        mul_le_mul_of_nonneg_left hL (by norm_num)
      have htl' : (97 / 285 : ℝ) * Real.log Y ≤ Real.log t := by
        simpa [t] using htl
      linarith
    linarith
  set a : ℕ := ⌊t⌋₊ with hadef
  set b : ℕ := ⌊2 * t⌋₊ with hbdef
  have ha1 : 1 ≤ a := by
    rw [hadef]
    apply Nat.le_floor
    have h1R : ((1 : ℕ) : ℝ) ≤ t := by
      push_cast
      linarith
    exact h1R
  have hbY : (b : ℝ) ≤ Y := by
    have hpq4 : (4 : ℝ) ≤ (p : ℝ) * q := by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
      have := mul_le_mul hp2 hq2 (by norm_num) (by norm_num)
      norm_num at this
      exact this
    have hb_le : (b : ℝ) ≤ 2 * t := by
      rw [hbdef]
      exact Nat.floor_le (by positivity)
    have htle : t ≤ Y / 4 := by
      rw [htdef, div_le_iff₀ (mul_pos hp0 hq0)]
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      have h := mul_le_mul_of_nonneg_left hpq4 hY0.le
      linarith
    linarith
  have hdens_apply := hdens Y hCY q h20 a b ha1 hbY
  have hsum_rough : (∑ n ∈ Ioc a b, LeanLab.BHP1997.Task308.roughIndicator n q) =
      (roughCount Y (p * q) q : ℝ) := by
    rw [roughCount_eq_sum_roughIndicator Y p q hp hq hqp]
    congr 1
    have h1 : a = ⌊Y / ((p : ℝ) * q)⌋₊ := by rw [hadef, htdef]
    have h2 : b = ⌊2 * Y / ((p : ℝ) * q)⌋₊ := by
      rw [hbdef, htdef]
      congr 1
      ring
    rw [h1, h2]
  have h := (abs_le.mp hdens_apply).1
  rw [Finset.sum_sub_distrib] at h
  have h' : (∑ n ∈ Ioc a b,
      ModelCount583.sourceBuchstab (Real.log (n : ℝ) / Real.log (q : ℝ)) /
        Real.log (q : ℝ)) - C * (b : ℝ) * Real.log Y ^ (-(2 : ℝ)) ≤
      ∑ n ∈ Ioc a b, LeanLab.BHP1997.Task308.roughIndicator n q := by
    linarith
  rw [hsum_rough] at h'
  have h1 : a = ⌊Y / ((p : ℝ) * q)⌋₊ := by rw [hadef, htdef]
  have h2 : b = ⌊2 * Y / ((p : ℝ) * q)⌋₊ := by
    rw [hbdef, htdef]
    congr 1
    ring
  simpa [h1, h2] using h'

private lemma pair_rough_lower_bound {w : ℝ → ℝ} (hw : IsBuchstab w)
    {C : ℝ} (hC : 0 < C)
    (hdens : ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ (1 / 20 : ℝ) ≤ (z : ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X →
        |∑ n ∈ Ioc a b, (LeanLab.BHP1997.Task308.roughIndicator n z -
            ModelCount583.sourceBuchstab (Real.log n / Real.log z) / Real.log z)| ≤
          C * b * Real.log X ^ (-(2 : ℝ)))
    {Y : ℝ} (hY : Real.exp 10000 ≤ Y) (hCY : C ≤ Y)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpl : (2 / 5 : ℝ) * Real.log Y < Real.log (p : ℝ))
    (hpu : Real.log (p : ℝ) ≤ (281 / 570 : ℝ) * Real.log Y)
    (hql : (1 / 10 : ℝ) * Real.log Y < Real.log (q : ℝ))
    (hqu : Real.log (q : ℝ) ≤ (1 / 6 : ℝ) * Real.log Y)
    (htl : (97 / 285 : ℝ) * Real.log Y ≤ Real.log (Y / ((p : ℝ) * q))) :
    w (Real.log (Y / ((p : ℝ) * q)) / Real.log (q : ℝ)) *
        ((Y / ((p : ℝ) * q)) / Real.log (q : ℝ)) -
      ((2 * C + 60) * ((Y / ((p : ℝ) * q)) / (Real.log Y) ^ 2) +
          10 / Real.log Y) ≤
      (roughCount Y (p * q) q : ℝ) := by
  have hcomp := pair_source_compare hw hY hp hq hpl hpu hql hqu htl
  have hden := pair_roughCount_lower hdens hY hCY hp hq hpl hpu hql hqu htl
  obtain ⟨hY0, hY1, hLbig⟩ := log_exp_facts hY
  have hLpos : 0 < Real.log Y := Real.log_pos hY1
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have htpos : 0 < Y / ((p : ℝ) * q) := by positivity
  have hb_le : (⌊2 * Y / ((p : ℝ) * q)⌋₊ : ℝ) ≤ 2 * (Y / ((p : ℝ) * q)) := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ 2 * Y / ((p : ℝ) * q) by positivity)
    have he : 2 * Y / ((p : ℝ) * q) = 2 * (Y / ((p : ℝ) * q)) := by ring
    simpa [he] using h
  have hpow : (Real.log Y) ^ (-(2 : ℝ)) = 1 / (Real.log Y) ^ 2 := by
    rw [Real.rpow_neg hLpos.le, Real.rpow_two]
    ring
  have hdensity_le : C * (⌊2 * Y / ((p : ℝ) * q)⌋₊ : ℝ) *
      (Real.log Y) ^ (-(2 : ℝ)) ≤
      2 * C * ((Y / ((p : ℝ) * q)) / (Real.log Y) ^ 2) := by
    rw [hpow]
    have h1 : C * (⌊2 * Y / ((p : ℝ) * q)⌋₊ : ℝ) * (1 / (Real.log Y) ^ 2) =
        C * (⌊2 * Y / ((p : ℝ) * q)⌋₊ : ℝ) / (Real.log Y) ^ 2 := by ring
    rw [h1]
    have h2 : C * (⌊2 * Y / ((p : ℝ) * q)⌋₊ : ℝ) / (Real.log Y) ^ 2 ≤
        C * (2 * (Y / ((p : ℝ) * q))) / (Real.log Y) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hb_le hC.le
    calc C * (⌊2 * Y / ((p : ℝ) * q)⌋₊ : ℝ) / (Real.log Y) ^ 2
        ≤ C * (2 * (Y / ((p : ℝ) * q))) / (Real.log Y) ^ 2 := h2
      _ = 2 * C * ((Y / ((p : ℝ) * q)) / (Real.log Y) ^ 2) := by ring
  have hnonneg : 0 ≤ (Y / ((p : ℝ) * q)) / (Real.log Y) ^ 2 := by positivity
  linarith


private lemma rough12_sum_bound {w : ℝ → ℝ} (hw : IsBuchstab w)
    {C : ℝ} (hC : 0 < C)
    (hdens : ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ (1 / 20 : ℝ) ≤ (z : ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b : ℝ) ≤ X →
        |∑ n ∈ Ioc a b, (LeanLab.BHP1997.Task308.roughIndicator n z -
            ModelCount583.sourceBuchstab (Real.log n / Real.log z) / Real.log z)| ≤
          C * b * Real.log X ^ (-(2 : ℝ)))
    {Y η : ℝ} (hY : Real.exp 10000 ≤ Y) (hCY : C ≤ Y)
    (hsmall : (2 * C + 60) / Real.log Y + 10 * Y ^ (-(1 / 3 : ℝ)) ≤ η) :
    buchstabMain labels12 w Y - η * (Y / Real.log Y) ≤ roughModel labels12 Y := by
  obtain ⟨hY0, hY1, hLbig⟩ := log_exp_facts hY
  set L : ℝ := Real.log Y with hLdef
  have hL : 10000 ≤ L := by simpa [L] using hLbig
  have hLpos : 0 < L := by linarith
  have hYL : 0 ≤ Y / Real.log Y := div_nonneg hY0.le hLpos.le
  let Ncap : ℕ := ⌊2 * Y⌋₊ + 1
  let cond : ℕ → ℕ → Prop := fun p q => p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels12
  let err : ℕ → ℕ → ℝ := fun p q =>
      (2 * C + 60) * ((Y / ((p : ℝ) * q)) / (Real.log Y) ^ 2) + 10 / Real.log Y
  have hbdiff : buchstabMain labels12 w Y - roughModel labels12 Y ≤
      ∑ p ∈ range Ncap, ∑ q ∈ range Ncap, if cond p q then err p q else 0 := by
    unfold buchstabMain roughModel
    dsimp only [Ncap, cond, err]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro q hq
    by_cases hc : p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels12
    · simp only [if_pos hc]
      obtain ⟨hpp, hqp, hreg⟩ := hc
      have hb := region_bounds_labels12 hY1 hreg
      obtain ⟨hp0', hq0', hpl, hpu, hql, hqu, htl, hupper⟩ := hb
      have hpair := pair_rough_lower_bound hw hC hdens hY hCY hpp hqp hpl hpu hql hqu htl
      linarith
    · simp only [if_neg hc]
      simp
  let P : Finset ℕ := (Ioc ⌊Y ^ (2 / 5 : ℝ)⌋₊ ⌊Y ^ (1 / 2 : ℝ)⌋₊).filter Nat.Prime
  let Q : Finset ℕ := (Ioc ⌊Y ^ (1 / 10 : ℝ)⌋₊ ⌊Y ^ (1 / 6 : ℝ)⌋₊).filter Nat.Prime
  let T : Finset (ℕ × ℕ) := (range Ncap ×ˢ range Ncap).filter (fun x => cond x.1 x.2)
  have hdouble : (∑ p ∈ range Ncap, ∑ q ∈ range Ncap, if cond p q then err p q else 0)
      = ∑ x ∈ T, err x.1 x.2 := by
    rw [← Finset.sum_product (s := range Ncap) (t := range Ncap)
      (f := fun x : ℕ × ℕ => if cond x.1 x.2 then err x.1 x.2 else 0)]
    rw [← Finset.sum_filter]
  have herr_sum_eq : ∑ x ∈ T, err x.1 x.2 =
      ((2 * C + 60) * Y / L ^ 2) * (∑ x ∈ T, (1 : ℝ) / ((x.1 : ℝ) * x.2)) +
        (10 / L) * (T.card : ℝ) := by
    have hterm : ∀ x ∈ T, err x.1 x.2 =
        ((2 * C + 60) * Y / L ^ 2) * (1 / ((x.1 : ℝ) * x.2)) + 10 / L := by
      intro x hx
      have hxcond := (Finset.mem_filter.mp hx).2
      dsimp [cond] at hxcond
      have hp0x : (x.1 : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.Prime.ne_zero hxcond.1)
      have hq0x : (x.2 : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.Prime.ne_zero hxcond.2.1)
      dsimp [err]
      rw [← hLdef]
      field_simp [hLpos.ne', hp0x, hq0x]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  have hTsub : T ⊆ P ×ˢ Q := by
    intro x hx
    obtain ⟨-, hxcond⟩ := Finset.mem_filter.mp hx
    dsimp [cond] at hxcond
    obtain ⟨hpp, hqp, hreg⟩ := hxcond
    have hb := region_bounds_labels12 hY1 hreg
    obtain ⟨hp0', hq0', hpl, hpu, hql, hqu, htl, hupper⟩ := hb
    have hp_pos : 0 < (x.1 : ℝ) := by exact_mod_cast hpp.pos
    have hq_pos : 0 < (x.2 : ℝ) := by exact_mod_cast hqp.pos
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hpp⟩
      · have hgt : Y ^ (2 / 5 : ℝ) < (x.1 : ℝ) := rpow_lt_of_log_lt hY0 hp_pos hpl
        have hfl : (⌊Y ^ (2 / 5 : ℝ)⌋₊ : ℝ) ≤ Y ^ (2 / 5 : ℝ) :=
          Nat.floor_le (Real.rpow_pos_of_pos hY0 _).le
        exact_mod_cast (lt_of_le_of_lt hfl hgt)
      · apply Nat.le_floor
        have h1 : (x.1 : ℝ) ≤ Y ^ (281 / 570 : ℝ) := le_rpow_of_log_le hY0 hp_pos hpu
        have h2 : Y ^ (281 / 570 : ℝ) ≤ Y ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num)
        linarith
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hqp⟩
      · have hgt : Y ^ (1 / 10 : ℝ) < (x.2 : ℝ) := rpow_lt_of_log_lt hY0 hq_pos hql
        have hfl : (⌊Y ^ (1 / 10 : ℝ)⌋₊ : ℝ) ≤ Y ^ (1 / 10 : ℝ) :=
          Nat.floor_le (Real.rpow_pos_of_pos hY0 _).le
        exact_mod_cast (lt_of_le_of_lt hfl hgt)
      · apply Nat.le_floor
        have h1 : (x.2 : ℝ) ≤ Y ^ (1 / 6 : ℝ) := le_rpow_of_log_le hY0 hq_pos hqu
        exact h1
  have hsumT : ∑ x ∈ T, (1 : ℝ) / ((x.1 : ℝ) * x.2) ≤ 1 := by
    have hsubsum : ∑ x ∈ T, (1 : ℝ) / ((x.1 : ℝ) * x.2) ≤
        ∑ x ∈ P ×ˢ Q, (1 : ℝ) / ((x.1 : ℝ) * x.2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun x _ _ => by positivity)
    have hprod : ∑ x ∈ P ×ˢ Q, (1 : ℝ) / ((x.1 : ℝ) * x.2) =
        (∑ p ∈ P, (1 : ℝ) / p) * (∑ q ∈ Q, (1 : ℝ) / q) := by
      rw [Finset.sum_product, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hpP
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hqQ
      have hpP' := (Finset.mem_filter.mp hpP).2
      have hqQ' := (Finset.mem_filter.mp hqQ).2
      have hp0p : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero hpP')
      have hq0q : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero hqQ')
      field_simp [hp0p, hq0q]
    have hPle : ∑ p ∈ P, (1 : ℝ) / p ≤ 1 := by
      simpa [P] using prime_recip_p_le_one hY
    have hQle : ∑ q ∈ Q, (1 : ℝ) / q ≤ 1 := by
      simpa [Q] using prime_recip_q_le_one hY
    have hP0 : 0 ≤ ∑ p ∈ P, (1 : ℝ) / p := Finset.sum_nonneg (fun p _ => by positivity)
    have hQ0 : 0 ≤ ∑ q ∈ Q, (1 : ℝ) / q := Finset.sum_nonneg (fun q _ => by positivity)
    calc ∑ x ∈ T, (1 : ℝ) / ((x.1 : ℝ) * x.2)
        ≤ ∑ x ∈ P ×ˢ Q, (1 : ℝ) / ((x.1 : ℝ) * x.2) := hsubsum
      _ = (∑ p ∈ P, (1 : ℝ) / p) * (∑ q ∈ Q, (1 : ℝ) / q) := hprod
      _ ≤ 1 * 1 := mul_le_mul hPle hQle hQ0 (by norm_num)
      _ = 1 := by norm_num
  have hcardT : (T.card : ℝ) ≤ Y ^ (2 / 3 : ℝ) := by
    have hsubcard : T.card ≤ (P ×ˢ Q).card := Finset.card_le_card hTsub
    have hPcard : (P.card : ℝ) ≤ Y ^ (1 / 2 : ℝ) := by
      have h1 : P.card ≤ (Ioc ⌊Y ^ (2 / 5 : ℝ)⌋₊ ⌊Y ^ (1 / 2 : ℝ)⌋₊).card := by
        dsimp [P]
        exact Finset.card_filter_le _ _
      have h2 : (Ioc ⌊Y ^ (2 / 5 : ℝ)⌋₊ ⌊Y ^ (1 / 2 : ℝ)⌋₊).card =
          ⌊Y ^ (1 / 2 : ℝ)⌋₊ - ⌊Y ^ (2 / 5 : ℝ)⌋₊ := Nat.card_Ioc _ _
      rw [h2] at h1
      have h3 : ((⌊Y ^ (1 / 2 : ℝ)⌋₊ - ⌊Y ^ (2 / 5 : ℝ)⌋₊ : ℕ) : ℝ) ≤
          ((⌊Y ^ (1 / 2 : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have h4 : ((⌊Y ^ (1 / 2 : ℝ)⌋₊ : ℕ) : ℝ) ≤ Y ^ (1 / 2 : ℝ) :=
        Nat.floor_le (Real.rpow_pos_of_pos hY0 _).le
      have h5 : (P.card : ℝ) ≤
          ((⌊Y ^ (1 / 2 : ℝ)⌋₊ - ⌊Y ^ (2 / 5 : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hQcard : (Q.card : ℝ) ≤ Y ^ (1 / 6 : ℝ) := by
      have h1 : Q.card ≤ (Ioc ⌊Y ^ (1 / 10 : ℝ)⌋₊ ⌊Y ^ (1 / 6 : ℝ)⌋₊).card := by
        dsimp [Q]
        exact Finset.card_filter_le _ _
      have h2 : (Ioc ⌊Y ^ (1 / 10 : ℝ)⌋₊ ⌊Y ^ (1 / 6 : ℝ)⌋₊).card =
          ⌊Y ^ (1 / 6 : ℝ)⌋₊ - ⌊Y ^ (1 / 10 : ℝ)⌋₊ := Nat.card_Ioc _ _
      rw [h2] at h1
      have h3 : ((⌊Y ^ (1 / 6 : ℝ)⌋₊ - ⌊Y ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤
          ((⌊Y ^ (1 / 6 : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have h4 : ((⌊Y ^ (1 / 6 : ℝ)⌋₊ : ℕ) : ℝ) ≤ Y ^ (1 / 6 : ℝ) :=
        Nat.floor_le (Real.rpow_pos_of_pos hY0 _).le
      have h5 : (Q.card : ℝ) ≤
          ((⌊Y ^ (1 / 6 : ℝ)⌋₊ - ⌊Y ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    have hprod_card : (P ×ˢ Q).card = P.card * Q.card := Finset.card_product P Q
    calc (T.card : ℝ) ≤ ((P ×ˢ Q).card : ℝ) := by exact_mod_cast hsubcard
      _ = (P.card : ℝ) * (Q.card : ℝ) := by rw [hprod_card, Nat.cast_mul]
      _ ≤ Y ^ (1 / 2 : ℝ) * Y ^ (1 / 6 : ℝ) :=
          mul_le_mul hPcard hQcard (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)
      _ = Y ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_add hY0]
          norm_num
  have herr_le : (∑ p ∈ range Ncap, ∑ q ∈ range Ncap, if cond p q then err p q else 0)
      ≤ (Y / Real.log Y) * η := by
    rw [hdouble, herr_sum_eq]
    have hKnn : 0 ≤ (2 * C + 60) * Y / L ^ 2 := by positivity
    have h10nn : 0 ≤ 10 / L := by positivity
    have h1 : ((2 * C + 60) * Y / L ^ 2) *
        (∑ x ∈ T, (1 : ℝ) / ((x.1 : ℝ) * x.2)) ≤
        ((2 * C + 60) * Y / L ^ 2) * 1 :=
      mul_le_mul_of_nonneg_left hsumT hKnn
    have h2 : (10 / L) * (T.card : ℝ) ≤ (10 / L) * Y ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left hcardT h10nn
    have h3 : ((2 * C + 60) * Y / L ^ 2) * 1 + (10 / L) * Y ^ (2 / 3 : ℝ) =
        (Y / Real.log Y) * ((2 * C + 60) / Real.log Y + 10 * Y ^ (-(1 / 3 : ℝ))) := by
      rw [show (2 / 3 : ℝ) = 1 + (-(1 / 3) : ℝ) by norm_num, Real.rpow_add hY0, Real.rpow_one]
      rw [show Real.log Y = L from hLdef.symm]
      field_simp [hLpos.ne', hY0.ne']
    calc ((2 * C + 60) * Y / L ^ 2) * (∑ x ∈ T, (1 : ℝ) / ((x.1 : ℝ) * x.2)) +
          (10 / L) * (T.card : ℝ)
        ≤ ((2 * C + 60) * Y / L ^ 2) * 1 + (10 / L) * Y ^ (2 / 3 : ℝ) :=
            add_le_add h1 h2
      _ = (Y / Real.log Y) * ((2 * C + 60) / Real.log Y + 10 * Y ^ (-(1 / 3 : ℝ))) := h3
      _ ≤ (Y / Real.log Y) * η := mul_le_mul_of_nonneg_left hsmall hYL
  have hfin := hbdiff.trans herr_le
  rw [mul_comm (Y / Real.log Y) η] at hfin
  linarith

/-- LEAF: Jia pages 281 and 282 with Lemma 21 on page 262, applied to each cofactor count
S of B_pq and q over regions 53 and 66, then summed; the Lemma 21 error is absorbed by the
Mertens bound for the sum of t over log q over these two regions. HARD -/
theorem rough12_lemma21_sum (w : ℝ → ℝ) (hw : IsBuchstab w) (η : ℝ) (hη : 0 < η) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      buchstabMain labels12 w Y - η * (Y / Real.log Y) ≤ roughModel labels12 Y := by
  obtain ⟨C, hC, hdens⟩ :=
    ModelCount583.rough_density_actual (1 / 20) 2 (by norm_num) (by norm_num)
  let K : ℝ := 2 * C + 60
  have hlim1 : Filter.Tendsto (fun Y : ℝ => K / Real.log Y) Filter.atTop (nhds 0) := by
    have h := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul K
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hlim2 : Filter.Tendsto (fun Y : ℝ => 10 * Y ^ (-(1 / 3 : ℝ))) Filter.atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).const_mul 10
  have hsum : Filter.Tendsto
      (fun Y : ℝ => K / Real.log Y + 10 * Y ^ (-(1 / 3 : ℝ))) Filter.atTop (nhds 0) := by
    simpa using hlim1.add hlim2
  have hev : ∀ᶠ Y : ℝ in Filter.atTop,
      K / Real.log Y + 10 * Y ^ (-(1 / 3 : ℝ)) ≤ η := by
    have hlt := hsum.eventually (Iio_mem_nhds (by simpa using hη))
    exact hlt.mono fun Y hY => le_of_lt hY
  obtain ⟨Y1, hY1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max Y1 (max (Real.exp 10000) C), fun Y hY => ?_⟩
  have hYev : Y1 ≤ Y := le_trans (le_max_left _ _) hY
  have hYbig : Real.exp 10000 ≤ Y :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hY)
  have hCY : C ≤ Y := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hY)
  have hsmallK : K / Real.log Y + 10 * Y ^ (-(1 / 3 : ℝ)) ≤ η := hY1 Y hYev
  exact rough12_sum_bound hw hC hdens hYbig hCY (by simpa [K] using hsmallK)
/-- LEAF: Jia pages 281 and 282, the prime number theorem Riemann sum step: the double prime
sum of the Lemma 21 main term over regions 53 and 66 is at least the Buchstab integral over
the seven printed subdomains, rows eleven to seventeen, times Y over log Y. HARD -/
theorem buchstabMain12_riemann (w : ℝ → ℝ) (hw : IsBuchstab w) (η : ℝ) (hη : 0 < η) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ((∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)), fullRow w i) - η) *
        (Y / Real.log Y) ≤ buchstabMain labels12 w Y := by
  -- BLOCKED OUT OF REACH: the closest imported leaf is for labels11.  Lean reported a type
  -- mismatch between rows below nine and the remaining rows, and between labels11 and labels12.
  -- The missing result is the prime double sum Riemann limit on regions 53 and 66.
  sorry

/-- Jia Lemma 27 pages 281 and 282: Decomp564c.rough12_to_integral from the leaves.
CONDITIONAL ON rough12_lemma21_sum and buchstabMain12_riemann. Same type as the parent. -/
theorem rough12_to_integral_from_leaves (δ : ℝ) (hδ : 0 < δ) :
    ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → 2 ≤ Y →
      (integral12 - δ) * Y / Real.log Y ≤ roughModel labels12 Y := by
  obtain ⟨w, hw⟩ := isBuchstab_exists
  have hrow : integral12 ≤
      ∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)), fullRow w i :=
    sum_le_sum fun i _ => row_integral_lower' w hw.1
      (buchstab_initial_segment w hw) (buchstab_global_lower w hw) i
  exact family_from_buchstab labels12 _ _ w hrow (rough12_lemma21_sum w hw)
    (buchstabMain12_riemann w hw) δ hδ

#print axioms rough12_lemma21_sum
#print axioms buchstabMain12_riemann
#print axioms rough12_to_integral_from_leaves
end
end LeanLab.Languasco2004.Feed564cRough
