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

set_option maxHeartbeats 2000000 in
private lemma region52_upper_z7m4 : ∀ i : Fin 53, regionData i.val 1 ≤ (3397 / 7830 : ℚ) := by
  intro i; fin_cases i <;> norm_num [regionData]
set_option maxHeartbeats 2000000 in
private lemma region64_upper_z7m4 : ∀ i : Fin 65, regionData i.val 1 ≤ (211 / 432 : ℚ) := by
  intro i; fin_cases i <;> norm_num [regionData]
private lemma rpow_lt_iff_log_div_lt_z7m4 {Y : ℝ} (hY : 1 < Y) {p a : ℝ} (hp : 0 < p) : Y ^ a < p ↔ a < Real.log p / Real.log Y := by
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hY0 a) hp, Real.log_rpow hY0]
  rw [lt_div_iff₀ hL]
private lemma le_rpow_iff_log_div_le_z7m4 {Y : ℝ} (hY : 1 < Y) {p b : ℝ} (hp : 0 < p) : p ≤ Y ^ b ↔ Real.log p / Real.log Y ≤ b := by
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  rw [← Real.log_le_log_iff hp (Real.rpow_pos_of_pos hY0 b), Real.log_rpow hY0]
  rw [div_le_iff₀ hL]
private lemma lt_rpow_iff_log_div_lt_z7m4 {Y : ℝ} (hY : 1 < Y) {p b : ℝ} (hp : 0 < p) : p < Y ^ b ↔ Real.log p / Real.log Y < b := by
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  rw [← Real.log_lt_log_iff hp (Real.rpow_pos_of_pos hY0 b), Real.log_rpow hY0]
  rw [div_lt_iff₀ hL]
private lemma rpow_mul_lt_iff_log_z7m4 {Y : ℝ} (hY : 1 < Y) {p q c d : ℝ} (hp : 0 < p) (hq : 0 < q) : p ^ c * Y ^ d < q ↔ c * (Real.log p / Real.log Y) + d < Real.log q / Real.log Y := by
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hpc : 0 < p ^ c := Real.rpow_pos_of_pos hp c
  have hYd : 0 < Y ^ d := Real.rpow_pos_of_pos hY0 d
  rw [← Real.log_lt_log_iff (mul_pos hpc hYd) hq]
  rw [Real.log_mul hpc.ne' hYd.ne', Real.log_rpow hp, Real.log_rpow hY0]
  have hdiv : Real.log q / Real.log Y = Real.log q / Real.log Y := rfl
  have e : c * (Real.log p / Real.log Y) + d = (c * Real.log p + d * Real.log Y) / Real.log Y := by field_simp [hL.ne']
  rw [e]
  exact (div_lt_div_iff_of_pos_right hL).symm
private lemma rpow_mul_gt_iff_log_z7m4 {Y : ℝ} (hY : 1 < Y) {p q c d : ℝ} (hp : 0 < p) (hq : 0 < q) : q < p ^ c * Y ^ d ↔ Real.log q / Real.log Y < c * (Real.log p / Real.log Y) + d := by
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hpc : 0 < p ^ c := Real.rpow_pos_of_pos hp c
  have hYd : 0 < Y ^ d := Real.rpow_pos_of_pos hY0 d
  rw [← Real.log_lt_log_iff hq (mul_pos hpc hYd)]
  rw [Real.log_mul hpc.ne' hYd.ne', Real.log_rpow hp, Real.log_rpow hY0]
  have e : c * (Real.log p / Real.log Y) + d = (c * Real.log p + d * Real.log Y) / Real.log Y := by field_simp [hL.ne']
  rw [e]
  exact (div_lt_div_iff_of_pos_right hL).symm
private lemma cond53_iff_log_z7m4 {Y : ℝ} (hY : 1 < Y) {p q : ℕ} (hp : 0 < (p : ℝ)) (hq : 0 < (q : ℝ)) : (Y ^ (3397 / 7830 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (4 / 9 : ℝ) ∧ (p : ℝ) ^ (-35 / 12 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-29 / 10 : ℝ) * Y ^ (17 / 12 : ℝ)) ↔ ((3397 / 7830 : ℝ) < Real.log (p : ℝ) / Real.log Y ∧ Real.log (p : ℝ) / Real.log Y ≤ (4 / 9 : ℝ) ∧ (17 / 12 : ℝ) + (-35 / 12 : ℝ) * (Real.log (p : ℝ) / Real.log Y) < Real.log (q : ℝ) / Real.log Y ∧ Real.log (q : ℝ) / Real.log Y < (17 / 12 : ℝ) + (-29 / 10 : ℝ) * (Real.log (p : ℝ) / Real.log Y)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(rpow_lt_iff_log_div_lt_z7m4 hY hp).mp h1,
      (le_rpow_iff_log_div_le_z7m4 hY hp).mp h2, ?_, ?_⟩
    · have h := (rpow_mul_lt_iff_log_z7m4 hY hp hq).mp h3
      linarith [h]
    · have h := (rpow_mul_gt_iff_log_z7m4 hY hp hq).mp h4
      linarith [h]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(rpow_lt_iff_log_div_lt_z7m4 hY hp).mpr h1,
      (le_rpow_iff_log_div_le_z7m4 hY hp).mpr h2, ?_, ?_⟩
    · apply (rpow_mul_lt_iff_log_z7m4 hY hp hq).mpr
      linarith [h3]
    · apply (rpow_mul_gt_iff_log_z7m4 hY hp hq).mpr
      linarith [h4]
private lemma cond66_iff_log_z7m4 {Y : ℝ} (hY : 1 < Y) {p q : ℕ} (hp : 0 < (p : ℝ)) (hq : 0 < (q : ℝ)) : (Y ^ (211 / 432 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (281 / 570 : ℝ) ∧ (p : ℝ) ^ (-58 / 9 : ℝ) * Y ^ (89 / 27 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-70 / 11 : ℝ) * Y ^ (36 / 11 : ℝ)) ↔ ((211 / 432 : ℝ) < Real.log (p : ℝ) / Real.log Y ∧ Real.log (p : ℝ) / Real.log Y ≤ (281 / 570 : ℝ) ∧ (89 / 27 : ℝ) + (-58 / 9 : ℝ) * (Real.log (p : ℝ) / Real.log Y) < Real.log (q : ℝ) / Real.log Y ∧ Real.log (q : ℝ) / Real.log Y < (36 / 11 : ℝ) + (-70 / 11 : ℝ) * (Real.log (p : ℝ) / Real.log Y)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(rpow_lt_iff_log_div_lt_z7m4 hY hp).mp h1,
      (le_rpow_iff_log_div_le_z7m4 hY hp).mp h2, ?_, ?_⟩
    · have h := (rpow_mul_lt_iff_log_z7m4 hY hp hq).mp h3
      linarith [h]
    · have h := (rpow_mul_gt_iff_log_z7m4 hY hp hq).mp h4
      linarith [h]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(rpow_lt_iff_log_div_lt_z7m4 hY hp).mpr h1,
      (le_rpow_iff_log_div_le_z7m4 hY hp).mpr h2, ?_, ?_⟩
    · apply (rpow_mul_lt_iff_log_z7m4 hY hp hq).mpr
      linarith [h3]
    · apply (rpow_mul_gt_iff_log_z7m4 hY hp hq).mpr
      linarith [h4]
private lemma regionIndex_cond53_z7m4 {Y : ℝ} (hY : 1 < Y) {p q : ℕ} (hlo : Y ^ (3397 / 7830 : ℝ) < (p : ℝ)) (hhi : (p : ℝ) ≤ Y ^ (4 / 9 : ℝ)) (hqlo : (p : ℝ) ^ (-35 / 12 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ)) (hqhi : (q : ℝ) < (p : ℝ) ^ (-29 / 10 : ℝ) * Y ^ (17 / 12 : ℝ)) : regionIndex Y p q = 53 := by
  have hY0 : 0 < Y := by linarith
  have h53wit : (53 : ℕ) ∈ Finset.Icc 1 69 ∧ Y ^ (regionData 53 0 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (regionData 53 1 : ℝ) ∧ (p : ℝ) ^ (regionData 53 2 : ℝ) * Y ^ (regionData 53 3 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (regionData 53 4 : ℝ) * Y ^ (regionData 53 5 : ℝ) := by
    refine ⟨by norm_num, ?_⟩
    simpa [regionData] using And.intro hlo (And.intro hhi (And.intro hqlo hqhi))
  have hex : ∃ i : ℕ, i ∈ Finset.Icc 1 69 ∧ Y ^ (regionData i 0 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (regionData i 1 : ℝ) ∧ (p : ℝ) ^ (regionData i 2 : ℝ) * Y ^ (regionData i 3 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (regionData i 4 : ℝ) * Y ^ (regionData i 5 : ℝ) := ⟨53, h53wit⟩
  rw [regionIndex, dif_pos hex]
  refine (Nat.find_eq_iff hex).mpr ⟨h53wit, ?_⟩
  intro n hn hnc
  obtain ⟨hnmem, -, hphi, -, -⟩ := hnc
  rw [Finset.mem_Icc] at hnmem
  have hleQ : regionData n 1 ≤ (3397 / 7830 : ℚ) := region52_upper_z7m4 ⟨n, hn⟩
  have hleR : (regionData n 1 : ℝ) ≤ (3397 / 7830 : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hleQ
    have hcast : ((3397 / 7830 : ℚ) : ℝ) = (3397 / 7830 : ℝ) := by norm_num
    simpa [hcast] using h
  have hYle : Y ^ (regionData n 1 : ℝ) ≤ Y ^ (3397 / 7830 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY.le hleR
  linarith
private lemma regionIndex_cond66_z7m4 {Y : ℝ} (hY : 1 < Y) {p q : ℕ} (hlo : Y ^ (211 / 432 : ℝ) < (p : ℝ)) (hhi : (p : ℝ) ≤ Y ^ (281 / 570 : ℝ)) (hqlo : (p : ℝ) ^ (-58 / 9 : ℝ) * Y ^ (89 / 27 : ℝ) < (q : ℝ)) (hqhi : (q : ℝ) < (p : ℝ) ^ (-70 / 11 : ℝ) * Y ^ (36 / 11 : ℝ)) : regionIndex Y p q = 66 := by
  have hY0 : 0 < Y := by linarith
  have h66wit : (66 : ℕ) ∈ Finset.Icc 1 69 ∧ Y ^ (regionData 66 0 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (regionData 66 1 : ℝ) ∧ (p : ℝ) ^ (regionData 66 2 : ℝ) * Y ^ (regionData 66 3 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (regionData 66 4 : ℝ) * Y ^ (regionData 66 5 : ℝ) := by
    refine ⟨by norm_num, ?_⟩
    simpa [regionData] using And.intro hlo (And.intro hhi (And.intro hqlo hqhi))
  have hex : ∃ i : ℕ, i ∈ Finset.Icc 1 69 ∧ Y ^ (regionData i 0 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (regionData i 1 : ℝ) ∧ (p : ℝ) ^ (regionData i 2 : ℝ) * Y ^ (regionData i 3 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (regionData i 4 : ℝ) * Y ^ (regionData i 5 : ℝ) := ⟨66, h66wit⟩
  rw [regionIndex, dif_pos hex]
  refine (Nat.find_eq_iff hex).mpr ⟨h66wit, ?_⟩
  intro n hn hnc
  obtain ⟨hnmem, -, hphi, -, hqhi_n⟩ := hnc
  rw [Finset.mem_Icc] at hnmem
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hn) with hlt65 | h65
  · have hleQ : regionData n 1 ≤ (211 / 432 : ℚ) := region64_upper_z7m4 ⟨n, hlt65⟩
    have hleR : (regionData n 1 : ℝ) ≤ (211 / 432 : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hleQ
      have hcast : ((211 / 432 : ℚ) : ℝ) = (211 / 432 : ℝ) := by norm_num
      simpa [hcast] using h
    have hYle : Y ^ (regionData n 1 : ℝ) ≤ Y ^ (211 / 432 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY.le hleR
    linarith
  · subst n
    have hqhi65 : (q : ℝ) < (p : ℝ) ^ (-58 / 9 : ℝ) * Y ^ (89 / 27 : ℝ) := by simpa [regionData] using hqhi_n
    linarith
private lemma regionIndex_labels12_iff_z7m4 {Y : ℝ} (hY : 1 < Y) {p q : ℕ} : regionIndex Y p q ∈ labels12 ↔ (Y ^ (3397 / 7830 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (4 / 9 : ℝ) ∧ (p : ℝ) ^ (-35 / 12 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-29 / 10 : ℝ) * Y ^ (17 / 12 : ℝ)) ∨ (Y ^ (211 / 432 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (281 / 570 : ℝ) ∧ (p : ℝ) ^ (-58 / 9 : ℝ) * Y ^ (89 / 27 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-70 / 11 : ℝ) * Y ^ (36 / 11 : ℝ)) := by
  constructor
  · intro hmem
    have hne : regionIndex Y p q ≠ 0 := by
      intro h0
      rw [h0] at hmem
      simp [labels12] at hmem
    have hspec := regionIndex_prop hne
    have h12 : regionIndex Y p q = 53 ∨ regionIndex Y p q = 66 := by simpa [labels12] using hmem
    rcases h12 with h53 | h66
    · left
      rw [h53] at hspec
      have h' : Y ^ (3397 / 7830 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (4 / 9 : ℝ) ∧ (p : ℝ) ^ (-35 / 12 : ℝ) * Y ^ (17 / 12 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-29 / 10 : ℝ) * Y ^ (17 / 12 : ℝ) := by simpa [regionData] using hspec.2
      exact h'
    · right
      rw [h66] at hspec
      have h' : Y ^ (211 / 432 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (281 / 570 : ℝ) ∧ (p : ℝ) ^ (-58 / 9 : ℝ) * Y ^ (89 / 27 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ) ^ (-70 / 11 : ℝ) * Y ^ (36 / 11 : ℝ) := by simpa [regionData] using hspec.2
      exact h'
  · rintro (h53 | h66)
    · have hpos : 0 < (p : ℝ) := lt_trans (Real.rpow_pos_of_pos (by linarith) _) h53.1
      have hqpos : 0 < (q : ℝ) := lt_trans
        (mul_pos (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos (by linarith) _)) h53.2.2.1
      rw [regionIndex_cond53_z7m4 hY h53.1 h53.2.1 h53.2.2.1 h53.2.2.2]
      simp [labels12]
    · have hpos : 0 < (p : ℝ) := lt_trans (Real.rpow_pos_of_pos (by linarith) _) h66.1
      have hqpos : 0 < (q : ℝ) := lt_trans
        (mul_pos (Real.rpow_pos_of_pos hpos _) (Real.rpow_pos_of_pos (by linarith) _)) h66.2.2.1
      rw [regionIndex_cond66_z7m4 hY h66.1 h66.2.1 h66.2.2.1 h66.2.2.2]
      simp [labels12]
private lemma abs_log_sub_le_div_of_ge_z7m4 {A B c : ℝ} (hc : 0 < c) (hA : c ≤ A) (hB : c ≤ B) : |Real.log A - Real.log B| ≤ |A - B| / c := by
  have hA0 : 0 < A := lt_of_lt_of_le hc hA
  have hB0 : 0 < B := lt_of_lt_of_le hc hB
  rcases le_total A B with hAB | hBA
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hB0 hA0)
    rw [Real.log_div hB0.ne' hA0.ne'] at hlog
    have he : B / A - 1 = (B - A) / A := by field_simp [hA0.ne']
    rw [he] at hlog
    have hle : (B - A) / A ≤ (B - A) / c := by
      rw [div_le_div_iff₀ hA0 hc]
      nlinarith [sub_nonneg.mpr hAB, hA]
    have h1 : |Real.log A - Real.log B| = Real.log B - Real.log A := by rw [abs_of_nonpos (by linarith [Real.log_le_log hA0 hAB])]; ring
    have h2 : |A - B| = B - A := by rw [abs_of_nonpos (by linarith : A - B ≤ 0)]; ring
    rw [h1, h2]
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hA0 hB0)
    rw [Real.log_div hA0.ne' hB0.ne'] at hlog
    have he : A / B - 1 = (A - B) / B := by field_simp [hB0.ne']
    rw [he] at hlog
    have hle : (A - B) / B ≤ (A - B) / c := by
      rw [div_le_div_iff₀ hB0 hc]
      nlinarith [sub_nonneg.mpr hBA, hB]
    have h1 : |Real.log A - Real.log B| = Real.log A - Real.log B := by rw [abs_of_nonneg (by linarith [Real.log_le_log hB0 hBA])]
    have h2 : |A - B| = A - B := abs_of_nonneg (by linarith)
    rw [h1, h2]
    linarith
private lemma mertens_window_z7m4 {Y x1 x2 : ℝ} (hY : 1 < Y) (hx1 : 0 < x1) (hx12 : x1 ≤ x2) (hx2 : x2 ≤ 2 * x1) (hLbig : 1000 ≤ x1 * Real.log Y) : |(∑ p ∈ (Finset.Ioc ⌊Y ^ x1⌋₊ ⌊Y ^ x2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (x2 / x1)| ≤ 100 / (x1 * Real.log Y) := by
  have hY0 : 0 < Y := by linarith
  set L : ℝ := Real.log Y with hLdef
  have hLpos : 0 < L := Real.log_pos hY
  have hx2pos : 0 < x2 := lt_of_lt_of_le hx1 hx12
  have hQpos : 0 < x1 * L := mul_pos hx1 hLpos
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  set a : ℝ := Y ^ x1 with hadef
  set b : ℝ := Y ^ x2 with hbdef
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hY0 x1
  have hb_pos : 0 < b := Real.rpow_pos_of_pos hY0 x2
  have hloga : Real.log a = x1 * L := by rw [hadef, Real.log_rpow hY0, hLdef]
  have hlogb : Real.log b = x2 * L := by rw [hbdef, Real.log_rpow hY0, hLdef]
  have hba : a ≤ b := Real.rpow_le_rpow_of_exponent_le hY.le hx12
  set y : ℕ := ⌊Y ^ x1⌋₊ with hydef
  set v : ℕ := ⌊Y ^ x2⌋₊ with hvdef
  have hy2 : 2 ≤ y := by
    rw [hydef]
    apply Nat.le_floor
    have h1 : Real.exp 1000 ≤ Y ^ x1 := by
      rw [Real.rpow_def_of_pos hY0]
      have : Real.log Y * x1 = x1 * Real.log Y := by ring
      rw [this]
      exact Real.exp_le_exp.mpr hLbig
    have h2 : (2 : ℝ) ≤ Real.exp 1000 := by
      have := Real.add_one_le_exp 1000
      linarith
    simpa using le_trans h2 h1
  have hyv : y ≤ v := by
    rw [hydef, hvdef]
    exact Nat.floor_le_floor hba
  have hv2 : 2 ≤ v := le_trans hy2 hyv
  have hy_pos : 0 < (y : ℝ) := by exact_mod_cast (by omega : 0 < y)
  have hv_pos : 0 < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hya : (y : ℝ) ≤ a := by rw [hydef]; exact Nat.floor_le (Real.rpow_nonneg hY0.le x1)
  have hvb : (v : ℝ) ≤ b := by rw [hvdef]; exact Nat.floor_le (Real.rpow_nonneg hY0.le x2)
  have hya_lt : a < (y : ℝ) + 1 := by rw [hydef]; exact Nat.lt_floor_add_one a
  have hvb_lt : b < (v : ℝ) + 1 := by rw [hvdef]; exact Nat.lt_floor_add_one b
  have hya_half : a / 2 ≤ (y : ℝ) := by
    have hy2R : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy2
    nlinarith
  have hvb_half : b / 2 ≤ (v : ℝ) := by
    have hv2R : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv2
    nlinarith
  have hlogy_lo : Real.log (y : ℝ) ≥ x1 * L - Real.log 2 := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < a / 2) hya_half
    rw [Real.log_div ha_pos.ne' (by norm_num : (2 : ℝ) ≠ 0), hloga] at h
    exact h
  have hlogy_hi : Real.log (y : ℝ) ≤ x1 * L := by
    have h := Real.log_le_log hy_pos hya
    rwa [hloga] at h
  have hlogv_lo : Real.log (v : ℝ) ≥ x2 * L - Real.log 2 := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < b / 2) hvb_half
    rw [Real.log_div hb_pos.ne' (by norm_num : (2 : ℝ) ≠ 0), hlogb] at h
    exact h
  have hlogv_hi : Real.log (v : ℝ) ≤ x2 * L := by
    have h := Real.log_le_log hv_pos hvb
    rwa [hlogb] at h
  have hQhalf : x1 * L / 2 ≤ Real.log (y : ℝ) := by
    have : Real.log 2 ≤ x1 * L / 2 := by linarith
    linarith
  have hQhalf_v : x1 * L / 2 ≤ Real.log (v : ℝ) := by
    have hx2L : x1 * L ≤ x2 * L := by nlinarith [hx12, hLpos]
    have : Real.log 2 ≤ x1 * L / 2 := by linarith
    linarith
  have hlogy_pos : 0 < Real.log (y : ℝ) := by linarith
  have hlogv_pos : 0 < Real.log (v : ℝ) := by linarith
  set D : ℝ := Real.log (Real.log (v : ℝ)) - Real.log (Real.log (y : ℝ)) with hDdef
  set M : ℝ := Real.log (x2 / x1) with hMdef
  have hM_eq : M = Real.log (Real.log b) - Real.log (Real.log a) := by
    rw [hMdef, hloga, hlogb]
    have hratio : x2 / x1 = (x2 * L) / (x1 * L) := by field_simp [hx1.ne', hLpos.ne']
    rw [hratio]
    have hx2L_pos : 0 < x2 * L := mul_pos hx2pos hLpos
    rw [Real.log_div hx2L_pos.ne' hQpos.ne']
  have hD_diff : |D - M| ≤ 4 / (x1 * L) := by
    have h1 : |Real.log (Real.log (v : ℝ)) - Real.log (Real.log b)| ≤ 2 / (x1 * L) := by
      have hbase := abs_log_sub_le_div_of_ge_z7m4 (A := Real.log (v : ℝ))
        (B := Real.log b) (c := x1 * L / 2) (by positivity)
        hQhalf_v
        (by rw [hlogb]; linarith [hQpos, mul_le_mul_of_nonneg_right hx12 hLpos.le])
      have hdiff : |Real.log (v : ℝ) - Real.log b| ≤ Real.log 2 := by
        rw [abs_of_nonpos (by linarith [hlogv_hi, hlogb])]
        rw [hlogb]; linarith [hlogv_lo]
      have hden : 0 < x1 * L / 2 := by positivity
      have hstep1 : |Real.log (Real.log (v : ℝ)) - Real.log (Real.log b)| ≤ Real.log 2 / (x1 * L / 2) :=
        le_trans hbase (div_le_div_of_nonneg_right hdiff hden.le)
      have hstep2 : Real.log 2 / (x1 * L / 2) ≤ 2 / (x1 * L) := by
        have h2 : Real.log 2 / (x1 * L / 2) ≤ 1 / (x1 * L / 2) := div_le_div_of_nonneg_right hlog2le hden.le
        have e : (1 : ℝ) / (x1 * L / 2) = 2 / (x1 * L) := by field_simp
        linarith
      exact le_trans hstep1 hstep2
    have h2 : |Real.log (Real.log (y : ℝ)) - Real.log (Real.log a)| ≤ 2 / (x1 * L) := by
      have hbase := abs_log_sub_le_div_of_ge_z7m4 (A := Real.log (y : ℝ))
        (B := Real.log a) (c := x1 * L / 2) (by positivity)
        hQhalf
        (by rw [hloga]; linarith [hQpos])
      have hdiff : |Real.log (y : ℝ) - Real.log a| ≤ Real.log 2 := by
        rw [abs_of_nonpos (by linarith [hlogy_hi, hloga])]
        rw [hloga]; linarith [hlogy_lo]
      have hden : 0 < x1 * L / 2 := by positivity
      have hstep1 : |Real.log (Real.log (y : ℝ)) - Real.log (Real.log a)| ≤ Real.log 2 / (x1 * L / 2) :=
        le_trans hbase (div_le_div_of_nonneg_right hdiff hden.le)
      have hstep2 : Real.log 2 / (x1 * L / 2) ≤ 2 / (x1 * L) := by
        have hle2 : Real.log 2 / (x1 * L / 2) ≤ 1 / (x1 * L / 2) := div_le_div_of_nonneg_right hlog2le hden.le
        have e : (1 : ℝ) / (x1 * L / 2) = 2 / (x1 * L) := by field_simp
        linarith
      exact le_trans hstep1 hstep2
    have htri : |(Real.log (Real.log (v : ℝ)) - Real.log (Real.log b)) - (Real.log (Real.log (y : ℝ)) - Real.log (Real.log a))| ≤ |Real.log (Real.log (v : ℝ)) - Real.log (Real.log b)| + |Real.log (Real.log (y : ℝ)) - Real.log (Real.log a)| := by
      have h := abs_add_le (Real.log (Real.log (v : ℝ)) - Real.log (Real.log b))
        (-(Real.log (Real.log (y : ℝ)) - Real.log (Real.log a)))
      rw [abs_neg] at h
      have heq : (Real.log (Real.log (v : ℝ)) - Real.log (Real.log b)) + (-(Real.log (Real.log (y : ℝ)) - Real.log (Real.log a))) = (Real.log (Real.log (v : ℝ)) - Real.log (Real.log b)) - (Real.log (Real.log (y : ℝ)) - Real.log (Real.log a)) := by ring
      rwa [heq] at h
    have hDM_eq : D - M = (Real.log (Real.log (v : ℝ)) - Real.log (Real.log b)) - (Real.log (Real.log (y : ℝ)) - Real.log (Real.log a)) := by rw [hM_eq, hDdef]; ring
    rw [hDM_eq]
    have hsum_abs : |Real.log (Real.log (v : ℝ)) - Real.log (Real.log b)| + |Real.log (Real.log (y : ℝ)) - Real.log (Real.log a)| ≤ 2 / (x1 * L) + 2 / (x1 * L) := add_le_add h1 h2
    have h4e : 2 / (x1 * L) + 2 / (x1 * L) = 4 / (x1 * L) := by ring
    linarith [htri, hsum_abs, h4e]
  have hM_abs : |M| ≤ 1 := by
    rw [hMdef]
    have hxx : x2 / x1 ≤ 2 := by rw [div_le_iff₀ hx1]; linarith
    have h1 : 1 ≤ x2 / x1 := by rw [le_div_iff₀ hx1]; linarith
    have hposratio : 0 < x2 / x1 := div_pos hx2pos hx1
    have hlog := Real.log_le_log hposratio hxx
    have hlog2 : Real.log 2 ≤ 1 := hlog2le
    rw [abs_of_nonneg (Real.log_nonneg h1)]
    linarith
  have hD_abs : |D| ≤ 2 := by
    have htri := abs_sub_abs_le_abs_sub D M
    have h4 : 4 / (x1 * L) ≤ 1 := by
      rw [div_le_iff₀ hQpos]
      linarith [hLbig]
    nlinarith [htri, hM_abs, hD_diff, h4]
  have hsum_eq : LeanLab.PNTSieve.Mertens.E v - LeanLab.PNTSieve.Mertens.E y = ∑ p ∈ (Finset.Ioc ⌊Y ^ x1⌋₊ ⌊Y ^ x2⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    have h := LeanLab.Languasco2004.Decomp588d.E_block_eq y v hyv
    simpa [hydef, hvdef] using h
  rw [← hsum_eq]
  have hblock := LeanLab.Languasco2004.Decomp588d.reciprocal_block_bounds y v hy2 hyv
  set ccoef : ℝ := Real.log (y : ℝ) / (Real.log (y : ℝ) + Real.log 2) with hccoef
  have hcoef_loss : 1 - ccoef = Real.log 2 / (Real.log (y : ℝ) + Real.log 2) := by
    rw [hccoef]
    have hden : Real.log (y : ℝ) + Real.log 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hden_pos : 0 < Real.log (y : ℝ) + Real.log 2 := by linarith
  have hcoef_bound : Real.log 2 / (Real.log (y : ℝ) + Real.log 2) ≤ 2 / (x1 * L) := by
    have h1 : Real.log (y : ℝ) + Real.log 2 ≥ x1 * L / 2 := by linarith
    have h2 : Real.log 2 / (Real.log (y : ℝ) + Real.log 2) ≤ 1 / (x1 * L / 2) := by
      calc Real.log 2 / (Real.log (y : ℝ) + Real.log 2)
          ≤ 1 / (Real.log (y : ℝ) + Real.log 2) := div_le_div_of_nonneg_right hlog2le hden_pos.le
        _ ≤ 1 / (x1 * L / 2) := by
            apply one_div_le_one_div_of_le (by positivity) h1
    have e : (1 : ℝ) / (x1 * L / 2) = 2 / (x1 * L) := by field_simp
    linarith
  have h14 : 14 / Real.log (y : ℝ) ≤ 28 / (x1 * L) := by
    have h1 : 14 / Real.log (y : ℝ) ≤ 14 / (x1 * L / 2) := by apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hQhalf
    have e : (14 : ℝ) / (x1 * L / 2) = 28 / (x1 * L) := by field_simp; ring
    linarith
  have h32 : 32 / (x1 * L) ≤ 100 / (x1 * L) := by apply div_le_div_of_nonneg_right (by norm_num) hQpos.le
  -- lower bound
  have hlow : M - 100 / (x1 * L) ≤ LeanLab.PNTSieve.Mertens.E v - LeanLab.PNTSieve.Mertens.E y := by
    have hLb : ccoef * D - 14 / Real.log (y : ℝ) ≤ LeanLab.PNTSieve.Mertens.E v - LeanLab.PNTSieve.Mertens.E y := hblock.1
    have hloss : M - D ≤ |D - M| := by
      have := neg_abs_le (D - M)
      linarith
    have hcoefD : (1 - ccoef) * D ≤ |1 - ccoef| * |D| := by
      calc (1 - ccoef) * D ≤ |(1 - ccoef) * D| := le_abs_self _
        _ = |1 - ccoef| * |D| := abs_mul _ _
    have hcoef_abs : |1 - ccoef| = Real.log 2 / (Real.log (y : ℝ) + Real.log 2) := by rw [hcoef_loss, abs_of_nonneg (by positivity)]
    have hcoefD' : (1 - ccoef) * D ≤ 4 / (x1 * L) := by
      rw [hcoef_abs] at hcoefD
      have := mul_le_mul hcoef_bound hD_abs (abs_nonneg D) (by positivity : (0:ℝ) ≤ 2 / (x1 * L))
      calc (1 - ccoef) * D ≤ (Real.log 2 / (Real.log (y : ℝ) + Real.log 2)) * |D| := hcoefD
        _ ≤ (2 / (x1 * L)) * 2 := this
        _ = 4 / (x1 * L) := by ring
    have hD_ge : M - 4 / (x1 * L) ≤ D := by linarith [hloss, hD_diff]
    have hcoef_ge : M - 8 / (x1 * L) ≤ ccoef * D := by
      have hDD : D = ccoef * D + (1 - ccoef) * D := by ring
      have h8e : 4 / (x1 * L) + 4 / (x1 * L) = 8 / (x1 * L) := by ring
      linarith [hDD, hcoefD', hD_ge, h8e]
    have h36 : 36 / (x1 * L) ≤ 100 / (x1 * L) := div_le_div_of_nonneg_right (by norm_num) hQpos.le
    have h36e : 8 / (x1 * L) + 28 / (x1 * L) = 36 / (x1 * L) := by ring
    linarith [hLb, hcoef_ge, h14, h36, h36e]
  -- upper bound
  have hup : LeanLab.PNTSieve.Mertens.E v - LeanLab.PNTSieve.Mertens.E y ≤ M + 100 / (x1 * L) := by
    have hUb : LeanLab.PNTSieve.Mertens.E v - LeanLab.PNTSieve.Mertens.E y ≤ D + 14 / Real.log (y : ℝ) := hblock.2
    have hDM : D - M ≤ |D - M| := le_abs_self _
    have hDle : D ≤ M + 4 / (x1 * L) := by linarith [hDM, hD_diff]
    have h32e : 4 / (x1 * L) + 28 / (x1 * L) = 32 / (x1 * L) := by ring
    linarith [hUb, hDle, h14, h32, h32e]
  rw [abs_le]
  constructor <;> linarith
private lemma mem_Ioc_floor_rpow_iff_z7m4 {Y x1 x2 : ℝ} (hY : 0 < Y) {p : ℕ} (hp : 0 < p) : p ∈ Finset.Ioc ⌊Y ^ x1⌋₊ ⌊Y ^ x2⌋₊ ↔ Y ^ x1 < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ x2 := by
  rw [Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact (Nat.floor_lt' (by omega : p ≠ 0)).mp h1
    · have h2r : (p : ℝ) ≤ (⌊Y ^ x2⌋₊ : ℝ) := by exact_mod_cast h2
      exact le_trans h2r (Nat.floor_le (Real.rpow_nonneg hY.le x2))
  · rintro ⟨h1, h2⟩
    constructor
    · exact (Nat.floor_lt' (by omega : p ≠ 0)).mpr h1
    · exact Nat.le_floor h2
private lemma mem_Ioc_floor_ceil_iff_z7m4 {Y x1 x2 : ℝ} (hY : 0 < Y) {p : ℕ} (hp : 0 < p) : p ∈ Finset.Ioc ⌊Y ^ x1⌋₊ (Nat.ceil (Y ^ x2) - 1) ↔ Y ^ x1 < (p : ℝ) ∧ (p : ℝ) < Y ^ x2 := by
  have hr2pos : 0 < Y ^ x2 := Real.rpow_pos_of_pos hY x2
  have hceil_pos : 1 ≤ Nat.ceil (Y ^ x2) := by
    have h := Nat.le_ceil (Y ^ x2)
    have hcpos : (0 : ℝ) < (Nat.ceil (Y ^ x2) : ℕ) := lt_of_lt_of_le hr2pos h
    have : 0 < Nat.ceil (Y ^ x2) := by exact_mod_cast hcpos
    omega
  rw [Finset.mem_Ioc]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · exact (Nat.floor_lt' (by omega : p ≠ 0)).mp h1
    · by_contra hlt
      push_neg at hlt
      have : Nat.ceil (Y ^ x2) ≤ p := Nat.ceil_le.mpr hlt
      omega
  · rintro ⟨h1, h2⟩
    constructor
    · exact (Nat.floor_lt' (by omega : p ≠ 0)).mpr h1
    · have hple : p ≤ Nat.ceil (Y ^ x2) := by
        have hltR : (p : ℝ) < (Nat.ceil (Y ^ x2) : ℝ) := lt_of_lt_of_le h2 (Nat.le_ceil _)
        exact_mod_cast le_of_lt hltR
      rcases lt_or_eq_of_le hple with hplt | heq
      · omega
      · exfalso
        have hleceil : Y ^ x2 ≤ (p : ℝ) := by rw [heq]; exact Nat.le_ceil _
        linarith
private lemma sum_Ioc_chain_z7m4 (g : ℕ → ℝ) {A : ℕ → ℕ} (hA : Monotone A) : ∀ N : ℕ, (∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ioc (A k) (A (k + 1)), g n) = ∑ n ∈ Finset.Ioc (A 0) (A N), g n := by
  intro N
  induction N with
  | zero => simp [Finset.Ioc_self]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      exact Finset.sum_Ioc_consecutive g (hA (Nat.zero_le N)) (hA (Nat.le_succ N))
private lemma sum_range_log_ratio_z7m4 (xk : ℕ → ℝ) {N : ℕ} (hpos : ∀ k ≤ N, 0 < xk k) : ∑ k ∈ Finset.range N, Real.log (xk (k + 1) / xk k) = Real.log (xk N) - Real.log (xk 0) := by
  have hstep : ∀ k ∈ Finset.range N, Real.log (xk (k + 1) / xk k) = Real.log (xk (k + 1)) - Real.log (xk k) := by
    intro k hk
    have hklt : k < N := Finset.mem_range.mp hk
    rw [Real.log_div (ne_of_gt (hpos (k + 1) (by omega)))
      (ne_of_gt (hpos k (by omega)))]
  rw [Finset.sum_congr rfl hstep, Finset.sum_range_sub (fun k => Real.log (xk k)) N]
private lemma riemann_prime_lower_closed_z7m4 {Y x y α M ε δ : ℝ} {N : ℕ} {f : ℝ → ℝ} (hY : 1 < Y) (hα : 0 < α) (hxα : α ≤ x) (hxy : x ≤ y) (hy2x : y ≤ 2 * x) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 < δ) (hN : 1 ≤ N) (hNd : (y - x) / (N : ℝ) ≤ δ) (hLbig : 1000 ≤ α * Real.log Y) (hfcont : ContinuousOn f (Set.Icc x y)) (hfnn : ∀ s ∈ Set.Icc x y, 0 ≤ f s) (hfb : ∀ s ∈ Set.Icc x y, f s ≤ M) (hfmod : ∀ s ∈ Set.Icc x y, ∀ t ∈ Set.Icc x y, |s - t| ≤ δ → |f s - f t| ≤ ε) : (∑ p ∈ (Finset.Ioc ⌊Y ^ x⌋₊ ⌊Y ^ y⌋₊).filter Nat.Prime, f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)) ≥ (∫ s in x..y, f s / s) - 2 * ε * Real.log (y / x) - 100 * M * (N : ℝ) / (α * Real.log Y) := by
  have hY0 : 0 < Y := by linarith
  set L : ℝ := Real.log Y with hLdef
  have hLpos : 0 < L := Real.log_pos hY
  have hαL : 1000 ≤ α * L := by rwa [hLdef]
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNr : (N : ℝ) ≠ 0 := hNpos.ne'
  let xk : ℕ → ℝ := fun k => x + (k : ℝ) * ((y - x) / (N : ℝ))
  have hxk0 : xk 0 = x := by dsimp [xk]; ring
  have hxkN : xk N = y := by
    dsimp [xk]
    field_simp [hNr]
    ring
  have hstep_nn : 0 ≤ (y - x) / (N : ℝ) := div_nonneg (by linarith) hNpos.le
  have hxk_mono : Monotone xk := by
    intro a b hab
    dsimp [xk]
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith [hstep_nn, habR]
  have hxk_diff : ∀ k : ℕ, xk (k + 1) - xk k = (y - x) / (N : ℝ) := by
    intro k
    dsimp [xk]
    push_cast
    ring
  have hxk_mem : ∀ k ≤ N, xk k ∈ Set.Icc x y := by
    intro k hk
    constructor
    · rw [← hxk0]
      exact hxk_mono (Nat.zero_le k)
    · rw [← hxkN]
      exact hxk_mono hk
  have hxk_pos : ∀ k ≤ N, 0 < xk k := by
    intro k hk
    have hmem := hxk_mem k hk
    linarith [hα, hxα, hmem.1]
  have hxk_le_two : ∀ k < N, xk (k + 1) ≤ 2 * xk k := by
    intro k hk
    have h1 : xk (k + 1) ≤ y := (hxk_mem (k + 1) (by omega)).2
    have h2 : x ≤ xk k := (hxk_mem k (by omega)).1
    linarith
  let A : ℕ → ℕ := fun k => ⌊Y ^ (xk k)⌋₊
  have hA_mono : Monotone A := by
    intro a b hab
    dsimp [A]
    exact Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hY.le (hxk_mono hab))
  have hA0 : A 0 = ⌊Y ^ x⌋₊ := by dsimp [A]; rw [hxk0]
  have hAN : A N = ⌊Y ^ y⌋₊ := by dsimp [A]; rw [hxkN]
  let Fp : ℕ → ℝ := fun p => f (Real.log (p : ℝ) / L) / (p : ℝ)
  let g : ℕ → ℝ := fun n => if n.Prime then Fp n else 0
  have hsumg : (∑ n ∈ Finset.Ioc (A 0) (A N), g n) = ∑ p ∈ (Finset.Ioc ⌊Y ^ x⌋₊ ⌊Y ^ y⌋₊).filter Nat.Prime, f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ) := by
    rw [hA0, hAN]
    dsimp [g, Fp]
    rw [Finset.sum_filter]
  have hS_eq : (∑ p ∈ (Finset.Ioc ⌊Y ^ x⌋₊ ⌊Y ^ y⌋₊).filter Nat.Prime, f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)) = ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ioc (A k) (A (k + 1)), g n := by
    rw [← hsumg]
    exact (sum_Ioc_chain_z7m4 g hA_mono N).symm
  let c : ℕ → ℝ := fun k => max (f (xk (k + 1)) - ε) 0
  have hck_nn : ∀ k, 0 ≤ c k := fun k => le_max_right _ _
  have hck_le : ∀ k < N, c k ≤ M := by
    intro k hk
    have hmem : xk (k + 1) ∈ Set.Icc x y := hxk_mem (k + 1) (by omega)
    have hf := hfb _ hmem
    exact max_le (by linarith) hM
  have hblock_lower : ∀ k < N, ∑ n ∈ Finset.Ioc (A k) (A (k + 1)), g n ≥ c k * Real.log (xk (k + 1) / xk k) - 100 * M / (α * L) := by
    intro k hk
    have hxkpos : 0 < xk k := hxk_pos k (by omega)
    have hxkpos1 : 0 < xk (k + 1) := hxk_pos (k + 1) (by omega)
    have hwin := mertens_window_z7m4 hY hxkpos (hxk_mono (Nat.le_succ k))
      (hxk_le_two k hk)
      (by
        have hge : α ≤ xk k := le_trans hxα (hxk_mem k (by omega)).1
        nlinarith [hαL, hge, hLpos])
    let S1 : ℝ := ∑ p ∈ (Finset.Ioc (A k) (A (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
    have hW' : |S1 - Real.log (xk (k + 1) / xk k)| ≤ 100 / (xk k * L) := by simpa [S1, A, hLdef] using hwin
    have hblockg : ∑ n ∈ Finset.Ioc (A k) (A (k + 1)), g n = ∑ p ∈ (Finset.Ioc (A k) (A (k + 1))).filter Nat.Prime, f (Real.log (p : ℝ) / L) / (p : ℝ) := by
      dsimp [g, Fp]
      rw [Finset.sum_filter]
    have hterm : ∀ p ∈ (Finset.Ioc (A k) (A (k + 1))).filter Nat.Prime, c k * ((1 : ℝ) / (p : ℝ)) ≤ f (Real.log (p : ℝ) / L) / (p : ℝ) := by
      intro p hp
      obtain ⟨hpmem, hpprime⟩ := Finset.mem_filter.mp hp
      have hppos : 0 < p := hpprime.pos
      have hpmem' : p ∈ Finset.Ioc ⌊Y ^ (xk k)⌋₊ ⌊Y ^ (xk (k + 1))⌋₊ := by simpa [A] using hpmem
      have hIoc := (mem_Ioc_floor_rpow_iff_z7m4 hY0 hppos).mp hpmem'
      have htlo : xk k < Real.log (p : ℝ) / L := by
        have h := (rpow_lt_iff_log_div_lt_z7m4 hY (by exact_mod_cast hppos)).mp hIoc.1
        simpa [hLdef] using h
      have hthi : Real.log (p : ℝ) / L ≤ xk (k + 1) := by
        have h := (le_rpow_iff_log_div_le_z7m4 hY (by exact_mod_cast hppos)).mp hIoc.2
        simpa [hLdef] using h
      have htmem : Real.log (p : ℝ) / L ∈ Set.Icc x y := ⟨le_trans (hxk_mem k (by omega)).1 htlo.le,
          le_trans hthi (hxk_mem (k + 1) (by omega)).2⟩
      have hmem2 : xk (k + 1) ∈ Set.Icc x y := hxk_mem (k + 1) (by omega)
      have hdist : |Real.log (p : ℝ) / L - xk (k + 1)| ≤ δ := by
        have hle : Real.log (p : ℝ) / L ≤ xk (k + 1) := hthi
        rw [abs_of_nonpos (by linarith)]
        have hdiff := hxk_diff k
        linarith
      have hmod := hfmod _ htmem _ hmem2 hdist
      have hge : f (xk (k + 1)) - ε ≤ f (Real.log (p : ℝ) / L) := by
        have h1 := (abs_le.mp hmod).1
        linarith
      have hnn := hfnn _ htmem
      have hft : c k ≤ f (Real.log (p : ℝ) / L) := by
        dsimp [c]
        exact max_le hge hnn
      have hpposR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hppos
      have hmul := mul_le_mul_of_nonneg_right hft (by positivity : (0 : ℝ) ≤ ((p : ℝ))⁻¹)
      calc c k * ((1 : ℝ) / (p : ℝ)) = c k * ((p : ℝ))⁻¹ := by rw [one_div]
        _ ≤ f (Real.log (p : ℝ) / L) * ((p : ℝ))⁻¹ := hmul
        _ = f (Real.log (p : ℝ) / L) / (p : ℝ) := by ring
    have hsum_ineq : c k * S1 ≤ ∑ p ∈ (Finset.Ioc (A k) (A (k + 1))).filter Nat.Prime, f (Real.log (p : ℝ) / L) / (p : ℝ) := by
      calc c k * S1 = ∑ p ∈ (Finset.Ioc (A k) (A (k + 1))).filter Nat.Prime,
            c k * ((1 : ℝ) / (p : ℝ)) := by
            dsimp [S1]
            rw [Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum hterm
    have hS1_low : Real.log (xk (k + 1) / xk k) - 100 / (xk k * L) ≤ S1 := by
      have h := (abs_le.mp hW').1
      linarith
    have hc_nn := hck_nn k
    have h1 := mul_le_mul_of_nonneg_left hS1_low hc_nn
    have herr_le : c k * (100 / (xk k * L)) ≤ 100 * M / (α * L) := by
      have hden1 : 0 < xk k * L := mul_pos hxkpos hLpos
      have hden2 : 0 < α * L := mul_pos hα hLpos
      have hge : α ≤ xk k := le_trans hxα (hxk_mem k (by omega)).1
      have hdiv : 100 / (xk k * L) ≤ 100 / (α * L) := div_le_div_of_nonneg_left (by norm_num) hden2 (by nlinarith [hge, hLpos])
      have hcM := hck_le k hk
      calc c k * (100 / (xk k * L)) ≤ M * (100 / (α * L)) := mul_le_mul hcM hdiv (by positivity) hM
        _ = 100 * M / (α * L) := by ring
    have h3 : c k * Real.log (xk (k + 1) / xk k) - 100 * M / (α * L) ≤ c k * S1 := by
      have := mul_le_mul_of_nonneg_left hS1_low hc_nn
      linarith [herr_le, this]
    rw [hblockg]
    exact le_trans h3 hsum_ineq
  have hsum_lower : (∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ioc (A k) (A (k + 1)), g n) ≥ (∑ k ∈ Finset.range N, c k * Real.log (xk (k + 1) / xk k)) - 100 * M * (N : ℝ) / (α * L) := by
    have hsum := Finset.sum_le_sum (fun k hk =>
      hblock_lower k (Finset.mem_range.mp hk))
    have hconst : (∑ k ∈ Finset.range N, (100 * M / (α * L) : ℝ)) = 100 * M * (N : ℝ) / (α * L) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    have h' : (∑ k ∈ Finset.range N, (c k * Real.log (xk (k + 1) / xk k) - 100 * M / (α * L))) ≤ ∑ k ∈ Finset.range N, ∑ n ∈ Finset.Ioc (A k) (A (k + 1)), g n := hsum
    rw [Finset.sum_sub_distrib, hconst] at h'
    linarith
  have hfk_cont : ∀ k < N, ContinuousOn (fun s : ℝ => f s / s) (Set.Icc (xk k) (xk (k + 1))) := by
    intro k hk
    have hsub : Set.Icc (xk k) (xk (k + 1)) ⊆ Set.Icc x y := by
      intro s hs
      exact ⟨le_trans (hxk_mem k (by omega)).1 hs.1,
        le_trans hs.2 (hxk_mem (k + 1) (by omega)).2⟩
    have hfc : ContinuousOn f (Set.Icc (xk k) (xk (k + 1))) := hfcont.mono hsub
    have hsc : ContinuousOn (fun s : ℝ => s⁻¹) (Set.Icc (xk k) (xk (k + 1))) := by
      apply ContinuousOn.inv₀ continuousOn_id
      intro s hs
      exact (lt_of_lt_of_le (hxk_pos k (by omega)) hs.1).ne'
    have hprod := hfc.mul hsc
    convert hprod using 1
    ext s
    rw [Pi.mul_apply, div_eq_mul_inv]
  have hint : ∀ k < N, IntervalIntegrable (fun s : ℝ => f s / s) MeasureTheory.volume (xk k) (xk (k + 1)) := by
    intro k hk
    exact (hfk_cont k hk).intervalIntegrable_of_Icc (hxk_mono (Nat.le_succ k))
  have hint_block : ∀ k < N, (∫ s in xk k..xk (k + 1), f s / s) ≤ (c k + 2 * ε) * Real.log (xk (k + 1) / xk k) := by
    intro k hk
    have hle : xk k ≤ xk (k + 1) := hxk_mono (Nat.le_succ k)
    have hsub : Set.Icc (xk k) (xk (k + 1)) ⊆ Set.Icc x y := by
      intro s hs
      exact ⟨le_trans (hxk_mem k (by omega)).1 hs.1,
        le_trans hs.2 (hxk_mem (k + 1) (by omega)).2⟩
    have hbound_cont : ContinuousOn (fun s : ℝ => (c k + 2 * ε) * s⁻¹) (Set.Icc (xk k) (xk (k + 1))) := by
      have hsc : ContinuousOn (fun s : ℝ => s⁻¹) (Set.Icc (xk k) (xk (k + 1))) := by
        apply ContinuousOn.inv₀ continuousOn_id
        intro s hs
        exact (lt_of_lt_of_le (hxk_pos k (by omega)) hs.1).ne'
      exact continuousOn_const.mul hsc
    have hmono : ∀ s ∈ Set.Icc (xk k) (xk (k + 1)), f s / s ≤ (c k + 2 * ε) * s⁻¹ := by
      intro s hs
      have hsxy : s ∈ Set.Icc x y := hsub hs
      have hs_pos : 0 < s := lt_of_lt_of_le (hxk_pos k (by omega)) hs.1
      have hmem2 : xk (k + 1) ∈ Set.Icc x y := hxk_mem (k + 1) (by omega)
      have hdist : |s - xk (k + 1)| ≤ δ := by
        rw [abs_of_nonpos (by linarith [hs.2])]
        have hdiff := hxk_diff k
        linarith [hs.1, hdiff, hNd]
      have hmod := hfmod s hsxy _ hmem2 hdist
      have hfs_le : f s ≤ f (xk (k + 1)) + ε := by
        have h1 := (abs_le.mp hmod).2
        linarith
      have hfx_le : f (xk (k + 1)) ≤ c k + ε := by
        dsimp [c]
        by_cases hcase : ε ≤ f (xk (k + 1))
        · have hmax : max (f (xk (k + 1)) - ε) 0 = f (xk (k + 1)) - ε := max_eq_left (by linarith)
          linarith
        · push_neg at hcase
          have hmax : max (f (xk (k + 1)) - ε) 0 = 0 := max_eq_right (by linarith)
          linarith
      have hfs : f s ≤ c k + 2 * ε := by linarith
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hfs (by positivity)
    have hI := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hle
      ((hfk_cont k hk).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hle)
      (hbound_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hle) hmono
    have hInt : (∫ s in xk k..xk (k + 1), (c k + 2 * ε) * s⁻¹) = (c k + 2 * ε) * Real.log (xk (k + 1) / xk k) := by
      rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos (hxk_pos k (by omega)) (hxk_pos (k + 1) (by omega))]
    rwa [hInt] at hI
  have hIntSum : (∑ k ∈ Finset.range N, ∫ s in xk k..xk (k + 1), f s / s) = ∫ s in x..y, f s / s := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (a := xk) (n := N) (f := fun s : ℝ => f s / s)
      (μ := MeasureTheory.volume) hint
    rw [hxk0, hxkN] at h
    exact h
  have hIntUpper : (∫ s in x..y, f s / s) ≤ (∑ k ∈ Finset.range N, c k * Real.log (xk (k + 1) / xk k)) + 2 * ε * Real.log (y / x) := by
    rw [← hIntSum]
    have hsumle := Finset.sum_le_sum (fun k hk =>
      hint_block k (Finset.mem_range.mp hk))
    have hdist : (∑ k ∈ Finset.range N, (c k + 2 * ε) * Real.log (xk (k + 1) / xk k)) = (∑ k ∈ Finset.range N, c k * Real.log (xk (k + 1) / xk k)) + 2 * ε * (∑ k ∈ Finset.range N, Real.log (xk (k + 1) / xk k)) := by
      have h1 : ∀ k ∈ Finset.range N, (c k + 2 * ε) * Real.log (xk (k + 1) / xk k) = c k * Real.log (xk (k + 1) / xk k) + (2 * ε) * Real.log (xk (k + 1) / xk k) := by intro k hk; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlogsum := sum_range_log_ratio_z7m4 xk (N := N) (fun k hk => hxk_pos k hk)
    have hlogyx : Real.log (xk N) - Real.log (xk 0) = Real.log (y / x) := by rw [hxk0, hxkN, Real.log_div (by linarith : y ≠ 0) (by linarith : x ≠ 0)]
    calc (∑ k ∈ Finset.range N, ∫ s in xk k..xk (k + 1), f s / s)
        ≤ ∑ k ∈ Finset.range N,
            (c k + 2 * ε) * Real.log (xk (k + 1) / xk k) := hsumle
      _ = (∑ k ∈ Finset.range N, c k * Real.log (xk (k + 1) / xk k)) +
            2 * ε * (∑ k ∈ Finset.range N, Real.log (xk (k + 1) / xk k)) := hdist
      _ = (∑ k ∈ Finset.range N, c k * Real.log (xk (k + 1) / xk k)) +
            2 * ε * Real.log (y / x) := by rw [hlogsum, hlogyx]
  rw [hS_eq]
  linarith [hsum_lower, hIntUpper]
private lemma riemann_prime_lower_strict_z7m4 {Y x y α M ε δ : ℝ} {N : ℕ} {f : ℝ → ℝ} (hY : 1 < Y) (hα : 0 < α) (hxα : α ≤ x) (hxy : x ≤ y) (hy2x : y ≤ 2 * x) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hδ : 0 < δ) (hN : 1 ≤ N) (hNd : (y - x) / (N : ℝ) ≤ δ) (hLbig : 1000 ≤ α * Real.log Y) (hfcont : ContinuousOn f (Set.Icc x y)) (hfnn : ∀ s ∈ Set.Icc x y, 0 ≤ f s) (hfb : ∀ s ∈ Set.Icc x y, f s ≤ M) (hfmod : ∀ s ∈ Set.Icc x y, ∀ t ∈ Set.Icc x y, |s - t| ≤ δ → |f s - f t| ≤ ε) : (∑ p ∈ (Finset.Ioc ⌊Y ^ x⌋₊ (Nat.ceil (Y ^ y) - 1)).filter Nat.Prime, f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)) ≥ (∫ s in x..y, f s / s) - 2 * ε * Real.log (y / x) - 101 * M * (N : ℝ) / (α * Real.log Y) := by
  have hclosed := riemann_prime_lower_closed_z7m4 hY hα hxα hxy hy2x hM hε hδ hN hNd
    hLbig hfcont hfnn hfb hfmod
  have hY0 : 0 < Y := by linarith
  have hLpos : 0 < Real.log Y := Real.log_pos hY
  let Tclosed : Finset ℕ := (Finset.Ioc ⌊Y ^ x⌋₊ ⌊Y ^ y⌋₊).filter Nat.Prime
  let Tstrict : Finset ℕ := (Finset.Ioc ⌊Y ^ x⌋₊ (Nat.ceil (Y ^ y) - 1)).filter Nat.Prime
  let Fp : ℕ → ℝ := fun p => f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)
  have hsub : Tstrict ⊆ Tclosed := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    have hpI' : p ∈ Finset.Ioc ⌊Y ^ x⌋₊ ⌊Y ^ y⌋₊ := by
      rw [Finset.mem_Ioc] at hpI ⊢
      have hceil_le : Nat.ceil (Y ^ y) - 1 ≤ ⌊Y ^ y⌋₊ := by
        have hc := Nat.ceil_le_floor_add_one (Y ^ y)
        omega
      exact ⟨by omega, le_trans hpI.2 hceil_le⟩
    exact Finset.mem_filter.mpr ⟨hpI', hpp⟩
  have hdiff_bound : (∑ p ∈ Tclosed \ Tstrict, Fp p) ≤ M / (α * Real.log Y) := by
    have hcard : (Tclosed \ Tstrict).card ≤ 1 := by
      have hsubsing : Tclosed \ Tstrict ⊆ {⌊Y ^ y⌋₊} := by
        intro q hq
        rw [Finset.mem_sdiff] at hq
        obtain ⟨hqc, hqns⟩ := hq
        obtain ⟨hqI, hqp⟩ := Finset.mem_filter.mp hqc
        rw [Finset.mem_Ioc] at hqI
        have hfloor_le_ceil : ⌊Y ^ y⌋₊ ≤ Nat.ceil (Y ^ y) := Nat.floor_le_ceil (Y ^ y)
        have hq_ge_ceil : Nat.ceil (Y ^ y) ≤ q := by
          by_contra hlt
          push_neg at hlt
          have hqle : q ≤ Nat.ceil (Y ^ y) - 1 := by omega
          exact hqns (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqI.1, hqle⟩, hqp⟩)
        have hqeq : q = ⌊Y ^ y⌋₊ := by omega
        simp [hqeq]
      have hc := Finset.card_le_card hsubsing
      simpa using hc
    have hterm_bound : ∀ q ∈ Tclosed \ Tstrict, Fp q ≤ M / (α * Real.log Y) := by
      intro q hq
      rw [Finset.mem_sdiff] at hq
      obtain ⟨hqc, hqns⟩ := hq
      obtain ⟨hqI, hqp⟩ := Finset.mem_filter.mp hqc
      rw [Finset.mem_Ioc] at hqI
      have hfloor_le_ceil : ⌊Y ^ y⌋₊ ≤ Nat.ceil (Y ^ y) := Nat.floor_le_ceil (Y ^ y)
      have hq_ge_ceil : Nat.ceil (Y ^ y) ≤ q := by
        by_contra hlt
        push_neg at hlt
        have hqle : q ≤ Nat.ceil (Y ^ y) - 1 := by omega
        exact hqns (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqI.1, hqle⟩, hqp⟩)
      have hqeqfloor : q = ⌊Y ^ y⌋₊ := by omega
      have hqeqceil : q = Nat.ceil (Y ^ y) := by omega
      have hq_pos : 0 < q := hqp.pos
      have hq_le_Yy : (q : ℝ) ≤ Y ^ y := by
        rw [hqeqfloor]
        exact Nat.floor_le (Real.rpow_nonneg hY0.le y)
      have hYy_le_q : Y ^ y ≤ (q : ℝ) := by
        rw [hqeqceil]
        exact Nat.le_ceil _
      have hYy_eq : Y ^ y = (q : ℝ) := le_antisymm hYy_le_q hq_le_Yy
      have hq_posR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
      have hlogq : Real.log (q : ℝ) / Real.log Y = y := by rw [← hYy_eq, Real.log_rpow hY0, mul_div_cancel_right₀ y hLpos.ne']
      have hFp_eq : Fp q = f y / (q : ℝ) := by
        dsimp [Fp]
        rw [hlogq]
      have hy_mem : y ∈ Set.Icc x y := ⟨hxy, le_rfl⟩
      have hfy_le : f y ≤ M := hfb y hy_mem
      have hfy_nn : 0 ≤ f y := hfnn y hy_mem
      have hq_ge : α * Real.log Y ≤ (q : ℝ) := by
        have hyα : α ≤ y := le_trans hxα hxy
        have hYα_le : Y ^ α ≤ Y ^ y := Real.rpow_le_rpow_of_exponent_le hY.le hyα
        have hYα_eq : Y ^ α = Real.exp (α * Real.log Y) := by rw [Real.rpow_def_of_pos hY0, mul_comm]
        have hexp : α * Real.log Y ≤ Real.exp (α * Real.log Y) := by
          have := Real.add_one_le_exp (α * Real.log Y)
          linarith
        have : α * Real.log Y ≤ (q : ℝ) := by
          rw [← hYy_eq]
          exact le_trans (le_trans hexp (le_of_eq hYα_eq.symm)) hYα_le
        exact this
      have hden : 0 < α * Real.log Y := by nlinarith [hα, hLpos, hLbig]
      rw [hFp_eq]
      have hdiv_le : f y / (q : ℝ) ≤ M / (q : ℝ) := div_le_div_of_nonneg_right hfy_le hq_posR.le
      have hdiv2 : M / (q : ℝ) ≤ M / (α * Real.log Y) := div_le_div_of_nonneg_left hM hden hq_ge
      exact le_trans hdiv_le hdiv2
    have hsum_le : (∑ q ∈ Tclosed \ Tstrict, Fp q) ≤ ∑ q ∈ Tclosed \ Tstrict, (M / (α * Real.log Y) : ℝ) := Finset.sum_le_sum hterm_bound
    have hconst : (∑ q ∈ Tclosed \ Tstrict, (M / (α * Real.log Y) : ℝ)) = ((Tclosed \ Tstrict).card : ℝ) * (M / (α * Real.log Y)) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hMn : 0 ≤ M / (α * Real.log Y) := by positivity
    have hcardR : (((Tclosed \ Tstrict).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hcard_mul : (((Tclosed \ Tstrict).card : ℕ) : ℝ) * (M / (α * Real.log Y)) ≤ 1 * (M / (α * Real.log Y)) := mul_le_mul_of_nonneg_right hcardR hMn
    calc (∑ q ∈ Tclosed \ Tstrict, Fp q)
        ≤ ∑ q ∈ Tclosed \ Tstrict, (M / (α * Real.log Y) : ℝ) := hsum_le
      _ = (((Tclosed \ Tstrict).card : ℕ) : ℝ) * (M / (α * Real.log Y)) := hconst
      _ ≤ 1 * (M / (α * Real.log Y)) := hcard_mul
      _ = M / (α * Real.log Y) := by ring
  have hclosed_eq : (∑ p ∈ Tclosed, Fp p) = (∑ p ∈ Tstrict, Fp p) + (∑ p ∈ Tclosed \ Tstrict, Fp p) := by
    have h := Finset.sum_sdiff hsub (f := Fp)
    linarith
  have hSdiff : (∑ p ∈ Tclosed, Fp p) - (∑ p ∈ Tstrict, Fp p) ≤ M / (α * Real.log Y) := by linarith
  have hMterm : M / (α * Real.log Y) ≤ M * (N : ℝ) / (α * Real.log Y) := by
    have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hden : 0 < α * Real.log Y := by nlinarith [hα, hLpos, hLbig]
    rw [div_le_div_iff₀ hden hden]
    have hMN : M ≤ M * (N : ℝ) := by
      have := mul_le_mul_of_nonneg_left hNR hM
      simpa using this
    exact mul_le_mul_of_nonneg_right hMN hden.le
  have hStrict_eq : (∑ p ∈ Tstrict, Fp p) = ∑ p ∈ (Finset.Ioc ⌊Y ^ x⌋₊ (Nat.ceil (Y ^ y) - 1)).filter Nat.Prime, f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ) := rfl
  have hClosed_eq : (∑ p ∈ Tclosed, Fp p) = ∑ p ∈ (Finset.Ioc ⌊Y ^ x⌋₊ ⌊Y ^ y⌋₊).filter Nat.Prime, f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ) := rfl
  rw [hStrict_eq]
  have hclosed' : (∫ s in x..y, f s / s) - 2 * ε * Real.log (y / x) - 100 * M * (N : ℝ) / (α * Real.log Y) ≤ ∑ p ∈ Tclosed, Fp p := by rw [hClosed_eq]; exact hclosed
  have hsplit : 101 * M * (N : ℝ) / (α * Real.log Y) = 100 * M * (N : ℝ) / (α * Real.log Y) + M * (N : ℝ) / (α * Real.log Y) := by ring
  linarith [hclosed', hSdiff, hMterm, hsplit]
private lemma Gfun_continuousOn_z7m4 (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Ici 1)) : ContinuousOn (fun z : ℝ × ℝ => w ((1 - z.1 - z.2)/z.2) / z.2) (Set.Icc (1/3 : ℝ) (1/2) ×ˢ Set.Icc (1/10 : ℝ) (1/5)) := by
  have hK := full_kernel_continuousOn' w hw
  have hprod : ContinuousOn (fun z : ℝ × ℝ => z.1 * z.2 * (w ((1 - z.1 - z.2)/z.2) / (z.1 * z.2^2))) (Set.Icc (1/3 : ℝ) (1/2) ×ˢ Set.Icc (1/10 : ℝ) (1/5)) := (continuous_fst.continuousOn.mul continuous_snd.continuousOn).mul hK
  apply hprod.congr
  intro z hz
  have ht : z.1 ≠ 0 := by linarith [hz.1.1]
  have hu : z.2 ≠ 0 := by linarith [hz.2.1]
  field_simp [ht, hu]
private lemma Hfun_continuousOn_z7m4 (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Ici 1)) : ContinuousOn (fun z : ℝ × ℝ => w ((1 - z.1 - z.2)/z.2) / z.2 / z.2) (Set.Icc (1/3 : ℝ) (1/2) ×ˢ Set.Icc (1/10 : ℝ) (1/5)) := by
  have hK := full_kernel_continuousOn' w hw
  have hprod : ContinuousOn (fun z : ℝ × ℝ => z.1 * (w ((1 - z.1 - z.2)/z.2) / (z.1 * z.2^2))) (Set.Icc (1/3 : ℝ) (1/2) ×ˢ Set.Icc (1/10 : ℝ) (1/5)) := continuous_fst.continuousOn.mul hK
  apply hprod.congr
  intro z hz
  have ht : z.1 ≠ 0 := by linarith [hz.1.1]
  have hu : z.2 ≠ 0 := by linarith [hz.2.1]
  field_simp [ht, hu]
private lemma Gfun_bounds_z7m4 {w : ℝ → ℝ} (hw : IsBuchstab w) {t u : ℝ} (ht0 : 1/3 ≤ t) (ht1 : t ≤ 1/2) (hu0 : 1/10 ≤ u) (hu1 : u ≤ 1/5) : 0 ≤ w ((1 - t - u)/u) / u ∧ w ((1 - t - u)/u) / u ≤ 10 := by
  have hu_pos : 0 < u := by linarith
  have hv1 : 1 ≤ (1 - t - u)/u := by
    rw [le_div_iff₀ hu_pos]
    linarith
  have hwb := w_bounds hw hv1
  constructor
  · exact div_nonneg (by linarith [hwb.1]) hu_pos.le
  · apply (div_le_iff₀ hu_pos).mpr
    have h2 : (10 : ℝ) * u ≥ 1 := by linarith
    nlinarith [hwb.2, h2, hu_pos]
private lemma Hfun_bounds_z7m4 {w : ℝ → ℝ} (hw : IsBuchstab w) {t u : ℝ} (ht0 : 1/3 ≤ t) (ht1 : t ≤ 1/2) (hu0 : 1/10 ≤ u) (hu1 : u ≤ 1/5) : 0 ≤ w ((1 - t - u)/u)/u/u ∧ w ((1 - t - u)/u)/u/u ≤ 100 := by
  have hG := Gfun_bounds_z7m4 hw ht0 ht1 hu0 hu1
  have hu_pos : 0 < u := by linarith
  constructor
  · exact div_nonneg hG.1 hu_pos.le
  · have h1 : w ((1 - t - u)/u) / u / u ≤ 10 / u := div_le_div_of_nonneg_right hG.2 hu_pos.le
    have h2 : 10 / u ≤ 100 := by
      rw [div_le_iff₀ hu_pos]
      linarith
    exact le_trans h1 h2
private lemma Gfun_uniform_z7m4 (w : ℝ → ℝ) (hw : IsBuchstab w) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ t u u' : ℝ, (1/3 : ℝ) ≤ t → t ≤ 1/2 → (1/10 : ℝ) ≤ u → u ≤ 1/5 → (1/10 : ℝ) ≤ u' → u' ≤ 1/5 → |u - u'| ≤ δ → |w ((1 - t - u)/u) / u - w ((1 - t - u')/u') / u'| ≤ ε := by
  have hcont := Gfun_continuousOn_z7m4 w hw.1
  have hcomp : IsCompact (Set.Icc (1/3:ℝ) (1/2) ×ˢ Set.Icc (1/10:ℝ) (1/5)) := isCompact_Icc.prod isCompact_Icc
  have huc := hcomp.uniformContinuousOn_of_continuous hcont
  obtain ⟨δ0, hδ0pos, hδ0⟩ := (Metric.uniformContinuousOn_iff_le.mp huc) ε hε
  refine ⟨δ0, hδ0pos, ?_⟩
  intro t u u' ht0 ht1 hu0 hu1 hu0' hu1' hdist
  have hz : (t, u) ∈ Set.Icc (1/3:ℝ) (1/2) ×ˢ Set.Icc (1/10:ℝ) (1/5) := ⟨⟨ht0, ht1⟩, ⟨hu0, hu1⟩⟩
  have hz' : (t, u') ∈ Set.Icc (1/3:ℝ) (1/2) ×ˢ Set.Icc (1/10:ℝ) (1/5) := ⟨⟨ht0, ht1⟩, ⟨hu0', hu1'⟩⟩
  have hd : dist (t, u) (t, u') ≤ δ0 := by
    have heq : dist (t, u) (t, u') = |u - u'| := by
      rw [Prod.dist_eq]
      simp [Real.dist_eq]
    rw [heq]
    exact hdist
  have h := hδ0 (t, u) hz (t, u') hz' hd
  rwa [Real.dist_eq] at h
private lemma continuousOn_exists_modulus_z7m4 {f : ℝ → ℝ} {a b : ℝ} (hf : ContinuousOn f (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |s - t| ≤ δ → |f s - f t| ≤ ε := by
  have huc := (isCompact_Icc (a := a) (b := b)).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.uniformContinuousOn_iff_le.mp huc) ε hε
  refine ⟨δ, hδpos, ?_⟩
  intro s hs t ht hst
  have hdist : dist s t ≤ δ := by rwa [Real.dist_eq]
  have h := hδ s hs t ht hdist
  rwa [Real.dist_eq] at h
private lemma phi_continuousOn_z7m4 (w : ℝ → ℝ) (hw : IsBuchstab w) {a b : ℝ} (ha : 1/3 ≤ a) (hb : b ≤ 1/2) (hab : a ≤ b) (l h : ℝ → ℝ) (hlc : Continuous l) (hhc : Continuous h) (hlb : ∀ t ∈ Set.Icc a b, (1/10 : ℝ) ≤ l t ∧ l t ≤ 1/5) (hhb : ∀ t ∈ Set.Icc a b, (1/10 : ℝ) ≤ h t ∧ h t ≤ 1/5) : ContinuousOn (fun t => ∫ u in (l t)..(h t), w ((1 - t - u)/u)/u/u) (Set.Icc a b) := by
  have hHcont := Hfun_continuousOn_z7m4 w hw.1
  have hsub : Set.Icc a b ×ˢ Set.Icc (1/10:ℝ) (1/5) ⊆ Set.Icc (1/3:ℝ) (1/2) ×ˢ Set.Icc (1/10:ℝ) (1/5) := by
    intro z hz
    exact ⟨⟨le_trans ha hz.1.1, le_trans hz.1.2 hb⟩, hz.2⟩
  have hFcont : ContinuousOn (Function.uncurry (fun t u : ℝ => w ((1 - t - u)/u)/u/u)) (Set.Icc a b ×ˢ Set.Icc (1/10:ℝ) (1/5)) := by
    exact hHcont.mono hsub
  exact LeanLab.Languasco2004.MovingIntegral548.moving_integral_continuousOn
    (fun t u : ℝ => w ((1 - t - u)/u)/u/u) a b (1/10) (1/5) l h hab (by norm_num)
    hFcont hlc hhc (fun t ht => ⟨(hlb t ht).1, (hlb t ht).2, (hhb t ht).1, (hhb t ht).2⟩)
private lemma phi_bounds_z7m4 (w : ℝ → ℝ) (hw : IsBuchstab w) {a b : ℝ} (ha : 1/3 ≤ a) (hb : b ≤ 1/2) (hab : a ≤ b) (l h : ℝ → ℝ) (hlb : ∀ t ∈ Set.Icc a b, (1/10 : ℝ) ≤ l t ∧ l t ≤ 1/5) (hhb : ∀ t ∈ Set.Icc a b, (1/10 : ℝ) ≤ h t ∧ h t ≤ 1/5) (hlh : ∀ t ∈ Set.Icc a b, l t ≤ h t) {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 ≤ (∫ u in (l t)..(h t), w ((1 - t - u)/u)/u/u) ∧ (∫ u in (l t)..(h t), w ((1 - t - u)/u)/u/u) ≤ 10 := by
  have hlt := hlb t ht
  have hht := hhb t ht
  have hle : l t ≤ h t := hlh t ht
  have htR : (1/3 : ℝ) ≤ t ∧ t ≤ 1/2 := ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
  have hnonneg : 0 ≤ (∫ u in (l t)..(h t), w ((1 - t - u)/u)/u/u) := by
    apply intervalIntegral.integral_nonneg hle
    intro u hu
    exact (Hfun_bounds_z7m4 hw htR.1 htR.2
      (le_trans hlt.1 hu.1) (le_trans hu.2 hht.2)).1
  refine ⟨hnonneg, ?_⟩
  have hnorm : ‖(∫ u in (l t)..(h t), w ((1 - t - u)/u)/u/u)‖ ≤ 100 * |h t - l t| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro u hu
    have huI : u ∈ Set.Icc (l t) (h t) := by
      rw [Set.uIoc_of_le hle] at hu
      exact ⟨le_of_lt hu.1, hu.2⟩
    have hb := Hfun_bounds_z7m4 hw htR.1 htR.2
      (le_trans hlt.1 huI.1) (le_trans huI.2 hht.2)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have hlen : |h t - l t| = h t - l t := abs_of_nonneg (by linarith)
  have hlen_le : h t - l t ≤ 1/10 := by linarith [hht.2, hlt.1]
  have hphi_abs : (∫ u in (l t)..(h t), w ((1 - t - u)/u)/u/u) ≤ 100 * (h t - l t) := by
    rw [hlen] at hnorm
    have hnorm' : |(∫ u in (l t)..(h t), w ((1 - t - u)/u)/u/u)| ≤ 100 * (h t - l t) := by simpa [Real.norm_eq_abs] using hnorm
    rw [abs_of_nonneg hnonneg] at hnorm'
    exact hnorm'
  nlinarith [hphi_abs, hlen_le]
private lemma inner_region_lower_z7m4 (w : ℝ → ℝ) (hw : IsBuchstab w) {a b : ℝ} (ha : 1/3 ≤ a) (hb : b ≤ 1/2) (hab : a ≤ b) (l h : ℝ → ℝ) (hlc : Continuous l) (hhc : Continuous h) (hlb : ∀ t ∈ Set.Icc a b, (1/10 : ℝ) ≤ l t ∧ l t ≤ 1/5) (hhb : ∀ t ∈ Set.Icc a b, (1/10 : ℝ) ≤ h t ∧ h t ≤ 1/5) (hlh : ∀ t ∈ Set.Icc a b, l t ≤ h t) {η : ℝ} (hη : 0 < η) : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ t ∈ Set.Icc a b, (∑ q ∈ (Finset.Ioc ⌊Y ^ (l t)⌋₊ (Nat.ceil (Y ^ (h t)) - 1)).filter Nat.Prime, w ((1 - t - Real.log (q : ℝ) / Real.log Y) / (Real.log (q : ℝ) / Real.log Y)) / (Real.log (q : ℝ) / Real.log Y) / (q : ℝ)) ≥ (∫ u in (l t)..(h t), w ((1 - t - u)/u)/u/u) - η := by
  let eps : ℝ := η / 16
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  obtain ⟨δ, hδpos, hδ⟩ := Gfun_uniform_z7m4 w hw heps_pos
  obtain ⟨N, hNgt⟩ := exists_nat_gt (1 / (10 * δ))
  have hNpos : 0 < N := by
    have hpos : 0 < (1 : ℝ) / (10 * δ) := by positivity
    have h : (0 : ℝ) < (N : ℝ) := lt_trans hpos hNgt
    exact_mod_cast h
  have hN1 : 1 ≤ N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNstep : (1/10 : ℝ) / (N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hNposR]
    have h1 : (1 : ℝ) < (N : ℝ) * (10 * δ) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 10 * δ)] at hNgt
      linarith
    nlinarith
  let C : ℝ := 10100 * (N : ℝ)
  have hCpos : 0 < C := by dsimp [C]; positivity
  let T : ℝ := max 10000 (2 * C / η)
  refine ⟨Real.exp T, ?_⟩
  intro Y hYle t ht
  have hT_ge : 10000 ≤ T := le_max_left _ _
  have hT_ge2 : 2 * C / η ≤ T := le_max_right _ _
  have hlog_ge_T : T ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos T) hYle
    rwa [Real.log_exp] at h
  have hL_ge : 10000 ≤ Real.log Y := le_trans hT_ge hlog_ge_T
  have hLpos : 0 < Real.log Y := by linarith
  have hL_clog : C / Real.log Y ≤ η / 2 := by
    rw [div_le_iff₀ hLpos]
    have h2 : 2 * C / η ≤ Real.log Y := le_trans hT_ge2 hlog_ge_T
    have h3 := (div_le_iff₀ hη).mp h2
    linarith
  have hYgt1 : 1 < Y := by
    have hExp : (1 : ℝ) < Real.exp T := by
      have := Real.add_one_lt_exp (x := T) (by linarith)
      linarith
    exact lt_of_lt_of_le hExp hYle
  have hYpos : 0 < Y := by linarith
  have htR : (1/3 : ℝ) ≤ t ∧ t ≤ 1/2 := ⟨le_trans ha ht.1, le_trans ht.2 hb⟩
  have hlt := hlb t ht
  have hht := hhb t ht
  have hlpos : 0 < l t := by linarith [hlt.1]
  have hhpos : 0 < h t := lt_of_lt_of_le hlpos (hlh t ht)
  have hlen : h t - l t ≤ 1/10 := by linarith [hht.2, hlt.1]
  have hNd : (h t - l t) / (N : ℝ) ≤ δ := by
    have hstep : (h t - l t) / (N : ℝ) ≤ (1/10 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hlen hNposR.le
    exact le_trans hstep hNstep
  have hfcont : ContinuousOn (fun u : ℝ => w ((1 - t - u)/u)/u) (Set.Icc (l t) (h t)) := by
    have hGcont := Gfun_continuousOn_z7m4 w hw.1
    have hmap : Set.MapsTo (fun u : ℝ => (t, u)) (Set.Icc (l t) (h t)) (Set.Icc (1/3 : ℝ) (1/2) ×ˢ Set.Icc (1/10 : ℝ) (1/5)) := by
      intro u hu
      exact ⟨htR, ⟨le_trans hlt.1 hu.1, le_trans hu.2 hht.2⟩⟩
    have hcomp := hGcont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
    exact hcomp
  have hfnn : ∀ u ∈ Set.Icc (l t) (h t), 0 ≤ w ((1 - t - u)/u)/u := by
    intro u hu
    exact (Gfun_bounds_z7m4 hw htR.1 htR.2
      (le_trans hlt.1 hu.1) (le_trans hu.2 hht.2)).1
  have hfb : ∀ u ∈ Set.Icc (l t) (h t), w ((1 - t - u)/u)/u ≤ 10 := by
    intro u hu
    exact (Gfun_bounds_z7m4 hw htR.1 htR.2
      (le_trans hlt.1 hu.1) (le_trans hu.2 hht.2)).2
  have hfmod : ∀ u ∈ Set.Icc (l t) (h t), ∀ v ∈ Set.Icc (l t) (h t), |u - v| ≤ δ → |w ((1 - t - u)/u)/u - w ((1 - t - v)/v)/v| ≤ eps := by
    intro u hu v hv huv
    exact hδ t u v htR.1 htR.2 (le_trans hlt.1 hu.1) (le_trans hu.2 hht.2)
      (le_trans hlt.1 hv.1) (le_trans hv.2 hht.2) huv
  have hstrict := riemann_prime_lower_strict_z7m4 (Y := Y) (x := l t) (y := h t)
    (α := 1/10) (M := 10) (ε := eps) (δ := δ) (N := N)
    (f := fun u : ℝ => w ((1 - t - u)/u)/u)
    hYgt1 (by norm_num) hlt.1 (hlh t ht)
    (by linarith [hht.2, hlt.1])
    (by norm_num) heps_pos.le hδpos hN1 hNd
    (by nlinarith [hL_ge])
    hfcont hfnn hfb hfmod
  have hlogratio : Real.log (h t / l t) ≤ Real.log 2 := by
    apply Real.log_le_log (div_pos hhpos hlpos)
    rw [div_le_iff₀ hlpos]
    linarith [hht.2, hlt.1]
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have herr1 : 2 * eps * Real.log (h t / l t) ≤ η / 2 := by
    have h1 : 2 * eps * Real.log (h t / l t) ≤ 2 * eps * 1 := by apply mul_le_mul_of_nonneg_left (le_trans hlogratio hlog2le) (by positivity)
    have he : 2 * eps = η / 8 := by dsimp [eps]; ring
    nlinarith [h1, he, hη]
  have herr2 : C / Real.log Y = 101 * 10 * (N : ℝ) / ((1/10) * Real.log Y) := by
    dsimp [C]
    field_simp [hLpos.ne']
    ring
  have hfinal := hstrict
  have hCexp : 101 * 10 * (N : ℝ) / ((1/10) * Real.log Y) ≤ η / 2 := by rw [← herr2]; exact hL_clog
  have hfinal' : (∫ u in (l t)..(h t), w ((1 - t - u)/u)/u/u) - η ≤ (∑ q ∈ (Finset.Ioc ⌊Y ^ (l t)⌋₊ (Nat.ceil (Y ^ (h t)) - 1)).filter Nat.Prime, w ((1 - t - Real.log (q : ℝ) / Real.log Y) / (Real.log (q : ℝ) / Real.log Y)) / (Real.log (q : ℝ) / Real.log Y) / (q : ℝ)) := by linarith [hfinal, herr1, hCexp]
  exact hfinal'
private lemma outer_region_lower_z7m4 (w : ℝ → ℝ) (hw : IsBuchstab w) {a b : ℝ} (ha : 1/3 ≤ a) (hb : b ≤ 1/2) (hab : a ≤ b) (l h : ℝ → ℝ) (hlc : Continuous l) (hhc : Continuous h) (hlb : ∀ t ∈ Set.Icc a b, (1/10 : ℝ) ≤ l t ∧ l t ≤ 1/5) (hhb : ∀ t ∈ Set.Icc a b, (1/10 : ℝ) ≤ h t ∧ h t ≤ 1/5) (hlh : ∀ t ∈ Set.Icc a b, l t ≤ h t) {η : ℝ} (hη : 0 < η) : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → (∑ p ∈ (Finset.Ioc ⌊Y ^ a⌋₊ ⌊Y ^ b⌋₊).filter Nat.Prime, (∫ u in (l (Real.log (p : ℝ) / Real.log Y)).. (h (Real.log (p : ℝ) / Real.log Y)), w ((1 - (Real.log (p : ℝ) / Real.log Y) - u)/u)/u/u) / (p : ℝ)) ≥ (∫ t in a..b, (∫ u in (l t)..(h t), w ((1 - t - u)/u)/u/u) / t) - η := by
  let Φ : ℝ → ℝ := fun t => ∫ u in (l t)..(h t), w ((1 - t - u)/u)/u/u
  let eps : ℝ := η / 8
  have heps_pos : 0 < eps := by dsimp [eps]; positivity
  have hφcont : ContinuousOn Φ (Set.Icc a b) := phi_continuousOn_z7m4 w hw ha hb hab l h hlc hhc hlb hhb
  obtain ⟨δ, hδpos, hδ⟩ := continuousOn_exists_modulus_z7m4 hφcont heps_pos
  obtain ⟨N, hNgt⟩ := exists_nat_gt (1 / (6 * δ))
  have hNpos : 0 < N := by
    have hpos : 0 < (1 : ℝ) / (6 * δ) := by positivity
    have h : (0 : ℝ) < (N : ℝ) := lt_trans hpos hNgt
    exact_mod_cast h
  have hN1 : 1 ≤ N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNstep : (1/6 : ℝ) / (N : ℝ) ≤ δ := by
    rw [div_le_iff₀ hNposR]
    have h1 : (1 : ℝ) < (N : ℝ) * (6 * δ) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 6 * δ)] at hNgt
      linarith
    nlinarith
  let C : ℝ := 3000 * (N : ℝ)
  have hCpos : 0 < C := by dsimp [C]; positivity
  let T : ℝ := max 4000 (4 * C / η)
  refine ⟨Real.exp T, ?_⟩
  intro Y hYle
  change (∑ p ∈ (Finset.Ioc ⌊Y ^ a⌋₊ ⌊Y ^ b⌋₊).filter Nat.Prime,
      Φ (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)) ≥
    (∫ t in a..b, Φ t / t) - η
  have hT_ge : 4000 ≤ T := le_max_left _ _
  have hT_ge2 : 4 * C / η ≤ T := le_max_right _ _
  have hlog_ge_T : T ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos T) hYle
    rwa [Real.log_exp] at h
  have hL_ge : 4000 ≤ Real.log Y := le_trans hT_ge hlog_ge_T
  have hLpos : 0 < Real.log Y := by linarith
  have hL_clog : C / Real.log Y ≤ η / 4 := by
    rw [div_le_iff₀ hLpos]
    have h2 : 4 * C / η ≤ Real.log Y := le_trans hT_ge2 hlog_ge_T
    have h3 := (div_le_iff₀ hη).mp h2
    linarith
  have hYgt1 : 1 < Y := by
    have hExp : (1 : ℝ) < Real.exp T := by
      have := Real.add_one_lt_exp (x := T) (by linarith)
      linarith
    exact lt_of_lt_of_le hExp hYle
  have hlen : b - a ≤ 1/6 := by linarith [ha, hb]
  have hNd : (b - a) / (N : ℝ) ≤ δ := by
    have hstep : (b - a) / (N : ℝ) ≤ (1/6 : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hlen hNposR.le
    exact le_trans hstep hNstep
  have hfnn : ∀ s ∈ Set.Icc a b, 0 ≤ Φ s := by
    intro s hs
    exact (phi_bounds_z7m4 w hw ha hb hab l h hlb hhb hlh hs).1
  have hfb : ∀ s ∈ Set.Icc a b, Φ s ≤ 10 := by
    intro s hs
    exact (phi_bounds_z7m4 w hw ha hb hab l h hlb hhb hlh hs).2
  have hfmod : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, |s - t| ≤ δ → |Φ s - Φ t| ≤ eps := by
    intro s hs t ht hst
    exact hδ s hs t ht hst
  have hclosed := riemann_prime_lower_closed_z7m4 (Y := Y) (x := a) (y := b)
    (α := 1/3) (M := 10) (ε := eps) (δ := δ) (N := N) (f := Φ)
    hYgt1 (by norm_num) ha hab (by linarith [ha, hb])
    (by norm_num) heps_pos.le hδpos hN1 hNd
    (by nlinarith [hL_ge])
    hφcont hfnn hfb hfmod
  have herr_eq : 100 * 10 * (N : ℝ) / ((1/3) * Real.log Y) = C / Real.log Y := by
    dsimp [C]
    field_simp [hLpos.ne']
    ring
  rw [herr_eq] at hclosed
  have hlogratio : Real.log (b / a) ≤ Real.log 2 := by
    have hapos : 0 < a := by linarith
    have bpos : 0 < b := lt_of_lt_of_le hapos hab
    apply Real.log_le_log (div_pos bpos hapos)
    rw [div_le_iff₀ hapos]
    linarith [ha, hb]
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have herr1 : 2 * eps * Real.log (b / a) ≤ η / 4 := by
    have h1 : 2 * eps * Real.log (b / a) ≤ 2 * eps * 1 := by apply mul_le_mul_of_nonneg_left (le_trans hlogratio hlog2le) (by positivity)
    have he : 2 * eps = η / 4 := by dsimp [eps]; ring
    nlinarith [h1, he, hη]
  linarith [hclosed, herr1, hL_clog, hη]
private lemma buchstabMain_term_eq_z7m4 {w : ℝ → ℝ} {Y : ℝ} {p q : ℕ} (hY : 1 < Y) (hp : p.Prime) (hq : q.Prime) : w (Real.log (Y / ((p : ℝ) * (q : ℝ))) / Real.log (q : ℝ)) * ((Y / ((p : ℝ) * (q : ℝ))) / Real.log (q : ℝ)) = (Y / Real.log Y) * ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * (w ((1 - (Real.log (p : ℝ) / Real.log Y) - (Real.log (q : ℝ) / Real.log Y)) / (Real.log (q : ℝ) / Real.log Y)) / (Real.log (q : ℝ) / Real.log Y)) := by
  have hY0 : 0 < Y := by linarith
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hLpos : 0 < Real.log Y := Real.log_pos hY
  have hlq_pos : 0 < Real.log (q : ℝ) := Real.log_pos hq1
  have hlogYpq : Real.log (Y / ((p : ℝ) * (q : ℝ))) = Real.log Y - Real.log (p : ℝ) - Real.log (q : ℝ) := by
    rw [Real.log_div (ne_of_gt hY0) (by positivity : ((p : ℝ) * (q : ℝ)) ≠ 0),
      Real.log_mul (ne_of_gt hp0) (ne_of_gt hq0)]
    ring
  have hratio : Real.log (Y / ((p : ℝ) * (q : ℝ))) / Real.log (q : ℝ) = (1 - (Real.log (p : ℝ) / Real.log Y) - (Real.log (q : ℝ) / Real.log Y)) / (Real.log (q : ℝ) / Real.log Y) := by
    rw [hlogYpq]
    field_simp [hLpos.ne', hlq_pos.ne']
  have hscale : (Y / ((p : ℝ) * (q : ℝ))) / Real.log (q : ℝ) = (Y / Real.log Y) * ((1 : ℝ) / (p : ℝ)) * ((1 : ℝ) / (q : ℝ)) * ((1 : ℝ) / (Real.log (q : ℝ) / Real.log Y)) := by field_simp [hLpos.ne', hp0.ne', hq0.ne', hlq_pos.ne']
  rw [hratio, hscale]
  ring
private lemma region1_ineq_z7m4 {t : ℝ} (ht0 : (3397/7830:ℝ) ≤ t) (ht1 : t ≤ (4/9:ℝ)) : (1/10 : ℝ) ≤ (17/12 : ℝ) + (-35/12)*t ∧ (17/12 : ℝ) + (-35/12)*t ≤ 1/5 ∧ (1/10 : ℝ) ≤ (17/12 : ℝ) + (-29/10)*t ∧ (17/12 : ℝ) + (-29/10)*t ≤ 1/5 ∧ (17/12 : ℝ) + (-35/12)*t ≤ (17/12 : ℝ) + (-29/10)*t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [ht0, ht1]
private lemma region2_ineq_z7m4 {t : ℝ} (ht0 : (211/432:ℝ) ≤ t) (ht1 : t ≤ (281/570:ℝ)) : (1/10 : ℝ) ≤ (89/27 : ℝ) + (-58/9)*t ∧ (89/27 : ℝ) + (-58/9)*t ≤ 1/5 ∧ (1/10 : ℝ) ≤ (36/11 : ℝ) + (-70/11)*t ∧ (36/11 : ℝ) + (-70/11)*t ≤ 1/5 ∧ (89/27 : ℝ) + (-58/9)*t ≤ (36/11 : ℝ) + (-70/11)*t := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [ht0, ht1]
private lemma row_inner_continuousOn_z7m4 (w : ℝ → ℝ) (hw : ContinuousOn w (Set.Ici 1)) {a b c d : ℝ} (ha : 1/3 ≤ a) (hb : b ≤ 1/2) (hc : 1/10 ≤ c) (hd : d ≤ 1/5) (hab : a ≤ b) (hcd : c ≤ d) (l h : ℝ → ℝ) (hlc : Continuous l) (hhc : Continuous h) (hlb : ∀ t ∈ Set.Icc a b, c ≤ l t ∧ l t ≤ d) (hhb : ∀ t ∈ Set.Icc a b, c ≤ h t ∧ h t ≤ d) : ContinuousOn (fun t => ∫ u in (l t)..(h t), w ((1 - t - u)/u)/(t*u^2)) (Set.Icc a b) := by
  have hFcont : ContinuousOn (Function.uncurry (fun t u : ℝ => w ((1 - t - u)/u)/(t*u^2))) (Set.Icc a b ×ˢ Set.Icc c d) := by
    have hK := full_kernel_continuousOn' w hw
    have hsub : Set.Icc a b ×ˢ Set.Icc c d ⊆ Set.Icc (1/3:ℝ) (1/2) ×ˢ Set.Icc (1/10:ℝ) (1/5) := by
      intro z hz
      exact ⟨⟨le_trans ha hz.1.1, le_trans hz.1.2 hb⟩,
        ⟨le_trans hc hz.2.1, le_trans hz.2.2 hd⟩⟩
    exact hK.mono hsub
  exact LeanLab.Languasco2004.MovingIntegral548.moving_integral_continuousOn
    (fun t u : ℝ => w ((1 - t - u)/u)/(t*u^2)) a b c d l h hab hcd
    hFcont hlc hhc (fun t ht => ⟨(hlb t ht).1, (hlb t ht).2, (hhb t ht).1, (hhb t ht).2⟩)
private lemma row_sum_eq_integral_z7m4 (w : ℝ → ℝ) (hw : IsBuchstab w) : (∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)), fullRow w i) = (∫ t in (3397/7830 : ℝ)..(4/9 : ℝ), (∫ u in ((17/12 : ℝ) + (-35/12)*t)..((17/12 : ℝ) + (-29/10)*t), w ((1 - t - u)/u)/u/u) / t) + (∫ t in (211/432 : ℝ)..(281/570 : ℝ), (∫ u in ((89/27 : ℝ) + (-58/9)*t)..((36/11 : ℝ) + (-70/11)*t), w ((1 - t - u)/u)/u/u) / t) := by
  let a1 : ℝ := 3397/7830
  let b1 : ℝ := 4/9
  let a2 : ℝ := 211/432
  let b2 : ℝ := 281/570
  let l1 : ℝ → ℝ := fun t => (17/12 : ℝ) + (-35/12)*t
  let h1 : ℝ → ℝ := fun t => (17/12 : ℝ) + (-29/10)*t
  let l2 : ℝ → ℝ := fun t => (89/27 : ℝ) + (-58/9)*t
  let h2 : ℝ → ℝ := fun t => (36/11 : ℝ) + (-70/11)*t
  let mm : ℝ → ℝ := fun t => (1/4 : ℝ) + (-1/4)*t
  let Φ1 : ℝ → ℝ := fun t => ∫ u in (l1 t)..(h1 t), w ((1 - t - u)/u)/u/u
  let Φ2 : ℝ → ℝ := fun t => ∫ u in (l2 t)..(h2 t), w ((1 - t - u)/u)/u/u
  let K : ℝ → ℝ → ℝ := fun t u => w ((1 - t - u)/u)/(t*u^2)
  change (∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)), fullRow w i) =
      (∫ t in a1..b1, Φ1 t / t) + (∫ t in a2..b2, Φ2 t / t)
  have ha1 : (1/3 : ℝ) ≤ a1 := by dsimp [a1]; norm_num
  have hb1 : b1 ≤ (1/2 : ℝ) := by dsimp [b1]; norm_num
  have ha1b1 : a1 ≤ b1 := by dsimp [a1, b1]; norm_num
  have ha1pos : (0 : ℝ) < a1 := lt_of_lt_of_le (by norm_num) ha1
  have ha2 : (1/3 : ℝ) ≤ a2 := by dsimp [a2]; norm_num
  have ha2pos : (0 : ℝ) < a2 := lt_of_lt_of_le (by norm_num) ha2
  have hb2 : b2 ≤ (1/2 : ℝ) := by dsimp [b2]; norm_num
  have ha2b2 : a2 ≤ b2 := by dsimp [a2, b2]; norm_num
  have hlc1 : Continuous l1 := by dsimp [l1]; fun_prop
  have hhc1 : Continuous h1 := by dsimp [h1]; fun_prop
  have hlc2 : Continuous l2 := by dsimp [l2]; fun_prop
  have hhc2 : Continuous h2 := by dsimp [h2]; fun_prop
  have hmc : Continuous mm := by dsimp [mm]; fun_prop
  have hreg1 : ∀ t ∈ Set.Icc a1 b1, (1/10 : ℝ) ≤ l1 t ∧ l1 t ≤ 1/5 ∧ (1/10 : ℝ) ≤ h1 t ∧ h1 t ≤ 1/5 ∧ l1 t ≤ h1 t := by intro t ht; exact region1_ineq_z7m4 ht.1 ht.2
  have hl1b : ∀ t ∈ Set.Icc a1 b1, (1/10 : ℝ) ≤ l1 t ∧ l1 t ≤ 1/5 := fun t ht => ⟨(hreg1 t ht).1, (hreg1 t ht).2.1⟩
  have hh1b : ∀ t ∈ Set.Icc a1 b1, (1/10 : ℝ) ≤ h1 t ∧ h1 t ≤ 1/5 := fun t ht => ⟨(hreg1 t ht).2.2.1, (hreg1 t ht).2.2.2.1⟩
  have hl1h1 : ∀ t ∈ Set.Icc a1 b1, l1 t ≤ h1 t := fun t ht => (hreg1 t ht).2.2.2.2
  have hreg2 : ∀ t ∈ Set.Icc a2 b2, (1/10 : ℝ) ≤ l2 t ∧ l2 t ≤ 1/5 ∧ (1/10 : ℝ) ≤ h2 t ∧ h2 t ≤ 1/5 ∧ l2 t ≤ h2 t := by intro t ht; exact region2_ineq_z7m4 ht.1 ht.2
  have hl2b : ∀ t ∈ Set.Icc a2 b2, (1/10 : ℝ) ≤ l2 t ∧ l2 t ≤ 1/5 := fun t ht => ⟨(hreg2 t ht).1, (hreg2 t ht).2.1⟩
  have hh2b : ∀ t ∈ Set.Icc a2 b2, (1/10 : ℝ) ≤ h2 t ∧ h2 t ≤ 1/5 := fun t ht => ⟨(hreg2 t ht).2.2.1, (hreg2 t ht).2.2.2.1⟩
  have hl2h2 : ∀ t ∈ Set.Icc a2 b2, l2 t ≤ h2 t := fun t ht => (hreg2 t ht).2.2.2.2
  have hm1a : ∀ t ∈ Set.Icc (7/16 : ℝ) (70/159 : ℝ), l1 t ≤ mm t := by intro t ht; dsimp [l1, mm]; nlinarith [ht.1]
  have hm1b : ∀ t ∈ Set.Icc (7/16 : ℝ) (70/159 : ℝ), mm t ≤ h1 t := by intro t ht; dsimp [h1, mm]; nlinarith [ht.2]
  have hm2a : ∀ t ∈ Set.Icc (329/669 : ℝ) (281/570 : ℝ), l2 t ≤ mm t := by intro t ht; dsimp [l2, mm]; nlinarith [ht.1]
  have hm2b : ∀ t ∈ Set.Icc (329/669 : ℝ) (281/570 : ℝ), mm t ≤ h2 t := by intro t ht; dsimp [h2, mm]; nlinarith [ht.2]
  have h7a1 : a1 ≤ (7/16 : ℝ) := by dsimp [a1]; norm_num
  have h7b1 : (7/16 : ℝ) ≤ b1 := by dsimp [b1]; norm_num
  have h70a1 : a1 ≤ (70/159 : ℝ) := by dsimp [a1]; norm_num
  have h70b1 : (70/159 : ℝ) ≤ b1 := by dsimp [b1]; norm_num
  have h329a2 : a2 ≤ (329/669 : ℝ) := by dsimp [a2]; norm_num
  have h329b2 : (329/669 : ℝ) ≤ b2 := by dsimp [b2]; norm_num
  have hrow9 : fullRow w 9 = ∫ t in a1..(7/16 : ℝ), ∫ u in (l1 t)..(h1 t), K t u := by
    dsimp [fullRow, a1, l1, h1, K]
    norm_num [numericData]
  have hrow10 : fullRow w 10 = ∫ t in (7/16 : ℝ)..(70/159 : ℝ), ∫ u in (l1 t)..(mm t), K t u := by
    dsimp [fullRow, l1, mm, K]
    norm_num [numericData]
  have hrow11 : fullRow w 11 = ∫ t in (7/16 : ℝ)..(70/159 : ℝ), ∫ u in (mm t)..(h1 t), K t u := by
    dsimp [fullRow, h1, mm, K]
    norm_num [numericData]
  have hrow12 : fullRow w 12 = ∫ t in (70/159 : ℝ)..b1, ∫ u in (l1 t)..(h1 t), K t u := by
    dsimp [fullRow, b1, l1, h1, K]
    norm_num [numericData]
  have hrow13 : fullRow w 13 = ∫ t in a2..(329/669 : ℝ), ∫ u in (l2 t)..(h2 t), K t u := by
    dsimp [fullRow, a2, l2, h2, K]
    norm_num [numericData]
  have hrow14 : fullRow w 14 = ∫ t in (329/669 : ℝ)..b2, ∫ u in (l2 t)..(mm t), K t u := by
    dsimp [fullRow, b2, l2, mm, K]
    norm_num [numericData]
  have hrow15 : fullRow w 15 = ∫ t in (329/669 : ℝ)..b2, ∫ u in (mm t)..(h2 t), K t u := by
    dsimp [fullRow, b2, h2, mm, K]
    norm_num [numericData]
  have hKcont_t : ∀ t : ℝ, (1/3 : ℝ) ≤ t → t ≤ 1/2 → ∀ u0 u1 : ℝ, (1/10 : ℝ) ≤ u0 → u0 ≤ u1 → u1 ≤ 1/5 → ContinuousOn (fun u : ℝ => K t u) (Set.Icc u0 u1) := by
    intro t ht0 ht1 u0 u1 hu0 hu01 hu1
    have hF := full_kernel_continuousOn' w hw.1
    have hcomp := hF.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun (u : ℝ) (hu : u ∈ Set.Icc u0 u1) =>
        ⟨⟨ht0, ht1⟩, ⟨le_trans hu0 hu.1, le_trans hu.2 hu1⟩⟩)
    dsimp only [Function.comp, K] at hcomp ⊢
    exact hcomp
  have hKrewrite : ∀ t : ℝ, t ≠ 0 → ∀ u0 u1 : ℝ, (∫ u in u0..u1, K t u) = (1/t) * (∫ u in u0..u1, w ((1 - t - u)/u)/u/u) := by
    intro t htne u0 u1
    have hcongr : (∫ u in u0..u1, K t u) = ∫ u in u0..u1, (1/t) * (w ((1 - t - u)/u)/u/u) := by
      apply intervalIntegral.integral_congr
      intro u hu
      dsimp [K]
      by_cases hu0 : u = 0
      · subst u; simp
      · field_simp [htne, hu0]
    rw [hcongr, intervalIntegral.integral_const_mul]
  have hinner9 : ∀ t ∈ Set.Icc a1 (7/16 : ℝ), (∫ u in (l1 t)..(h1 t), K t u) = Φ1 t / t := by
    intro t ht
    have ht' : t ∈ Set.Icc a1 b1 := ⟨ht.1, le_trans ht.2 h7b1⟩
    have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha1pos ht.1)
    rw [hKrewrite t htne]
    dsimp [Φ1]
    ring
  have hinner12 : ∀ t ∈ Set.Icc (70/159 : ℝ) b1, (∫ u in (l1 t)..(h1 t), K t u) = Φ1 t / t := by
    intro t ht
    have ht' : t ∈ Set.Icc a1 b1 := ⟨le_trans h70a1 ht.1, ht.2⟩
    have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha1pos ht'.1)
    rw [hKrewrite t htne]
    dsimp [Φ1]
    ring
  have hinner1011 : ∀ t ∈ Set.Icc (7/16 : ℝ) (70/159 : ℝ), (∫ u in (l1 t)..(mm t), K t u) + (∫ u in (mm t)..(h1 t), K t u) = Φ1 t / t := by
    intro t ht
    have ht' : t ∈ Set.Icc a1 b1 := ⟨le_trans h7a1 ht.1, le_trans ht.2 h70b1⟩
    have htR : (1/3 : ℝ) ≤ t ∧ t ≤ 1/2 := ⟨le_trans ha1 ht'.1, le_trans ht'.2 hb1⟩
    have hl1h1t : l1 t ≤ h1 t := hl1h1 t ht'
    have hm1 : l1 t ≤ mm t := hm1a t ht
    have hm2 : mm t ≤ h1 t := hm1b t ht
    have hu0 : (1/10 : ℝ) ≤ l1 t := (hl1b t ht').1
    have hu1 : h1 t ≤ 1/5 := (hh1b t ht').2
    have hcont : ContinuousOn (fun u : ℝ => K t u) (Set.Icc (l1 t) (h1 t)) := hKcont_t t htR.1 htR.2 (l1 t) (h1 t) hu0 hl1h1t hu1
    have hI1 : IntervalIntegrable (fun u : ℝ => K t u) MeasureTheory.volume (l1 t) (mm t) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hm1
      exact hcont.mono (fun u hu => ⟨hu.1, le_trans hu.2 hm2⟩)
    have hI2 : IntervalIntegrable (fun u : ℝ => K t u) MeasureTheory.volume (mm t) (h1 t) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hm2
      exact hcont.mono (fun u hu => ⟨le_trans hm1 hu.1, hu.2⟩)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha1pos ht'.1)
    rw [hadd, hKrewrite t htne]
    dsimp [Φ1]
    ring
  have hinner1315 : ∀ t ∈ Set.Icc (329/669 : ℝ) b2, (∫ u in (l2 t)..(mm t), K t u) + (∫ u in (mm t)..(h2 t), K t u) = Φ2 t / t := by
    intro t ht
    have ht' : t ∈ Set.Icc a2 b2 := ⟨le_trans h329a2 ht.1, ht.2⟩
    have htR : (1/3 : ℝ) ≤ t ∧ t ≤ 1/2 := ⟨le_trans ha2 ht'.1, le_trans ht'.2 hb2⟩
    have hl2h2t : l2 t ≤ h2 t := hl2h2 t ht'
    have hm1 : l2 t ≤ mm t := hm2a t ht
    have hm2 : mm t ≤ h2 t := hm2b t ht
    have hu0 : (1/10 : ℝ) ≤ l2 t := (hl2b t ht').1
    have hu1 : h2 t ≤ 1/5 := (hh2b t ht').2
    have hcont : ContinuousOn (fun u : ℝ => K t u) (Set.Icc (l2 t) (h2 t)) := hKcont_t t htR.1 htR.2 (l2 t) (h2 t) hu0 hl2h2t hu1
    have hI1 : IntervalIntegrable (fun u : ℝ => K t u) MeasureTheory.volume (l2 t) (mm t) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hm1
      exact hcont.mono (fun u hu => ⟨hu.1, le_trans hu.2 hm2⟩)
    have hI2 : IntervalIntegrable (fun u : ℝ => K t u) MeasureTheory.volume (mm t) (h2 t) := by
      apply ContinuousOn.intervalIntegrable_of_Icc hm2
      exact hcont.mono (fun u hu => ⟨le_trans hm1 hu.1, hu.2⟩)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha2pos ht'.1)
    rw [hadd, hKrewrite t htne]
    dsimp [Φ2]
    ring
  have hinner13 : ∀ t ∈ Set.Icc a2 (329/669 : ℝ), (∫ u in (l2 t)..(h2 t), K t u) = Φ2 t / t := by
    intro t ht
    have ht' : t ∈ Set.Icc a2 b2 := ⟨ht.1, le_trans ht.2 h329b2⟩
    have htne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le ha2pos ht.1)
    rw [hKrewrite t htne]
    dsimp [Φ2]
    ring
  have h7_70 : (7/16 : ℝ) ≤ 70/159 := by norm_num
  have h70_329 : (70/159 : ℝ) ≤ 329/669 := by norm_num
  have hrow9val : fullRow w 9 = ∫ t in a1..(7/16 : ℝ), Φ1 t / t := by
    rw [hrow9]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h7a1] at ht
    exact hinner9 t ht
  have hrow12val : fullRow w 12 = ∫ t in (70/159 : ℝ)..b1, Φ1 t / t := by
    rw [hrow12]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h70b1] at ht
    exact hinner12 t ht
  have hrow13val : fullRow w 13 = ∫ t in a2..(329/669 : ℝ), Φ2 t / t := by
    rw [hrow13]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h329a2] at ht
    exact hinner13 t ht
  have hinner10_cont : ContinuousOn (fun t => ∫ u in (l1 t)..(mm t), K t u) (Set.Icc (7/16 : ℝ) (70/159 : ℝ)) := by
    apply row_inner_continuousOn_z7m4 w hw.1 (a := 7/16) (b := 70/159)
      (c := 1/10) (d := 1/5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h7_70 (by norm_num)
      l1 mm hlc1 hmc
    · intro t ht
      have ht' : t ∈ Set.Icc a1 b1 := ⟨le_trans h7a1 ht.1, le_trans ht.2 h70b1⟩
      exact hl1b t ht'
    · intro t ht
      have ht' : t ∈ Set.Icc a1 b1 := ⟨le_trans h7a1 ht.1, le_trans ht.2 h70b1⟩
      exact ⟨le_trans (hl1b t ht').1 (hm1a t ht), le_trans (hm1b t ht) (hh1b t ht').2⟩
  have hinner11_cont : ContinuousOn (fun t => ∫ u in (mm t)..(h1 t), K t u) (Set.Icc (7/16 : ℝ) (70/159 : ℝ)) := by
    apply row_inner_continuousOn_z7m4 w hw.1 (a := 7/16) (b := 70/159)
      (c := 1/10) (d := 1/5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) h7_70 (by norm_num)
      mm h1 hmc hhc1
    · intro t ht
      have ht' : t ∈ Set.Icc a1 b1 := ⟨le_trans h7a1 ht.1, le_trans ht.2 h70b1⟩
      exact ⟨le_trans (hl1b t ht').1 (hm1a t ht), le_trans (hm1b t ht) (hh1b t ht').2⟩
    · intro t ht
      have ht' : t ∈ Set.Icc a1 b1 := ⟨le_trans h7a1 ht.1, le_trans ht.2 h70b1⟩
      exact hh1b t ht'
  have hrow10_11 : fullRow w 10 + fullRow w 11 = ∫ t in (7/16 : ℝ)..(70/159 : ℝ), Φ1 t / t := by
    rw [hrow10, hrow11]
    rw [← intervalIntegral.integral_add
      (hinner10_cont.intervalIntegrable_of_Icc h7_70)
      (hinner11_cont.intervalIntegrable_of_Icc h7_70)]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le h7_70] at ht
    exact hinner1011 t ht
  have hinner14_cont : ContinuousOn (fun t => ∫ u in (l2 t)..(mm t), K t u) (Set.Icc (329/669 : ℝ) b2) := by
    apply row_inner_continuousOn_z7m4 w hw.1 (a := 329/669) (b := b2)
      (c := 1/10) (d := 1/5)
      (by norm_num) (by dsimp [b2]; norm_num) (by norm_num) (by norm_num)
      (by dsimp [b2]; norm_num) (by norm_num)
      l2 mm hlc2 hmc
    · intro t ht
      have ht' : t ∈ Set.Icc a2 b2 := ⟨le_trans h329a2 ht.1, ht.2⟩
      exact hl2b t ht'
    · intro t ht
      have ht' : t ∈ Set.Icc a2 b2 := ⟨le_trans h329a2 ht.1, ht.2⟩
      exact ⟨le_trans (hl2b t ht').1 (hm2a t ht), le_trans (hm2b t ht) (hh2b t ht').2⟩
  have hinner15_cont : ContinuousOn (fun t => ∫ u in (mm t)..(h2 t), K t u) (Set.Icc (329/669 : ℝ) b2) := by
    apply row_inner_continuousOn_z7m4 w hw.1 (a := 329/669) (b := b2)
      (c := 1/10) (d := 1/5)
      (by norm_num) (by dsimp [b2]; norm_num) (by norm_num) (by norm_num)
      (by dsimp [b2]; norm_num) (by norm_num)
      mm h2 hmc hhc2
    · intro t ht
      have ht' : t ∈ Set.Icc a2 b2 := ⟨le_trans h329a2 ht.1, ht.2⟩
      exact ⟨le_trans (hl2b t ht').1 (hm2a t ht), le_trans (hm2b t ht) (hh2b t ht').2⟩
    · intro t ht
      have ht' : t ∈ Set.Icc a2 b2 := ⟨le_trans h329a2 ht.1, ht.2⟩
      exact hh2b t ht'
  have hrow14_15 : fullRow w 14 + fullRow w 15 = ∫ t in (329/669 : ℝ)..b2, Φ2 t / t := by
    rw [hrow14, hrow15]
    rw [← intervalIntegral.integral_add
      (hinner14_cont.intervalIntegrable_of_Icc (by dsimp [b2]; norm_num))
      (hinner15_cont.intervalIntegrable_of_Icc (by dsimp [b2]; norm_num))]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by dsimp [b2]; norm_num : (329/669 : ℝ) ≤ b2)] at ht
    exact hinner1315 t ht
  have hΦ1cont : ContinuousOn Φ1 (Set.Icc a1 b1) := phi_continuousOn_z7m4 w hw ha1 hb1 ha1b1 l1 h1 hlc1 hhc1 hl1b hh1b
  have hΦ2cont : ContinuousOn Φ2 (Set.Icc a2 b2) := phi_continuousOn_z7m4 w hw ha2 hb2 ha2b2 l2 h2 hlc2 hhc2 hl2b hh2b
  have hF1cont : ContinuousOn (fun t => Φ1 t / t) (Set.Icc a1 b1) := by
    apply hΦ1cont.div continuousOn_id
    intro t ht
    exact ne_of_gt (lt_of_lt_of_le ha1pos ht.1)
  have hF2cont : ContinuousOn (fun t => Φ2 t / t) (Set.Icc a2 b2) := by
    apply hΦ2cont.div continuousOn_id
    intro t ht
    exact ne_of_gt (lt_of_lt_of_le ha2pos ht.1)
  have hF1_a7 : IntervalIntegrable (fun t => Φ1 t / t) MeasureTheory.volume a1 (7/16) := (hF1cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 h7b1⟩)).intervalIntegrable_of_Icc h7a1
  have hF1_a70 : IntervalIntegrable (fun t => Φ1 t / t) MeasureTheory.volume a1 (70/159) := (hF1cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 h70b1⟩)).intervalIntegrable_of_Icc h70a1
  have hF1_7_70 : IntervalIntegrable (fun t => Φ1 t / t) MeasureTheory.volume (7/16) (70/159) := (hF1cont.mono (fun t ht => ⟨le_trans h7a1 ht.1, le_trans ht.2 h70b1⟩)).intervalIntegrable_of_Icc h7_70
  have hF1_70_b : IntervalIntegrable (fun t => Φ1 t / t) MeasureTheory.volume (70/159) b1 := (hF1cont.mono (fun t ht => ⟨le_trans h70a1 ht.1, ht.2⟩)).intervalIntegrable_of_Icc h70b1
  have houter1 : (∫ t in a1..(7/16 : ℝ), Φ1 t / t) + (∫ t in (7/16 : ℝ)..(70/159 : ℝ), Φ1 t / t) + (∫ t in (70/159 : ℝ)..b1, Φ1 t / t) = ∫ t in a1..b1, Φ1 t / t := by
    have hA := intervalIntegral.integral_add_adjacent_intervals hF1_a7 hF1_7_70
    have hB := intervalIntegral.integral_add_adjacent_intervals hF1_a70 hF1_70_b
    calc (∫ t in a1..(7/16 : ℝ), Φ1 t / t) +
          (∫ t in (7/16 : ℝ)..(70/159 : ℝ), Φ1 t / t) +
          (∫ t in (70/159 : ℝ)..b1, Φ1 t / t)
        = (∫ t in a1..(70/159 : ℝ), Φ1 t / t) +
            (∫ t in (70/159 : ℝ)..b1, Φ1 t / t) := by rw [hA]
      _ = ∫ t in a1..b1, Φ1 t / t := hB
  have hF2_a329 : IntervalIntegrable (fun t => Φ2 t / t) MeasureTheory.volume a2 (329/669) := (hF2cont.mono (fun t ht => ⟨ht.1, le_trans ht.2 h329b2⟩)).intervalIntegrable_of_Icc h329a2
  have hF2_329_b : IntervalIntegrable (fun t => Φ2 t / t) MeasureTheory.volume (329/669) b2 := (hF2cont.mono (fun t ht => ⟨le_trans h329a2 ht.1, ht.2⟩)).intervalIntegrable_of_Icc h329b2
  have houter2 : (∫ t in a2..(329/669 : ℝ), Φ2 t / t) + (∫ t in (329/669 : ℝ)..b2, Φ2 t / t) = ∫ t in a2..b2, Φ2 t / t := intervalIntegral.integral_add_adjacent_intervals hF2_a329 hF2_329_b
  have hsum_rows : (∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)), fullRow w i) = fullRow w 9 + (fullRow w 10 + fullRow w 11) + fullRow w 12 + fullRow w 13 + (fullRow w 14 + fullRow w 15) := by
    have hset : (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)) = ({9,10,11,12,13,14,15} : Finset (Fin 16)) := by decide
    rw [hset]
    simp [Finset.sum_insert]
    ring
  rw [hsum_rows, hrow9val, hrow10_11, hrow12val, hrow13val, hrow14_15]
  linarith [houter1, houter2]
private theorem buchstabMain12_riemann_z7m4 (w : ℝ → ℝ) (hw : IsBuchstab w) (η : ℝ) (hη : 0 < η) : ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ((∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)), fullRow w i) - η) * (Y / Real.log Y) ≤ buchstabMain labels12 w Y := by
  let a1 : ℝ := 3397/7830
  let b1 : ℝ := 4/9
  let a2 : ℝ := 211/432
  let b2 : ℝ := 281/570
  let l1 : ℝ → ℝ := fun t => (17/12 : ℝ) + (-35/12)*t
  let h1 : ℝ → ℝ := fun t => (17/12 : ℝ) + (-29/10)*t
  let l2 : ℝ → ℝ := fun t => (89/27 : ℝ) + (-58/9)*t
  let h2 : ℝ → ℝ := fun t => (36/11 : ℝ) + (-70/11)*t
  let Φ1 : ℝ → ℝ := fun t => ∫ u in (l1 t)..(h1 t), w ((1 - t - u)/u)/u/u
  let Φ2 : ℝ → ℝ := fun t => ∫ u in (l2 t)..(h2 t), w ((1 - t - u)/u)/u/u
  have ha1 : (1/3 : ℝ) ≤ a1 := by dsimp [a1]; norm_num
  have hb1 : b1 ≤ (1/2 : ℝ) := by dsimp [b1]; norm_num
  have ha1b1 : a1 ≤ b1 := by dsimp [a1, b1]; norm_num
  have ha2 : (1/3 : ℝ) ≤ a2 := by dsimp [a2]; norm_num
  have hb2 : b2 ≤ (1/2 : ℝ) := by dsimp [b2]; norm_num
  have ha2b2 : a2 ≤ b2 := by dsimp [a2, b2]; norm_num
  have hlc1 : Continuous l1 := by dsimp [l1]; fun_prop
  have hhc1 : Continuous h1 := by dsimp [h1]; fun_prop
  have hlc2 : Continuous l2 := by dsimp [l2]; fun_prop
  have hhc2 : Continuous h2 := by dsimp [h2]; fun_prop
  have hreg1 : ∀ t ∈ Set.Icc a1 b1, (1/10 : ℝ) ≤ l1 t ∧ l1 t ≤ 1/5 ∧ (1/10 : ℝ) ≤ h1 t ∧ h1 t ≤ 1/5 ∧ l1 t ≤ h1 t := by intro t ht; exact region1_ineq_z7m4 ht.1 ht.2
  have hl1b : ∀ t ∈ Set.Icc a1 b1, (1/10 : ℝ) ≤ l1 t ∧ l1 t ≤ 1/5 := fun t ht => ⟨(hreg1 t ht).1, (hreg1 t ht).2.1⟩
  have hh1b : ∀ t ∈ Set.Icc a1 b1, (1/10 : ℝ) ≤ h1 t ∧ h1 t ≤ 1/5 := fun t ht => ⟨(hreg1 t ht).2.2.1, (hreg1 t ht).2.2.2.1⟩
  have hl1h1 : ∀ t ∈ Set.Icc a1 b1, l1 t ≤ h1 t := fun t ht => (hreg1 t ht).2.2.2.2
  have hreg2 : ∀ t ∈ Set.Icc a2 b2, (1/10 : ℝ) ≤ l2 t ∧ l2 t ≤ 1/5 ∧ (1/10 : ℝ) ≤ h2 t ∧ h2 t ≤ 1/5 ∧ l2 t ≤ h2 t := by intro t ht; exact region2_ineq_z7m4 ht.1 ht.2
  have hl2b : ∀ t ∈ Set.Icc a2 b2, (1/10 : ℝ) ≤ l2 t ∧ l2 t ≤ 1/5 := fun t ht => ⟨(hreg2 t ht).1, (hreg2 t ht).2.1⟩
  have hh2b : ∀ t ∈ Set.Icc a2 b2, (1/10 : ℝ) ≤ h2 t ∧ h2 t ≤ 1/5 := fun t ht => ⟨(hreg2 t ht).2.2.1, (hreg2 t ht).2.2.2.1⟩
  have hl2h2 : ∀ t ∈ Set.Icc a2 b2, l2 t ≤ h2 t := fun t ht => (hreg2 t ht).2.2.2.2
  obtain ⟨Y1, hY1⟩ := inner_region_lower_z7m4 w hw ha1 hb1 ha1b1 l1 h1 hlc1 hhc1
    hl1b hh1b hl1h1 (η := η / 32) (by positivity)
  obtain ⟨Y2, hY2⟩ := inner_region_lower_z7m4 w hw ha2 hb2 ha2b2 l2 h2 hlc2 hhc2
    hl2b hh2b hl2h2 (η := η / 32) (by positivity)
  obtain ⟨Y3, hY3⟩ := outer_region_lower_z7m4 w hw ha1 hb1 ha1b1 l1 h1 hlc1 hhc1
    hl1b hh1b hl1h1 (η := η / 4) (by positivity)
  obtain ⟨Y4, hY4⟩ := outer_region_lower_z7m4 w hw ha2 hb2 ha2b2 l2 h2 hlc2 hhc2
    hl2b hh2b hl2h2 (η := η / 4) (by positivity)
  refine ⟨max (max (max Y1 Y2) (max Y3 Y4)) (Real.exp 10000), ?_⟩
  intro Y hYle
  have hY12le : max (max Y1 Y2) (max Y3 Y4) ≤ Y := le_trans (le_max_left _ _) hYle
  have hY1le : Y1 ≤ Y := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hY12le)
  have hY2le : Y2 ≤ Y := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hY12le)
  have hY3le : Y3 ≤ Y := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hY12le)
  have hY4le : Y4 ≤ Y := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hY12le)
  have hE : Real.exp 10000 ≤ Y := le_trans (le_max_right _ _) hYle
  have hExpGT : (1 : ℝ) < Real.exp 10000 := by
    have := Real.add_one_lt_exp (x := (10000 : ℝ)) (by norm_num)
    linarith
  have hYgt1 : 1 < Y := lt_of_lt_of_le hExpGT hE
  have hYpos : 0 < Y := by linarith
  have hL_ge : 10000 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 10000) hE
    rwa [Real.log_exp] at this
  have hLpos : 0 < Real.log Y := by linarith
  have hYLnn : 0 ≤ Y / Real.log Y := div_nonneg hYpos.le hLpos.le
  let M : ℕ := ⌊2 * Y⌋₊ + 1
  let P1 : Finset ℕ := (Finset.Ioc ⌊Y ^ a1⌋₊ ⌊Y ^ b1⌋₊).filter Nat.Prime
  let P2 : Finset ℕ := (Finset.Ioc ⌊Y ^ a2⌋₊ ⌊Y ^ b2⌋₊).filter Nat.Prime
  let Q1 : ℕ → Finset ℕ := fun p =>
    (Finset.Ioc ⌊Y ^ (l1 (Real.log (p : ℝ) / Real.log Y))⌋₊
      (Nat.ceil (Y ^ (h1 (Real.log (p : ℝ) / Real.log Y))) - 1)).filter Nat.Prime
  let Q2 : ℕ → Finset ℕ := fun p =>
    (Finset.Ioc ⌊Y ^ (l2 (Real.log (p : ℝ) / Real.log Y))⌋₊
      (Nat.ceil (Y ^ (h2 (Real.log (p : ℝ) / Real.log Y))) - 1)).filter Nat.Prime
  let G : ℝ → ℝ → ℝ := fun t u => w ((1 - t - u)/u)/u
  let D1 : ℝ := ∑ p ∈ P1, ((1 : ℝ)/(p : ℝ)) *
      (∑ q ∈ Q1 p, G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ))
  let D2 : ℝ := ∑ p ∈ P2, ((1 : ℝ)/(p : ℝ)) *
      (∑ q ∈ Q2 p, G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ))
  have hP1_t : ∀ p ∈ P1, Real.log (p : ℝ) / Real.log Y ∈ Set.Icc a1 b1 := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    have hppos : 0 < p := hpp.pos
    have hIoc := (mem_Ioc_floor_rpow_iff_z7m4 hYpos hppos).mp hpI
    have htlo : a1 < Real.log (p : ℝ) / Real.log Y := (rpow_lt_iff_log_div_lt_z7m4 hYgt1 (by exact_mod_cast hppos)).mp hIoc.1
    have hthi : Real.log (p : ℝ) / Real.log Y ≤ b1 := (le_rpow_iff_log_div_le_z7m4 hYgt1 (by exact_mod_cast hppos)).mp hIoc.2
    exact ⟨le_of_lt htlo, hthi⟩
  have hP2_t : ∀ p ∈ P2, Real.log (p : ℝ) / Real.log Y ∈ Set.Icc a2 b2 := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    have hppos : 0 < p := hpp.pos
    have hIoc := (mem_Ioc_floor_rpow_iff_z7m4 hYpos hppos).mp hpI
    have htlo : a2 < Real.log (p : ℝ) / Real.log Y := (rpow_lt_iff_log_div_lt_z7m4 hYgt1 (by exact_mod_cast hppos)).mp hIoc.1
    have hthi : Real.log (p : ℝ) / Real.log Y ≤ b2 := (le_rpow_iff_log_div_le_z7m4 hYgt1 (by exact_mod_cast hppos)).mp hIoc.2
    exact ⟨le_of_lt htlo, hthi⟩
  have ha1pos : (0 : ℝ) < a1 := lt_of_lt_of_le (by norm_num) ha1
  have ha2pos : (0 : ℝ) < a2 := lt_of_lt_of_le (by norm_num) ha2
  have hb12a1 : b1 ≤ 2 * a1 := by dsimp [a1, b1]; norm_num
  have hb22a2 : b2 ≤ 2 * a2 := by dsimp [a2, b2]; norm_num
  have ha1L : 1000 ≤ a1 * Real.log Y := by
    have h1 : (1/3 : ℝ) * Real.log Y ≤ a1 * Real.log Y := mul_le_mul_of_nonneg_right ha1 hLpos.le
    have h2 : (1000 : ℝ) ≤ (1/3) * Real.log Y := by linarith
    exact le_trans h2 h1
  have ha2L : 1000 ≤ a2 * Real.log Y := by
    have h1 : (1/3 : ℝ) * Real.log Y ≤ a2 * Real.log Y := mul_le_mul_of_nonneg_right ha2 hLpos.le
    have h2 : (1000 : ℝ) ≤ (1/3) * Real.log Y := by linarith
    exact le_trans h2 h1
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hmass1 : (∑ p ∈ P1, (1 : ℝ)/(p : ℝ)) ≤ 2 := by
    have habs := mertens_window_z7m4 hYgt1 ha1pos ha1b1 hb12a1 ha1L
    have habs' : |(∑ p ∈ P1, (1 : ℝ)/(p : ℝ)) - Real.log (b1 / a1)| ≤ 100 / (a1 * Real.log Y) := by simpa [P1] using habs
    have hup := (abs_le.mp habs').2
    have hratio : b1 / a1 ≤ 2 := by
      rw [div_le_iff₀ ha1pos]
      linarith [ha1, hb1]
    have hbpos : 0 < b1 := lt_of_lt_of_le ha1pos ha1b1
    have hlog_le : Real.log (b1 / a1) ≤ 1 := by
      have := Real.log_le_log (div_pos hbpos ha1pos) hratio
      linarith [hlog2le]
    have hC_le : 100 / (a1 * Real.log Y) ≤ 1 := by
      have hden : 0 < a1 * Real.log Y := mul_pos ha1pos hLpos
      rw [div_le_iff₀ hden]
      linarith [ha1L]
    linarith
  have hmass2 : (∑ p ∈ P2, (1 : ℝ)/(p : ℝ)) ≤ 2 := by
    have habs := mertens_window_z7m4 hYgt1 ha2pos ha2b2 hb22a2 ha2L
    have habs' : |(∑ p ∈ P2, (1 : ℝ)/(p : ℝ)) - Real.log (b2 / a2)| ≤ 100 / (a2 * Real.log Y) := by simpa [P2] using habs
    have hup := (abs_le.mp habs').2
    have hratio : b2 / a2 ≤ 2 := by
      rw [div_le_iff₀ ha2pos]
      linarith [ha2, hb2]
    have hbpos : 0 < b2 := lt_of_lt_of_le ha2pos ha2b2
    have hlog_le : Real.log (b2 / a2) ≤ 1 := by
      have := Real.log_le_log (div_pos hbpos ha2pos) hratio
      linarith [hlog2le]
    have hC_le : 100 / (a2 * Real.log Y) ≤ 1 := by
      have hden : 0 < a2 * Real.log Y := mul_pos ha2pos hLpos
      rw [div_le_iff₀ hden]
      linarith [ha2L]
    linarith
  have hD1_inner : D1 ≥ (∑ p ∈ P1, ((1 : ℝ)/(p : ℝ)) * Φ1 (Real.log (p : ℝ)/Real.log Y)) - (η/32) * (∑ p ∈ P1, (1 : ℝ)/(p : ℝ)) := by
    have hterm : ∀ p ∈ P1, ((1 : ℝ)/(p : ℝ)) * Φ1 (Real.log (p : ℝ)/Real.log Y) - (η/32) * ((1 : ℝ)/(p : ℝ)) ≤ ((1 : ℝ)/(p : ℝ)) * (∑ q ∈ Q1 p, G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) := by
      intro p hp
      have hpt := hP1_t p hp
      have hpp := (Finset.mem_filter.mp hp).2
      have hinner := hY1 Y hY1le (Real.log (p : ℝ)/Real.log Y) hpt
      have hinner' : (∑ q ∈ Q1 p, G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) ≥ Φ1 (Real.log (p : ℝ)/Real.log Y) - η/32 := by simpa [Q1, G, Φ1, l1, h1] using hinner
      have hpinv : 0 ≤ (1 : ℝ)/(p : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hinner' hpinv
      have heq : ((1 : ℝ)/(p : ℝ)) * (Φ1 (Real.log (p : ℝ)/Real.log Y) - η/32) = ((1 : ℝ)/(p : ℝ)) * Φ1 (Real.log (p : ℝ)/Real.log Y) - (η/32) * ((1 : ℝ)/(p : ℝ)) := by ring
      linarith [hmul, heq]
    have hD1_def : D1 = ∑ p ∈ P1, ((1 : ℝ)/(p : ℝ)) * (∑ q ∈ Q1 p, G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) := rfl
    rw [hD1_def]
    have hsum := Finset.sum_le_sum hterm
    have hsplit : (∑ p ∈ P1, (((1 : ℝ)/(p : ℝ)) * Φ1 (Real.log (p : ℝ)/Real.log Y) - (η/32) * ((1 : ℝ)/(p : ℝ)))) = (∑ p ∈ P1, ((1 : ℝ)/(p : ℝ)) * Φ1 (Real.log (p : ℝ)/Real.log Y)) - (η/32) * (∑ p ∈ P1, (1 : ℝ)/(p : ℝ)) := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hsum, hsplit]
  have hOut1 : (∑ p ∈ P1, Φ1 (Real.log (p : ℝ)/Real.log Y) / (p : ℝ)) ≥ (∫ t in a1..b1, Φ1 t / t) - η/4 := by
    have h := hY3 Y hY3le
    simpa [P1, Φ1, l1, h1] using h
  have hD1_low : D1 ≥ (∫ t in a1..b1, Φ1 t / t) - 5 * η / 16 := by
    have hsumΦ : (∑ p ∈ P1, ((1 : ℝ)/(p : ℝ)) * Φ1 (Real.log (p : ℝ)/Real.log Y)) = ∑ p ∈ P1, Φ1 (Real.log (p : ℝ)/Real.log Y) / (p : ℝ) := by apply Finset.sum_congr rfl; intro p hp; ring
    have h1 := hD1_inner
    have h2 := hOut1
    have h3 := hmass1
    have h4 : (η/32) * (∑ p ∈ P1, (1 : ℝ)/(p : ℝ)) ≤ (η/32) * 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith [h1, h2, h4, hsumΦ]
  have hD2_inner : D2 ≥ (∑ p ∈ P2, ((1 : ℝ)/(p : ℝ)) * Φ2 (Real.log (p : ℝ)/Real.log Y)) - (η/32) * (∑ p ∈ P2, (1 : ℝ)/(p : ℝ)) := by
    have hterm : ∀ p ∈ P2, ((1 : ℝ)/(p : ℝ)) * Φ2 (Real.log (p : ℝ)/Real.log Y) - (η/32) * ((1 : ℝ)/(p : ℝ)) ≤ ((1 : ℝ)/(p : ℝ)) * (∑ q ∈ Q2 p, G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) := by
      intro p hp
      have hpt := hP2_t p hp
      have hinner := hY2 Y hY2le (Real.log (p : ℝ)/Real.log Y) hpt
      have hinner' : (∑ q ∈ Q2 p, G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) ≥ Φ2 (Real.log (p : ℝ)/Real.log Y) - η/32 := by simpa [Q2, G, Φ2, l2, h2] using hinner
      have hpinv : 0 ≤ (1 : ℝ)/(p : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hinner' hpinv
      have heq : ((1 : ℝ)/(p : ℝ)) * (Φ2 (Real.log (p : ℝ)/Real.log Y) - η/32) = ((1 : ℝ)/(p : ℝ)) * Φ2 (Real.log (p : ℝ)/Real.log Y) - (η/32) * ((1 : ℝ)/(p : ℝ)) := by ring
      linarith [hmul, heq]
    have hD2_def : D2 = ∑ p ∈ P2, ((1 : ℝ)/(p : ℝ)) * (∑ q ∈ Q2 p, G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) := rfl
    rw [hD2_def]
    have hsum := Finset.sum_le_sum hterm
    have hsplit : (∑ p ∈ P2, (((1 : ℝ)/(p : ℝ)) * Φ2 (Real.log (p : ℝ)/Real.log Y) - (η/32) * ((1 : ℝ)/(p : ℝ)))) = (∑ p ∈ P2, ((1 : ℝ)/(p : ℝ)) * Φ2 (Real.log (p : ℝ)/Real.log Y)) - (η/32) * (∑ p ∈ P2, (1 : ℝ)/(p : ℝ)) := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith [hsum, hsplit]
  have hOut2 : (∑ p ∈ P2, Φ2 (Real.log (p : ℝ)/Real.log Y) / (p : ℝ)) ≥ (∫ t in a2..b2, Φ2 t / t) - η/4 := by
    have h := hY4 Y hY4le
    simpa [P2, Φ2, l2, h2] using h
  have hD2_low : D2 ≥ (∫ t in a2..b2, Φ2 t / t) - 5 * η / 16 := by
    have hsumΦ : (∑ p ∈ P2, ((1 : ℝ)/(p : ℝ)) * Φ2 (Real.log (p : ℝ)/Real.log Y)) = ∑ p ∈ P2, Φ2 (Real.log (p : ℝ)/Real.log Y) / (p : ℝ) := by apply Finset.sum_congr rfl; intro p hp; ring
    have h1 := hD2_inner
    have h2 := hOut2
    have h3 := hmass2
    have h4 : (η/32) * (∑ p ∈ P2, (1 : ℝ)/(p : ℝ)) ≤ (η/32) * 2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith [h1, h2, h4, hsumΦ]
  have hS0_eq : (∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)), fullRow w i) = (∫ t in a1..b1, Φ1 t / t) + (∫ t in a2..b2, Φ2 t / t) := by
    have h := row_sum_eq_integral_z7m4 w hw
    simpa [a1, b1, a2, b2, l1, h1, l2, h2, Φ1, Φ2] using h
  let cond12 : ℕ → ℕ → Prop := fun p q => p.Prime ∧ q.Prime ∧ regionIndex Y p q ∈ labels12
  let Bterm : ℕ → ℕ → ℝ := fun p q =>
    w (Real.log (Y / ((p : ℝ) * (q : ℝ))) / Real.log (q : ℝ)) *
      ((Y / ((p : ℝ) * (q : ℝ))) / Real.log (q : ℝ))
  let QF : ℕ × ℕ → ℝ := fun x =>
    (Y / Real.log Y) * ((1 : ℝ)/(x.1 : ℝ)) * ((1 : ℝ)/(x.2 : ℝ)) *
      G (Real.log (x.1 : ℝ)/Real.log Y) (Real.log (x.2 : ℝ)/Real.log Y)
  let Sel : ℕ → ℕ → Prop := fun p q => (p ∈ P1 ∧ q ∈ Q1 p) ∨ (p ∈ P2 ∧ q ∈ Q2 p)
  have hYhalf_le : Y ^ (1/2 : ℝ) ≤ 2 * Y := by
    have h1 : Y ^ (1/2 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hYgt1.le (by norm_num)
    rw [Real.rpow_one] at h1
    linarith [hYpos]
  have hY15_le : Y ^ (1/5 : ℝ) ≤ 2 * Y := by
    have h1 : Y ^ (1/5 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hYgt1.le (by norm_num)
    rw [Real.rpow_one] at h1
    linarith [hYpos]
  have hP1sub : P1 ⊆ Finset.range M := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    have hppos : 0 < p := hpp.pos
    have hIoc := (mem_Ioc_floor_rpow_iff_z7m4 hYpos hppos).mp hpI
    have hle : (p : ℝ) ≤ Y ^ b1 := hIoc.2
    have hb1le : Y ^ b1 ≤ Y ^ (1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hYgt1.le (by dsimp [b1]; norm_num)
    have hp2Y : (p : ℝ) ≤ 2 * Y := le_trans hle (le_trans hb1le hYhalf_le)
    have hpf : p ≤ ⌊2 * Y⌋₊ := Nat.le_floor hp2Y
    exact Finset.mem_range.mpr (by simpa [M] using Nat.lt_succ_of_le hpf)
  have hP2sub : P2 ⊆ Finset.range M := by
    intro p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp
    have hppos : 0 < p := hpp.pos
    have hIoc := (mem_Ioc_floor_rpow_iff_z7m4 hYpos hppos).mp hpI
    have hle : (p : ℝ) ≤ Y ^ b2 := hIoc.2
    have hb2le : Y ^ b2 ≤ Y ^ (1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hYgt1.le (by dsimp [b2]; norm_num)
    have hp2Y : (p : ℝ) ≤ 2 * Y := le_trans hle (le_trans hb2le hYhalf_le)
    have hpf : p ≤ ⌊2 * Y⌋₊ := Nat.le_floor hp2Y
    exact Finset.mem_range.mpr (by simpa [M] using Nat.lt_succ_of_le hpf)
  have hQ1sub : ∀ p ∈ P1, Q1 p ⊆ Finset.range M := by
    intro p hp q hq
    obtain ⟨hqI, hqp⟩ := Finset.mem_filter.mp hq
    have hqpos : 0 < q := hqp.pos
    have hqIoc := (mem_Ioc_floor_ceil_iff_z7m4 hYpos hqpos).mp hqI
    have ht := hP1_t p hp
    have hhle : h1 (Real.log (p : ℝ)/Real.log Y) ≤ 1/5 := (hh1b _ ht).2
    have hqY : (q : ℝ) < Y ^ (1/5 : ℝ) := lt_of_lt_of_le hqIoc.2 (Real.rpow_le_rpow_of_exponent_le hYgt1.le hhle)
    have hq2Y : (q : ℝ) < 2 * Y := lt_of_lt_of_le hqY hY15_le
    have hqf : q ≤ ⌊2 * Y⌋₊ := Nat.le_floor (le_of_lt hq2Y)
    exact Finset.mem_range.mpr (by simpa [M] using Nat.lt_succ_of_le hqf)
  have hQ2sub : ∀ p ∈ P2, Q2 p ⊆ Finset.range M := by
    intro p hp q hq
    obtain ⟨hqI, hqp⟩ := Finset.mem_filter.mp hq
    have hqpos : 0 < q := hqp.pos
    have hqIoc := (mem_Ioc_floor_ceil_iff_z7m4 hYpos hqpos).mp hqI
    have ht := hP2_t p hp
    have hhle : h2 (Real.log (p : ℝ)/Real.log Y) ≤ 1/5 := (hh2b _ ht).2
    have hqY : (q : ℝ) < Y ^ (1/5 : ℝ) := lt_of_lt_of_le hqIoc.2 (Real.rpow_le_rpow_of_exponent_le hYgt1.le hhle)
    have hq2Y : (q : ℝ) < 2 * Y := lt_of_lt_of_le hqY hY15_le
    have hqf : q ≤ ⌊2 * Y⌋₊ := Nat.le_floor (le_of_lt hq2Y)
    exact Finset.mem_range.mpr (by simpa [M] using Nat.lt_succ_of_le hqf)
  have hcond_bounds : ∀ p q, p.Prime → q.Prime → regionIndex Y p q ∈ labels12 → (1/3 : ℝ) ≤ Real.log (p : ℝ)/Real.log Y ∧ Real.log (p : ℝ)/Real.log Y ≤ 1/2 ∧ (1/10 : ℝ) ≤ Real.log (q : ℝ)/Real.log Y ∧ Real.log (q : ℝ)/Real.log Y ≤ 1/5 := by
    intro p q hpp hqp hreg
    have hp0R : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hq0R : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have hreg' := (regionIndex_labels12_iff_z7m4 hYgt1).mp hreg
    rcases hreg' with h53 | h66
    · have h := (cond53_iff_log_z7m4 hYgt1 hp0R hq0R).mp h53
      have htI : Real.log (p : ℝ)/Real.log Y ∈ Set.Icc a1 b1 := ⟨le_of_lt h.1, h.2.1⟩
      have hl := hl1b _ htI
      have hh := hh1b _ htI
      exact ⟨le_trans ha1 htI.1, le_trans htI.2 hb1,
        le_trans hl.1 (le_of_lt h.2.2.1), le_trans (le_of_lt h.2.2.2) hh.2⟩
    · have h := (cond66_iff_log_z7m4 hYgt1 hp0R hq0R).mp h66
      have htI : Real.log (p : ℝ)/Real.log Y ∈ Set.Icc a2 b2 := ⟨le_of_lt h.1, h.2.1⟩
      have hl := hl2b _ htI
      have hh := hh2b _ htI
      exact ⟨le_trans ha2 htI.1, le_trans htI.2 hb2,
        le_trans hl.1 (le_of_lt h.2.2.1), le_trans (le_of_lt h.2.2.2) hh.2⟩
  have hTerm_nonneg : ∀ p q, cond12 p q → 0 ≤ Bterm p q := by
    intro p q hc
    obtain ⟨hpp, hqp, hreg⟩ := hc
    have hb := hcond_bounds p q hpp hqp hreg
    have hvpos : 0 < Real.log (q : ℝ)/Real.log Y := by linarith [hb.2.1]
    have hu_ge : (1 : ℝ) ≤ (1 - Real.log (p : ℝ)/Real.log Y - Real.log (q : ℝ)/Real.log Y) / (Real.log (q : ℝ)/Real.log Y) := by
      rw [le_div_iff₀ hvpos]
      linarith [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    have hwb := w_bounds hw hu_ge
    have ht_eq := buchstabMain_term_eq_z7m4 (w := w) hYgt1 hpp hqp
    dsimp [Bterm]
    rw [ht_eq]
    have hGnn : 0 ≤ w ((1 - Real.log (p : ℝ)/Real.log Y - Real.log (q : ℝ)/Real.log Y) / (Real.log (q : ℝ)/Real.log Y)) / (Real.log (q : ℝ)/Real.log Y) := div_nonneg (by linarith [hwb.1]) hvpos.le
    exact mul_nonneg (mul_nonneg (mul_nonneg hYLnn (by positivity)) (by positivity)) hGnn
  have hpoint : ∀ x ∈ Finset.range M ×ˢ Finset.range M, (if Sel x.1 x.2 then QF x else 0) ≤ (if cond12 x.1 x.2 then Bterm x.1 x.2 else 0) := by
    intro x hx
    by_cases hs : Sel x.1 x.2
    · rw [if_pos hs]
      have hcond : cond12 x.1 x.2 := by
        rcases hs with ⟨hp1, hq1⟩ | ⟨hp2, hq2⟩
        · obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp1
          obtain ⟨hqI, hqp⟩ := Finset.mem_filter.mp hq1
          have hppos : 0 < x.1 := hpp.pos
          have hqpos : 0 < x.2 := hqp.pos
          have hIocp := (mem_Ioc_floor_rpow_iff_z7m4 hYpos hppos).mp hpI
          have htlo : a1 < Real.log (x.1 : ℝ)/Real.log Y := (rpow_lt_iff_log_div_lt_z7m4 hYgt1 (by exact_mod_cast hppos)).mp hIocp.1
          have hthi : Real.log (x.1 : ℝ)/Real.log Y ≤ b1 := (le_rpow_iff_log_div_le_z7m4 hYgt1 (by exact_mod_cast hppos)).mp hIocp.2
          have hIocq := (mem_Ioc_floor_ceil_iff_z7m4 hYpos hqpos).mp hqI
          have hulo : l1 (Real.log (x.1 : ℝ)/Real.log Y) < Real.log (x.2 : ℝ)/Real.log Y := (rpow_lt_iff_log_div_lt_z7m4 hYgt1 (by exact_mod_cast hqpos)).mp hIocq.1
          have huhi : Real.log (x.2 : ℝ)/Real.log Y < h1 (Real.log (x.1 : ℝ)/Real.log Y) := (lt_rpow_iff_log_div_lt_z7m4 hYgt1 (by exact_mod_cast hqpos)).mp hIocq.2
          have hc53 := (cond53_iff_log_z7m4 hYgt1 (by exact_mod_cast hppos)
            (by exact_mod_cast hqpos)).mpr ⟨htlo, hthi, hulo, huhi⟩
          have hri := regionIndex_cond53_z7m4 hYgt1 hc53.1 hc53.2.1 hc53.2.2.1 hc53.2.2.2
          exact ⟨hpp, hqp, by rw [hri]; simp [labels12]⟩
        · obtain ⟨hpI, hpp⟩ := Finset.mem_filter.mp hp2
          obtain ⟨hqI, hqp⟩ := Finset.mem_filter.mp hq2
          have hppos : 0 < x.1 := hpp.pos
          have hqpos : 0 < x.2 := hqp.pos
          have hIocp := (mem_Ioc_floor_rpow_iff_z7m4 hYpos hppos).mp hpI
          have htlo : a2 < Real.log (x.1 : ℝ)/Real.log Y := (rpow_lt_iff_log_div_lt_z7m4 hYgt1 (by exact_mod_cast hppos)).mp hIocp.1
          have hthi : Real.log (x.1 : ℝ)/Real.log Y ≤ b2 := (le_rpow_iff_log_div_le_z7m4 hYgt1 (by exact_mod_cast hppos)).mp hIocp.2
          have hIocq := (mem_Ioc_floor_ceil_iff_z7m4 hYpos hqpos).mp hqI
          have hulo : l2 (Real.log (x.1 : ℝ)/Real.log Y) < Real.log (x.2 : ℝ)/Real.log Y := (rpow_lt_iff_log_div_lt_z7m4 hYgt1 (by exact_mod_cast hqpos)).mp hIocq.1
          have huhi : Real.log (x.2 : ℝ)/Real.log Y < h2 (Real.log (x.1 : ℝ)/Real.log Y) := (lt_rpow_iff_log_div_lt_z7m4 hYgt1 (by exact_mod_cast hqpos)).mp hIocq.2
          have hc66 := (cond66_iff_log_z7m4 hYgt1 (by exact_mod_cast hppos)
            (by exact_mod_cast hqpos)).mpr ⟨htlo, hthi, hulo, huhi⟩
          have hri := regionIndex_cond66_z7m4 hYgt1 hc66.1 hc66.2.1 hc66.2.2.1 hc66.2.2.2
          exact ⟨hpp, hqp, by rw [hri]; simp [labels12]⟩
      rw [if_pos hcond]
      have hEq := buchstabMain_term_eq_z7m4 (w := w) hYgt1 hcond.1 hcond.2.1
      rw [show Bterm x.1 x.2 = (Y / Real.log Y) * ((1 : ℝ)/(x.1 : ℝ)) *
          ((1 : ℝ)/(x.2 : ℝ)) *
          (w ((1 - (Real.log (x.1 : ℝ)/Real.log Y) - (Real.log (x.2 : ℝ)/Real.log Y)) /
              (Real.log (x.2 : ℝ)/Real.log Y)) /
            (Real.log (x.2 : ℝ)/Real.log Y)) by
        dsimp [Bterm]; exact hEq]
    · rw [if_neg hs]
      by_cases hc : cond12 x.1 x.2
      · rw [if_pos hc]
        exact hTerm_nonneg x.1 x.2 hc
      · rw [if_neg hc]
  have hPdisj : ∀ p, ¬ (p ∈ P1 ∧ p ∈ P2) := by
    intro p ⟨hp1, hp2⟩
    have h1 := (hP1_t p hp1).2
    have h2 := (hP2_t p hp2).1
    have hlt : b1 < a2 := by dsimp [a2, b1]; norm_num
    linarith
  have hS1 : (∑ x ∈ Finset.range M ×ˢ Finset.range M, (if x.1 ∈ P1 ∧ x.2 ∈ Q1 x.1 then QF x else 0)) = (Y / Real.log Y) * D1 := by
    rw [Finset.sum_product]
    have hinner : ∀ p : ℕ, (∑ q ∈ Finset.range M, (if p ∈ P1 ∧ q ∈ Q1 p then QF (p, q) else 0)) = if p ∈ P1 then (Y / Real.log Y) * ((1 : ℝ)/(p : ℝ)) * (∑ q ∈ Q1 p, G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) else 0 := by
      intro p
      by_cases hp : p ∈ P1
      · rw [if_pos hp]
        have hcongr : ∀ q ∈ Finset.range M, (if p ∈ P1 ∧ q ∈ Q1 p then QF (p, q) else 0) = if q ∈ Q1 p then (Y / Real.log Y) * ((1 : ℝ)/(p : ℝ)) * (G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) else 0 := by
          intro q hq
          by_cases hqQ : q ∈ Q1 p
          · rw [if_pos ⟨hp, hqQ⟩, if_pos hqQ]
            dsimp [QF]
            ring
          · rw [if_neg (fun h => hqQ h.2), if_neg hqQ]
        have hsumc := Finset.sum_congr rfl hcongr
        rw [hsumc, ← Finset.sum_filter]
        have hfilterQ : (Finset.range M).filter (fun q => q ∈ Q1 p) = Q1 p := by
          ext q
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hqM, hqQ⟩; exact hqQ
          · intro hqQ; exact ⟨hQ1sub p hp hqQ, hqQ⟩
        rw [hfilterQ, ← Finset.mul_sum]
      · rw [if_neg hp]
        apply Finset.sum_eq_zero
        intro q hq
        rw [if_neg (fun h => hp h.1)]
    calc (∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
          (if p ∈ P1 ∧ q ∈ Q1 p then QF (p, q) else 0))
        = ∑ p ∈ Finset.range M, (if p ∈ P1 then (Y / Real.log Y) * ((1 : ℝ)/(p : ℝ)) *
            (∑ q ∈ Q1 p, G (Real.log (p : ℝ)/Real.log Y)
              (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) else 0) := by
          apply Finset.sum_congr rfl; intro p hp; exact hinner p
      _ = ∑ p ∈ P1, ((Y / Real.log Y) * ((1 : ℝ)/(p : ℝ)) *
            (∑ q ∈ Q1 p, G (Real.log (p : ℝ)/Real.log Y)
              (Real.log (q : ℝ)/Real.log Y) / (q : ℝ))) := by
          rw [← Finset.sum_filter]
          have hfilterP : (Finset.range M).filter (fun p => p ∈ P1) = P1 := by
            ext p; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpM, hpP⟩; exact hpP
            · intro hpP; exact ⟨hP1sub hpP, hpP⟩
          rw [hfilterP]
      _ = (Y / Real.log Y) * D1 := by
          dsimp [D1]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p hp; ring
  have hS2 : (∑ x ∈ Finset.range M ×ˢ Finset.range M, (if x.1 ∈ P2 ∧ x.2 ∈ Q2 x.1 then QF x else 0)) = (Y / Real.log Y) * D2 := by
    rw [Finset.sum_product]
    have hinner : ∀ p : ℕ, (∑ q ∈ Finset.range M, (if p ∈ P2 ∧ q ∈ Q2 p then QF (p, q) else 0)) = if p ∈ P2 then (Y / Real.log Y) * ((1 : ℝ)/(p : ℝ)) * (∑ q ∈ Q2 p, G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) else 0 := by
      intro p
      by_cases hp : p ∈ P2
      · rw [if_pos hp]
        have hcongr : ∀ q ∈ Finset.range M, (if p ∈ P2 ∧ q ∈ Q2 p then QF (p, q) else 0) = if q ∈ Q2 p then (Y / Real.log Y) * ((1 : ℝ)/(p : ℝ)) * (G (Real.log (p : ℝ)/Real.log Y) (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) else 0 := by
          intro q hq
          by_cases hqQ : q ∈ Q2 p
          · rw [if_pos ⟨hp, hqQ⟩, if_pos hqQ]
            dsimp [QF]
            ring
          · rw [if_neg (fun h => hqQ h.2), if_neg hqQ]
        have hsumc := Finset.sum_congr rfl hcongr
        rw [hsumc, ← Finset.sum_filter]
        have hfilterQ : (Finset.range M).filter (fun q => q ∈ Q2 p) = Q2 p := by
          ext q
          simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hqM, hqQ⟩; exact hqQ
          · intro hqQ; exact ⟨hQ2sub p hp hqQ, hqQ⟩
        rw [hfilterQ, ← Finset.mul_sum]
      · rw [if_neg hp]
        apply Finset.sum_eq_zero
        intro q hq
        rw [if_neg (fun h => hp h.1)]
    calc (∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
          (if p ∈ P2 ∧ q ∈ Q2 p then QF (p, q) else 0))
        = ∑ p ∈ Finset.range M, (if p ∈ P2 then (Y / Real.log Y) * ((1 : ℝ)/(p : ℝ)) *
            (∑ q ∈ Q2 p, G (Real.log (p : ℝ)/Real.log Y)
              (Real.log (q : ℝ)/Real.log Y) / (q : ℝ)) else 0) := by
          apply Finset.sum_congr rfl; intro p hp; exact hinner p
      _ = ∑ p ∈ P2, ((Y / Real.log Y) * ((1 : ℝ)/(p : ℝ)) *
            (∑ q ∈ Q2 p, G (Real.log (p : ℝ)/Real.log Y)
              (Real.log (q : ℝ)/Real.log Y) / (q : ℝ))) := by
          rw [← Finset.sum_filter]
          have hfilterP : (Finset.range M).filter (fun p => p ∈ P2) = P2 := by
            ext p; simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hpM, hpP⟩; exact hpP
            · intro hpP; exact ⟨hP2sub hpP, hpP⟩
          rw [hfilterP]
      _ = (Y / Real.log Y) * D2 := by
          dsimp [D2]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro p hp; ring
  have hSsel : (∑ x ∈ Finset.range M ×ˢ Finset.range M, (if Sel x.1 x.2 then QF x else 0)) = (Y / Real.log Y) * (D1 + D2) := by
    have hsplit : (∑ x ∈ Finset.range M ×ˢ Finset.range M, (if Sel x.1 x.2 then QF x else 0)) = (∑ x ∈ Finset.range M ×ˢ Finset.range M, (if x.1 ∈ P1 ∧ x.2 ∈ Q1 x.1 then QF x else 0)) + (∑ x ∈ Finset.range M ×ˢ Finset.range M, (if x.1 ∈ P2 ∧ x.2 ∈ Q2 x.1 then QF x else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h1 : x.1 ∈ P1 ∧ x.2 ∈ Q1 x.1
      · have h2 : ¬ (x.1 ∈ P2 ∧ x.2 ∈ Q2 x.1) := by
          intro h; exact hPdisj x.1 ⟨h1.1, h.1⟩
        simp [Sel, h1, h2]
      · by_cases h2 : x.1 ∈ P2 ∧ x.2 ∈ Q2 x.1
        · simp [Sel, h1, h2]
        · simp [Sel, h1, h2]
    rw [hsplit, hS1, hS2]
    ring
  have hB_eq : buchstabMain labels12 w Y = ∑ x ∈ Finset.range M ×ˢ Finset.range M, (if cond12 x.1 x.2 then Bterm x.1 x.2 else 0) := by
    have h := Finset.sum_product (Finset.range (⌊2 * Y⌋₊ + 1)) (Finset.range (⌊2 * Y⌋₊ + 1))
      (fun x : ℕ × ℕ => if cond12 x.1 x.2 then Bterm x.1 x.2 else 0)
    dsimp [buchstabMain, M, cond12, Bterm] at h ⊢
    exact h.symm
  have hB_ge : (Y / Real.log Y) * (D1 + D2) ≤ buchstabMain labels12 w Y := by
    rw [hB_eq, ← hSsel]
    exact Finset.sum_le_sum hpoint
  have hD_low : (∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)), fullRow w i) - η ≤ D1 + D2 := by
    have h5 : 5 * η / 8 ≤ η := by linarith
    linarith [hD1_low, hD2_low, hS0_eq, h5]
  have hmul := mul_le_mul_of_nonneg_left hD_low hYLnn
  calc ((∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)),
          fullRow w i) - η) * (Y / Real.log Y)
      = (Y / Real.log Y) * ((∑ i ∈ (Finset.univ.filter (fun i : Fin 16 => ¬ i.val < 9)),
          fullRow w i) - η) := by ring
    _ ≤ (Y / Real.log Y) * (D1 + D2) := hmul
    _ ≤ buchstabMain labels12 w Y := hB_ge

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
  exact buchstabMain12_riemann_z7m4 w hw η hη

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
