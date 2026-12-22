/-
Helper lemmas for LeanLab/Languasco2004/Decomp564a_rough30_Leaves.lean
(split out because the target with its helpers exceeds the 3000 line file limit).
No leaf statement lives here; every declaration below is a proof helper.
-/
import LeanLab.Languasco2004.Model564
import LeanLab.Languasco2004.Decomp564a_rough30_Mertens
import LeanLab.Languasco2004.ModelCount583

namespace LeanLab.Languasco2004.Decomp564aRoughLeaves
open Finset Real Decomp279a Decomp316a Decomp316c GroupSplit548 Model564 Numeric30_548
noncomputable section
attribute [local instance] Classical.propDecidable

lemma region_pq_log_bounds (Y p q a b c d e f : ℝ) (hY : 1 < Y)
    (hp : 0 < p) (hq : 0 < q)
    (ha : 1/3 ≤ a) (hb : b ≤ 1/2) (hc : c ≤ 0) (he : e < 0)
    (hql : 1/10 ≤ b * c + d) (hqu : a * e + f ≤ 1/5)
    (hplo : Y ^ a < p) (hphi : p ≤ Y ^ b)
    (hqlo : p ^ c * Y ^ d < q) (hqhi : q < p ^ e * Y ^ f) :
    Y ^ (1/3 : ℝ) < p ∧ p ≤ Y ^ (1/2 : ℝ) ∧
      Y ^ (1/10 : ℝ) < q ∧ q ≤ Y ^ (1/5 : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := hY.le
  have hple : Y ^ (1/3:ℝ) ≤ Y ^ a := Real.rpow_le_rpow_of_exponent_le hY1 ha
  have hpge : p ≤ Y ^ (1/2:ℝ) := hphi.trans (Real.rpow_le_rpow_of_exponent_le hY1 hb)
  have hpc : Y ^ (b * c) ≤ p ^ c := by
    have h1 : (Y ^ b) ^ c ≤ p ^ c := Real.rpow_le_rpow_of_nonpos hp hphi hc
    rwa [← Real.rpow_mul hY0.le b c] at h1
  have hYd : 0 < Y ^ d := Real.rpow_pos_of_pos hY0 d
  have hqle : Y ^ (1/10:ℝ) < q := by
    have h1 : Y ^ (b * c + d) < q := by
      calc Y ^ (b * c + d) = Y ^ (b * c) * Y ^ d := by rw [Real.rpow_add hY0]
        _ ≤ p ^ c * Y ^ d := mul_le_mul_of_nonneg_right hpc hYd.le
        _ < q := hqlo
    exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hY1 hql) h1
  have hpe : p ^ e < Y ^ (a * e) := by
    have h1 : p ^ e < (Y ^ a) ^ e :=
      Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hY0 a) hplo he
    rwa [← Real.rpow_mul hY0.le a e] at h1
  have hYf : 0 ≤ Y ^ f := (Real.rpow_pos_of_pos hY0 f).le
  have hqge : q ≤ Y ^ (1/5:ℝ) := by
    have h1 : q < Y ^ (a * e + f) := by
      calc q < p ^ e * Y ^ f := hqhi
        _ ≤ Y ^ (a * e) * Y ^ f := mul_le_mul_of_nonneg_right hpe.le hYf
        _ = Y ^ (a * e + f) := by rw [Real.rpow_add hY0]
    exact h1.le.trans (Real.rpow_le_rpow_of_exponent_le hY1 hqu)
  exact ⟨lt_of_le_of_lt hple hplo, hpge, hqle, hqge⟩

lemma region30_bounds (Y : ℝ) (hY : 1 < Y) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime)
    (hR0 : Y ^ (34 / 99 : ℝ) < (p : ℝ))
    (hR1 : (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ))
    (hR2 : (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ))
    (hR3 : (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ)) :
    Y ^ (1/3 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (1/2 : ℝ) ∧
      Y ^ (1/10 : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ Y ^ (1/5 : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  exact region_pq_log_bounds Y (p:ℝ) (q:ℝ)
    (34/99) (1649/4752) (-2) (85/99) (-58/49) (85/147) hY hp0 hq0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hR0 hR1 hR2 hR3

lemma sifted_multiples_card_fsm (L U d : ℕ) (z : ℝ) (hd : 0 < d)
    (hrough : ∀ r : ℕ, r.Prime → (r:ℝ) < z → ¬ r ∣ d) :
    ((Ioc L U).filter (fun a => d ∣ a ∧
      ∀ r : ℕ, r.Prime → (r:ℝ) < z → ¬ r ∣ a)).card =
    ((Ioc (L / d) (U / d)).filter (fun m =>
      ∀ r : ℕ, r.Prime → (r:ℝ) < z → ¬ r ∣ m)).card := by
  classical
  symm
  apply Finset.card_bij (fun m _ => m * d)
  · intro m hm
    obtain ⟨hmI, hmR⟩ := mem_filter.mp hm
    obtain ⟨hL, hU⟩ := mem_Ioc.mp hmI
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hL,
      (Nat.le_div_iff_mul_le hd).mp hU⟩, dvd_mul_left d m, ?_⟩
    intro r hr hrz hrmd
    rcases hr.dvd_mul.mp hrmd with hrm | hrd
    · exact hmR r hr hrz hrm
    · exact hrough r hr hrz hrd
  · intro m hm k hk hmk
    exact Nat.eq_of_mul_eq_mul_right hd hmk
  · intro a ha
    obtain ⟨haI, hda, haR⟩ := mem_filter.mp ha
    obtain ⟨m, rfl⟩ := hda
    refine ⟨m, mem_filter.mpr ⟨?_, ?_⟩, Nat.mul_comm m d⟩
    · apply mem_Ioc.mpr
      constructor
      · apply (Nat.div_lt_iff_lt_mul hd).mpr
        simpa only [Nat.mul_comm] using (mem_Ioc.mp haI).1
      · apply (Nat.le_div_iff_mul_le hd).mpr
        simpa only [Nat.mul_comm] using (mem_Ioc.mp haI).2
    · intro r hr hrz hrm
      exact haR r hr hrz (dvd_mul_of_dvd_right hrm d)

lemma roughCount_eq_sieved_card (Y : ℝ) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hqp : q ≤ p) :
    roughCount Y (p * q) q =
      (LeanLab.Languasco2004.Sieve565.sieved
        (Ioc ⌊Y / ((p:ℝ) * q)⌋₊ ⌊2 * (Y / ((p:ℝ) * q))⌋₊) 1 (q:ℝ)).card := by
  unfold roughCount
  have hrough : ∀ r : ℕ, r.Prime → (r:ℝ) < (q:ℝ) → ¬ r ∣ p * q := by
    intro r hr hrq hrd
    have hrq' : r < q := by exact_mod_cast hrq
    rcases hr.dvd_mul.mp hrd with hrp | hrq
    · have he : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      omega
    · have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      omega
  have hc := sifted_multiples_card_fsm ⌊Y⌋₊ ⌊2 * Y⌋₊ (p * q) (q:ℝ)
    (Nat.mul_pos hp.pos hq.pos) hrough
  have hfloor1 : ⌊Y⌋₊ / (p*q) = ⌊Y / ((p:ℝ) * q)⌋₊ := by
    have h := (Nat.floor_div_natCast (K := ℝ) Y (p*q)).symm
    simpa only [Nat.cast_mul] using h
  have hfloor2 : ⌊2*Y⌋₊ / (p*q) = ⌊2 * (Y / ((p:ℝ) * q))⌋₊ := by
    have h := (Nat.floor_div_natCast (K := ℝ) (2*Y) (p*q)).symm
    have he : (2*Y) / (((p*q : ℕ)) : ℝ) = 2 * (Y / ((p:ℝ) * q)) := by
      rw [Nat.cast_mul]; field_simp
    calc ⌊2*Y⌋₊ / (p*q) = ⌊(2*Y) / (((p*q : ℕ)) : ℝ)⌋₊ := h
      _ = ⌊2 * (Y / ((p:ℝ) * q))⌋₊ := by rw [he]
  have hmem : (Ioc (⌊Y⌋₊ / (p*q)) (⌊2*Y⌋₊ / (p*q))).filter
      (fun m => ∀ r : ℕ, r.Prime → (r:ℝ) < (q:ℝ) → ¬ r ∣ m)
      = LeanLab.Languasco2004.Sieve565.sieved
          (Ioc (⌊Y⌋₊ / (p*q)) (⌊2*Y⌋₊ / (p*q))) 1 (q:ℝ) := by
    ext m
    simp only [LeanLab.Languasco2004.Sieve565.sieved, mem_filter]
    constructor
    · rintro ⟨hm, hR⟩
      exact ⟨hm, fun r hr hrz h1 hrm => hR r hr hrz hrm⟩
    · rintro ⟨hm, hR⟩
      exact ⟨hm, fun r hr hrz hrm => hR r hr hrz hr.not_dvd_one hrm⟩
  rw [hc, hmem, hfloor1, hfloor2]

lemma log_le_rpow_three_tenths (Y : ℝ) (hY : 1 < Y) (hlog : 1000 ≤ Real.log Y) :
    Real.log Y ≤ Y ^ (3 / 10 : ℝ) := by
  have hY0 : 0 < Y := by linarith
  have h1 : Real.log Y ≤ 4 * Y ^ (1 / 4 : ℝ) := by
    have h := Real.log_le_rpow_div (x := Y) hY0.le (by norm_num : (0:ℝ) < 1/4)
    calc Real.log Y ≤ Y ^ (1/4:ℝ) / (1/4:ℝ) := h
      _ = 4 * Y ^ (1/4:ℝ) := by ring
  have h4 : (4:ℝ) ≤ Y ^ (1 / 20 : ℝ) := by
    rw [Real.le_rpow_iff_log_le (by norm_num : (0:ℝ) < 4) hY0]
    have hlog4 : Real.log 4 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
      linarith
    nlinarith [hlog]
  have hmul : 4 * Y ^ (1 / 4 : ℝ) ≤ Y ^ (1 / 4 : ℝ) * Y ^ (1 / 20 : ℝ) := by
    have hYq : 0 ≤ Y ^ (1 / 4 : ℝ) := Real.rpow_nonneg hY0.le _
    calc 4 * Y ^ (1 / 4 : ℝ) = Y ^ (1 / 4 : ℝ) * 4 := by ring
      _ ≤ Y ^ (1 / 4 : ℝ) * Y ^ (1 / 20 : ℝ) := mul_le_mul_of_nonneg_left h4 hYq
  have hsum : Y ^ (1 / 4 : ℝ) * Y ^ (1 / 20 : ℝ) = Y ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_add hY0]
    norm_num
  linarith [h1, hmul, hsum]


lemma region30_s_bounds (Y : ℝ) (hY : 1 < Y) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime)
    (hR0 : Y ^ (34 / 99 : ℝ) < (p : ℝ))
    (hR1 : (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ))
    (hR2 : (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ))
    (hR3 : (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ)) :
    2 ≤ Real.log (Y / ((p:ℝ) * q)) / Real.log (q:ℝ) ∧
      Real.log (Y / ((p:ℝ) * q)) / Real.log (q:ℝ) ≤ 3 := by
  have hY0 : 0 < Y := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hlogq : 0 < Real.log (q:ℝ) := Real.log_pos hq1
  have hpqpos : 0 < (p:ℝ) * q := mul_pos hp0 hq0
  have hlogt_eq : Real.log (Y / ((p:ℝ) * q)) = Real.log Y - Real.log (p:ℝ) - Real.log (q:ℝ) := by
    rw [Real.log_div hY0.ne' hpqpos.ne', Real.log_mul hp0.ne' hq0.ne']
    ring
  set τ : ℝ := Real.log (p:ℝ) / Real.log Y with hτdef
  set υ : ℝ := Real.log (q:ℝ) / Real.log Y with hυdef
  have hτl : 34 / 99 ≤ τ := by
    rw [hτdef, le_div_iff₀ hlogY]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hY0 (34 / 99 : ℝ)) hR0.le
    rwa [Real.log_rpow hY0] at h
  have hτu : τ ≤ 1649 / 4752 := by
    rw [hτdef, div_le_iff₀ hlogY]
    have h := Real.log_le_log hp0 hR1
    rw [Real.log_rpow hY0] at h
    linarith
  have hυl : 85 / 99 - 2 * τ ≤ υ := by
    have hpos1 : 0 < (p:ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) := by positivity
    have h := Real.log_lt_log hpos1 hR2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hp0,
      Real.log_rpow hY0] at h
    have h' : (85 / 99) * Real.log Y - 2 * Real.log (p:ℝ) ≤ Real.log (q:ℝ) := by linarith
    rw [hυdef, hτdef]
    have he : 85 / 99 - 2 * (Real.log (p:ℝ) / Real.log Y) =
        ((85 / 99) * Real.log Y - 2 * Real.log (p:ℝ)) / Real.log Y := by
      field_simp [hlogY.ne']
    rw [he]
    exact div_le_div_of_nonneg_right h' hlogY.le
  have hυu : υ ≤ 85 / 147 - 58 / 49 * τ := by
    have h := Real.log_lt_log hq0 hR3
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hp0,
      Real.log_rpow hY0] at h
    have h' : Real.log (q:ℝ) ≤ (85 / 147) * Real.log Y - (58 / 49) * Real.log (p:ℝ) := by linarith
    rw [hυdef, hτdef]
    have he : 85 / 147 - 58 / 49 * (Real.log (p:ℝ) / Real.log Y) =
        ((85 / 147) * Real.log Y - (58 / 49) * Real.log (p:ℝ)) / Real.log Y := by
      field_simp [hlogY.ne']
    rw [he]
    exact div_le_div_of_nonneg_right h' hlogY.le
  have hreg30 := LeanLab.Languasco2004.Kernel548.region30_argument τ υ hτl hτu hυl hυu
  obtain ⟨_, _, _, hs2raw, hs3raw⟩ := hreg30
  have hs_eq : Real.log (Y / ((p:ℝ) * q)) / Real.log (q:ℝ) = (1 - τ - υ) / υ := by
    rw [hτdef, hυdef, hlogt_eq]
    field_simp [hlogY.ne', hlogq.ne']
  constructor
  · rw [hs_eq]; exact hs2raw
  · rw [hs_eq]; exact hs3raw

lemma buchstab_main_formula_eq (Y p q : ℝ) (hY : 0 < Y) (hp : 0 < p) (hq : 0 < q)
    (hq1 : 1 < q)
    (hs2 : 2 ≤ Real.log (Y / (p * q)) / Real.log q)
    (hs3 : Real.log (Y / (p * q)) / Real.log q ≤ 3) :
    Y / (p * q) * ((1 + Real.log (Real.log (Y / (p * q)) / Real.log q - 1)) /
        Real.log (Y / (p * q)))
      = LeanLab.Languasco2004.ModelCount583.sourceBuchstab
          (Real.log (Y / (p * q)) / Real.log q) * ((Y / (p * q)) / Real.log q) := by
  set s : ℝ := Real.log (Y / (p * q)) / Real.log q with hsdef
  have hpqq : 0 < p * q := mul_pos hp hq
  have hlogq : 0 < Real.log q := Real.log_pos hq1
  have hs0 : 0 < s := by
    have : 2 ≤ s := hs2
    linarith
  have hsw : LeanLab.Languasco2004.ModelCount583.sourceBuchstab s =
      (1 + Real.log (s - 1)) / s := by
    have hsource : LeanLab.Languasco2004.ModelCount583.sourceBuchstab s =
        Buchstab578.buchstab s := by
      unfold LeanLab.Languasco2004.ModelCount583.sourceBuchstab
      rw [if_neg (by linarith : ¬ s < 1)]
    rw [hsource, Buchstab578.buchstab_two_three s hs2 hs3]
  have e1 : Real.log (Y / (p * q)) = s * Real.log q := by
    rw [hsdef, div_mul_cancel₀ _ hlogq.ne']
  have e2 : Real.log (Y / (p * q)) / Real.log q - 1 = s - 1 := by
    rw [e1, mul_div_cancel_right₀ _ hlogq.ne']
  rw [e2, e1, hsw]
  field_simp [hlogq.ne', hs0.ne']

lemma rough30_pair_lower
    (C : ℝ) (hC : 0 < C)
    (hdens : ∀ X : ℝ, C ≤ X → ∀ z : ℕ, X ^ (1/10:ℝ) ≤ (z:ℝ) →
      ∀ a b : ℕ, 1 ≤ a → (b:ℝ) ≤ X →
      |∑ n ∈ Ioc a b, (LeanLab.BHP1997.Task308.roughIndicator n z -
          LeanLab.Languasco2004.ModelCount583.sourceBuchstab (Real.log n / Real.log z) / Real.log z)| ≤
        C * b * Real.log X ^ (-(2:ℝ)))
    (Y : ℝ) (hY : 1 < Y) (hlog1000 : 1000 ≤ Real.log Y) (hCY : C ≤ Y)
    (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hR0 : Y ^ (34 / 99 : ℝ) < (p : ℝ))
    (hR1 : (p : ℝ) ≤ Y ^ (1649 / 4752 : ℝ))
    (hR2 : (p : ℝ) ^ (-2 : ℝ) * Y ^ (85 / 99 : ℝ) < (q : ℝ))
    (hR3 : (q : ℝ) < (p : ℝ) ^ (-58 / 49 : ℝ) * Y ^ (85 / 147 : ℝ)) :
    LeanLab.Languasco2004.ModelCount583.sourceBuchstab
        (Real.log (Y / ((p:ℝ) * q)) / Real.log (q:ℝ)) *
        ((Y / ((p:ℝ) * q)) / Real.log (q:ℝ)) -
      (2 * C + 200 * Real.log 2 + 10) * (Y / ((p:ℝ) * q)) / (Real.log Y)^2
      ≤ (roughCount Y (p * q) q : ℝ) := by
  obtain ⟨hPlo, hPhi, hQlo, hQhi⟩ := region30_bounds Y hY p q hp hq hR0 hR1 hR2 hR3
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := hY.le
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
  have hq1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hlogq : 0 < Real.log (q:ℝ) := Real.log_pos hq1
  have hY15 : Y ^ (1/5:ℝ) ≤ Y ^ (1/3:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hqplt : (q:ℝ) < (p:ℝ) := by linarith [hQhi, hY15, hPlo]
  have hqp : q ≤ p := by exact_mod_cast hqplt.le
  set t : ℝ := Y / ((p:ℝ) * q) with htdef
  have hpqpos : 0 < (p:ℝ) * q := mul_pos hp0 hq0
  have htpos : 0 < t := by rw [htdef]; positivity
  have hlp : Real.log (p:ℝ) ≤ (1/2) * Real.log Y := by
    have h := Real.log_le_log hp0 hPhi
    rwa [Real.log_rpow hY0] at h
  have hlq : Real.log (q:ℝ) ≤ (1/5) * Real.log Y := by
    have h := Real.log_le_log hq0 hQhi
    rwa [Real.log_rpow hY0] at h
  have hlogt_eq : Real.log t = Real.log Y - Real.log (p:ℝ) - Real.log (q:ℝ) := by
    rw [htdef, Real.log_div hY0.ne' hpqpos.ne', Real.log_mul hp0.ne' hq0.ne']
    ring
  have hY310_t : Y ^ (3/10:ℝ) ≤ t := by
    apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hY0 _) htpos).mp
    rw [Real.log_rpow hY0, hlogt_eq]
    linarith
  have htlog : Real.log Y ≤ t :=
    le_trans (log_le_rpow_three_tenths Y hY (by linarith)) hY310_t
  have hY15_310 : Y ^ (1/5:ℝ) ≤ Y ^ (3/10:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hqt : (q:ℝ) ≤ t := hQhi.trans (hY15_310.trans hY310_t)
  set a : ℕ := ⌊t⌋₊ with ha
  set b : ℕ := ⌊2 * t⌋₊ with hb
  have ha1 : 1 ≤ a := by
    rw [ha]
    apply Nat.le_floor
    rw [Nat.cast_one]
    linarith
  have hab : a ≤ b := by
    rw [ha, hb]; exact Nat.floor_mono (by linarith [htpos])
  have hb_le_Y : (b:ℝ) ≤ Y := by
    have hb_le : (b:ℝ) ≤ 2*t := by
      rw [hb]; exact Nat.floor_le (by positivity)
    have hpq4 : (4:ℝ) ≤ (p:ℝ) * q := by
      have hp2 : (2:ℝ) ≤ (p:ℝ) := by exact_mod_cast hp.two_le
      have hq2 : (2:ℝ) ≤ (q:ℝ) := by exact_mod_cast hq.two_le
      nlinarith
    have ht_le : t ≤ Y / 4 := by
      rw [htdef, div_le_div_iff₀ hpqpos (by norm_num : (0:ℝ) < 4)]
      have h := mul_le_mul_of_nonneg_left hpq4 hY0.le
      nlinarith
    linarith
  have hzq : Y ^ (1/10:ℝ) ≤ (q:ℝ) := hQlo.le
  set S : ℝ := ∑ n ∈ Ioc a b,
    LeanLab.Languasco2004.ModelCount583.sourceBuchstab (Real.log n / Real.log (q:ℝ)) / Real.log (q:ℝ) with hSdef
  have hD := hdens Y hCY q hzq a b ha1 hb_le_Y
  rw [Finset.sum_sub_distrib] at hD
  have hsieve : roughCount Y (p*q) q =
      (LeanLab.Languasco2004.Sieve565.sieved (Ioc a b) 1 (q:ℝ)).card := by
    simpa [htdef, ha, hb] using roughCount_eq_sieved_card Y p q hp hq hqp
  have hsumR : (∑ n ∈ Ioc a b, LeanLab.BHP1997.Task308.roughIndicator n q) =
      (roughCount Y (p * q) q : ℝ) := by
    rw [hsieve]
    exact LeanLab.Languasco2004.ModelCount583.rough_indicator_sum_eq_sieved_card (Ioc a b) q
  rw [hsumR] at hD
  have hRD : |(roughCount Y (p * q) q : ℝ) - S| ≤
      C * b * Real.log Y ^ (-(2:ℝ)) := by
    rw [hSdef]
    exact hD
  set s : ℝ := Real.log t / Real.log (q:ℝ) with hsdef
  have hs23 := region30_s_bounds Y hY p q hp hq hR0 hR1 hR2 hR3
  have hs2 : 2 ≤ s := hs23.1
  have hs3 : s ≤ 3 := hs23.2
  have hs1 : 1 ≤ s := by linarith
  have hsw : LeanLab.Languasco2004.ModelCount583.sourceBuchstab s =
      (1 + Real.log (s - 1)) / s := by
    have hsource : LeanLab.Languasco2004.ModelCount583.sourceBuchstab s =
        Buchstab578.buchstab s := by
      unfold LeanLab.Languasco2004.ModelCount583.sourceBuchstab
      rw [if_neg (by linarith : ¬ s < 1)]
    rw [hsource, Buchstab578.buchstab_two_three s hs2 hs3]
  have hterm : ∀ n ∈ Ioc a b,
      |LeanLab.Languasco2004.ModelCount583.sourceBuchstab (Real.log n / Real.log (q:ℝ)) / Real.log (q:ℝ)
        - LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ)| ≤
      (Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ) := by
    intro n hn
    obtain ⟨hna, hnb⟩ := mem_Ioc.mp hn
    have hna_floor : ⌊t⌋₊ < n := by simpa [ha] using hna
    have hnt : t < n := Nat.lt_of_floor_lt hna_floor
    have hnb_floor : n ≤ ⌊2*t⌋₊ := by simpa [hb] using hnb
    have hnb2 : (n:ℝ) ≤ 2*t :=
      (Nat.cast_le.mpr hnb_floor).trans (Nat.floor_le (by positivity))
    have hnpos : 0 < (n:ℝ) := by
      have hn0 : 0 < n := by omega
      exact_mod_cast hn0
    have hlogn_lo : Real.log t ≤ Real.log (n:ℝ) := Real.log_le_log htpos hnt.le
    have hlogn_hi : Real.log (n:ℝ) ≤ Real.log (2*t) := Real.log_le_log hnpos hnb2
    have hlog2t : Real.log (2*t) = Real.log 2 + Real.log t := by
      rw [Real.log_mul (by norm_num) htpos.ne']
    have hu_ge : s ≤ Real.log (n:ℝ) / Real.log (q:ℝ) := by
      rw [hsdef]
      exact div_le_div_of_nonneg_right hlogn_lo hlogq.le
    have hu_le : Real.log (n:ℝ) / Real.log (q:ℝ) ≤ s + Real.log 2 / Real.log (q:ℝ) := by
      have h := div_le_div_of_nonneg_right hlogn_hi hlogq.le
      rw [hlog2t] at h
      have he : (Real.log 2 + Real.log t) / Real.log (q:ℝ) =
          s + Real.log 2 / Real.log (q:ℝ) := by rw [hsdef]; ring
      rwa [he] at h
    have hlip := LeanLab.BHP1997.Decomp514a.two_density_buchstab_lipschitz
      LeanLab.Languasco2004.ModelCount583.sourceBuchstab_isBuchstab LeanLab.Languasco2004.ModelCount583.sourceBuchstab_zeroBelowOne
      hs1 hu_ge
    have hclose : |LeanLab.Languasco2004.ModelCount583.sourceBuchstab (Real.log (n:ℝ) / Real.log (q:ℝ)) - LeanLab.Languasco2004.ModelCount583.sourceBuchstab s| ≤
        Real.log 2 / Real.log (q:ℝ) := by
      rw [abs_sub_comm]
      exact hlip.trans (by linarith [hu_le])
    calc |LeanLab.Languasco2004.ModelCount583.sourceBuchstab (Real.log n / Real.log (q:ℝ)) / Real.log (q:ℝ)
          - LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ)|
        = |LeanLab.Languasco2004.ModelCount583.sourceBuchstab (Real.log (n:ℝ) / Real.log (q:ℝ)) - LeanLab.Languasco2004.ModelCount583.sourceBuchstab s| /
            Real.log (q:ℝ) := by
          rw [← sub_div, abs_div, abs_of_pos hlogq]
      _ ≤ (Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ) :=
          div_le_div_of_nonneg_right hclose hlogq.le
  have hSdiff : |S - ∑ n ∈ Ioc a b, LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ)| ≤
      (∑ n ∈ Ioc a b, (Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) := by
    rw [hSdef, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
  have hsumw : (∑ n ∈ Ioc a b, LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ)) =
      ((b - a : ℕ) : ℝ) * (LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ)) := by
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have hsumerr : (∑ n ∈ Ioc a b, (Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) =
      ((b - a : ℕ) : ℝ) * ((Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) := by
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have hN_le : ((b - a : ℕ) : ℝ) ≤ 2*t := by
    have hb_le : (b:ℝ) ≤ 2*t := by
      rw [hb]; exact Nat.floor_le (by positivity)
    rw [Nat.cast_sub hab]
    have : (0:ℝ) ≤ a := Nat.cast_nonneg a
    linarith
  have hN_close : |((b - a : ℕ) : ℝ) - t| ≤ 1 := by
    have ha_le : (a:ℝ) ≤ t := by rw [ha]; exact Nat.floor_le htpos.le
    have ha_lt : t < (a:ℝ) + 1 := by rw [ha]; exact Nat.lt_floor_add_one t
    have hb_le : (b:ℝ) ≤ 2*t := by rw [hb]; exact Nat.floor_le (by positivity)
    have hb_lt : 2*t < (b:ℝ) + 1 := by rw [hb]; exact Nat.lt_floor_add_one (2*t)
    rw [Nat.cast_sub hab, abs_le]
    constructor <;> linarith
  have hw_bound : |LeanLab.Languasco2004.ModelCount583.sourceBuchstab s| ≤ 1 := by
    have hsource : LeanLab.Languasco2004.ModelCount583.sourceBuchstab s =
        Buchstab578.buchstab s := by
      unfold LeanLab.Languasco2004.ModelCount583.sourceBuchstab
      rw [if_neg (by linarith : ¬ s < 1)]
    rw [hsource]
    have hb := LeanLab.Languasco2004.Bounds578.buchstab_basic_bounds s hs1
    rw [abs_le]
    constructor <;> linarith [hb.1, hb.2]
  have hWN_close : |((b - a : ℕ) : ℝ) * (LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ)) -
      LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * t / Real.log (q:ℝ)| ≤ 1 / Real.log (q:ℝ) := by
    have he : ((b - a : ℕ) : ℝ) * (LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ)) -
        LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * t / Real.log (q:ℝ) =
        LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * (((b - a : ℕ) : ℝ) - t) / Real.log (q:ℝ) := by
      field_simp [hlogq.ne']
    rw [he, abs_div, abs_mul, abs_of_pos hlogq]
    calc |LeanLab.Languasco2004.ModelCount583.sourceBuchstab s| * |((b - a : ℕ) : ℝ) - t| / Real.log (q:ℝ)
        ≤ 1 * 1 / Real.log (q:ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogq.le
          exact mul_le_mul hw_bound hN_close (abs_nonneg _) (by norm_num)
      _ = 1 / Real.log (q:ℝ) := by ring
  have hS_close : |S - LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * t / Real.log (q:ℝ)| ≤
      2*t * Real.log 2 / (Real.log (q:ℝ))^2 + 1 / Real.log (q:ℝ) := by
    have hSdiff' : |S - ((b - a : ℕ) : ℝ) * (LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ))| ≤
        ((b - a : ℕ) : ℝ) * ((Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) := by
      simpa only [hsumw, hsumerr] using hSdiff
    have htri : |S - LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * t / Real.log (q:ℝ)| ≤
        |S - ((b - a : ℕ) : ℝ) * (LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ))| +
        |((b - a : ℕ) : ℝ) * (LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ)) - LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * t / Real.log (q:ℝ)| := by
      calc |S - LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * t / Real.log (q:ℝ)|
          = |(S - ((b - a : ℕ) : ℝ) * (LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ))) +
              (((b - a : ℕ) : ℝ) * (LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ)) - LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * t / Real.log (q:ℝ))| := by
            congr 1; ring
        _ ≤ _ := abs_add_le _ _
    have herr_nn : 0 ≤ (Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ) := by
      have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    calc |S - LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * t / Real.log (q:ℝ)|
        ≤ |S - ((b - a : ℕ) : ℝ) * (LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ))| +
          |((b - a : ℕ) : ℝ) * (LeanLab.Languasco2004.ModelCount583.sourceBuchstab s / Real.log (q:ℝ)) - LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * t / Real.log (q:ℝ)| := htri
      _ ≤ ((b - a : ℕ) : ℝ) * ((Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) +
          1 / Real.log (q:ℝ) := add_le_add hSdiff' hWN_close
      _ ≤ 2*t * ((Real.log 2 / Real.log (q:ℝ)) / Real.log (q:ℝ)) + 1 / Real.log (q:ℝ) := by
          have := mul_le_mul_of_nonneg_right hN_le herr_nn
          linarith
      _ = 2*t * Real.log 2 / (Real.log (q:ℝ))^2 + 1 / Real.log (q:ℝ) := by
          field_simp [hlogq.ne']
  have hlogpow : Real.log Y ^ (-(2:ℝ)) = 1 / (Real.log Y)^2 := by
    rw [Real.rpow_neg hlogY.le, Real.rpow_two]
    ring
  have hRD' : |(roughCount Y (p * q) q : ℝ) - S| ≤
      2*C*t / (Real.log Y)^2 := by
    have hb_le : (b:ℝ) ≤ 2*t := by
      rw [hb]; exact Nat.floor_le (by positivity)
    calc |(roughCount Y (p * q) q : ℝ) - S|
        ≤ C * b * Real.log Y ^ (-(2:ℝ)) := hRD
      _ = C * b / (Real.log Y)^2 := by rw [hlogpow]; ring
      _ ≤ 2*C*t / (Real.log Y)^2 := by
          have hcb : C * b ≤ C * (2*t) := mul_le_mul_of_nonneg_left hb_le hC.le
          have hpos : 0 ≤ 1 / (Real.log Y)^2 := by positivity
          calc C * b / (Real.log Y)^2 = (C * b) * (1 / (Real.log Y)^2) := by ring
            _ ≤ (C * (2*t)) * (1 / (Real.log Y)^2) := mul_le_mul_of_nonneg_right hcb hpos
            _ = 2*C*t / (Real.log Y)^2 := by ring
  have hqlog : (1/10) * Real.log Y ≤ Real.log (q:ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hY0 (1/10:ℝ)) hQlo.le
    rwa [Real.log_rpow hY0] at h
  have hinvlogq : 1 / Real.log (q:ℝ) ≤ 10 / Real.log Y := by
    have h1 : 1 / Real.log (q:ℝ) ≤ 1 / ((1/10) * Real.log Y) :=
      one_div_le_one_div_of_le (by positivity) hqlog
    calc 1 / Real.log (q:ℝ) ≤ 1 / ((1/10) * Real.log Y) := h1
      _ = 10 / Real.log Y := by field_simp
  have hinvsq : 1 / (Real.log (q:ℝ))^2 ≤ 100 / (Real.log Y)^2 := by
    have hsq := mul_le_mul hinvlogq hinvlogq (by positivity) (by positivity)
    calc 1 / (Real.log (q:ℝ))^2 = (1 / Real.log (q:ℝ)) * (1 / Real.log (q:ℝ)) := by ring
      _ ≤ (10 / Real.log Y) * (10 / Real.log Y) := hsq
      _ = 100 / (Real.log Y)^2 := by ring
  have herr_absorb : 2*t * Real.log 2 / (Real.log (q:ℝ))^2 + 1 / Real.log (q:ℝ)
      ≤ (200*Real.log 2 + 10) * t / (Real.log Y)^2 := by
    have hlog2nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h1 : 2*t * Real.log 2 / (Real.log (q:ℝ))^2
        ≤ 200*t * Real.log 2 / (Real.log Y)^2 := by
      have hcoef : 0 ≤ 2*t * Real.log 2 := by positivity
      calc 2*t * Real.log 2 / (Real.log (q:ℝ))^2
          = (2*t * Real.log 2) * (1 / (Real.log (q:ℝ))^2) := by ring
        _ ≤ (2*t * Real.log 2) * (100 / (Real.log Y)^2) :=
            mul_le_mul_of_nonneg_left hinvsq hcoef
        _ = 200*t * Real.log 2 / (Real.log Y)^2 := by ring
    have h2 : 1 / Real.log (q:ℝ) ≤ 10*t / (Real.log Y)^2 := by
      have hlogY2 : 0 < (Real.log Y)^2 := sq_pos_of_pos hlogY
      calc 1 / Real.log (q:ℝ) ≤ 10 / Real.log Y := hinvlogq
        _ = 10 * Real.log Y / (Real.log Y)^2 := by field_simp [hlogY.ne']
        _ ≤ 10 * t / (Real.log Y)^2 := by
            apply div_le_div_of_nonneg_right _ hlogY2.le
            linarith [htlog]
    have hsum := add_le_add h1 h2
    have heq : 200*t * Real.log 2 / (Real.log Y)^2 + 10*t / (Real.log Y)^2 =
        (200*Real.log 2 + 10) * t / (Real.log Y)^2 := by ring
    linarith [hsum, heq]
  have hS_low : LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * t / Real.log (q:ℝ) -
      (2*t * Real.log 2 / (Real.log (q:ℝ))^2 + 1 / Real.log (q:ℝ)) ≤ S := by
    have := (abs_le.mp hS_close).1
    linarith
  have hR_low : S - 2*C*t / (Real.log Y)^2 ≤ (roughCount Y (p * q) q : ℝ) := by
    have := (abs_le.mp hRD').1
    linarith
  have hgoal_eq : (2*C + 200*Real.log 2 + 10) * t / (Real.log Y)^2 =
      2*C*t / (Real.log Y)^2 + (200*Real.log 2 + 10) * t / (Real.log Y)^2 := by ring
  have hgoal_norm : LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * (t / Real.log (q:ℝ)) = LeanLab.Languasco2004.ModelCount583.sourceBuchstab s * t / Real.log (q:ℝ) := by ring
  linarith [hS_low, hR_low, herr_absorb, hgoal_eq, hgoal_norm]

-- generic copied helpers
-- BEGIN copied generic helpers
lemma priv_inv_sqrt_tele30 (m : ℕ) (hm : 2 ≤ m) :
    1 / (Real.sqrt m * ((m : ℝ) - 1)) ≤ 3 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  set a := Real.sqrt ((m : ℝ) - 1) with ha
  set b := Real.sqrt (m : ℝ) with hb
  have ha2 : a ^ 2 = (m : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hb2 : b ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  -- b ≤ 2a since b² = a² + 1 ≤ 4a²
  have hb2a : b ≤ 2 * a := by nlinarith
  rw [← ha2]
  rw [div_le_iff₀ (by positivity)]
  have key : 1 / a - 1 / b = 1 / (a * b * (a + b)) := by
    field_simp
    nlinarith
  rw [key]
  rw [show 3 * (1 / (a * b * (a + b))) * (b * a ^ 2) = 3 * a / (a + b) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma priv_log_term_le30 (m : ℕ) (hm : 2 ≤ m) :
    Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      6 * (1 / Real.sqrt ((m : ℝ) - 1) - 1 / Real.sqrt m) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : Real.log m ≤ 2 * Real.sqrt m := by
    have := Real.log_le_rpow_div (x := (m : ℝ)) (by linarith) (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at this
    linarith
  have hs0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hss : Real.sqrt (m : ℝ) * Real.sqrt m = m := Real.mul_self_sqrt (by linarith)
  have h1 : Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 2 * (1 / (Real.sqrt m * ((m : ℝ) - 1))) := by
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    rw [div_le_iff₀ (by nlinarith)]
    have e : 2 * (1 / (Real.sqrt m * ((m : ℝ) - 1))) * ((m : ℝ) * ((m : ℝ) - 1)) =
        2 * Real.sqrt m := by
      field_simp
      linarith [hss]
    rw [e]
    exact hlog
  have h2 := priv_inv_sqrt_tele30 m hm
  linarith

lemma priv_tele_Ioc30 (g : ℕ → ℝ) : ∀ n : ℕ, 1 ≤ n →
    ∑ m ∈ Ioc 1 n, (g (m - 1) - g m) = g 1 - g n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Ioc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma priv_sum_log_div_pred_le30 (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 6 := by
  rcases Nat.lt_or_ge n 1 with h | h
  · have : n = 0 := by omega
    subst this
    rw [show Nat.primesLE 0 = ∅ by decide]
    simp
  have hsub : Nat.primesLE n ⊆ Ioc 1 n := by
    intro p hp
    rw [Nat.primesLE_eq_filter_Icc_zero, mem_filter, mem_Icc] at hp
    rw [mem_Ioc]; exact ⟨hp.2.one_lt, hp.1.2⟩
  have hnn : ∀ m ∈ Ioc 1 n, 0 ≤ Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    rw [mem_Ioc] at hm
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm.1
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  calc ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ m ∈ Ioc 1 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnn m hm)
    _ ≤ ∑ m ∈ Ioc 1 n, 6 * ((fun k : ℕ => 1 / Real.sqrt (k : ℝ)) (m - 1) -
          (fun k : ℕ => 1 / Real.sqrt (k : ℝ)) m) := by
        apply sum_le_sum
        intro m hm
        rw [mem_Ioc] at hm
        have := priv_log_term_le30 m (by omega)
        simp only
        rw [Nat.cast_sub (by omega : 1 ≤ m)]
        simpa using this
    _ = 6 * (1 - 1 / Real.sqrt n) := by
        rw [← mul_sum, priv_tele_Ioc30 (fun k : ℕ => 1 / Real.sqrt (k : ℝ)) n h]
        simp
    _ ≤ 6 := by
        have : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
        linarith

lemma priv_log_factorial_ge30 (n : ℕ) : (n : ℝ) * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h1 := Real.pow_div_factorial_le_exp (n : ℝ) hn.le n
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_div (by positivity) hf.ne', Real.log_pow, Real.log_exp] at h2
  linarith

theorem priv_C_ge30 (n : ℕ) : Real.log n - 7 ≤ LeanLab.PNTSieve.Mertens.C n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [LeanLab.PNTSieve.Mertens.C]
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  rw [LeanLab.PNTSieve.Mertens.C_eq]
  have hleg := LeanLab.AlmostPrimes.RSLogSum.log_factorial_eq n
  have hup : ∀ p ∈ Nat.primesLE n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p ≤
      (n : ℝ) * (Real.log p / p) + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    rw [Nat.primesLE_eq_filter_Icc_zero, mem_filter] at hp
    have hpp := hp.2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hv := Nat.factorization_factorial_le_div_pred hpp n
    have hv' : ((n.factorial.factorization p : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
      have h1 : ((n.factorial.factorization p : ℕ) : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by
        exact_mod_cast hv
      refine h1.trans ?_
      have := Nat.cast_div_le (α := ℝ) (m := n) (n := p - 1)
      rwa [Nat.cast_sub hpp.one_le, Nat.cast_one] at this
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    calc ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p ≤ (n : ℝ) / ((p : ℝ) - 1) * Real.log p :=
          mul_le_mul_of_nonneg_right hv' hl
      _ = (n : ℝ) * (Real.log p / p) + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          field_simp
          ring
  have hsum := sum_le_sum hup
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hleg] at hsum
  have h6 := priv_sum_log_div_pred_le30 n
  have hlf := priv_log_factorial_ge30 n
  have : (n : ℝ) * (Real.log n - 7) ≤ (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hn

theorem priv_abel_block30 (y v : ℕ) (hy : 2 ≤ y) (hyv : y ≤ v) :
    LeanLab.PNTSieve.Mertens.E v - LeanLab.PNTSieve.Mertens.E y = LeanLab.PNTSieve.Mertens.C v / log v - LeanLab.PNTSieve.Mertens.C y / log y +
      ∑ n ∈ Ico y v, LeanLab.PNTSieve.Mertens.C n * (1 / log n - 1 / log ((n : ℝ) + 1)) := by
  induction v, hyv using Nat.le_induction with
  | base => simp
  | succ v hyv ih =>
    have hE : LeanLab.PNTSieve.Mertens.E (v + 1) = LeanLab.PNTSieve.Mertens.E v + LeanLab.PNTSieve.Mertens.c (v + 1) / log ((v : ℝ) + 1) := by
      unfold LeanLab.PNTSieve.Mertens.E
      rw [sum_Icc_succ_top (by omega)]
      push_cast
      ring
    have hC : LeanLab.PNTSieve.Mertens.C (v + 1) = LeanLab.PNTSieve.Mertens.C v + LeanLab.PNTSieve.Mertens.c (v + 1) := by
      unfold LeanLab.PNTSieve.Mertens.C
      rw [sum_Icc_succ_top (by omega)]
    rw [hE, hC, sum_Ico_succ_top hyv]
    push_cast
    linear_combination ih

theorem priv_log_kernel_bounds30 {l L U : ℝ} (hl : 0 < l) (hlL : l ≤ L) (hLU : L ≤ U)
    (hU : U ≤ L + log 2) :
    l / (l + log 2) * (log U - log L) ≤ L * (1 / L - 1 / U) ∧
      L * (1 / L - 1 / U) ≤ log U - log L := by
  have hL : 0 < L := hl.trans_le hlL
  have hU0 : 0 < U := hL.trans_le hLU
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hc : l / (l + log 2) ≤ L / U := by
    rw [div_le_div_iff₀ (by positivity) hU0]
    nlinarith
  have hc0 : 0 ≤ l / (l + log 2) := by positivity
  have hδ : 0 ≤ U / L - 1 := by rw [sub_nonneg, le_div_iff₀ hL]; linarith
  have hlog : log U - log L = log (U / L) := (Real.log_div hU0.ne' hL.ne').symm
  have he : L * (1 / L - 1 / U) = 1 - L / U := by field_simp
  constructor
  · rw [hlog]
    calc l / (l + log 2) * log (U / L) ≤ l / (l + log 2) * (U / L - 1) :=
          mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hU0 hL)) hc0
      _ ≤ (L / U) * (U / L - 1) := mul_le_mul_of_nonneg_right hc hδ
      _ = L * (1 / L - 1 / U) := by field_simp
  · rw [he, hlog]
    simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos hU0 hL)

theorem priv_reciprocal_block_bounds30 (y v : ℕ) (hy : 2 ≤ y) (hyv : y ≤ v) :
    (log y / (log y + log 2)) * (log (log v) - log (log y)) - 14 / log y ≤ LeanLab.PNTSieve.Mertens.E v - LeanLab.PNTSieve.Mertens.E y ∧
      LeanLab.PNTSieve.Mertens.E v - LeanLab.PNTSieve.Mertens.E y ≤ (log (log v) - log (log y)) + 14 / log y := by
  have hyR : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hvR : (y : ℝ) ≤ v := by exact_mod_cast hyv
  have hly : 0 < log y := Real.log_pos (by linarith)
  have hlv : 0 < log v := Real.log_pos (by linarith)
  have hbL : -(7 / log v) - 7 / log y ≤ LeanLab.PNTSieve.Mertens.C v / log v - LeanLab.PNTSieve.Mertens.C y / log y := by
    have h1 := (div_le_div_of_nonneg_right (priv_C_ge30 v) hlv.le)
    have h2 := (div_le_div_of_nonneg_right (LeanLab.PNTSieve.Mertens.C_le y (by omega)) hly.le)
    rw [sub_div, div_self hlv.ne'] at h1
    rw [add_div, div_self hly.ne'] at h2
    linarith
  have hbU : LeanLab.PNTSieve.Mertens.C v / log v - LeanLab.PNTSieve.Mertens.C y / log y ≤ 7 / log v + 7 / log y := by
    have h1 := (div_le_div_of_nonneg_right (LeanLab.PNTSieve.Mertens.C_le v (by omega)) hlv.le)
    have h2 := (div_le_div_of_nonneg_right (priv_C_ge30 y) hly.le)
    rw [add_div, div_self hlv.ne'] at h1
    rw [sub_div, div_self hly.ne'] at h2
    linarith
  have hterms : ∀ n ∈ Ico y v,
      (log y / (log y + log 2)) * (log (log ((n : ℝ) + 1)) - log (log n)) -
        7 * (1 / log n - 1 / log ((n : ℝ) + 1)) ≤
          LeanLab.PNTSieve.Mertens.C n * (1 / log n - 1 / log ((n : ℝ) + 1)) ∧
      LeanLab.PNTSieve.Mertens.C n * (1 / log n - 1 / log ((n : ℝ) + 1)) ≤
        (log (log ((n : ℝ) + 1)) - log (log n)) +
          7 * (1 / log n - 1 / log ((n : ℝ) + 1)) := by
    intro n hn
    have hn' := mem_Ico.mp hn
    have hn2 : 2 ≤ n := hy.trans hn'.1
    have hnR : (y : ℝ) ≤ n := by exact_mod_cast hn'.1
    have hln : log y ≤ log n := Real.log_le_log (by linarith) hnR
    have hln1 : log n ≤ log ((n : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    have hupper : log ((n : ℝ) + 1) ≤ log n + log 2 := by
      rw [← Real.log_mul (by linarith : (n : ℝ) ≠ 0) (by norm_num)]
      apply Real.log_le_log (by linarith)
      linarith
    have hk := priv_log_kernel_bounds30 hly hln hln1 hupper
    have hd := LeanLab.PNTSieve.Mertens.diff_nonneg hn2
    have hL := mul_le_mul_of_nonneg_right (priv_C_ge30 n) hd
    have hU := mul_le_mul_of_nonneg_right (LeanLab.PNTSieve.Mertens.C_le n (by omega)) hd
    constructor <;> nlinarith [hk.1, hk.2]
  have hsL := sum_le_sum (fun n hn => (hterms n hn).1)
  have hsU := sum_le_sum (fun n hn => (hterms n hn).2)
  have htel1 : (∑ n ∈ Ico y v, (log (log ((n : ℝ) + 1)) - log (log n))) =
      log (log v) - log (log y) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (sum_Ico_sub (fun n : ℕ => log (log n)) hyv)
  have htel2 : (∑ n ∈ Ico y v, (1 / log n - 1 / log ((n : ℝ) + 1))) =
      1 / log y - 1 / log v := by
    have h := sum_Ico_sub (fun n : ℕ => -(1 / log n)) hyv
    push_cast at h
    simpa only [sub_eq_add_neg, neg_neg, add_comm] using h
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, htel1, htel2] at hsL
  rw [sum_add_distrib, ← mul_sum, htel1, htel2] at hsU
  rw [priv_abel_block30 y v hy hyv]
  simp only [div_eq_mul_inv] at hbL hbU hsL hsU ⊢
  constructor <;> linarith

theorem priv_E_block_eq30 (y v : ℕ) (hyv : y ≤ v) :
    LeanLab.PNTSieve.Mertens.E v - LeanLab.PNTSieve.Mertens.E y = ∑ p ∈ (Ioc y v).filter Nat.Prime, (1 : ℝ) / p := by
  have hsplit := sum_Ioc_consecutive (fun m : ℕ => LeanLab.PNTSieve.Mertens.c m / log m) (Nat.zero_le y) hyv
  have hinterval (N : ℕ) : Ioc 0 N = Icc 1 N := by
    ext m
    simp only [mem_Ioc, mem_Icc]
    omega
  simp only [hinterval] at hsplit
  change LeanLab.PNTSieve.Mertens.E y + _ = LeanLab.PNTSieve.Mertens.E v at hsplit
  have hE : LeanLab.PNTSieve.Mertens.E v - LeanLab.PNTSieve.Mertens.E y = ∑ m ∈ Ioc y v, LeanLab.PNTSieve.Mertens.c m / log m := by linarith
  rw [hE, sum_filter]
  apply sum_congr rfl
  intro n hn
  unfold LeanLab.PNTSieve.Mertens.c
  split_ifs with hp
  · have hl : 0 < log n := Real.log_pos (by exact_mod_cast hp.one_lt)
    field_simp
  · simp

lemma log_log_sub_integral {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Real.log (Real.log b) - Real.log (Real.log a) =
      ∫ x in a..b, 1 / (x * Real.log x) := by
  have ha0 : 0 < a := by linarith
  have hcont : ContinuousOn (fun x : ℝ => 1 / (x * Real.log x)) (Set.Icc a b) := by
    apply ContinuousOn.div continuousOn_const
    · apply ContinuousOn.mul continuousOn_id
      apply ContinuousOn.log continuousOn_id
      intro x hx
      simpa using (ne_of_gt (show 0 < x by linarith [hx.1, ha]))
    · intro x hx
      apply mul_ne_zero
      · linarith [hx.1]
      · exact (Real.log_pos (by linarith [hx.1])).ne'
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y : ℝ => Real.log (Real.log y))
      (1 / (x * Real.log x)) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx2 : 2 ≤ x := ha.trans hx.1
    have hx0 : x ≠ 0 := by linarith
    have hx1 : x ≠ 1 := by linarith
    have hxm1 : x ≠ -1 := by linarith
    have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have h := Real.hasDerivAt_log_log hx0 hx1 hxm1
    convert h using 1
    field_simp [hx0, hl]
  have hint : IntervalIntegrable (fun x : ℝ => 1 / (x * Real.log x)) MeasureTheory.volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

lemma sum_Ioc_mul_eq_by_parts (a : ℕ → ℝ) (f : ℕ → ℝ) (L V : ℕ) (hLV : L ≤ V) :
    ∑ n ∈ Ioc L V, a n * f n =
      (∑ n ∈ Ioc L V, a n) * f V -
        ∑ k ∈ Ico L V, (∑ n ∈ Ioc L k, a n) * (f (k+1) - f k) := by
  induction V, hLV using Nat.le_induction with
  | base => simp
  | succ V hLV ih =>
    have h1 : Ioc L (V+1) = insert (V+1) (Ioc L V) := by
      ext n
      simp only [mem_Ioc, mem_insert]
      omega
    have h2 : Ico L (V+1) = insert V (Ico L V) := by
      ext n
      simp only [mem_Ico, mem_insert]
      omega
    have hnot1 : V+1 ∉ Ioc L V := by simp
    have hnot2 : V ∉ Ico L V := by simp
    rw [h1, Finset.sum_insert hnot1, h2, Finset.sum_insert hnot2, ih]
    rw [Finset.sum_insert hnot1]
    ring

lemma prime_recip_prefix_error (L k : ℕ) (hL : 2 ≤ L) (hLk : L ≤ k)
    (hR1 : Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ)) ≤ 1) :
    |(∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ)) -
      (Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ)))| ≤
      15 / Real.log (L:ℝ) := by
  have hL2R : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hlogL : 0 < Real.log (L:ℝ) := Real.log_pos (by linarith)
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden : 0 < Real.log (L:ℝ) + Real.log 2 := by linarith
  have hR0 : 0 ≤ Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ)) := by
    have hle : Real.log (L:ℝ) ≤ Real.log (k:ℝ) :=
      Real.log_le_log (by linarith) (by exact_mod_cast hLk)
    have := Real.log_le_log hlogL hle
    linarith
  have hb := priv_reciprocal_block_bounds30 L k hL hLk
  rw [priv_E_block_eq30 L k hLk] at hb
  obtain ⟨hbL, hbU⟩ := hb
  have hcoef : Real.log (L:ℝ) / (Real.log (L:ℝ) + Real.log 2) =
      1 - Real.log 2 / (Real.log (L:ℝ) + Real.log 2) := by
    field_simp [hden.ne']
    ring
  set invL : ℝ := 1 / Real.log (L:ℝ) with hinvL
  have hinvLpos : 0 < invL := by rw [hinvL]; positivity
  set R : ℝ := Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ)) with hRdef
  have hcoef_le : Real.log 2 / (Real.log (L:ℝ) + Real.log 2) ≤ invL := by
    rw [hinvL, div_le_div_iff₀ hden hlogL]
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hlog2 hlogL.le, hlog2pos, hlogL]
  have hδR : Real.log 2 / (Real.log (L:ℝ) + Real.log 2) * R ≤ invL := by
    have := mul_le_mul hcoef_le hR1 hR0 hinvLpos.le
    simpa using this
  have hLbound' : (1 - Real.log 2 / (Real.log (L:ℝ) + Real.log 2)) * R -
      14 * invL ≤ ∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ) := by
    have h := hbL
    rw [show (14:ℝ) / Real.log (L:ℝ) = 14 * invL by rw [hinvL]; ring] at h
    rwa [show Real.log (L:ℝ) / (Real.log (L:ℝ) + Real.log 2) =
      1 - Real.log 2 / (Real.log (L:ℝ) + Real.log 2) by exact hcoef] at h
  have hUbound' : ∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ) ≤
      R + 14 * invL := by
    have h := hbU
    rwa [show (14:ℝ) / Real.log (L:ℝ) = 14 * invL by rw [hinvL]; ring] at h
  have hrearr : (1 - Real.log 2 / (Real.log (L:ℝ) + Real.log 2)) * R - 14 * invL =
      R - Real.log 2 / (Real.log (L:ℝ) + Real.log 2) * R - 14 * invL := by ring
  have h15 : (15:ℝ) / Real.log (L:ℝ) = 15 * invL := by rw [hinvL]; ring
  have hsum_low : R - 15 * invL ≤
      ∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ) := by
    linarith [hLbound', hrearr, hδR]
  have hsum_up : ∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ) ≤
      R + 15 * invL := by
    linarith [hUbound', hinvLpos]
  rw [h15, abs_le]
  constructor <;> linarith [hsum_low, hsum_up]

lemma sum_Ioc_sub_succ (q : ℕ → ℝ) (L V : ℕ) (hLV : L ≤ V) :
    ∑ n ∈ Ioc L V, (q n - q (n-1)) = q V - q L := by
  induction V, hLV using Nat.le_induction with
  | base => simp
  | succ V hLV ih =>
    rw [Finset.sum_Ioc_succ_top hLV, ih]
    simp only [Nat.add_sub_cancel]
    ring

lemma sum_Ioc_eq_sum_Ico_succ (f : ℕ → ℝ) (L V : ℕ) (hLV : L ≤ V) :
    ∑ j ∈ Ioc L V, f j = ∑ k ∈ Ico L V, f (k+1) := by
  induction V, hLV using Nat.le_induction with
  | base => simp
  | succ V hLV ih =>
    rw [Finset.sum_Ioc_succ_top hLV, Finset.sum_Ico_succ_top hLV, ih]

lemma integral_Ico_sum (f : ℝ → ℝ) (L V : ℕ) (hLV : L ≤ V)
    (hf : ContinuousOn f (Set.Icc (L:ℝ) (V:ℝ))) :
    (∫ x in (L:ℝ)..(V:ℝ), f x) =
      ∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ), f x := by
  have hint : ∀ k ∈ Ico L V, IntervalIntegrable f MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) := by
    intro k hk
    obtain ⟨hkL, hkV⟩ := Finset.mem_Ico.mp hk
    have hkc : (L:ℝ) ≤ (k:ℝ) := by exact_mod_cast hkL
    have hk1nat : k + 1 ≤ V := by omega
    have hk1 : ((k+1:ℕ):ℝ) ≤ (V:ℝ) := by exact_mod_cast hk1nat
    have hle : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith
    exact (hf.mono (Set.Icc_subset_Icc hkc hk1)).intervalIntegrable_of_Icc hle
  have hint' : ∀ k ∈ Set.Ico L V,
      IntervalIntegrable f MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) := by
    intro k hk
    exact hint k (Finset.mem_Ico.mpr ⟨hk.1, hk.2⟩)
  have h := intervalIntegral.sum_integral_adjacent_intervals_Ico
    (a := fun k : ℕ => (k:ℝ)) (f := f) (μ := MeasureTheory.volume) (m := L) (n := V) hLV hint' 
  simpa using h.symm

lemma Q_by_parts (G : ℝ → ℝ) (L V : ℕ) (hL : 2 ≤ L) (hLV : L ≤ V) :
    (Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ))) * G (V:ℝ) -
      ∑ k ∈ Ico L V, (Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ))) *
        (G ((k+1:ℕ):ℝ) - G (k:ℝ))
    = ∑ k ∈ Ioc L V, G (k:ℝ) *
        ∫ x in (((k:ℕ):ℝ) - 1)..(k:ℝ), 1 / (x * Real.log x) := by
  let q : ℕ → ℝ := fun n => Real.log (Real.log (n:ℝ)) - Real.log (Real.log (L:ℝ))
  have hqL : q L = 0 := by dsimp [q]; ring
  have htel : ∀ k, L ≤ k → ∑ n ∈ Ioc L k, (q n - q (n-1)) = q k := by
    intro k hk
    rw [sum_Ioc_sub_succ q L k hk, hqL]
    ring
  have hsp := sum_Ioc_mul_eq_by_parts (fun n => q n - q (n-1)) (fun n => G (n:ℝ)) L V hLV
  have hsp2 : ∑ n ∈ Ioc L V, (q n - q (n-1)) * G (n:ℝ) =
      q V * G (V:ℝ) -
        ∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ)) := by
    rw [hsp, htel V hLV]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [htel k (Finset.mem_Ico.mp hk).1]
  have hqdiff : ∀ n ∈ Ioc L V, q n - q (n-1) =
      ∫ x in (((n:ℕ):ℝ) - 1)..(n:ℝ), 1 / (x * Real.log x) := by
    intro n hn
    obtain ⟨hLn, hVn⟩ := mem_Ioc.mp hn
    have hn3 : 3 ≤ n := by omega
    have hsub : ((n-1:ℕ):ℝ) = (n:ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]
      norm_num
    have h2le : (2:ℝ) ≤ ((n-1:ℕ):ℝ) := by
      rw [hsub]
      have : (3:ℝ) ≤ n := by exact_mod_cast hn3
      linarith
    have hle : ((n-1:ℕ):ℝ) ≤ (n:ℝ) := by
      rw [hsub]; linarith
    have h := log_log_sub_integral (a := ((n-1:ℕ):ℝ)) (b := (n:ℝ)) h2le hle
    have hqeq : q n - q (n-1) =
        Real.log (Real.log (n:ℝ)) - Real.log (Real.log ((n-1:ℕ):ℝ)) := by
      dsimp [q]; ring
    rw [hqeq]
    simpa only [hsub] using h
  have hleft : ∑ n ∈ Ioc L V, (q n - q (n-1)) * G (n:ℝ) =
      ∑ k ∈ Ioc L V, G (k:ℝ) *
        ∫ x in (((k:ℕ):ℝ) - 1)..(k:ℝ), 1 / (x * Real.log x) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [hqdiff n hn]
    ring
  rw [← hsp2, hleft]

lemma continuousOn_inv_mul_log {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun x : ℝ => 1 / (x * Real.log x)) (Set.Icc a b) := by
  apply ContinuousOn.div continuousOn_const
  · apply ContinuousOn.mul continuousOn_id
    apply ContinuousOn.log continuousOn_id
    intro x hx
    simpa using (ne_of_gt (show 0 < x by linarith [hx.1, ha]))
  · intro x hx
    have hx2 : 2 ≤ x := le_trans ha hx.1
    exact mul_ne_zero (by linarith) (Real.log_pos (by linarith)).ne'

lemma continuousOn_of_lipschitz_icc (G : ℝ → ℝ) (L V : ℕ) (M1 : ℝ) (hM1 : 0 ≤ M1)
    (hGlip : ∀ x ∈ Set.Icc (L:ℝ) (V:ℝ), ∀ y ∈ Set.Icc (L:ℝ) (V:ℝ),
      |G x - G y| ≤ M1 * |x - y|) :
    ContinuousOn G (Set.Icc (L:ℝ) (V:ℝ)) := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  refine ⟨ε / (M1 + 1), by positivity, fun a ha hab => ?_⟩
  have h1 : |G a - G b| ≤ M1 * |a - b| := hGlip a ha b hb
  have h2 : |a - b| < ε / (M1 + 1) := by
    have := hab
    rw [Real.dist_eq] at this
    exact this
  have hcoef : M1 / (M1 + 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h2m : M1 * |a - b| ≤ M1 * (ε / (M1 + 1)) :=
    mul_le_mul_of_nonneg_left h2.le hM1
  have h2e : M1 * (ε / (M1 + 1)) ≤ ε := by
    have heq : M1 * (ε / (M1 + 1)) = (M1 / (M1 + 1)) * ε := by ring
    rw [heq]
    calc (M1 / (M1 + 1)) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hcoef hε.le
      _ = ε := by ring
  have hcoef_lt : M1 / (M1 + 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h2e_lt : M1 * (ε / (M1 + 1)) < ε := by
    have heq : M1 * (ε / (M1 + 1)) = (M1 / (M1 + 1)) * ε := by ring
    rw [heq]
    calc (M1 / (M1 + 1)) * ε < 1 * ε :=
          mul_lt_mul_of_pos_right hcoef_lt hε
      _ = ε := by ring
  have h3 : M1 * |a - b| < ε := lt_of_le_of_lt h2m h2e_lt
  rw [Real.dist_eq]
  linarith

lemma Q_sum_close_integral (G : ℝ → ℝ) (L V : ℕ) (hL : 2 ≤ L) (hLV : L ≤ V)
    (M1 : ℝ) (hM1 : 0 ≤ M1)
    (hGlip : ∀ x ∈ Set.Icc (L:ℝ) (V:ℝ), ∀ y ∈ Set.Icc (L:ℝ) (V:ℝ),
      |G x - G y| ≤ M1 * |x - y|)
    (hR1 : Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ)) ≤ 1) :
    |(Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ))) * G (V:ℝ) -
      ∑ k ∈ Ico L V, (Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ))) *
        (G ((k+1:ℕ):ℝ) - G (k:ℝ))
      - ∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x)| ≤ M1 := by
  rcases eq_or_lt_of_le hLV with hEq | hlt
  · subst V
    have hz : (Real.log (Real.log (L:ℝ)) - Real.log (Real.log (L:ℝ))) * G (L:ℝ) = 0 := by ring
    rw [hz]
    simp only [Finset.Ico_self, Finset.sum_empty, sub_zero,
      intervalIntegral.integral_same, abs_zero]
    exact hM1
  · have hLVle : L ≤ V := hlt.le
    have hL2R : (2:ℝ) ≤ L := by exact_mod_cast hL
    have hV2R : (2:ℝ) ≤ V := le_trans hL2R (by exact_mod_cast hLVle)
    have hLVreal : (L:ℝ) ≤ (V:ℝ) := by exact_mod_cast hLVle
    have hGcont : ContinuousOn G (Set.Icc (L:ℝ) (V:ℝ)) :=
      continuousOn_of_lipschitz_icc G L V M1 hM1 hGlip
    have hf0cont : ContinuousOn (fun x : ℝ => 1 / (x * Real.log x)) (Set.Icc (L:ℝ) (V:ℝ)) :=
      continuousOn_inv_mul_log hL2R hLVreal
    have hfcont : ContinuousOn (fun x : ℝ => G x / (x * Real.log x)) (Set.Icc (L:ℝ) (V:ℝ)) := by
      have hmul : ContinuousOn (fun x : ℝ => G x * (1 / (x * Real.log x)))
          (Set.Icc (L:ℝ) (V:ℝ)) := hGcont.mul hf0cont
      convert hmul using 1
      ext x
      ring
    have hQ := Q_by_parts G L V hL hLVle
    have hreidx : ∑ k ∈ Ioc L V, G (k:ℝ) *
        ∫ x in (((k:ℕ):ℝ) - 1)..(k:ℝ), 1 / (x * Real.log x)
        = ∑ k ∈ Ico L V, G ((k+1:ℕ):ℝ) *
          ∫ x in (k:ℝ)..((k+1:ℕ):ℝ), 1 / (x * Real.log x) := by
      rw [sum_Ioc_eq_sum_Ico_succ (fun j : ℕ => G (j:ℝ) *
        ∫ x in (((j:ℕ):ℝ) - 1)..(j:ℝ), 1 / (x * Real.log x)) L V hLVle]
      apply Finset.sum_congr rfl
      intro k hk
      have hk_eq : ((((k+1:ℕ):ℝ)) - 1) = (k:ℝ) := by push_cast; ring
      rw [hk_eq]
    have hsplit := integral_Ico_sum (fun x : ℝ => G x / (x * Real.log x)) L V hLVle hfcont
    have hAeq : (Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ))) * G (V:ℝ) -
        ∑ k ∈ Ico L V, (Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ))) *
          (G ((k+1:ℕ):ℝ) - G (k:ℝ))
        = ∑ k ∈ Ico L V, G ((k+1:ℕ):ℝ) *
          ∫ x in (k:ℝ)..((k+1:ℕ):ℝ), 1 / (x * Real.log x) := by
      rw [hQ, hreidx]
    have hdiff : (Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ))) * G (V:ℝ) -
        ∑ k ∈ Ico L V, (Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ))) *
          (G ((k+1:ℕ):ℝ) - G (k:ℝ))
        - ∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x)
        = ∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
            (G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x) := by
      rw [hAeq, hsplit, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      obtain ⟨hkL, hkV⟩ := Finset.mem_Ico.mp hk
      have hkc : (L:ℝ) ≤ (k:ℝ) := by exact_mod_cast hkL
      have hk1nat : k + 1 ≤ V := by omega
      have hk1 : ((k+1:ℕ):ℝ) ≤ (V:ℝ) := by exact_mod_cast hk1nat
      have hle : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith
      have hsub : Set.Icc (k:ℝ) ((k+1:ℕ):ℝ) ⊆ Set.Icc (L:ℝ) (V:ℝ) :=
        Set.Icc_subset_Icc hkc hk1
      have hcont_g : ContinuousOn (fun x : ℝ => G x / (x * Real.log x))
          (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) := hfcont.mono hsub
      have hcont_c : ContinuousOn (fun x : ℝ => G ((k+1:ℕ):ℝ) * (1 / (x * Real.log x)))
          (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) :=
        continuousOn_const.mul (hf0cont.mono hsub)
      have hIg : IntervalIntegrable (fun x : ℝ => G x / (x * Real.log x))
          MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) :=
        hcont_g.intervalIntegrable_of_Icc hle
      have hIc : IntervalIntegrable (fun x : ℝ => G ((k+1:ℕ):ℝ) * (1 / (x * Real.log x)))
          MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) :=
        hcont_c.intervalIntegrable_of_Icc hle
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hIc hIg]
      apply intervalIntegral.integral_congr
      intro x hx
      ring
    rw [hdiff]
    calc |∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
          (G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x)|
        ≤ ∑ k ∈ Ico L V, |∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
          (G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
          1 / (x * Real.log x) * M1 := by
          apply Finset.sum_le_sum
          intro k hk
          obtain ⟨hkL, hkV⟩ := Finset.mem_Ico.mp hk
          have hkc : (L:ℝ) ≤ (k:ℝ) := by exact_mod_cast hkL
          have hk1nat : k + 1 ≤ V := by omega
          have hk1 : ((k+1:ℕ):ℝ) ≤ (V:ℝ) := by exact_mod_cast hk1nat
          have hle : (k:ℝ) ≤ ((k+1:ℕ):ℝ) := by push_cast; linarith
          have hsub : Set.Icc (k:ℝ) ((k+1:ℕ):ℝ) ⊆ Set.Icc (L:ℝ) (V:ℝ) :=
            Set.Icc_subset_Icc hkc hk1
          have hf0sub : ContinuousOn (fun x : ℝ => 1 / (x * Real.log x))
              (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) := hf0cont.mono hsub
          have hf0int : IntervalIntegrable (fun x : ℝ => 1 / (x * Real.log x))
              MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) :=
            hf0sub.intervalIntegrable_of_Icc hle
          have hcont_abs : ContinuousOn
              (fun x : ℝ => |(G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x)|)
              (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) := by
            have hnum : ContinuousOn (fun x : ℝ => G ((k+1:ℕ):ℝ) - G x)
                (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) := continuousOn_const.sub (hGcont.mono hsub)
            have hden : ContinuousOn (fun x : ℝ => x * Real.log x)
                (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) := by
              apply ContinuousOn.mul continuousOn_id
              apply ContinuousOn.log continuousOn_id
              intro x hx
              have hx2 : 2 ≤ x := le_trans hL2R (le_trans hkc hx.1)
              simpa using (ne_of_gt (show 0 < x by linarith))
            exact (hnum.div hden (fun x hx => by
              have hx2 : 2 ≤ x := le_trans hL2R (le_trans hkc hx.1)
              exact mul_ne_zero (by linarith) (Real.log_pos (by linarith)).ne')).abs
          have hIabs := intervalIntegral.abs_integral_le_integral_abs
            (μ := MeasureTheory.volume) hle
            (f := fun x : ℝ => (G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x))
          have hboundint : ContinuousOn (fun x : ℝ => 1 / (x * Real.log x) * M1)
              (Set.Icc (k:ℝ) ((k+1:ℕ):ℝ)) :=
            hf0sub.mul continuousOn_const
          have hIabs_int : IntervalIntegrable
              (fun x : ℝ => |(G ((k+1:ℕ):ℝ) - G x) / (x * Real.log x)|)
              MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) :=
            hcont_abs.intervalIntegrable_of_Icc hle
          have hboundint_int : IntervalIntegrable
              (fun x : ℝ => 1 / (x * Real.log x) * M1)
              MeasureTheory.volume (k:ℝ) ((k+1:ℕ):ℝ) :=
            hboundint.intervalIntegrable_of_Icc hle
          refine hIabs.trans (intervalIntegral.integral_mono_on hle
            hIabs_int hboundint_int ?_)
          intro x hx
          have hx2 : 2 ≤ x := le_trans hL2R (le_trans hkc hx.1)
          have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
          have hxI : x ∈ Set.Icc (L:ℝ) (V:ℝ) := hsub hx
          have hkpI : ((k+1:ℕ):ℝ) ∈ Set.Icc (L:ℝ) (V:ℝ) := by
            refine ⟨?_, hk1⟩
            exact_mod_cast (le_trans hkL (Nat.le_succ k))
          have hlip := hGlip ((k+1:ℕ):ℝ) hkpI x hxI
          have hdist : |((k+1:ℕ):ℝ) - x| ≤ 1 := by
            rw [abs_of_nonneg (by linarith [hx.2])]
            push_cast
            linarith [hx.1]
          have hgl : |G ((k+1:ℕ):ℝ) - G x| ≤ M1 := by
            have := mul_le_mul_of_nonneg_left hdist hM1
            simpa using hlip.trans this
          rw [abs_div, abs_of_pos (mul_pos (by linarith) hlogx)]
          have hdiv := div_le_div_of_nonneg_right hgl (by positivity : 0 ≤ x * Real.log x)
          convert hdiv using 1
          ring
      _ = M1 * ∫ x in (L:ℝ)..(V:ℝ), 1 / (x * Real.log x) := by
          have hsum_int : ∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
              1 / (x * Real.log x) * M1
              = M1 * ∑ k ∈ Ico L V, ∫ x in (k:ℝ)..((k+1:ℕ):ℝ),
                1 / (x * Real.log x) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k hk
            rw [intervalIntegral.integral_mul_const, mul_comm]
          rw [hsum_int]
          congr 1
          rw [integral_Ico_sum (fun x : ℝ => 1 / (x * Real.log x)) L V hLVle hf0cont]
      _ = M1 * (Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ))) := by
          rw [log_log_sub_integral (a := (L:ℝ)) (b := (V:ℝ)) hL2R hLVreal]
      _ ≤ M1 := by
          have := mul_le_mul_of_nonneg_left hR1 hM1
          simpa using this

lemma prime_sum_abel_approx
    (L V : ℕ) (hL : 2 ≤ L) (hLV : L ≤ V)
    (G : ℝ → ℝ) (M0 M1 Vg : ℝ) (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hVg : 0 ≤ Vg)
    (hGbound : ∀ x ∈ Set.Icc (L:ℝ) (V:ℝ), |G x| ≤ M0)
    (hGlip : ∀ x ∈ Set.Icc (L:ℝ) (V:ℝ), ∀ y ∈ Set.Icc (L:ℝ) (V:ℝ),
      |G x - G y| ≤ M1 * |x - y|)
    (hvar : ∑ k ∈ Ico L V, |G ((k+1:ℕ):ℝ) - G (k:ℝ)| ≤ Vg)
    (hR1 : Real.log (Real.log (V:ℝ)) - Real.log (Real.log (L:ℝ)) ≤ 1) :
    |(∑ p ∈ (Ioc L V).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) -
      (∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x))| ≤
      15 / Real.log (L:ℝ) * (M0 + Vg) + M1 := by
  have hL2R : (2:ℝ) ≤ L := by exact_mod_cast hL
  have hLVreal : (L:ℝ) ≤ (V:ℝ) := by exact_mod_cast hLV
  have hlogL : 0 < Real.log (L:ℝ) := Real.log_pos (by linarith)
  let q : ℕ → ℝ := fun n => Real.log (Real.log (n:ℝ)) - Real.log (Real.log (L:ℝ))
  let a : ℕ → ℝ := fun n => if n.Prime then 1 / (n:ℝ) else 0
  let P : ℕ → ℝ := fun k => ∑ n ∈ Ioc L k, a n
  have hPfilter : ∀ k, P k = ∑ p ∈ (Ioc L k).filter Nat.Prime, (1:ℝ) / (p:ℝ) := by
    intro k
    simp [P, a, Finset.sum_filter]
  have hE_bound : ∀ k, L ≤ k → k ≤ V → |P k - q k| ≤ 15 / Real.log (L:ℝ) := by
    intro k hLk hkV
    rw [hPfilter k]
    have hRk_le : Real.log (Real.log (k:ℝ)) - Real.log (Real.log (L:ℝ)) ≤ 1 := by
      have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (le_trans hL hLk)
      have hk0 : 0 < Real.log (k:ℝ) := Real.log_pos (by linarith)
      have hV2 : (2:ℝ) ≤ V := by exact_mod_cast (le_trans hL hLV)
      have hV0 : 0 < Real.log (V:ℝ) := Real.log_pos (by linarith)
      have hle : Real.log (k:ℝ) ≤ Real.log (V:ℝ) :=
        Real.log_le_log (by linarith) (by exact_mod_cast hkV)
      have hloglog : Real.log (Real.log (k:ℝ)) ≤ Real.log (Real.log (V:ℝ)) :=
        Real.log_le_log hk0 hle
      linarith
    exact prime_recip_prefix_error L k hL hLk hRk_le
  have hsum_eq : (∑ p ∈ (Ioc L V).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) =
      ∑ n ∈ Ioc L V, a n * G (n:ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n hn
    by_cases hp : n.Prime
    · simp only [a, hp, if_true]
      ring
    · simp [a, hp]
  have hSP : (∑ p ∈ (Ioc L V).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) =
      P V * G (V:ℝ) -
        ∑ k ∈ Ico L V, P k * (G ((k+1:ℕ):ℝ) - G (k:ℝ)) := by
    rw [hsum_eq]
    exact sum_Ioc_mul_eq_by_parts a (fun n => G (n:ℝ)) L V hLV
  have hsplit : (∑ p ∈ (Ioc L V).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) =
      (q V * G (V:ℝ) -
        ∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ)))
      + ((P V - q V) * G (V:ℝ) -
        ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) := by
    rw [hSP]
    have hsumsplit : (∑ k ∈ Ico L V, P k * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) =
        (∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) +
        (∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have hPV : P V = q V + (P V - q V) := by ring
    rw [hPV, hsumsplit]
    ring
  have hQbound := Q_sum_close_integral G L V hL hLV M1 hM1 hGlip hR1
  have hEpart : |(P V - q V) * G (V:ℝ) -
      ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| ≤
      15 / Real.log (L:ℝ) * (M0 + Vg) := by
    have hGV : |G (V:ℝ)| ≤ M0 := hGbound (V:ℝ) ⟨hLVreal, le_rfl⟩
    have hEV : |P V - q V| ≤ 15 / Real.log (L:ℝ) := hE_bound V hLV le_rfl
    have hEk : ∀ k ∈ Ico L V, |P k - q k| ≤ 15 / Real.log (L:ℝ) := by
      intro k hk
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk
      exact hE_bound k h1 (le_of_lt h2)
    have hfacnn : 0 ≤ 15 / Real.log (L:ℝ) := by positivity
    have htri : |(P V - q V) * G (V:ℝ) -
        ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| ≤
        |(P V - q V) * G (V:ℝ)| +
        |∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| := by
      calc |(P V - q V) * G (V:ℝ) -
            ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))|
          = |(P V - q V) * G (V:ℝ) +
              -(∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ)))| := by ring_nf
        _ ≤ |(P V - q V) * G (V:ℝ)| +
              |-(∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ)))| := abs_add_le _ _
        _ = |(P V - q V) * G (V:ℝ)| +
              |∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| := by rw [abs_neg]
    have hterm1 : |(P V - q V) * G (V:ℝ)| ≤ 15 / Real.log (L:ℝ) * M0 := by
      rw [abs_mul]
      exact mul_le_mul hEV hGV (abs_nonneg _) hfacnn
    have hterm2 : |∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| ≤
        15 / Real.log (L:ℝ) * Vg := by
      calc |∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))|
          ≤ ∑ k ∈ Ico L V, |(P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Ico L V, (15 / Real.log (L:ℝ)) *
              |G ((k+1:ℕ):ℝ) - G (k:ℝ)| := by
            apply Finset.sum_le_sum
            intro k hk
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hEk k hk) (abs_nonneg _)
        _ = (15 / Real.log (L:ℝ)) *
              ∑ k ∈ Ico L V, |G ((k+1:ℕ):ℝ) - G (k:ℝ)| := by
            rw [Finset.mul_sum]
        _ ≤ (15 / Real.log (L:ℝ)) * Vg :=
            mul_le_mul_of_nonneg_left hvar hfacnn
    calc |(P V - q V) * G (V:ℝ) -
          ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))|
        ≤ |(P V - q V) * G (V:ℝ)| +
          |∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| := htri
      _ ≤ 15 / Real.log (L:ℝ) * M0 + 15 / Real.log (L:ℝ) * Vg :=
          add_le_add hterm1 hterm2
      _ = 15 / Real.log (L:ℝ) * (M0 + Vg) := by ring
  have htri2 : |(∑ p ∈ (Ioc L V).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) -
      (∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x))| ≤
      |(q V * G (V:ℝ) -
        ∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ)))
        - (∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x))| +
      |(P V - q V) * G (V:ℝ) -
        ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))| := by
    rw [hsplit]
    have hre : ((q V * G (V:ℝ) -
          ∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) +
        ((P V - q V) * G (V:ℝ) -
          ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ)))) -
          (∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x))
        = ((q V * G (V:ℝ) -
            ∑ k ∈ Ico L V, q k * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) -
            (∫ x in (L:ℝ)..(V:ℝ), G x / (x * Real.log x))) +
            ((P V - q V) * G (V:ℝ) -
            ∑ k ∈ Ico L V, (P k - q k) * (G ((k+1:ℕ):ℝ) - G (k:ℝ))) := by
          ring_nf
    rw [hre]
    exact abs_add_le _ _
  linarith [htri2, hQbound, hEpart]

lemma abs_log_sub_le_div {L x y : ℝ} (hL : 0 < L) (hxL : L ≤ x) (hyL : L ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / L := by
  have hx0 : 0 < x := lt_of_lt_of_le hL hxL
  have hy0 : 0 < y := lt_of_lt_of_le hL hyL
  rcases le_total x y with hxy | hyx
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hx0)
    rw [Real.log_div hy0.ne' hx0.ne'] at hlog
    have he : y / x - 1 = (y - x) / x := by
      field_simp [hx0.ne']
    rw [he] at hlog
    have hle : (y - x) / x ≤ (y - x) / L := by
      rw [div_le_div_iff₀ hx0 hL]
      nlinarith [sub_nonneg.mpr hxy, hxL]
    have hnonneg : 0 ≤ Real.log y - Real.log x := by
      have := Real.log_le_log hx0 hxy
      linarith
    have h1 : |Real.log x - Real.log y| = Real.log y - Real.log x := by
      rw [abs_of_nonpos (by linarith)]; ring
    have h2 : |x - y| = y - x := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [h1, h2]
    linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    rw [Real.log_div hx0.ne' hy0.ne'] at hlog
    have he : x / y - 1 = (x - y) / y := by
      field_simp [hy0.ne']
    rw [he] at hlog
    have hle : (x - y) / y ≤ (x - y) / L := by
      rw [div_le_div_iff₀ hy0 hL]
      nlinarith [sub_nonneg.mpr hyx, hyL]
    have hnonneg : 0 ≤ Real.log x - Real.log y := by
      have := Real.log_le_log hy0 hyx
      linarith
    have h1 : |Real.log x - Real.log y| = Real.log x - Real.log y :=
      abs_of_nonneg hnonneg
    have h2 : |x - y| = x - y := abs_of_nonneg (by linarith)
    rw [h1, h2]
    linarith

lemma abs_integral_bounded_Icc {f : ℝ → ℝ} {a b M : ℝ}
    (hsub : Set.uIoc a b ⊆ Set.Icc (1/20:ℝ) (1/5))
    (hb : ∀ u ∈ Set.Icc (1/20:ℝ) (1/5), |f u| ≤ M) :
    |∫ u in a..b, f u| ≤ M * |b - a| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := M) (f := f)
    (fun x hx => by
      have hx' := hsub hx
      simpa [Real.norm_eq_abs] using hb x hx')
  simpa [Real.norm_eq_abs] using h
-- END copied generic helpers



lemma uIoc_subset_Icc_30 {a b lo hi : ℝ}
    (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    Set.uIoc a b ⊆ Set.Icc lo hi := by
  intro u hu
  rw [Set.mem_uIoc] at hu
  rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

lemma d30_box_bounds {t u : ℝ}
    (ht0 : 34 / 99 ≤ t) (ht1 : t ≤ 1649 / 4752)
    (hu0 : 3 / 20 ≤ u) (hu1 : u ≤ 1 / 5) :
    0 < t ∧ 0 < u ∧ 0 < 1 - t - u ∧
      1 ≤ (1 - t) / u - 2 ∧ (1 - t) / u - 2 ≤ 3 := by
  have ht : 0 < t := by linarith
  have hu : 0 < u := by linarith
  have hD : 0 < 1 - t - u := by linarith
  have h3 : 3 * u ≤ 1 - t := by linarith
  have h5 : 1 - t ≤ 5 * u := by linarith
  constructor
  · exact ht
  constructor
  · exact hu
  constructor
  · exact hD
  constructor
  · have h1 : (3 : ℝ) ≤ (1 - t) / u := (le_div_iff₀ hu).mpr (by linarith)
    linarith
  · have h1 : (1 - t) / u ≤ 5 := (div_le_iff₀ hu).mpr h5
    linarith

lemma d30_psi_contDiff :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ =>
      (1 + Real.log ((1 - z.1) / z.2 - 2)) / (z.1 * z.2 * (1 - z.1 - z.2)))
      (Set.Icc (34/99 : ℝ) (1649/4752 : ℝ) ×ˢ Set.Icc (3/20 : ℝ) (1/5 : ℝ)) := by
  apply ContDiffOn.div
  · apply ContDiffOn.add contDiffOn_const
    apply ContDiffOn.log
    · apply ContDiffOn.sub
      · apply ContDiffOn.div (by fun_prop) (by fun_prop)
        intro z hz
        have := d30_box_bounds hz.1.1 hz.1.2 hz.2.1 hz.2.2
        linarith [this.2.1]
      · fun_prop
    · intro z hz
      have := d30_box_bounds hz.1.1 hz.1.2 hz.2.1 hz.2.2
      linarith [this.2.2.2.1]
  · fun_prop
  · intro z hz
    have := d30_box_bounds hz.1.1 hz.1.2 hz.2.1 hz.2.2
    have ht := this.1; have hu := this.2.1; have hD := this.2.2.1
    exact (mul_pos (mul_pos ht hu) hD).ne'

lemma d30_h_contDiff :
    ContDiffOn ℝ 1 (fun z : ℝ × ℝ =>
      (1 + Real.log ((1 - z.1) / z.2 - 2)) / (1 - z.1 - z.2))
      (Set.Icc (34/99 : ℝ) (1649/4752 : ℝ) ×ˢ Set.Icc (3/20 : ℝ) (1/5 : ℝ)) := by
  apply ContDiffOn.div
  · apply ContDiffOn.add contDiffOn_const
    apply ContDiffOn.log
    · apply ContDiffOn.sub
      · apply ContDiffOn.div (by fun_prop) (by fun_prop)
        intro z hz
        have := d30_box_bounds hz.1.1 hz.1.2 hz.2.1 hz.2.2
        linarith [this.2.1]
      · fun_prop
    · intro z hz
      have := d30_box_bounds hz.1.1 hz.1.2 hz.2.1 hz.2.2
      linarith [this.2.2.2.1]
  · fun_prop
  · intro z hz
    have := d30_box_bounds hz.1.1 hz.1.2 hz.2.1 hz.2.2
    linarith [this.2.2.1]

set_option maxHeartbeats 2000000 in
lemma d30_lipschitz_data :
    ∃ K M : ℝ, 0 < K ∧ 0 < M ∧
      (∀ z ∈ Set.Icc (34/99 : ℝ) (1649/4752 : ℝ) ×ˢ Set.Icc (3/20 : ℝ) (1/5 : ℝ),
        |(1 + Real.log ((1 - z.1) / z.2 - 2)) / (1 - z.1 - z.2)| ≤ M) ∧
      (∀ z ∈ Set.Icc (34/99 : ℝ) (1649/4752 : ℝ) ×ˢ Set.Icc (3/20 : ℝ) (1/5 : ℝ),
       ∀ w ∈ Set.Icc (34/99 : ℝ) (1649/4752 : ℝ) ×ˢ Set.Icc (3/20 : ℝ) (1/5 : ℝ),
        |(1 + Real.log ((1 - z.1) / z.2 - 2)) / (1 - z.1 - z.2) -
          (1 + Real.log ((1 - w.1) / w.2 - 2)) / (1 - w.1 - w.2)| ≤ K * dist z w) ∧
      (∀ z ∈ Set.Icc (34/99 : ℝ) (1649/4752 : ℝ) ×ˢ Set.Icc (3/20 : ℝ) (1/5 : ℝ),
        |(1 + Real.log ((1 - z.1) / z.2 - 2)) / (z.1 * z.2 * (1 - z.1 - z.2))| ≤ M) ∧
      (∀ z ∈ Set.Icc (34/99 : ℝ) (1649/4752 : ℝ) ×ˢ Set.Icc (3/20 : ℝ) (1/5 : ℝ),
       ∀ w ∈ Set.Icc (34/99 : ℝ) (1649/4752 : ℝ) ×ˢ Set.Icc (3/20 : ℝ) (1/5 : ℝ),
        |(1 + Real.log ((1 - z.1) / z.2 - 2)) / (z.1 * z.2 * (1 - z.1 - z.2)) -
          (1 + Real.log ((1 - w.1) / w.2 - 2)) / (w.1 * w.2 * (1 - w.1 - w.2))| ≤ K * dist z w) := by
  let B : Set (ℝ × ℝ) :=
    Set.Icc (34/99 : ℝ) (1649/4752 : ℝ) ×ˢ Set.Icc (3/20 : ℝ) (1/5 : ℝ)
  have hconv : Convex ℝ B := (convex_Icc (34/99 : ℝ) (1649/4752 : ℝ)).prod (convex_Icc (3/20 : ℝ) (1/5 : ℝ))
  have hcomp : IsCompact B := isCompact_Icc.prod isCompact_Icc
  obtain ⟨Kh, hKh⟩ := d30_h_contDiff.exists_lipschitzOnWith (by norm_num) hconv hcomp
  obtain ⟨Kp, hKp⟩ := d30_psi_contDiff.exists_lipschitzOnWith (by norm_num) hconv hcomp
  obtain ⟨Bh, hBh⟩ := hcomp.exists_bound_of_continuousOn d30_h_contDiff.continuousOn
  obtain ⟨Bp, hBp⟩ := hcomp.exists_bound_of_continuousOn d30_psi_contDiff.continuousOn
  set K : ℝ := max (Kh : ℝ) (max (Kp : ℝ) 1) with hKdef
  set M : ℝ := max (max Bh 0) (max (max Bp 0) 1) with hMdef
  have hKpos : 0 < K := by
    rw [hKdef]
    have h1 : (1 : ℝ) ≤ max (Kp : ℝ) 1 := le_max_right _ _
    have h2 : max (Kp : ℝ) 1 ≤ max (Kh : ℝ) (max (Kp : ℝ) 1) := le_max_right _ _
    linarith
  have hMpos : 0 < M := by
    rw [hMdef]
    have h1 : (1 : ℝ) ≤ max (max Bp 0) 1 := le_max_right _ _
    have h2 : max (max Bp 0) 1 ≤ max (max Bh 0) (max (max Bp 0) 1) := le_max_right _ _
    linarith
  refine ⟨K, M, hKpos, hMpos, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have h := hBh z hz
    rw [Real.norm_eq_abs] at h
    have hle1 : Bh ≤ M := by rw [hMdef]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  · intro z hz w hw
    have h := hKh.dist_le_mul z hz w hw
    rw [Real.dist_eq] at h
    have hle : (Kh:ℝ) ≤ K := by rw [hKdef]; exact le_max_left _ _
    have hnn : 0 ≤ dist z w := dist_nonneg
    calc |(1 + Real.log ((1 - z.1) / z.2 - 2)) / (1 - z.1 - z.2) -
          (1 + Real.log ((1 - w.1) / w.2 - 2)) / (1 - w.1 - w.2)|
        = dist ((1 + Real.log ((1 - z.1) / z.2 - 2)) / (1 - z.1 - z.2))
            ((1 + Real.log ((1 - w.1) / w.2 - 2)) / (1 - w.1 - w.2)) := by
          rw [Real.dist_eq, abs_sub_comm]
      _ ≤ (Kh:ℝ) * dist z w := h
      _ ≤ K * dist z w := mul_le_mul_of_nonneg_right hle hnn
  · intro z hz
    have h := hBp z hz
    rw [Real.norm_eq_abs] at h
    have hle1 : Bp ≤ M := by
      rw [hMdef]
      have h1 : Bp ≤ max Bp 0 := le_max_left _ _
      have h2 : max Bp 0 ≤ max (max Bh 0) (max (max Bp 0) 1) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      exact le_trans h1 h2
    linarith
  · intro z hz w hw
    have h := hKp.dist_le_mul z hz w hw
    rw [Real.dist_eq] at h
    have hle : (Kp:ℝ) ≤ K := by
      rw [hKdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    have hnn : 0 ≤ dist z w := dist_nonneg
    calc |(1 + Real.log ((1 - z.1) / z.2 - 2)) / (z.1 * z.2 * (1 - z.1 - z.2)) -
          (1 + Real.log ((1 - w.1) / w.2 - 2)) / (w.1 * w.2 * (1 - w.1 - w.2))|
        = dist ((1 + Real.log ((1 - z.1) / z.2 - 2)) / (z.1 * z.2 * (1 - z.1 - z.2)))
            ((1 + Real.log ((1 - w.1) / w.2 - 2)) / (w.1 * w.2 * (1 - w.1 - w.2))) := by
          rw [Real.dist_eq, abs_sub_comm]
      _ ≤ (Kp:ℝ) * dist z w := h
      _ ≤ K * dist z w := mul_le_mul_of_nonneg_right hle hnn



set_option maxHeartbeats 2000000 in
lemma inner30_lipschitz :
    ∃ C : ℝ, 0 < C ∧ ∀ t1 t2 : ℝ,
      34/99 ≤ t1 → t1 ≤ 1649/4752 → 34/99 ≤ t2 → t2 ≤ 1649/4752 →
      |inner30 t1 - inner30 t2| ≤ C * |t1 - t2| := by
  obtain ⟨K, M, hKpos, hMpos, hHb, hHl, hPb, hPl⟩ := d30_lipschitz_data
  refine ⟨K + 4 * M + 1, by positivity, ?_⟩
  intro t1 t2 ht10 ht11 ht20 ht21
  let B : Set (ℝ × ℝ) :=
    Set.Icc (34/99 : ℝ) (1649/4752 : ℝ) ×ˢ Set.Icc (3/20 : ℝ) (1/5 : ℝ)
  let U0 : ℝ := 3 / 20
  let U1 : ℝ := 1 / 5
  let ψ : ℝ × ℝ → ℝ := fun z =>
    (1 + Real.log ((1 - z.1) / z.2 - 2)) / (z.1 * z.2 * (1 - z.1 - z.2))
  let a1 : ℝ := 85/99 - 2*t1
  let b1 : ℝ := 85/147 - 58/49*t1
  let a2 : ℝ := 85/99 - 2*t2
  let b2 : ℝ := 85/147 - 58/49*t2
  have hψcont : ContDiffOn ℝ 1 ψ B := d30_psi_contDiff
  have hmem : ∀ t : ℝ, 34/99 ≤ t → t ≤ 1649/4752 →
      ∀ u : ℝ, 85/99 - 2*t ≤ u → u ≤ 85/147 - 58/49*t → (t, u) ∈ B := by
    intro t h0 h1 u hu0 hu1
    refine ⟨⟨h0, h1⟩, ⟨?_, ?_⟩⟩
    · have e : (85/99 - 2*(1649/4752 : ℝ)) = 391/2376 := by norm_num
      have hge : (3/20:ℝ) ≤ 391/2376 := by norm_num
      have : 85/99 - 2*(1649/4752 : ℝ) ≤ 85/99 - 2*t := by nlinarith
      dsimp [U0]; linarith
    · have e : (85/147 - (58/49)*(34/99 : ℝ)) = 17/99 := by norm_num
      have hle : (17/99:ℝ) ≤ 1/5 := by norm_num
      have : 85/147 - (58/49)*t ≤ 85/147 - (58/49)*(34/99 : ℝ) := by nlinarith
      dsimp [U1]; linarith
  have ha1b1 : a1 ≤ b1 := by
    have e : b1 - a1 = (40/49) * (t1 - 34/99) := by dsimp [a1, b1]; ring
    have : 0 ≤ t1 - 34/99 := by linarith
    nlinarith
  have ha2b2 : a2 ≤ b2 := by
    have e : b2 - a2 = (40/49) * (t2 - 34/99) := by dsimp [a2, b2]; ring
    have : 0 ≤ t2 - 34/99 := by linarith
    nlinarith
  have hrange : ∀ t : ℝ, 34/99 ≤ t → t ≤ 1649/4752 →
      U0 ≤ 85/99 - 2*t ∧ 85/99 - 2*t ≤ U1 ∧ U0 ≤ 85/147 - 58/49*t ∧ 85/147 - 58/49*t ≤ U1 := by
    intro t h0 h1
    have hlo := (show (85/99 - 2*(1649/4752 : ℝ)) = 391/2376 by norm_num)
    have hhi := (show (85/147 - (58/49)*(34/99 : ℝ)) = 17/99 by norm_num)
    have hU0 : (3/20:ℝ) ≤ 391/2376 := by norm_num
    have hU1 : (17/99:ℝ) ≤ 1/5 := by norm_num
    have ha0 : U0 ≤ 85/99 - 2*t := by
      have e : (85/99 - 2*(1649/4752 : ℝ)) = 391/2376 := by norm_num
      have : 85/99 - 2*(1649/4752 : ℝ) ≤ 85/99 - 2*t := by nlinarith
      dsimp [U0]; linarith
    have ha1 : 85/99 - 2*t ≤ U1 := by
      have e : (85/99 - 2*(34/99 : ℝ)) = 17/99 := by norm_num
      have : 85/99 - 2*t ≤ 85/99 - 2*(34/99 : ℝ) := by nlinarith
      dsimp [U1]; linarith
    have hb0 : U0 ≤ 85/147 - 58/49*t := by
      have : 85/147 - (58/49)*(1649/4752 : ℝ) ≤ 85/147 - (58/49)*t := by nlinarith
      have e : (85/147 - (58/49)*(1649/4752 : ℝ)) = 19499/116424 := by norm_num
      have h4 : (3/20 : ℝ) ≤ 19499/116424 := by norm_num
      dsimp [U0]; linarith
    have hb1 : 85/147 - 58/49*t ≤ U1 := by
      have : 85/147 - (58/49)*t ≤ 85/147 - (58/49)*(34/99 : ℝ) := by nlinarith
      dsimp [U1]; linarith
    exact ⟨ha0, ha1, hb0, hb1⟩
  obtain ⟨hr1_0, hr1_1, hr1_2, hr1_3⟩ := hrange t1 ht10 ht11
  obtain ⟨hr2_0, hr2_1, hr2_2, hr2_3⟩ := hrange t2 ht20 ht21
  have hint : ∀ (t : ℝ) (ht0 : 34/99 ≤ t) (ht1 : t ≤ 1649/4752) (p q : ℝ),
      U0 ≤ p → p ≤ U1 → U0 ≤ q → q ≤ U1 →
      IntervalIntegrable (fun u : ℝ => ψ (t, u)) MeasureTheory.volume p q := by
    intro t ht0 ht1 p q hp0 hp1 hq0 hq1
    have hcont : ContinuousOn (fun u : ℝ => ψ (t, u)) (Set.uIcc p q) := by
      have hsub : Set.uIcc p q ⊆ Set.Icc U0 U1 := by
        intro u hu
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have hmap : Set.MapsTo (fun u : ℝ => (t, u)) (Set.uIcc p q) B := by
        intro u hu
        have hu' := hsub hu
        exact ⟨⟨ht0, ht1⟩, hu'⟩
      have hpcont : ContinuousOn (fun u : ℝ => (t, u)) (Set.uIcc p q) :=
        ContinuousOn.prodMk continuousOn_const continuousOn_id
      exact hψcont.continuousOn.comp hpcont hmap
    exact hcont.intervalIntegrable
  have hint1 := hint t1 ht10 ht11 a1 b1 hr1_0 hr1_1 hr1_2 hr1_3
  have hint2 := hint t2 ht20 ht21 a2 b2 hr2_0 hr2_1 hr2_2 hr2_3
  have hint2_a1b1 := hint t2 ht20 ht21 a1 b1 hr1_0 hr1_1 hr1_2 hr1_3
  have hint2_a1a2 := hint t2 ht20 ht21 a1 a2 hr1_0 hr1_1 hr2_0 hr2_1
  have hint2_b1b2 := hint t2 ht20 ht21 b1 b2 hr1_2 hr1_3 hr2_2 hr2_3
  have hunf1 : inner30 t1 = ∫ u in a1..b1, ψ (t1, u) := by
    unfold inner30
    dsimp [a1, b1, ψ]
  have hunf2 : inner30 t2 = ∫ u in a2..b2, ψ (t2, u) := by
    unfold inner30
    dsimp [a2, b2, ψ]
  have hcom := intervalIntegral.integral_interval_sub_interval_comm'
    (f := fun u => ψ (t2, u)) hint2 (hint2_a1b1) (hint2_a1a2.symm)
  have hsubint := intervalIntegral.integral_sub hint2_a1b1 hint1
  have hdiff : inner30 t2 - inner30 t1 =
      ((∫ u in b1..b2, ψ (t2, u)) - (∫ u in a1..a2, ψ (t2, u))) +
      (∫ u in a1..b1, (ψ (t2, u) - ψ (t1, u))) := by
    rw [hunf2, hunf1]
    have hsplit : (∫ u in a2..b2, ψ (t2, u)) - (∫ u in a1..b1, ψ (t1, u)) =
        ((∫ u in a2..b2, ψ (t2, u)) - (∫ u in a1..b1, ψ (t2, u))) +
          ((∫ u in a1..b1, ψ (t2, u)) - (∫ u in a1..b1, ψ (t1, u))) := by ring
    rw [hsplit, hcom, hsubint]
  have hdist_eq : ∀ u t2 t1 : ℝ, dist (t2, u) (t1, u) = |t2 - t1| := by
    intro u t2 t1
    rw [Prod.dist_eq]
    simp [Real.dist_eq, dist_self]
  have hterm1 : |∫ u in a1..b1, (ψ (t2, u) - ψ (t1, u))| ≤ K * |t1 - t2| := by
    have hle1 : |b1 - a1| ≤ 1 := by
      have : |b1 - a1| = b1 - a1 := abs_of_nonneg (by linarith)
      have : b1 - a1 ≤ U1 - U0 := by dsimp [a1,b1]; linarith
      have hU : U1 - U0 ≤ 1 := by dsimp [U0,U1]; norm_num
      linarith
    have hbound : ∀ u ∈ Set.uIoc a1 b1, |ψ (t2, u) - ψ (t1, u)| ≤ K * |t1 - t2| := by
      intro u hu
      have huI : u ∈ Set.Icc U0 U1 :=
        uIoc_subset_Icc_30 ⟨hr1_0, hr1_1⟩ ⟨hr1_2, hr1_3⟩ hu
      have hz : (t2, u) ∈ B := ⟨⟨ht20, ht21⟩, huI⟩
      have hw : (t1, u) ∈ B := ⟨⟨ht10, ht11⟩, huI⟩
      have h := hPl (t2, u) hz (t1, u) hw
      have hd : dist (t2, u) (t1, u) = |t2 - t1| := hdist_eq u t2 t1
      rw [hd] at h
      have : |ψ (t2, u) - ψ (t1, u)| ≤ K * |t2 - t1| := h
      simpa [abs_sub_comm] using this
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a1) (b := b1) (C := K * |t1 - t2|)
      (f := fun u => ψ (t2, u) - ψ (t1, u)) (fun u hu => by
        simpa [Real.norm_eq_abs] using hbound u hu)
    rw [Real.norm_eq_abs] at h
    have hnn : 0 ≤ K * |t1 - t2| := by positivity
    calc |∫ u in a1..b1, (ψ (t2, u) - ψ (t1, u))|
        ≤ K * |t1 - t2| * |b1 - a1| := h
      _ ≤ K * |t1 - t2| * 1 := by
          have := mul_le_mul_of_nonneg_left hle1 hnn
          linarith
      _ = K * |t1 - t2| := by ring
  have hbound_b : |∫ u in b1..b2, ψ (t2, u)| ≤ 2 * M * |t2 - t1| := by
    have hbd : |b2 - b1| = (58/49) * |t2 - t1| := by
      have e : b2 - b1 = (-(58/49)) * (t2 - t1) := by dsimp [b1,b2]; ring
      rw [e, abs_mul, abs_neg]
      norm_num [abs_mul]
    have hle : |b2 - b1| ≤ 2 * |t2 - t1| := by rw [hbd]; nlinarith [abs_nonneg (t2-t1)]
    have hbound : ∀ u ∈ Set.uIoc b1 b2, |ψ (t2, u)| ≤ M := by
      intro u hu
      have huI : u ∈ Set.Icc U0 U1 :=
        uIoc_subset_Icc_30 ⟨hr1_2, hr1_3⟩ ⟨hr2_2, hr2_3⟩ hu
      have hz : (t2, u) ∈ B := ⟨⟨ht20, ht21⟩, huI⟩
      have := hPb (t2, u) hz
      simpa [ψ] using this
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := b1) (b := b2) (C := M)
      (f := fun u => ψ (t2, u)) (fun u hu => by simpa [Real.norm_eq_abs] using hbound u hu)
    rw [Real.norm_eq_abs] at h
    calc |∫ u in b1..b2, ψ (t2, u)| ≤ M * |b2 - b1| := h
      _ ≤ M * (2 * |t2 - t1|) := by nlinarith [hMpos.le]
      _ = 2 * M * |t2 - t1| := by ring
  have hbound_a : |∫ u in a1..a2, ψ (t2, u)| ≤ 2 * M * |t2 - t1| := by
    have hbd : |a2 - a1| = 2 * |t2 - t1| := by
      have e : a2 - a1 = (-2) * (t2 - t1) := by dsimp [a1,a2]; ring
      rw [e, abs_mul, abs_neg]
      norm_num
    have hbound : ∀ u ∈ Set.uIoc a1 a2, |ψ (t2, u)| ≤ M := by
      intro u hu
      have huI : u ∈ Set.Icc U0 U1 :=
        uIoc_subset_Icc_30 ⟨hr1_0, hr1_1⟩ ⟨hr2_0, hr2_1⟩ hu
      have hz : (t2, u) ∈ B := ⟨⟨ht20, ht21⟩, huI⟩
      have := hPb (t2, u) hz
      simpa [ψ] using this
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a1) (b := a2) (C := M)
      (f := fun u => ψ (t2, u)) (fun u hu => by simpa [Real.norm_eq_abs] using hbound u hu)
    rw [Real.norm_eq_abs] at h
    calc |∫ u in a1..a2, ψ (t2, u)| ≤ M * |a2 - a1| := h
      _ = 2 * M * |t2 - t1| := by rw [hbd]; ring
  have hboundary : |(∫ u in b1..b2, ψ (t2, u)) - (∫ u in a1..a2, ψ (t2, u))|
      ≤ 4 * M * |t2 - t1| := by
    have htri : |(∫ u in b1..b2, ψ (t2, u)) - (∫ u in a1..a2, ψ (t2, u))| ≤
        |∫ u in b1..b2, ψ (t2, u)| + |∫ u in a1..a2, ψ (t2, u)| := by
      have := abs_add_le (∫ u in b1..b2, ψ (t2, u)) (-(∫ u in a1..a2, ψ (t2, u)))
      simpa [sub_eq_add_neg] using this
    linarith [htri, hbound_b, hbound_a]
  have hfinal : |inner30 t2 - inner30 t1| ≤ (K + 4 * M + 1) * |t1 - t2| := by
    rw [hdiff]
    have htri := abs_add_le ((∫ u in b1..b2, ψ (t2, u)) - (∫ u in a1..a2, ψ (t2, u)))
      (∫ u in a1..b1, (ψ (t2, u) - ψ (t1, u)))
    have hKnn : 0 ≤ K := hKpos.le
    have hMnn : 0 ≤ M := hMpos.le
    have habs : |t1 - t2| = |t2 - t1| := abs_sub_comm t1 t2
    nlinarith [abs_nonneg (t1 - t2)]
  rwa [abs_sub_comm] at hfinal



lemma inner30_product_lipschitz :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
      (∀ t : ℝ, 34/99 ≤ t → t ≤ 1649/4752 → |inner30 t| ≤ B) ∧
      (∀ t1 t2 : ℝ, 34/99 ≤ t1 → t1 ≤ 1649/4752 →
        34/99 ≤ t2 → t2 ≤ 1649/4752 →
        |t1 * inner30 t1 - t2 * inner30 t2| ≤ C * |t1 - t2|) := by
  obtain ⟨Cl, hClpos, hCl⟩ := inner30_lipschitz
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (34/99 : ℝ) (1649/4752 : ℝ)) inner30_continuousOn
  set B : ℝ := max B0 1 with hBdef
  have hBpos : 0 < B := by
    rw [hBdef]
    have hle : (1 : ℝ) ≤ max B0 1 := le_max_right B0 1
    linarith
  refine ⟨B, Cl + B + 1, hBpos, by positivity, ?_, ?_⟩
  · intro t ht0 ht1
    have h := hB0 t ⟨ht0, ht1⟩
    rw [Real.norm_eq_abs] at h
    have hle : B0 ≤ B := le_max_left _ _
    linarith
  · intro t1 t2 ht10 ht11 ht20 ht21
    have hf1 : |inner30 t1| ≤ B := by
      have h := hB0 t1 ⟨ht10, ht11⟩
      rw [Real.norm_eq_abs] at h
      have hle : B0 ≤ B := le_max_left _ _
      linarith
    have hf2 : |inner30 t2| ≤ B := by
      have h := hB0 t2 ⟨ht20, ht21⟩
      rw [Real.norm_eq_abs] at h
      have hle : B0 ≤ B := le_max_left _ _
      linarith
    have hlip := hCl t1 t2 ht10 ht11 ht20 ht21
    have ht1b : |t1| ≤ 1 := by
      have hpos : 0 ≤ t1 := by linarith
      rw [abs_of_nonneg hpos]
      linarith
    have heq : t1 * inner30 t1 - t2 * inner30 t2 =
        t1 * (inner30 t1 - inner30 t2) + (t1 - t2) * inner30 t2 := by ring
    rw [heq]
    calc |t1 * (inner30 t1 - inner30 t2) + (t1 - t2) * inner30 t2|
        ≤ |t1 * (inner30 t1 - inner30 t2)| + |(t1 - t2) * inner30 t2| := abs_add_le _ _
      _ = |t1| * |inner30 t1 - inner30 t2| + |t1 - t2| * |inner30 t2| := by
          rw [abs_mul, abs_mul]
      _ ≤ 1 * (Cl * |t1 - t2|) + |t1 - t2| * B := by
          apply add_le_add
          · exact mul_le_mul ht1b hlip (abs_nonneg _) (by norm_num)
          · exact mul_le_mul_of_nonneg_left hf2 (abs_nonneg _)
      _ ≤ (Cl + B + 1) * |t1 - t2| := by
          nlinarith [abs_nonneg (t1 - t2)]
      _ = (Cl + B + 1) * |t1 - t2| := rfl

lemma tau_inner30_identity (t : ℝ) (ht0 : 0 < t)
    (htl : 34/99 ≤ t) (htu : t ≤ 1649/4752) :
    t * inner30 t =
      ∫ u in (85/99 - 2*t)..(85/147 - 58/49*t),
        (1 + Real.log ((1 - t) / u - 2)) / (u * (1 - t - u)) := by
  unfold inner30
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by
    have e : (85/147 - 58/49*t) - (85/99 - 2*t) = (40/49) * (t - 34/99) := by ring
    have : 0 ≤ t - 34/99 := by linarith
    nlinarith)] at hu
  have hu0 : 0 < u := by linarith [hu.1, htu]
  have ht0' : t ≠ 0 := ht0.ne'
  field_simp [ht0', hu0.ne']



lemma integral_log_subst_h
    (g : ℝ → ℝ) (L : ℝ) (hL : 0 < L)
    (p q : ℝ) (hp : 1 < p) (hpq : p ≤ q)
    (hgcont : ContinuousOn g (Set.uIcc (Real.log p / L) (Real.log q / L))) :
    (∫ x in p..q, g (Real.log x / L) / (x * Real.log x)) =
      ∫ u in (Real.log p / L)..(Real.log q / L), g u / u := by
  let f : ℝ → ℝ := fun x => Real.log x / L
  let g' : ℝ → ℝ := fun u => g u / u
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp
  have hlogq_pos : 0 < Real.log q := Real.log_pos (lt_of_lt_of_le hp hpq)
  have hfp : 0 < f p := div_pos hlogp_pos hL
  have hfq : 0 < f q := div_pos hlogq_pos hL
  have hfpq : f p ≤ f q := div_le_div_of_nonneg_right (Real.log_le_log hp0 hpq) hL.le
  have hfderiv : ∀ x ∈ Set.uIcc p q, HasDerivAt f (1 / (x * L)) x := by
    intro x hx
    have hx2 : 1 < x := by
      rw [Set.uIcc_of_le hpq] at hx
      linarith [hx.1, hp]
    have hx0 : x ≠ 0 := by linarith
    have hd := (Real.hasDerivAt_log hx0).div_const L
    convert hd using 1
    field_simp [hx0, hL.ne']
  have hfcont : ContinuousOn (fun x : ℝ => 1 / (x * L)) (Set.uIcc p q) := by
    rw [Set.uIcc_of_le hpq]
    apply ContinuousOn.div continuousOn_const (continuousOn_id.mul continuousOn_const)
    intro x hx
    exact mul_ne_zero (ne_of_gt (lt_of_lt_of_le hp0 hx.1)) hL.ne'
  have himage : f '' Set.uIcc p q = Set.uIcc (f p) (f q) := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.uIcc_of_le hpq] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hp0 hx.1
      rw [Set.mem_uIcc]
      exact Or.inl ⟨div_le_div_of_nonneg_right (Real.log_le_log hp0 hx.1) hL.le,
        div_le_div_of_nonneg_right (Real.log_le_log hx0 hx.2) hL.le⟩
    · intro hu
      have hu' : u ∈ Set.Icc (f p) (f q) := by
        rw [← Set.uIcc_of_le hfpq]; exact hu
      obtain ⟨hu1, hu2⟩ := hu'
      have hpx : p ≤ Real.exp (u * L) := by
        rw [← Real.exp_log hp0]
        apply Real.exp_le_exp.mpr
        have := (div_le_iff₀ hL).mp hu1
        linarith
      have hxq : Real.exp (u * L) ≤ q := by
        rw [← Real.exp_log hq0]
        apply Real.exp_le_exp.mpr
        have := (le_div_iff₀ hL).mp hu2
        have hle : u * L ≤ Real.log q := by linarith
        linarith
      refine ⟨Real.exp (u * L), ?_, ?_⟩
      · rw [Set.uIcc_of_le hpq]; exact ⟨hpx, hxq⟩
      · dsimp [f]; rw [Real.log_exp]; field_simp [hL.ne']
  have hg'cont : ContinuousOn g' (f '' Set.uIcc p q) := by
    rw [himage]
    have hpos : ∀ u ∈ Set.uIcc (f p) (f q), 0 < u := by
      intro u hu
      have huI : u ∈ Set.Icc (f p) (f q) := by
        rw [← Set.uIcc_of_le hfpq]; exact hu
      linarith [huI.1, hfp]
    apply ContinuousOn.div hgcont continuousOn_id
    intro u hu
    exact (hpos u hu).ne'
  have hcomp := intervalIntegral.integral_comp_mul_deriv' (a := p) (b := q)
    (f := f) (f' := fun x : ℝ => 1 / (x * L)) (g := g') hfderiv hfcont hg'cont
  have heq : (∫ x in p..q, g (Real.log x / L) / (x * Real.log x)) =
      ∫ x in p..q, (g' ∘ f) x * (1 / (x * L)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hpq] at hx
    have hx2 : 1 < x := by linarith [hx.1, hp]
    have hx0 : 0 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos hx2
    change g (Real.log x / L) / (x * Real.log x) =
      (g (Real.log x / L) / (Real.log x / L)) * (1 / (x * L))
    field_simp [hx0.ne', hlogx.ne', hL.ne']
  rw [heq, hcomp]

lemma floor_power_log_bounds30 (Y a : ℝ) (hY : 1 < Y)
    (ha0 : 1/1000 ≤ a) (hLbig : 10000 ≤ Real.log Y) :
    2 ≤ ⌊Y ^ a⌋₊ ∧
      a * Real.log Y - Real.log 2 ≤ Real.log (⌊Y ^ a⌋₊ : ℝ) ∧
      Real.log (⌊Y ^ a⌋₊ : ℝ) ≤ a * Real.log Y := by
  have hY0 : 0 < Y := by linarith
  have hLpos : 0 < Real.log Y := Real.log_pos hY
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    linarith
  have hpow4 : (4 : ℝ) ≤ Y ^ a := by
    rw [Real.le_rpow_iff_log_le (by norm_num : (0:ℝ) < 4) hY0]
    have hmul : (1/1000 : ℝ) * Real.log Y ≤ a * Real.log Y :=
      mul_le_mul_of_nonneg_right ha0 hLpos.le
    have hbig : (4 : ℝ) ≤ (1/1000 : ℝ) * Real.log Y := by nlinarith [hLbig]
    have hlog4 : Real.log 4 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4); linarith
    linarith
  set N : ℕ := ⌊Y ^ a⌋₊ with hN
  have hNle : (N : ℝ) ≤ Y ^ a := by rw [hN]; exact Nat.floor_le (Real.rpow_nonneg hY0.le a)
  have hNgt : Y ^ a - 1 < (N : ℝ) := by
    have := Nat.lt_floor_add_one (Y ^ a); rw [← hN] at this; linarith
  have hNge2 : 2 ≤ N := by
    have : (2 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  refine ⟨hNge2, ?_, ?_⟩
  · have h1 := Real.log_le_log (by linarith : (0:ℝ) < Y ^ a / 2) (by linarith : Y ^ a / 2 ≤ (N:ℝ))
    rw [Real.log_div (Real.rpow_pos_of_pos hY0 a).ne' (by norm_num : (2:ℝ) ≠ 0),
      Real.log_rpow hY0] at h1
    linarith
  · have h1 := Real.log_le_log (by
      exact_mod_cast (by omega : (0:ℕ) < N)) hNle
    rwa [Real.log_rpow hY0] at h1

lemma ceil_power_log_bounds30 (Y a : ℝ) (hY : 1 < Y)
    (ha0 : 1/1000 ≤ a) (hLbig : 10000 ≤ Real.log Y) :
    2 ≤ Nat.ceil (Y ^ a) - 1 ∧
      a * Real.log Y - Real.log 2 ≤ Real.log ((Nat.ceil (Y ^ a) - 1 : ℕ) : ℝ) ∧
      Real.log ((Nat.ceil (Y ^ a) - 1 : ℕ) : ℝ) ≤ a * Real.log Y := by
  have hY0 : 0 < Y := by linarith
  have hLpos : 0 < Real.log Y := Real.log_pos hY
  have hpow4 : (4 : ℝ) ≤ Y ^ a := by
    rw [Real.le_rpow_iff_log_le (by norm_num : (0:ℝ) < 4) hY0]
    have hmul : (1/1000 : ℝ) * Real.log Y ≤ a * Real.log Y :=
      mul_le_mul_of_nonneg_right ha0 hLpos.le
    have hbig : (4 : ℝ) ≤ (1/1000 : ℝ) * Real.log Y := by nlinarith [hLbig]
    have hlog4 : Real.log 4 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4); linarith
    linarith
  set M : ℕ := Nat.ceil (Y ^ a) with hM
  have hceil_ge : Y ^ a ≤ (M : ℝ) := by rw [hM]; exact Nat.le_ceil _
  have hceil_lt : (M : ℝ) < Y ^ a + 1 := by
    rw [hM]; exact Nat.ceil_lt_add_one (Real.rpow_nonneg hY0.le a)
  have hMpos : 1 ≤ M := by
    have : (1:ℝ) < (M:ℝ) := by linarith
    exact_mod_cast this.le
  have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
    rw [Nat.cast_sub hMpos]; norm_num
  have hNge_half : Y ^ a / 2 ≤ ((M - 1 : ℕ) : ℝ) := by rw [hcast]; linarith
  have hNle : ((M - 1 : ℕ) : ℝ) ≤ Y ^ a := by rw [hcast]; linarith
  have hNge2 : 2 ≤ M - 1 := by
    have : (2 : ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by rw [hcast]; linarith
    exact_mod_cast this
  refine ⟨hNge2, ?_, ?_⟩
  · have h1 := Real.log_le_log (by linarith : (0:ℝ) < Y ^ a / 2) hNge_half
    rw [Real.log_div (Real.rpow_pos_of_pos hY0 a).ne' (by norm_num : (2:ℝ) ≠ 0),
      Real.log_rpow hY0] at h1
    linarith
  · have h1 := Real.log_le_log (by
      have : (0:ℝ) < ((M - 1 : ℕ) : ℝ) := by
        have : (2:ℝ) ≤ ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hNge2
        linarith
      exact this) hNle
    rwa [Real.log_rpow hY0] at h1

lemma sum_Ico_inv_le_log (L V : ℕ) (hL : 2 ≤ L) (hLV : L ≤ V) :
    ∑ k ∈ Ico L V, (1:ℝ)/(k:ℝ) ≤ Real.log (V:ℝ) := by
  have hmain : ∀ n : ℕ, 2 ≤ n → (∑ k ∈ Ico 2 n, (1:ℝ)/(k:ℝ)) ≤ Real.log ((n-1:ℕ):ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ico_succ_top (by omega : 2 ≤ n)]
      have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
      have hprev : ((n-1:ℕ):ℝ) = (n:ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
      have hcast : ((n+1-1:ℕ):ℝ) = (n:ℝ) := by norm_num
      rw [hcast]
      have hlog : (1:ℝ)/(n:ℝ) ≤ Real.log (n:ℝ) - Real.log ((n-1:ℕ):ℝ) := by
        have hnpos : (0:ℝ) < n := by linarith
        have hnm1pos : (0:ℝ) < ((n-1:ℕ):ℝ) := by rw [hprev]; linarith
        have hx : 0 < (n:ℝ)/((n-1:ℕ):ℝ) := by positivity
        have h := Real.one_sub_inv_le_log_of_pos hx
        have he : 1 - ((n:ℝ)/((n-1:ℕ):ℝ))⁻¹ = 1/(n:ℝ) := by
          rw [hprev]; field_simp; ring
        rw [he, Real.log_div hnpos.ne' hnm1pos.ne'] at h
        exact h
      linarith [ih, hlog]
  have hV2 : 2 ≤ V := le_trans hL hLV
  have hsub : Ico L V ⊆ Ico 2 V := by
    intro k hk; simp only [mem_Ico] at hk ⊢; omega
  have hstep1 : ∑ k ∈ Ico L V, (1:ℝ)/(k:ℝ) ≤ ∑ k ∈ Ico 2 V, (1:ℝ)/(k:ℝ) := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro k hk _
    have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
    have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hV1 : (1:ℝ) ≤ ((V-1:ℕ):ℝ) := by
    have : 1 ≤ V - 1 := by omega
    exact_mod_cast this
  have hlogle : Real.log ((V-1:ℕ):ℝ) ≤ Real.log (V:ℝ) := by
    apply Real.log_le_log (by linarith)
    have : V - 1 ≤ V := by omega
    exact_mod_cast this
  exact le_trans hstep1 (le_trans (hmain V hV2) hlogle)

set_option maxHeartbeats 4000000 in
lemma inner_prime_approx_uniform
    (Kh Mh ε : ℝ) (hKh : 0 < Kh) (hMh : 0 < Mh) (hε : 0 < ε) (hε2 : ε ≤ 1/2000)
    (h : ℝ → ℝ → ℝ)
    (hb : ∀ z ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ), |h z.1 z.2| ≤ Mh)
    (hl : ∀ z ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ),
      ∀ w ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ),
        |h z.1 z.2 - h w.1 w.2| ≤ Kh * dist z w)
    (hc : ∀ t : ℝ, 34/99 ≤ t → t ≤ 1649/4752 →
      ContinuousOn (fun u : ℝ => h t u) (Set.Icc (3/20:ℝ) (1/5:ℝ))) :
    ∃ Cerr : ℝ, 0 < Cerr ∧ ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ t : ℝ, 34/99 + ε ≤ t → t ≤ 1649/4752 →
        |(∑ q ∈ (Ioc ⌊Y ^ (85/99 - 2*t)⌋₊ (Nat.ceil (Y ^ (85/147 - 58/49*t)) - 1)).filter Nat.Prime,
            h t (Real.log q / Real.log Y) / (q:ℝ)) -
          ∫ u in (85/99 - 2*t)..(85/147 - 58/49*t), h t u / u|
        ≤ Cerr / Real.log Y := by
  set Cerr : ℝ := 1000 * (Kh + Mh + 1) with hCerrdef
  have hCerr : 0 < Cerr := by positivity
  refine ⟨Cerr, hCerr, Real.exp (max (1000000:ℝ) (100000 / ε)), ?_⟩
  intro Y hY t ht0 ht1
  set T0 : ℝ := max (1000000:ℝ) (100000 / ε) with hT0def
  have hT0pos : 0 < T0 := by
    have : (1000000:ℝ) ≤ T0 := le_max_left _ _
    linarith
  have hY1 : 1 < Y := by
    have : (1:ℝ) < Real.exp T0 := by
      have := Real.add_one_lt_exp (x := T0) hT0pos.ne'
      linarith
    exact this.trans_le hY
  have hLle : T0 ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos T0) hY
    rwa [Real.log_exp] at h
  set L : ℝ := Real.log Y with hLdef
  have hLpos : 0 < L := by rw [hLdef]; exact Real.log_pos hY1
  have hLbig : 10000 ≤ L := by
    have : (1000000:ℝ) ≤ L := by
      rw [hLdef]; exact le_trans (le_max_left _ _) hLle
    linarith
  have hLeps : 100000 / ε ≤ L := by
    rw [hLdef]; exact le_trans (le_max_right _ _) hLle
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  set a : ℝ := 85/99 - 2*t with hadef
  set b : ℝ := 85/147 - 58/49*t with hbdef
  have ha0 : 0 < a := by rw [hadef]; linarith
  have hb0 : 0 < b := by rw [hbdef]; linarith
  have ha_range : 391/2376 ≤ a ∧ a ≤ 17/99 := by
    constructor <;> rw [hadef] <;> norm_num at * <;> nlinarith
  have hb_range : 391/2376 ≤ b ∧ b ≤ 17/99 := by
    constructor
    · have hconst : (19499/116424 : ℝ) ≤ b := by rw [hbdef]; nlinarith
      have h2 : (391/2376 : ℝ) ≤ 19499/116424 := by norm_num
      linarith
    · rw [hbdef]; nlinarith
  have hw : (40/49) * ε ≤ b - a := by
    have e : b - a = (40/49) * (t - 34/99) := by rw [hadef, hbdef]; ring
    rw [e]; nlinarith
  set Lq : ℕ := ⌊Y ^ a⌋₊ with hLqdef
  set Vq : ℕ := Nat.ceil (Y ^ b) - 1 with hVqdef
  obtain ⟨hLq2, hLqlo, hLqhi⟩ := floor_power_log_bounds30 Y a hY1 (by linarith [ha_range.1]) hLbig
  obtain ⟨hVq2, hVqlo, hVqhi⟩ := ceil_power_log_bounds30 Y b hY1 (by linarith [hb_range.1]) hLbig
  have hLqpos : (0:ℝ) < Lq := by exact_mod_cast (by omega : 0 < Lq)
  have hVqpos : (0:ℝ) < Vq := by exact_mod_cast (by omega : 0 < Vq)
  have hLV : Lq ≤ Vq := by
    have hsep : Real.log (Lq:ℝ) < Real.log (Vq:ℝ) := by
      have h1 : b * L - Real.log 2 ≤ Real.log (Vq:ℝ) := by rw [hLdef]; exact hVqlo
      have h2 : Real.log (Lq:ℝ) ≤ a * L := by rw [hLdef]; exact hLqhi
      have h3 : Real.log 2 < (b - a) * L := by
        have hcoef : (0:ℝ) < (40/49) * ε := by positivity
        have hm := mul_le_mul_of_nonneg_left hLeps hcoef.le
        have he : (40/49) * ε * (100000 / ε) = 4000000 / 49 := by field_simp [hε.ne']; norm_num
        rw [he] at hm
        have hmul := mul_le_mul_of_nonneg_left hw hLpos.le
        nlinarith [hlog2le, hm, hmul]
      linarith
    by_contra h
    push_neg at h
    have : Real.log (Vq:ℝ) ≤ Real.log (Lq:ℝ) :=
      Real.log_le_log hVqpos (by exact_mod_cast le_of_lt h)
    linarith
  have hR1 : Real.log (Real.log (Vq:ℝ)) - Real.log (Real.log (Lq:ℝ)) ≤ 1 := by
    have hlogLq_pos : 0 < Real.log (Lq:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Lq))
    have hlogVq_pos : 0 < Real.log (Vq:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Vq))
    rw [← Real.log_div hlogVq_pos.ne' hlogLq_pos.ne']
    have hmargin : (3/20) * L + Real.log 2 ≤ (391/2376) * L := by
      have hc1 : (391/2376 - 3/20 : ℝ) ≥ 1/1000 := by norm_num
      have h1 : (1/1000 : ℝ) * L ≥ 1 := by nlinarith [hLbig]
      nlinarith [hc1, hLpos, h1, hlog2le]
    have hratio : Real.log (Vq:ℝ) / Real.log (Lq:ℝ) ≤ 340/297 := by
      rw [div_le_iff₀ hlogLq_pos]
      have h2 : a * L - Real.log 2 ≤ Real.log (Lq:ℝ) := by rw [hLdef]; exact hLqlo
      have hmul : (391/2376) * L ≤ a * L := mul_le_mul_of_nonneg_right ha_range.1 hLpos.le
      have hlo : (3/20) * L ≤ Real.log (Lq:ℝ) := by linarith
      have h2' : Real.log (Vq:ℝ) ≤ b * L := by rw [hLdef]; exact hVqhi
      have hbmul : b * L ≤ (17/99) * L := mul_le_mul_of_nonneg_right hb_range.2 hLpos.le
      have hhi : Real.log (Vq:ℝ) ≤ (17/99) * L := by linarith
      have heq : (3/20) * L * (340/297) = (17/99) * L := by ring
      have hcoefpos : (0:ℝ) ≤ 340/297 := by norm_num
      nlinarith [mul_le_mul_of_nonneg_left hlo hcoefpos, hhi, heq]
    have hsmall : Real.log (340/297) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 340/297)]
      have := Real.exp_one_gt_d9
      norm_num at this ⊢
      linarith
    have := Real.log_le_log (by positivity : (0:ℝ) < Real.log (Vq:ℝ) / Real.log (Lq:ℝ)) hratio
    linarith
  have hu_mem : ∀ x ∈ Set.Icc (Lq:ℝ) (Vq:ℝ), Real.log x / L ∈ Set.Icc (3/20:ℝ) (1/5:ℝ) := by
    intro x hx
    have hxpos : 0 < x := by linarith [hLqpos, hx.1]
    have hmargin : (3/20) * L + Real.log 2 ≤ (391/2376) * L := by
      have hc1 : (391/2376 - 3/20 : ℝ) ≥ 1/1000 := by norm_num
      have h1 : (1/1000 : ℝ) * L ≥ 1 := by nlinarith [hLbig]
      nlinarith [hc1, hLpos, h1, hlog2le]
    have hlogx_lo : (3/20) * L ≤ Real.log x := by
      have h1 : Real.log (Lq:ℝ) ≤ Real.log x := Real.log_le_log hLqpos hx.1
      have h2 : a * L - Real.log 2 ≤ Real.log (Lq:ℝ) := by rw [hLdef]; exact hLqlo
      have hmul : (391/2376) * L ≤ a * L := mul_le_mul_of_nonneg_right ha_range.1 hLpos.le
      linarith
    have hlogx_hi : Real.log x ≤ (1/5) * L := by
      have h1 : Real.log x ≤ Real.log (Vq:ℝ) := Real.log_le_log hxpos hx.2
      have h2 : Real.log (Vq:ℝ) ≤ b * L := by rw [hLdef]; exact hVqhi
      have hbmul : b * L ≤ (17/99) * L := mul_le_mul_of_nonneg_right hb_range.2 hLpos.le
      have hle : (17/99 : ℝ) ≤ 1/5 := by norm_num
      have := mul_le_mul_of_nonneg_right hle hLpos.le
      linarith
    constructor
    · rw [le_div_iff₀ hLpos]; linarith
    · rw [div_le_iff₀ hLpos]; linarith
  let G : ℝ → ℝ := fun x => h t (Real.log x / L)
  have hGbound : ∀ x ∈ Set.Icc (Lq:ℝ) (Vq:ℝ), |G x| ≤ Mh := by
    intro x hx
    exact hb (t, Real.log x / L) ⟨⟨by linarith, ht1⟩, hu_mem x hx⟩
  have hGlip : ∀ x ∈ Set.Icc (Lq:ℝ) (Vq:ℝ), ∀ y ∈ Set.Icc (Lq:ℝ) (Vq:ℝ),
      |G x - G y| ≤ (Kh / (L * (Lq:ℝ))) * |x - y| := by
    intro x hx y hy
    have hz : (t, Real.log x / L) ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ) :=
      ⟨⟨by linarith, ht1⟩, hu_mem x hx⟩
    have hw' : (t, Real.log y / L) ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ) :=
      ⟨⟨by linarith, ht1⟩, hu_mem y hy⟩
    have h := hl (t, Real.log x / L) hz (t, Real.log y / L) hw'
    have hdist : dist (t, Real.log x / L) (t, Real.log y / L) =
        |Real.log x / L - Real.log y / L| := by
      rw [Prod.dist_eq]; simp [Real.dist_eq, dist_self]
    rw [hdist] at h
    have hlog : |Real.log x / L - Real.log y / L| ≤ |x - y| / (L * (Lq:ℝ)) := by
      rw [← sub_div, abs_div, abs_of_pos hLpos]
      have h1 := abs_log_sub_le_div hLqpos hx.1 hy.1
      calc |Real.log x - Real.log y| / L ≤ (|x - y| / (Lq:ℝ)) / L :=
            div_le_div_of_nonneg_right h1 hLpos.le
        _ = |x - y| / (L * (Lq:ℝ)) := by field_simp
    calc |G x - G y| ≤ Kh * |Real.log x / L - Real.log y / L| := h
      _ ≤ Kh * (|x - y| / (L * (Lq:ℝ))) := by gcongr
      _ = (Kh / (L * (Lq:ℝ))) * |x - y| := by field_simp
  have hvar : ∑ k ∈ Ico Lq Vq, |G ((k+1:ℕ):ℝ) - G (k:ℝ)| ≤ Kh := by
    have hterm : ∀ k ∈ Ico Lq Vq,
        |G ((k+1:ℕ):ℝ) - G (k:ℝ)| ≤ Kh * (1 / ((k:ℝ) * L)) := by
      intro k hk
      have hkL : Lq ≤ k := (mem_Ico.mp hk).1
      have hkV : k < Vq := (mem_Ico.mp hk).2
      have hk2 : 2 ≤ k := by omega
      have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hk_mem : (k:ℝ) ∈ Set.Icc (Lq:ℝ) (Vq:ℝ) :=
        ⟨by exact_mod_cast hkL, by exact_mod_cast (by omega : k ≤ Vq)⟩
      have hk1_mem : (((k+1:ℕ):ℝ)) ∈ Set.Icc (Lq:ℝ) (Vq:ℝ) :=
        ⟨by exact_mod_cast (by omega : Lq ≤ k+1), by exact_mod_cast (by omega : k+1 ≤ Vq)⟩
      have hz : (t, Real.log ((k+1:ℕ):ℝ) / L) ∈
          Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ) :=
        ⟨⟨by linarith, ht1⟩, hu_mem _ hk1_mem⟩
      have hw' : (t, Real.log (k:ℝ) / L) ∈
          Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ) :=
        ⟨⟨by linarith, ht1⟩, hu_mem _ hk_mem⟩
      have hstep := hl (t, Real.log ((k+1:ℕ):ℝ) / L) hz (t, Real.log (k:ℝ) / L) hw'
      have hdist : dist (t, Real.log ((k+1:ℕ):ℝ) / L) (t, Real.log (k:ℝ) / L) =
          |Real.log ((k+1:ℕ):ℝ) / L - Real.log (k:ℝ) / L| := by
        rw [Prod.dist_eq]; simp [Real.dist_eq, dist_self]
      rw [hdist] at hstep
      have hlogdiff : Real.log ((k+1:ℕ):ℝ) - Real.log (k:ℝ) ≤ 1/(k:ℝ) := by
        have hcast : ((k+1:ℕ):ℝ) = (k:ℝ)+1 := by push_cast; ring
        rw [hcast]
        have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((k:ℝ)+1)/k by positivity)
        rw [Real.log_div (by positivity) hkpos.ne'] at h
        have he : ((k:ℝ)+1)/k - 1 = 1/k := by field_simp; ring
        linarith
      have hlogdiff_nn : 0 ≤ Real.log ((k+1:ℕ):ℝ) - Real.log (k:ℝ) := by
        have := Real.log_le_log hkpos (show (k:ℝ) ≤ ((k+1:ℕ):ℝ) by push_cast; linarith)
        linarith
      have habs : |Real.log ((k+1:ℕ):ℝ)/L - Real.log (k:ℝ)/L| ≤ 1/((k:ℝ)*L) := by
        rw [← sub_div, abs_div, abs_of_pos hLpos]
        have h1 : |Real.log ((k+1:ℕ):ℝ) - Real.log (k:ℝ)| ≤ 1/(k:ℝ) := by
          rw [abs_of_nonneg hlogdiff_nn]; exact hlogdiff
        calc |Real.log ((k+1:ℕ):ℝ) - Real.log (k:ℝ)| / L
            ≤ (1/(k:ℝ)) / L := div_le_div_of_nonneg_right h1 hLpos.le
          _ = 1/((k:ℝ)*L) := by field_simp
      calc |G ((k+1:ℕ):ℝ) - G (k:ℝ)|
          = |h t (Real.log ((k+1:ℕ):ℝ)/L) - h t (Real.log (k:ℝ)/L)| := rfl
        _ ≤ Kh * |Real.log ((k+1:ℕ):ℝ)/L - Real.log (k:ℝ)/L| := hstep
        _ ≤ Kh * (1/((k:ℝ)*L)) := by gcongr
    have hsum := sum_le_sum hterm
    have hharm : ∑ k ∈ Ico Lq Vq, 1 / ((k:ℝ) * L) ≤ 1 := by
      have h1 : ∑ k ∈ Ico Lq Vq, 1 / ((k:ℝ) * L) = (1/L) * ∑ k ∈ Ico Lq Vq, 1/(k:ℝ) := by
        rw [Finset.mul_sum]; apply sum_congr rfl; intro k _; field_simp [hLpos.ne']
      rw [h1]
      have h2 := sum_Ico_inv_le_log Lq Vq (by omega) hLV
      have h3 : Real.log (Vq:ℝ) ≤ L := by
        have h4 : Real.log (Vq:ℝ) ≤ b * L := by rw [hLdef]; exact hVqhi
        have h5 : b * L ≤ 1 * L := mul_le_mul_of_nonneg_right (by linarith) hLpos.le
        linarith
      have := mul_le_mul_of_nonneg_left (le_trans h2 h3) (by positivity : (0:ℝ) ≤ 1/L)
      calc (1/L) * ∑ k ∈ Ico Lq Vq, 1/(k:ℝ) ≤ (1/L) * L := by
            simpa using this
        _ = 1 := by field_simp
    calc ∑ k ∈ Ico Lq Vq, |G ((k+1:ℕ):ℝ) - G (k:ℝ)|
        ≤ ∑ k ∈ Ico Lq Vq, Kh * (1 / ((k:ℝ) * L)) := hsum
      _ = Kh * (∑ k ∈ Ico Lq Vq, 1 / ((k:ℝ) * L)) := by rw [Finset.mul_sum]
      _ ≤ Kh * 1 := by gcongr
      _ = Kh := by ring
  have habel := prime_sum_abel_approx Lq Vq (by omega) hLV G Mh (Kh / (L * (Lq:ℝ))) Kh
    hMh.le (by positivity) hKh.le hGbound hGlip hvar hR1
  -- rewrite Abel main integral via substitution
  have huIcc : Set.uIcc (Lq:ℝ) (Vq:ℝ) = Set.Icc (Lq:ℝ) (Vq:ℝ) :=
    Set.uIcc_of_le (by exact_mod_cast hLV)
  have hsubst := integral_log_subst_h (fun u => h t u) L hLpos (Lq:ℝ) (Vq:ℝ)
    (by exact_mod_cast (by omega : 1 < Lq)) (by exact_mod_cast hLV)
    (by
      apply (hc t (by linarith) ht1).mono
      intro u hu
      have hLqmem : Real.log (Lq:ℝ) / L ∈ Set.Icc (3/20:ℝ) (1/5:ℝ) := by
        constructor
        · have h2 : a * L - Real.log 2 ≤ Real.log (Lq:ℝ) := by rw [hLdef]; exact hLqlo
          have hmul : (391/2376) * L ≤ a * L := mul_le_mul_of_nonneg_right ha_range.1 hLpos.le
          have hmargin : (3/20) * L + Real.log 2 ≤ (391/2376) * L := by
            have hc1 : (391/2376 - 3/20 : ℝ) ≥ 1/1000 := by norm_num
            have h1 : (1/1000 : ℝ) * L ≥ 1 := by nlinarith [hLbig]
            nlinarith [hc1, hLpos, h1, hlog2le]
          rw [le_div_iff₀ hLpos]; linarith
        · have h2 : Real.log (Lq:ℝ) ≤ a * L := by rw [hLdef]; exact hLqhi
          have hmul : a * L ≤ (17/99) * L := mul_le_mul_of_nonneg_right ha_range.2 hLpos.le
          rw [div_le_iff₀ hLpos]
          have hle : (17/99 : ℝ) ≤ 1/5 := by norm_num
          nlinarith [mul_le_mul_of_nonneg_right hle hLpos.le]
      have hVqmem : Real.log (Vq:ℝ) / L ∈ Set.Icc (3/20:ℝ) (1/5:ℝ) := by
        constructor
        · have h2 : b * L - Real.log 2 ≤ Real.log (Vq:ℝ) := by rw [hLdef]; exact hVqlo
          have hmul : (391/2376) * L ≤ b * L := mul_le_mul_of_nonneg_right hb_range.1 hLpos.le
          have hmargin : (3/20) * L + Real.log 2 ≤ (391/2376) * L := by
            have hc1 : (391/2376 - 3/20 : ℝ) ≥ 1/1000 := by norm_num
            have h1 : (1/1000 : ℝ) * L ≥ 1 := by nlinarith [hLbig]
            nlinarith [hc1, hLpos, h1, hlog2le]
          rw [le_div_iff₀ hLpos]; linarith
        · have h2 : Real.log (Vq:ℝ) ≤ b * L := by rw [hLdef]; exact hVqhi
          have hmul : b * L ≤ (17/99) * L := mul_le_mul_of_nonneg_right hb_range.2 hLpos.le
          rw [div_le_iff₀ hLpos]
          have hle : (17/99 : ℝ) ≤ 1/5 := by norm_num
          nlinarith [mul_le_mul_of_nonneg_right hle hLpos.le]
      rw [Set.mem_uIcc] at hu
      rcases hu with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
        constructor <;> linarith [hLqmem.1, hLqmem.2, hVqmem.1, hVqmem.2, h1, h2])
  -- integral comparison to a..b
  have hint_diff : |(∫ u in (Real.log (Lq:ℝ) / L)..(Real.log (Vq:ℝ) / L), h t u / u) -
      ∫ u in a..b, h t u / u| ≤ (20 * Mh / 3) * (|Real.log (Lq:ℝ)/L - a| + |Real.log (Vq:ℝ)/L - b|) := by
    let H : ℝ → ℝ := fun u => h t u / u
    have hHcont : ContinuousOn H (Set.Icc (3/20:ℝ) (1/5:ℝ)) := by
      apply ContinuousOn.div (hc t (by linarith) ht1) continuousOn_id
      intro u hu; exact (by linarith [hu.1] : u ≠ 0)
    have hHbound : ∀ u ∈ Set.Icc (3/20:ℝ) (1/5:ℝ), |H u| ≤ 20*Mh/3 := by
      intro u hu
      have huB : (t, u) ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) ×ˢ Set.Icc (3/20:ℝ) (1/5:ℝ) :=
        ⟨⟨by linarith, ht1⟩, hu⟩
      have h1 := hb (t, u) huB
      have hu0 : (3/20:ℝ) ≤ u := hu.1
      dsimp [H]
      rw [abs_div, abs_of_pos (by linarith : 0 < u)]
      have := div_le_div_of_nonneg_right h1 (by linarith : (0:ℝ) ≤ u)
      calc |h t u| / u ≤ Mh / (3/20) := by
            have h2 : |h t u| / u ≤ Mh / u := div_le_div_of_nonneg_right h1 (by linarith)
            have h3 : Mh / u ≤ Mh / (3/20) := by
              apply div_le_div_of_nonneg_left hMh.le (by linarith) hu0
            linarith
        _ = 20 * Mh / 3 := by field_simp
    have hLq_range : (3/20:ℝ) ≤ Real.log (Lq:ℝ)/L ∧ Real.log (Lq:ℝ)/L ≤ 1/5 := by
      constructor
      · have h2 : a * L - Real.log 2 ≤ Real.log (Lq:ℝ) := by rw [hLdef]; exact hLqlo
        have hmul : (391/2376) * L ≤ a * L := mul_le_mul_of_nonneg_right ha_range.1 hLpos.le
        have hmargin : (3/20) * L + Real.log 2 ≤ (391/2376) * L := by
          have hc1 : (391/2376 - 3/20 : ℝ) ≥ 1/1000 := by norm_num
          have h1 : (1/1000 : ℝ) * L ≥ 1 := by nlinarith [hLbig]
          nlinarith [hc1, hLpos, h1, hlog2le]
        rw [le_div_iff₀ hLpos]; linarith
      · have h2 : Real.log (Lq:ℝ) ≤ a * L := by rw [hLdef]; exact hLqhi
        have hmul : a * L ≤ (17/99) * L := mul_le_mul_of_nonneg_right ha_range.2 hLpos.le
        rw [div_le_iff₀ hLpos]
        have hle : (17/99 : ℝ) ≤ 1/5 := by norm_num
        nlinarith [mul_le_mul_of_nonneg_right hle hLpos.le]
    have hVq_range : (3/20:ℝ) ≤ Real.log (Vq:ℝ)/L ∧ Real.log (Vq:ℝ)/L ≤ 1/5 := by
      constructor
      · have h2 : b * L - Real.log 2 ≤ Real.log (Vq:ℝ) := by rw [hLdef]; exact hVqlo
        have hmul : (391/2376) * L ≤ b * L := mul_le_mul_of_nonneg_right hb_range.1 hLpos.le
        have hmargin : (3/20) * L + Real.log 2 ≤ (391/2376) * L := by
          have hc1 : (391/2376 - 3/20 : ℝ) ≥ 1/1000 := by norm_num
          have h1 : (1/1000 : ℝ) * L ≥ 1 := by nlinarith [hLbig]
          nlinarith [hc1, hLpos, h1, hlog2le]
        rw [le_div_iff₀ hLpos]; linarith
      · have h2 : Real.log (Vq:ℝ) ≤ b * L := by rw [hLdef]; exact hVqhi
        have hmul : b * L ≤ (17/99) * L := mul_le_mul_of_nonneg_right hb_range.2 hLpos.le
        rw [div_le_iff₀ hLpos]
        have hle : (17/99 : ℝ) ≤ 1/5 := by norm_num
        nlinarith [mul_le_mul_of_nonneg_right hle hLpos.le]
    have ha_range2 : (3/20:ℝ) ≤ a ∧ a ≤ 1/5 := by constructor <;> linarith [ha_range]
    have hb_range2 : (3/20:ℝ) ≤ b ∧ b ≤ 1/5 := by constructor <;> linarith [hb_range]
    have hint1 : IntervalIntegrable H MeasureTheory.volume (Real.log (Lq:ℝ)/L) (Real.log (Vq:ℝ)/L) :=
      (hHcont.mono (by
        intro u hu
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> constructor <;> linarith [hLq_range.1,hLq_range.2,hVq_range.1,hVq_range.2])).intervalIntegrable
    have hint2 : IntervalIntegrable H MeasureTheory.volume a b :=
      (hHcont.mono (by
        intro u hu
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> constructor <;> linarith [ha_range2.1,ha_range2.2,hb_range2.1,hb_range2.2])).intervalIntegrable
    have hint3 : IntervalIntegrable H MeasureTheory.volume (Real.log (Lq:ℝ)/L) a :=
      (hHcont.mono (by
        intro u hu
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> constructor <;> linarith [hLq_range.1,hLq_range.2,ha_range2.1,ha_range2.2])).intervalIntegrable
    have hint4 : IntervalIntegrable H MeasureTheory.volume (Real.log (Vq:ℝ)/L) b :=
      (hHcont.mono (by
        intro u hu
        rw [Set.mem_uIcc] at hu
        rcases hu with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> constructor <;> linarith [hVq_range.1,hVq_range.2,hb_range2.1,hb_range2.2])).intervalIntegrable
    have hcom := intervalIntegral.integral_interval_sub_interval_comm'
      (f := H) hint1 hint2 hint3
    have hbd1 : |∫ u in Real.log (Lq:ℝ)/L..a, H u| ≤ (20*Mh/3) * |Real.log (Lq:ℝ)/L - a| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := Real.log (Lq:ℝ)/L) (b := a)
        (C := 20*Mh/3) (f := H) (fun u hu => by
          have hu' : u ∈ Set.Icc (3/20:ℝ) (1/5:ℝ) := by
            rw [Set.mem_uIoc] at hu
            rcases hu with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
              constructor <;> linarith [h1, h2, hLq_range.1, hLq_range.2, ha_range2.1, ha_range2.2]
          simpa [Real.norm_eq_abs] using hHbound u hu')
      rw [Real.norm_eq_abs] at h
      simpa [abs_sub_comm] using h
    have hbd2 : |∫ u in b..Real.log (Vq:ℝ)/L, H u| ≤ (20*Mh/3) * |Real.log (Vq:ℝ)/L - b| := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := Real.log (Vq:ℝ)/L)
        (C := 20*Mh/3) (f := H) (fun u hu => by
          have hu' : u ∈ Set.Icc (3/20:ℝ) (1/5:ℝ) := by
            rw [Set.mem_uIoc] at hu
            rcases hu with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;>
              constructor <;> linarith [h1, h2, hVq_range.1, hVq_range.2, hb_range2.1, hb_range2.2]
          simpa [Real.norm_eq_abs] using hHbound u hu')
      rw [Real.norm_eq_abs] at h
      simpa [abs_sub_comm] using h
    rw [hcom]
    have hneg : (∫ u in a..(Real.log (Lq:ℝ)/L), H u) =
        - ∫ u in (Real.log (Lq:ℝ)/L)..a, H u := intervalIntegral.integral_symm _ _
    rw [hneg, sub_eq_add_neg, neg_neg]
    have htri2 := abs_add_le (∫ u in b..Real.log (Vq:ℝ)/L, H u)
      (∫ u in Real.log (Lq:ℝ)/L..a, H u)
    linarith [htri2, hbd1, hbd2]
  have hlogLq_pos : 0 < Real.log (Lq:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Lq))
  have hlogLq_ge : (4/25) * L ≤ Real.log (Lq:ℝ) := by
    have h2 : a * L - Real.log 2 ≤ Real.log (Lq:ℝ) := by rw [hLdef]; exact hLqlo
    have hmul : (391/2376) * L ≤ a * L := mul_le_mul_of_nonneg_right ha_range.1 hLpos.le
    have hmargin : (4/25) * L + Real.log 2 ≤ (391/2376) * L := by
      have hc1 : (391/2376 - 4/25 : ℝ) ≥ 1/1000 := by norm_num
      have h1 : (1/1000 : ℝ) * L ≥ 1 := by nlinarith [hLbig]
      nlinarith [hc1, hLpos, h1, hlog2le]
    linarith
  have habel_bound : |(∑ q ∈ (Ioc Lq Vq).filter Nat.Prime, G (q:ℝ) / (q:ℝ)) -
      (∫ x in (Lq:ℝ)..(Vq:ℝ), G x / (x * Real.log x))| ≤
      15 / Real.log (Lq:ℝ) * (Mh + Kh) + Kh / (L * (Lq:ℝ)) := habel
  have habel_tight : 15 / Real.log (Lq:ℝ) * (Mh + Kh) + Kh / (L * (Lq:ℝ)) ≤
      (375/4) * (Mh + Kh) / L + Kh / L := by
    have h1 : 15 / Real.log (Lq:ℝ) ≤ 15 / ((4/25) * L) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity) hlogLq_ge
    have h2 : 15 / ((4/25) * L) * (Mh + Kh) = (375/4) * (Mh + Kh) / L := by field_simp; ring
    have h3 : Kh / (L * (Lq:ℝ)) ≤ Kh / L := by
      have hLq2' : 2 ≤ Lq := by rw [hLqdef]; exact hLq2
      have h1le : (1:ℝ) ≤ (Lq:ℝ) := by exact_mod_cast (by omega : 1 ≤ Lq)
      have hm : L * 1 ≤ L * (Lq:ℝ) := mul_le_mul_of_nonneg_left h1le hLpos.le
      exact div_le_div_of_nonneg_left hKh.le hLpos (by simpa using hm)
    have h5 : 15 / Real.log (Lq:ℝ) * (Mh + Kh) ≤ (375/4) * (Mh + Kh) / L := by
      have := mul_le_mul_of_nonneg_right h1 (by linarith [hMh, hKh] : 0 ≤ Mh + Kh)
      calc 15 / Real.log (Lq:ℝ) * (Mh + Kh) ≤ 15 / ((4/25) * L) * (Mh + Kh) := this
        _ = (375/4) * (Mh + Kh) / L := by field_simp; ring
    linarith
  have hlogLq_ge2 : 15 / Real.log (Lq:ℝ) * (Mh + Kh) + Kh / (L * (Lq:ℝ)) ≤ Cerr / L := by
    refine le_trans habel_tight ?_
    rw [hCerrdef, ← add_div]
    apply div_le_div_of_nonneg_right _ hLpos.le
    nlinarith [hKh, hMh]
  have hsubst' : (∫ x in (Lq:ℝ)..(Vq:ℝ), G x / (x * Real.log x)) =
      ∫ u in (Real.log (Lq:ℝ) / L)..(Real.log (Vq:ℝ) / L), h t u / u := by
    simpa [G] using hsubst
  have hend : |Real.log (Lq:ℝ)/L - a| + |Real.log (Vq:ℝ)/L - b| ≤ 2 * Real.log 2 / L := by
    have e1 : |Real.log (Lq:ℝ)/L - a| ≤ Real.log 2 / L := by
      have h2 : a * L - Real.log 2 ≤ Real.log (Lq:ℝ) := by rw [hLdef]; exact hLqlo
      have h3 : Real.log (Lq:ℝ) ≤ a * L := by rw [hLdef]; exact hLqhi
      have h4 : -Real.log 2 ≤ Real.log (Lq:ℝ) - a * L := by linarith
      have h5 : Real.log (Lq:ℝ) - a * L ≤ 0 := by linarith
      rw [show Real.log (Lq:ℝ)/L - a = (Real.log (Lq:ℝ) - a*L)/L by field_simp]
      rw [abs_div, abs_of_pos hLpos]
      have h6 : |Real.log (Lq:ℝ) - a*L| ≤ Real.log 2 := by
        rw [abs_of_nonpos h5]; linarith
      exact div_le_div_of_nonneg_right h6 hLpos.le
    have e2 : |Real.log (Vq:ℝ)/L - b| ≤ Real.log 2 / L := by
      have h2 : b * L - Real.log 2 ≤ Real.log (Vq:ℝ) := by rw [hLdef]; exact hVqlo
      have h3 : Real.log (Vq:ℝ) ≤ b * L := by rw [hLdef]; exact hVqhi
      have h4 : -Real.log 2 ≤ Real.log (Vq:ℝ) - b * L := by linarith
      have h5 : Real.log (Vq:ℝ) - b * L ≤ 0 := by linarith
      rw [show Real.log (Vq:ℝ)/L - b = (Real.log (Vq:ℝ) - b*L)/L by field_simp]
      rw [abs_div, abs_of_pos hLpos]
      have h6 : |Real.log (Vq:ℝ) - b*L| ≤ Real.log 2 := by
        rw [abs_of_nonpos h5]; linarith
      exact div_le_div_of_nonneg_right h6 hLpos.le
    calc |Real.log (Lq:ℝ)/L - a| + |Real.log (Vq:ℝ)/L - b|
        ≤ Real.log 2 / L + Real.log 2 / L := add_le_add e1 e2
      _ = 2 * Real.log 2 / L := by field_simp; ring
  have hint_bound : |(∫ u in (Real.log (Lq:ℝ)/L)..(Real.log (Vq:ℝ)/L), h t u / u) -
      ∫ u in a..b, h t u / u| ≤ (40 * Mh) / (3 * L) := by
    have h1 := hint_diff
    have h2 : (20 * Mh / 3) * (|Real.log (Lq:ℝ)/L - a| + |Real.log (Vq:ℝ)/L - b|)
        ≤ (20 * Mh / 3) * (2 * Real.log 2 / L) := by
      apply mul_le_mul_of_nonneg_left hend (by positivity)
    have h3 : (20 * Mh / 3) * (2 * Real.log 2 / L) ≤ (40 * Mh) / (3 * L) := by
      have he : (20 * Mh / 3) * (2 * Real.log 2 / L) = (40 * Mh / 3) * Real.log 2 / L := by ring
      have he2 : (40 * Mh) / (3 * L) = (40 * Mh / 3) / L := by ring
      rw [he, he2]
      have hmul2 : (40 * Mh / 3) * Real.log 2 ≤ 40 * Mh / 3 := by nlinarith [hlog2le, hMh]
      exact div_le_div_of_nonneg_right hmul2 hLpos.le
    linarith
  -- conclude
  have hsum_eq : (∑ q ∈ (Ioc Lq Vq).filter Nat.Prime, G (q:ℝ)/(q:ℝ)) =
      ∑ q ∈ (Ioc ⌊Y ^ (85/99 - 2*t)⌋₊ (Nat.ceil (Y ^ (85/147 - 58/49*t)) - 1)).filter Nat.Prime,
        h t (Real.log q / Real.log Y) / (q:ℝ) := by
    dsimp [G]
  have hfinal : |(∑ q ∈ (Ioc ⌊Y ^ (85/99 - 2*t)⌋₊ (Nat.ceil (Y ^ (85/147 - 58/49*t)) - 1)).filter Nat.Prime,
        h t (Real.log q / Real.log Y) / (q:ℝ)) -
      ∫ u in a..b, h t u / u| ≤ Cerr / L := by
    have heq : (∑ q ∈ (Ioc Lq Vq).filter Nat.Prime, G (q:ℝ)/(q:ℝ)) -
        ∫ u in a..b, h t u / u =
        ((∑ q ∈ (Ioc Lq Vq).filter Nat.Prime, G (q:ℝ)/(q:ℝ)) -
          ∫ u in (Real.log (Lq:ℝ)/L)..(Real.log (Vq:ℝ)/L), h t u / u) +
        ((∫ u in (Real.log (Lq:ℝ)/L)..(Real.log (Vq:ℝ)/L), h t u / u) -
          ∫ u in a..b, h t u / u) := by ring
    have hA : |(∑ q ∈ (Ioc Lq Vq).filter Nat.Prime, G (q:ℝ)/(q:ℝ)) -
        ∫ u in (Real.log (Lq:ℝ)/L)..(Real.log (Vq:ℝ)/L), h t u / u| ≤
        (375/4) * (Mh + Kh) / L + Kh / L := by
      rw [← hsubst']
      exact le_trans habel_bound habel_tight
    have hB : |(∫ u in (Real.log (Lq:ℝ)/L)..(Real.log (Vq:ℝ)/L), h t u / u) -
        ∫ u in a..b, h t u / u| ≤ 40 * Mh / (3 * L) := hint_bound
    have hcombo :
        |(∑ q ∈ (Ioc Lq Vq).filter Nat.Prime, G (q:ℝ)/(q:ℝ)) -
          ∫ u in (Real.log (Lq:ℝ)/L)..(Real.log (Vq:ℝ)/L), h t u / u| +
        |(∫ u in (Real.log (Lq:ℝ)/L)..(Real.log (Vq:ℝ)/L), h t u / u) -
          ∫ u in a..b, h t u / u| ≤ Cerr / L := by
      rw [hCerrdef]
      calc |(∑ q ∈ (Ioc Lq Vq).filter Nat.Prime, G (q:ℝ)/(q:ℝ)) -
            ∫ u in (Real.log (Lq:ℝ)/L)..(Real.log (Vq:ℝ)/L), h t u / u| +
          |(∫ u in (Real.log (Lq:ℝ)/L)..(Real.log (Vq:ℝ)/L), h t u / u) -
            ∫ u in a..b, h t u / u|
          ≤ ((375/4) * (Mh + Kh) / L + Kh / L) + (40 * Mh / (3 * L)) := add_le_add hA hB
        _ = ((375/4) * (Mh + Kh) + Kh + 40 * Mh / 3) / L := by field_simp
        _ ≤ 1000 * (Kh + Mh + 1) / L := by
            apply div_le_div_of_nonneg_right _ hLpos.le
            nlinarith [hKh, hMh]
    rw [← hsum_eq, heq]
    exact le_trans (abs_add_le _ _) hcombo
  simpa [hLdef] using hfinal


lemma abs_interval_integrals_diff_le {f : ℝ → ℝ} {B lo hi a b c d : ℝ}
    (ha : lo ≤ a) (ha' : a ≤ hi) (hb : lo ≤ b) (hb' : b ≤ hi)
    (hc : lo ≤ c) (hc' : c ≤ hi) (hd : lo ≤ d) (hd' : d ≤ hi)
    (hB : 0 ≤ B) (hcont : ContinuousOn f (Set.Icc lo hi))
    (hbd : ∀ x ∈ Set.Icc lo hi, |f x| ≤ B) :
    |(∫ x in a..b, f x) - (∫ x in c..d, f x)| ≤ B * (|b - d| + |a - c|) := by
  have hint : ∀ p q, lo ≤ p → p ≤ hi → lo ≤ q → q ≤ hi →
      IntervalIntegrable f MeasureTheory.volume p q := by
    intro p q hp hq hp2 hq2
    have hsub : Set.uIcc p q ⊆ Set.Icc lo hi := by
      intro x hx; rw [Set.mem_uIcc] at hx
      rcases hx with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> constructor <;> linarith
    exact (hcont.mono hsub).intervalIntegrable
  have hcomm := intervalIntegral.integral_interval_sub_interval_comm'
    (f := f) (hint a b ha ha' hb hb') (hint c d hc hc' hd hd') (hint a c ha ha' hc hc')
  have hbound : ∀ p q, lo ≤ p → p ≤ hi → lo ≤ q → q ≤ hi →
      |∫ x in p..q, f x| ≤ B * |q - p| := by
    intro p q hp hp2 hq hq2
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (C := B) (f := f)
      (fun x hx => by
        have hx' : x ∈ Set.Icc lo hi :=
          uIoc_subset_Icc_30 ⟨hp, hp2⟩ ⟨hq, hq2⟩ hx
        simpa [Real.norm_eq_abs] using hbd x hx')
    rwa [Real.norm_eq_abs] at h
  rw [hcomm]
  have h1 := hbound d b hd hd' hb hb'
  have h2 := hbound c a hc hc' ha ha'
  have htri : |(∫ x in d..b, f x) - (∫ x in c..a, f x)| ≤
      |∫ x in d..b, f x| + |∫ x in c..a, f x| := by
    have := abs_add_le (∫ x in d..b, f x) (-(∫ x in c..a, f x))
    simpa [sub_eq_add_neg] using this
  linarith [htri, h1, h2]

set_option maxHeartbeats 4000000 in
lemma outer_prime_approx (ε : ℝ) (hε : 0 < ε) (hε2 : ε ≤ 1/2000) :
    ∃ C : ℝ, 0 < C ∧ ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      |(∑ p ∈ (Ioc ⌊Y ^ (34/99 + ε)⌋₊ ⌊Y ^ (1649/4752 : ℝ)⌋₊).filter Nat.Prime,
            (Real.log p / Real.log Y) * inner30 (Real.log p / Real.log Y) / (p:ℝ)) -
        ∫ t in (34/99 + ε)..(1649/4752), inner30 t| ≤ C / Real.log Y := by
  obtain ⟨B, C1, hBpos, hC1pos, hBbound, hClip⟩ := inner30_product_lipschitz
  let Cerr : ℝ := 50 * (B + C1 + 1)
  refine ⟨Cerr, by positivity, Real.exp (max (1000000:ℝ) (100000 / ε)), ?_⟩
  intro Y hY
  have hY1 : 1 < Y := by
    have hpos : 0 < max (1000000:ℝ) (100000 / ε) := by
      have : (1000000:ℝ) ≤ max 1000000 (100000/ε) := le_max_left _ _
      linarith
    have : (1:ℝ) < Real.exp (max (1000000:ℝ) (100000 / ε)) := by
      have := Real.add_one_lt_exp (x := max (1000000:ℝ) (100000 / ε)) hpos.ne'; linarith
    exact this.trans_le hY
  have hLle : max (1000000:ℝ) (100000 / ε) ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos _) hY; rwa [Real.log_exp] at h
  have hLle2 : 1000000 ≤ Real.log Y := le_trans (le_max_left _ _) hLle
  have hLeps : 100000 / ε ≤ Real.log Y := le_trans (le_max_right _ _) hLle
  set L : ℝ := Real.log Y with hLdef
  have hLpos : 0 < L := by rw [hLdef]; exact Real.log_pos hY1
  have hLbig : 10000 ≤ L := by rw [hLdef]; linarith [hLle2]
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
  have hLeps' : 100000 / ε ≤ L := by rw [hLdef]; exact hLeps
  set Tlo : ℝ := 34/99 + ε with hTlodef
  set Thi : ℝ := 1649/4752 with hThidef
  have hTlo0 : 0 < Tlo := by rw [hTlodef]; linarith
  have hTle : Tlo ≤ Thi := by rw [hTlodef, hThidef]; nlinarith [hε2]
  set Lp : ℕ := ⌊Y ^ Tlo⌋₊ with hLpdef
  set Vp : ℕ := ⌊Y ^ Thi⌋₊ with hVpdef
  obtain ⟨hLp2, hLplo, hLphi⟩ := floor_power_log_bounds30 Y Tlo hY1 (by rw [hTlodef]; linarith) hLbig
  obtain ⟨hVp2, hVplo, hVphi⟩ := floor_power_log_bounds30 Y Thi hY1 (by rw [hThidef]; norm_num) hLbig
  have hLppos : (0:ℝ) < Lp := by exact_mod_cast (by omega : 0 < Lp)
  have hVppos : (0:ℝ) < Vp := by exact_mod_cast (by omega : 0 < Vp)
  have hLV : Lp ≤ Vp := by
    have hsep : Real.log (Lp:ℝ) < Real.log (Vp:ℝ) := by
      have h1 : Thi * L - Real.log 2 ≤ Real.log (Vp:ℝ) := by rw [hLdef]; exact hVplo
      have h2 : Real.log (Lp:ℝ) ≤ Tlo * L := by rw [hLdef]; exact hLphi
      have hw : (17/4752 - 1/2000 : ℝ) ≤ Thi - Tlo := by rw [hTlodef,hThidef]; linarith
      have h3 : Real.log 2 < (Thi - Tlo) * L := by
        have hm := mul_le_mul_of_nonneg_right hw hLpos.le
        have hLleL : (1000000:ℝ) ≤ L := by rw [hLdef]; exact hLle2
        have hc : (0:ℝ) ≤ 17/4752 - 1/2000 := by norm_num
        have hbig : (1:ℝ) ≤ (17/4752 - 1/2000) * L := by
          have := mul_le_mul_of_nonneg_left hLleL hc
          have h1 : (1:ℝ) ≤ (17/4752 - 1/2000) * 1000000 := by norm_num
          linarith
        have hlog2lt : Real.log 2 < 1 := by
          have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
          linarith
        exact lt_of_lt_of_le (lt_of_lt_of_le hlog2lt hbig) hm
      linarith
    by_contra h
    push_neg at h
    have := Real.log_le_log hVppos (by exact_mod_cast le_of_lt h : (Vp:ℝ) ≤ (Lp:ℝ))
    linarith
  have hR1 : Real.log (Real.log (Vp:ℝ)) - Real.log (Real.log (Lp:ℝ)) ≤ 1 := by
    have hlogLp_pos : 0 < Real.log (Lp:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Lp))
    have hlogVp_pos : 0 < Real.log (Vp:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Vp))
    rw [← Real.log_div hlogVp_pos.ne' hlogLp_pos.ne']
    have hratio : Real.log (Vp:ℝ) / Real.log (Lp:ℝ) ≤ 3/2 := by
      rw [div_le_iff₀ hlogLp_pos]
      have h1 : Real.log (Vp:ℝ) ≤ Thi * L := by rw [hLdef]; exact hVphi
      have h2 : (1/3) * L ≤ Real.log (Lp:ℝ) := by
        have hT : (1/3 : ℝ) + 1/100 ≤ Tlo := by rw [hTlodef]; linarith [hε]
        have hmul := mul_le_mul_of_nonneg_right hT hLpos.le
        have hLleL : (1000000:ℝ) ≤ L := by rw [hLdef]; exact hLle2
        have hbig : Real.log 2 ≤ (1/100 : ℝ) * L := by nlinarith [hLleL, hlog2le]
        have h := hLplo; rw [← hLdef] at h; linarith
      have hThi_le : Thi ≤ 1/2 := by rw [hThidef]; norm_num
      have hthis := mul_le_mul_of_nonneg_right hThi_le hLpos.le
      have hLle3 : L ≤ 3 * Real.log (Lp:ℝ) := by linarith
      have hhalf : (1/2) * L ≤ (3/2) * Real.log (Lp:ℝ) := by linarith
      exact le_trans h1 (le_trans hthis hhalf)
    have hsmall : Real.log (3/2) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num : (0:ℝ) < 3/2)]
      have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
    have := Real.log_le_log (div_pos hlogVp_pos hlogLp_pos) hratio
    linarith
  have hu_mem : ∀ x ∈ Set.Icc (Lp:ℝ) (Vp:ℝ), Real.log x / L ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) := by
    intro x hx
    have hxpos : 0 < x := by linarith [hLppos, hx.1]
    have hlog2b : Real.log 2 ≤ ε * L := by
      have hmul : (100000:ℝ) ≤ ε * L := by
        have := mul_le_mul_of_nonneg_left hLeps' hε.le
        rwa [mul_div_cancel₀ _ hε.ne'] at this
      linarith [hlog2le]
    have h1 : Real.log (Lp:ℝ) ≤ Real.log x := Real.log_le_log hLppos hx.1
    have h2 : Tlo * L - Real.log 2 ≤ Real.log (Lp:ℝ) := by rw [hLdef]; exact hLplo
    have h3 : Real.log x ≤ Real.log (Vp:ℝ) := Real.log_le_log hxpos hx.2
    have h4 : Real.log (Vp:ℝ) ≤ Thi * L := by rw [hLdef]; exact hVphi
    constructor
    · rw [le_div_iff₀ hLpos]
      have hT : (34/99 : ℝ) + ε ≤ Tlo := by rw [hTlodef]
      have hmul := mul_le_mul_of_nonneg_right hT hLpos.le
      linarith
    · rw [div_le_iff₀ hLpos]
      have hle : Thi ≤ 1649/4752 := by rw [hThidef]
      have := mul_le_mul_of_nonneg_right hle hLpos.le
      exact le_trans h3 (le_trans h4 this)
  let G : ℝ → ℝ := fun x => (Real.log x / L) * inner30 (Real.log x / L)
  have hGbound : ∀ x ∈ Set.Icc (Lp:ℝ) (Vp:ℝ), |G x| ≤ B := by
    intro x hx
    have hu := hu_mem x hx
    have hb := hBbound (Real.log x / L) hu.1 hu.2
    have huabs : |Real.log x / L| ≤ 1 := by
      have hLp1 : (1:ℝ) ≤ (Lp:ℝ) := by
        have h2 : (2:ℝ) ≤ (Lp:ℝ) := by exact_mod_cast (by omega : 2 ≤ Lp)
        linarith
      have hx1 : (1:ℝ) ≤ x := le_trans hLp1 hx.1
      have h0 : 0 ≤ Real.log x / L := div_nonneg (Real.log_nonneg hx1) hLpos.le
      rw [abs_of_nonneg h0]
      calc Real.log x / L ≤ 1649/4752 := hu.2
        _ ≤ 1 := by norm_num
    dsimp [G]
    rw [abs_mul]
    calc |Real.log x / L| * |inner30 (Real.log x / L)| ≤ 1 * B :=
          mul_le_mul huabs hb (abs_nonneg _) (by norm_num)
      _ = B := by ring
  have hGlip : ∀ x ∈ Set.Icc (Lp:ℝ) (Vp:ℝ), ∀ y ∈ Set.Icc (Lp:ℝ) (Vp:ℝ),
      |G x - G y| ≤ (C1 / (L * (Lp:ℝ))) * |x - y| := by
    intro x hx y hy
    have hux := hu_mem x hx; have huy := hu_mem y hy
    have hl := hClip (Real.log x / L) (Real.log y / L) hux.1 hux.2 huy.1 huy.2
    have hlog := abs_log_sub_le_div hLppos hx.1 hy.1
    have hdiv : |Real.log x / L - Real.log y / L| ≤ |x - y| / (L * (Lp:ℝ)) := by
      rw [← sub_div, abs_div, abs_of_pos hLpos]
      calc |Real.log x - Real.log y| / L ≤ (|x - y| / (Lp:ℝ)) / L :=
            div_le_div_of_nonneg_right hlog hLpos.le
        _ = |x - y| / (L * (Lp:ℝ)) := by field_simp
    calc |G x - G y| ≤ C1 * |Real.log x / L - Real.log y / L| := hl
      _ ≤ C1 * (|x - y| / (L * (Lp:ℝ))) := by gcongr
      _ = (C1 / (L * (Lp:ℝ))) * |x - y| := by field_simp
  have hvar : ∑ k ∈ Ico Lp Vp, |G ((k+1:ℕ):ℝ) - G (k:ℝ)| ≤ C1 := by
    have hterm : ∀ k ∈ Ico Lp Vp,
        |G ((k+1:ℕ):ℝ) - G (k:ℝ)| ≤ C1 * (1 / ((k:ℝ) * L)) := by
      intro k hk
      have hkL : Lp ≤ k := (mem_Ico.mp hk).1
      have hk2 : 2 ≤ k := by omega
      have hkpos : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hux : Real.log ((k+1:ℕ):ℝ) / L ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) :=
        hu_mem _ ⟨by exact_mod_cast (le_trans hkL (Nat.le_succ k)), by exact_mod_cast (Nat.succ_le_of_lt (mem_Ico.mp hk).2)⟩
      have huy : Real.log (k:ℝ) / L ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) :=
        hu_mem _ ⟨by exact_mod_cast hkL, by exact_mod_cast (le_of_lt (mem_Ico.mp hk).2)⟩
      have hl := hClip (Real.log ((k+1:ℕ):ℝ) / L) (Real.log (k:ℝ) / L) hux.1 hux.2 huy.1 huy.2
      have hdist : |Real.log ((k+1:ℕ):ℝ) / L - Real.log (k:ℝ) / L| ≤ 1 / ((k:ℝ) * L) := by
        have hlogdiff : Real.log ((k+1:ℕ):ℝ) - Real.log (k:ℝ) ≤ 1/(k:ℝ) := by
          have hcast : ((k+1:ℕ):ℝ) = (k:ℝ)+1 := by push_cast; ring
          rw [hcast]
          have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < ((k:ℝ)+1)/k by positivity)
          rw [Real.log_div (by positivity) hkpos.ne'] at h
          have he : ((k:ℝ)+1)/k - 1 = 1/k := by field_simp; ring
          linarith
        have hlogdiff_nn : 0 ≤ Real.log ((k+1:ℕ):ℝ) - Real.log (k:ℝ) := by
          have := Real.log_le_log hkpos (show (k:ℝ) ≤ ((k+1:ℕ):ℝ) by push_cast; linarith)
          linarith
        rw [← sub_div, abs_div, abs_of_pos hLpos]
        have h1 : |Real.log ((k+1:ℕ):ℝ) - Real.log (k:ℝ)| ≤ 1/(k:ℝ) := by
          rw [abs_of_nonneg hlogdiff_nn]; exact hlogdiff
        calc |Real.log ((k+1:ℕ):ℝ) - Real.log (k:ℝ)| / L
            ≤ (1/(k:ℝ)) / L := div_le_div_of_nonneg_right h1 hLpos.le
          _ = 1/((k:ℝ)*L) := by field_simp
      calc |G ((k+1:ℕ):ℝ) - G (k:ℝ)|
          = |(Real.log ((k+1:ℕ):ℝ)/L) * inner30 (Real.log ((k+1:ℕ):ℝ)/L) -
              (Real.log (k:ℝ)/L) * inner30 (Real.log (k:ℝ)/L)| := rfl
        _ ≤ C1 * |Real.log ((k+1:ℕ):ℝ)/L - Real.log (k:ℝ)/L| := hl
        _ ≤ C1 * (1/((k:ℝ)*L)) := by gcongr
    have hsum := sum_le_sum hterm
    have hharm : ∑ k ∈ Ico Lp Vp, 1 / ((k:ℝ) * L) ≤ 1 := by
      have h1 : ∑ k ∈ Ico Lp Vp, 1 / ((k:ℝ) * L) = (1/L) * ∑ k ∈ Ico Lp Vp, 1/(k:ℝ) := by
        rw [Finset.mul_sum]; apply sum_congr rfl; intro k _; field_simp
      rw [h1]
      have h2 := sum_Ico_inv_le_log Lp Vp (by omega) hLV
      have h3 : Real.log (Vp:ℝ) ≤ L := by
        have h4 : Real.log (Vp:ℝ) ≤ Thi * L := by rw [hLdef]; exact hVphi
        have h5 : Thi * L ≤ 1 * L := mul_le_mul_of_nonneg_right (by rw [hThidef]; norm_num) hLpos.le
        linarith
      have := mul_le_mul_of_nonneg_left (le_trans h2 h3) (by positivity : (0:ℝ) ≤ 1/L)
      calc (1/L) * ∑ k ∈ Ico Lp Vp, 1/(k:ℝ) ≤ (1/L) * L := by simpa using this
        _ = 1 := by field_simp
    calc ∑ k ∈ Ico Lp Vp, |G ((k+1:ℕ):ℝ) - G (k:ℝ)|
        ≤ ∑ k ∈ Ico Lp Vp, C1 * (1 / ((k:ℝ) * L)) := hsum
      _ = C1 * (∑ k ∈ Ico Lp Vp, 1 / ((k:ℝ) * L)) := by rw [Finset.mul_sum]
      _ ≤ C1 * 1 := by gcongr
      _ = C1 := by ring
  have habel := prime_sum_abel_approx Lp Vp (by omega) hLV G B (C1 / (L * (Lp:ℝ))) C1
    hBpos.le (by positivity) hC1pos.le hGbound hGlip hvar hR1
  have hFcont : ContinuousOn (fun u : ℝ => u * inner30 u) (Set.uIcc (Real.log (Lp:ℝ) / L) (Real.log (Vp:ℝ) / L)) := by
    have hcontIcc : ContinuousOn (fun u : ℝ => u * inner30 u) (Set.Icc (34/99:ℝ) (1649/4752:ℝ)) :=
      continuousOn_id.mul inner30_continuousOn
    apply hcontIcc.mono
    intro u hu
    have h1 : Real.log (Lp:ℝ)/L ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) :=
      hu_mem (Lp:ℝ) ⟨le_rfl, by exact_mod_cast hLV⟩
    have h2 : Real.log (Vp:ℝ)/L ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) :=
      hu_mem (Vp:ℝ) ⟨by exact_mod_cast hLV, le_rfl⟩
    rw [Set.mem_uIcc] at hu
    rcases hu with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]
  have hsubst := integral_log_subst_h (fun u : ℝ => u * inner30 u) L hLpos (Lp:ℝ) (Vp:ℝ)
     (by exact_mod_cast (by omega : 1 < Lp)) (by exact_mod_cast hLV) hFcont
  have hsubst2 : (∫ x in (Lp:ℝ)..(Vp:ℝ), G x / (x * Real.log x)) =
      ∫ u in (Real.log (Lp:ℝ)/L)..(Real.log (Vp:ℝ)/L), inner30 u := by
    rw [show (fun x : ℝ => G x / (x * Real.log x)) =
      (fun x : ℝ => (fun u : ℝ => u * inner30 u) (Real.log x / L) / (x * Real.log x)) from rfl]
    rw [hsubst]
    apply intervalIntegral.integral_congr
    intro u hu
    have h1 : Real.log (Lp:ℝ)/L ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) :=
      hu_mem (Lp:ℝ) ⟨le_rfl, by exact_mod_cast hLV⟩
    have h2 : Real.log (Vp:ℝ)/L ∈ Set.Icc (34/99:ℝ) (1649/4752:ℝ) :=
      hu_mem (Vp:ℝ) ⟨by exact_mod_cast hLV, le_rfl⟩
    rw [Set.uIcc_of_le (div_le_div_of_nonneg_right (Real.log_le_log hLppos (by exact_mod_cast hLV)) hLpos.le)] at hu
    have hu0 : u ≠ 0 := by linarith [hu.1, h1.1]
    field_simp [hu0]
  have hlogLp_ge : (1/3) * L ≤ Real.log (Lp:ℝ) := by
    have hT : (1/3 : ℝ) + 1/100 ≤ Tlo := by rw [hTlodef]; linarith [hε]
    have hmul := mul_le_mul_of_nonneg_right hT hLpos.le
    have hbig : Real.log 2 ≤ (1/100 : ℝ) * L := by nlinarith [hLle, hlog2le]
    have h := hLplo; rw [← hLdef] at h; linarith
  have habel_tight : |(∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) -
      (∫ x in (Lp:ℝ)..(Vp:ℝ), G x / (x * Real.log x))| ≤
      45 * (B + C1) / L + C1 / L := by
    refine le_trans habel ?_
    have h1 : 15 / Real.log (Lp:ℝ) ≤ 45 / L := by
      have := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 15) (by positivity) hlogLp_ge
      calc 15 / Real.log (Lp:ℝ) ≤ 15 / ((1/3)*L) := this
        _ = 45 / L := by field_simp; norm_num
    have h2 : 15 / Real.log (Lp:ℝ) * (B + C1) ≤ 45 * (B + C1) / L := by
      have hBC : 0 ≤ B + C1 := by linarith [hBpos, hC1pos]
      have hmul := mul_le_mul_of_nonneg_right h1 hBC
      calc 15 / Real.log (Lp:ℝ) * (B + C1) ≤ 45 / L * (B + C1) := hmul
        _ = 45 * (B + C1) / L := by ring
    have h3 : C1 / (L * (Lp:ℝ)) ≤ C1 / L := by
      have h1le : (1:ℝ) ≤ (Lp:ℝ) := by exact_mod_cast (by omega : 1 ≤ Lp)
      have hm : L * 1 ≤ L * (Lp:ℝ) := mul_le_mul_of_nonneg_left h1le hLpos.le
      exact div_le_div_of_nonneg_left hC1pos.le hLpos (by simpa using hm)
    linarith
  have habel_bound : |(∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) -
      (∫ x in (Lp:ℝ)..(Vp:ℝ), G x / (x * Real.log x))| ≤ Cerr / L := by
    refine le_trans habel_tight ?_
    rw [show Cerr = 50 * (B + C1 + 1) by rfl, ← add_div]
    apply div_le_div_of_nonneg_right _ hLpos.le
    nlinarith [hBpos, hC1pos]
  have hend : |(∫ u in (Real.log (Lp:ℝ)/L)..(Real.log (Vp:ℝ)/L), inner30 u) -
      (∫ t in Tlo..Thi, inner30 t)| ≤ 2 * B / L := by
    have h := abs_interval_integrals_diff_le (f := inner30) (B := B) (lo := 34/99) (hi := 1649/4752)
      (a := Real.log (Lp:ℝ)/L) (b := Real.log (Vp:ℝ)/L) (c := Tlo) (d := Thi)
      (by have := hu_mem (Lp:ℝ) ⟨le_rfl, by exact_mod_cast hLV⟩; exact this.1)
      (by have := hu_mem (Lp:ℝ) ⟨le_rfl, by exact_mod_cast hLV⟩; exact this.2)
      (by have := hu_mem (Vp:ℝ) ⟨by exact_mod_cast hLV, le_rfl⟩; exact this.1)
      (by have := hu_mem (Vp:ℝ) ⟨by exact_mod_cast hLV, le_rfl⟩; exact this.2)
      (by rw [hTlodef]; linarith)
      (by rw [hTlodef]; linarith [hε2])
      (by rw [hThidef]; norm_num)
      (by rw [hThidef])
      hBpos.le inner30_continuousOn (fun x hx => hBbound x hx.1 hx.2)
    have e1 : |Tlo - Real.log (Lp:ℝ)/L| ≤ Real.log 2 / L := by
      have h2 : Tlo * L - Real.log 2 ≤ Real.log (Lp:ℝ) := by rw [hLdef]; exact hLplo
      have h3 : Real.log (Lp:ℝ) ≤ Tlo * L := by rw [hLdef]; exact hLphi
      rw [show Tlo - Real.log (Lp:ℝ)/L = (Tlo*L - Real.log (Lp:ℝ))/L by field_simp]
      rw [abs_div, abs_of_pos hLpos]
      have h4 : |Tlo*L - Real.log (Lp:ℝ)| ≤ Real.log 2 := by
        rw [abs_of_nonneg (by linarith)]; linarith
      exact div_le_div_of_nonneg_right h4 hLpos.le
    have e2 : |Real.log (Vp:ℝ)/L - Thi| ≤ Real.log 2 / L := by
      have h2 : Thi * L - Real.log 2 ≤ Real.log (Vp:ℝ) := by rw [hLdef]; exact hVplo
      have h3 : Real.log (Vp:ℝ) ≤ Thi * L := by rw [hLdef]; exact hVphi
      rw [show Real.log (Vp:ℝ)/L - Thi = (Real.log (Vp:ℝ) - Thi*L)/L by field_simp]
      rw [abs_div, abs_of_pos hLpos]
      have h4 : |Real.log (Vp:ℝ) - Thi*L| ≤ Real.log 2 := by
        rw [abs_of_nonpos (by linarith)]; linarith
      exact div_le_div_of_nonneg_right h4 hLpos.le
    have habs : |Real.log (Vp:ℝ)/L - Thi| + |Real.log (Lp:ℝ)/L - Tlo| ≤ 2 * Real.log 2 / L := by
      have e1' : |Real.log (Lp:ℝ)/L - Tlo| ≤ Real.log 2 / L := by
        calc |Real.log (Lp:ℝ)/L - Tlo| = |Tlo - Real.log (Lp:ℝ)/L| := abs_sub_comm _ _
          _ ≤ Real.log 2 / L := e1
      calc |Real.log (Vp:ℝ)/L - Thi| + |Real.log (Lp:ℝ)/L - Tlo|
          ≤ Real.log 2 / L + Real.log 2 / L := add_le_add e2 e1'
        _ = 2 * Real.log 2 / L := by field_simp; ring
    have h2 := mul_le_mul_of_nonneg_left habs hBpos.le
    have h3 : B * (2 * Real.log 2 / L) ≤ 2 * B / L := by
      have : B * (2 * Real.log 2 / L) = 2 * B * Real.log 2 / L := by ring
      rw [this]
      apply div_le_div_of_nonneg_right _ hLpos.le
      nlinarith [hBpos, hlog2le]
    linarith [h, h2, h3]
  have hsum_eq : (∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, G (p:ℝ) / (p:ℝ)) =
      ∑ p ∈ (Ioc ⌊Y ^ (34/99 + ε)⌋₊ ⌊Y ^ (1649/4752 : ℝ)⌋₊).filter Nat.Prime,
        (Real.log p / Real.log Y) * inner30 (Real.log p / Real.log Y) / (p:ℝ) := by
    dsimp [G]
  have hfinal : |(∑ p ∈ (Ioc ⌊Y ^ (34/99 + ε)⌋₊ ⌊Y ^ (1649/4752 : ℝ)⌋₊).filter Nat.Prime,
        (Real.log p / Real.log Y) * inner30 (Real.log p / Real.log Y) / (p:ℝ)) -
      ∫ t in Tlo..Thi, inner30 t| ≤ Cerr / L := by
    have heq : (∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, G (p:ℝ)/(p:ℝ)) - ∫ t in Tlo..Thi, inner30 t =
        ((∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, G (p:ℝ)/(p:ℝ)) -
          ∫ x in (Lp:ℝ)..(Vp:ℝ), G x / (x * Real.log x)) +
        ((∫ x in (Lp:ℝ)..(Vp:ℝ), G x / (x * Real.log x)) - ∫ t in Tlo..Thi, inner30 t) := by ring
    have hA : |(∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, G (p:ℝ)/(p:ℝ)) -
        ∫ x in (Lp:ℝ)..(Vp:ℝ), G x / (x * Real.log x)| ≤ 45 * (B + C1) / L + C1 / L := habel_tight
    have hB2 : |(∫ x in (Lp:ℝ)..(Vp:ℝ), G x / (x * Real.log x)) - ∫ t in Tlo..Thi, inner30 t| ≤ 2 * B / L := by
      rw [hsubst2]
      exact hend
    have hcombo :
        |(∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, G (p:ℝ)/(p:ℝ)) -
          ∫ x in (Lp:ℝ)..(Vp:ℝ), G x / (x * Real.log x)| +
        |(∫ x in (Lp:ℝ)..(Vp:ℝ), G x / (x * Real.log x)) - ∫ t in Tlo..Thi, inner30 t| ≤ Cerr / L := by
      rw [show Cerr = 50 * (B + C1 + 1) by rfl]
      calc |(∑ p ∈ (Ioc Lp Vp).filter Nat.Prime, G (p:ℝ)/(p:ℝ)) -
            ∫ x in (Lp:ℝ)..(Vp:ℝ), G x / (x * Real.log x)| +
          |(∫ x in (Lp:ℝ)..(Vp:ℝ), G x / (x * Real.log x)) - ∫ t in Tlo..Thi, inner30 t|
          ≤ (45 * (B + C1) / L + C1 / L) + 2 * B / L := add_le_add hA hB2
        _ = (45 * (B + C1) + C1 + 2 * B) / L := by field_simp
        _ ≤ 50 * (B + C1 + 1) / L := by
            apply div_le_div_of_nonneg_right _ hLpos.le
            nlinarith [hBpos, hC1pos]
    rw [← hsum_eq, heq]
    exact le_trans (abs_add_le _ _) hcombo
  simpa only [hTlodef, hThidef, hLdef] using hfinal
end
end LeanLab.Languasco2004.Decomp564aRoughLeaves
