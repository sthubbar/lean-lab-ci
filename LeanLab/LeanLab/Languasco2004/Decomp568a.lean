/-
Jia 1996 pages 263 and 277 to 279, displays 48 and 53 to 56.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
The source prime transfer and model asymptotic remain OPEN.
-/
import LeanLab.Languasco2004.Numeric568
import LeanLab.Languasco2004.GroupSplit548
import LeanLab.Languasco2004.Decomp564a_rough30_Helpers
namespace LeanLab.Languasco2004.Decomp568a
open Finset Real Decomp279a Decomp316a GroupSplit548 Numeric568
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Page 263 display 48: the integer model count S of B_d and z.
The model sifts all primes and has no primality condition on a complement. -/
def modelSifted (Y : ℝ) (d : ℕ) (z : ℝ) : ℕ :=
  ((Ioc ⌊Y⌋₊ ⌊2 * Y⌋₊).filter (fun a => d ∣ a ∧
    ∀ p : ℕ, p.Prime → (p : ℝ) < z → ¬ p ∣ a)).card

/-- Page 279: the integer model for the selected Omega4 region.
The fixed cap exceeds both prime indices on the source domain. -/
def model4 (Y : ℝ) : ℝ :=
  ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
      Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
    ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
      (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
      (modelSifted Y (p * q) q : ℝ)

/-- Page 279: the real coefficient of the complete Omega4 integral. -/
def integral4 : ℝ := ∫ t in (41 / 180 : ℝ)..(8 / 33), inner4 t

/-- Every term of the integer model is nonnegative. -/
private lemma model4_nonneg (Y : ℝ) : 0 ≤ model4 Y := by
  unfold model4
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro q hq
  exact_mod_cast Nat.zero_le _

/-- LEAF. Page 279 after displays 53 to 56, using Lemma 21 on page 262.
Only the all integer model is compared with its Buchstab integral.
No prime complementary variable or exceptional set occurs in this leaf. -/
private lemma sourceBuchstab_eq_buchstabInitial_568_v4t8z {u : ℝ} (h1 : 1 ≤ u) (h3 : u ≤ 3) :
    LeanLab.Languasco2004.ModelCount583.sourceBuchstab u = BuchstabInitial316.buchstabInitial u := by
  by_cases h2 : u ≤ 2
  · have hu : ¬ u < 1 := by linarith
    rw [LeanLab.Languasco2004.ModelCount583.sourceBuchstab, if_neg hu, LeanLab.Languasco2004.Buchstab578.buchstab_initial u h1 h2,
      BuchstabInitial316.buchstabInitial_eq_inv h2]
  · have h2' : 2 ≤ u := le_of_not_ge h2
    have hu : ¬ u < 1 := by linarith
    rw [LeanLab.Languasco2004.ModelCount583.sourceBuchstab, if_neg hu, LeanLab.Languasco2004.Buchstab578.buchstab_two_three u h2' h3,
      BuchstabInitial316.buchstabInitial_eq_log h2']
private lemma sifted_multiples_card_fsm4_v4t8z (L U d : ℕ) (z : ℝ) (hd : 0 < d)
    (hrough : ∀ r : ℕ, r.Prime → (r : ℝ) < z → ¬ r ∣ d) :
    ((Ioc L U).filter (fun a => d ∣ a ∧ ∀ r : ℕ, r.Prime → (r : ℝ) < z → ¬ r ∣ a)).card =
    ((Ioc (L / d) (U / d)).filter (fun m => ∀ r : ℕ, r.Prime → (r : ℝ) < z → ¬ r ∣ m)).card := by
  classical
  symm
  apply Finset.card_bij (fun m _ => m * d)
  · intro m hm
    obtain ⟨hmI, hmR⟩ := mem_filter.mp hm
    obtain ⟨hL, hU⟩ := mem_Ioc.mp hmI
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mp hL, (Nat.le_div_iff_mul_le hd).mp hU⟩, dvd_mul_left d m, ?_⟩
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
private lemma modelSifted_eq_cofactor_fsm4_v4t8z (Y : ℝ) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) :
    modelSifted Y (p * q) q = ((Ioc ⌊Y / ((p * q : ℕ) : ℝ)⌋₊ ⌊2 * (Y / ((p * q : ℕ) : ℝ))⌋₊).filter
        (fun m => ∀ r : ℕ, r.Prime → (r : ℝ) < q → ¬ r ∣ m)).card := by
  have hrough : ∀ r : ℕ, r.Prime → (r : ℝ) < q → ¬ r ∣ p * q := by
    intro r hr hrq hrd
    have hrq' : r < q := by exact_mod_cast hrq
    rcases hr.dvd_mul.mp hrd with hrp | hrq
    · have he : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      omega
    · have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      omega
  have hc := sifted_multiples_card_fsm4_v4t8z ⌊Y⌋₊ ⌊2 * Y⌋₊ (p * q) q
    (Nat.mul_pos hp.pos hq.pos) hrough
  change modelSifted Y (p * q) q = _ at hc
  simpa only [← mul_div_assoc, Nat.floor_div_natCast] using hc
private lemma modelSifted_eq_roughSum_fsm4_v4t8z (Y : ℝ) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) :
    (modelSifted Y (p * q) q : ℝ) = ∑ m ∈ Ioc ⌊Y / ((p : ℝ) * q)⌋₊ ⌊2 * (Y / ((p : ℝ) * q))⌋₊,
        LeanLab.BHP1997.Task308.roughIndicator m q := by
  have hco := modelSifted_eq_cofactor_fsm4_v4t8z Y p q hp hq hqp
  have hcast : ((p * q : ℕ) : ℝ) = (p : ℝ) * q := by push_cast; ring
  set s : Finset ℕ := Ioc ⌊Y / ((p : ℝ) * q)⌋₊
    ⌊2 * (Y / ((p : ℝ) * q))⌋₊ with hsdef
  have hco' : modelSifted Y (p * q) q = (s.filter (fun m => ∀ r : ℕ, r.Prime → (r : ℝ) < q → ¬ r ∣ m)).card := by simpa [hsdef, hcast] using hco
  rw [hco', LeanLab.Languasco2004.ModelCount583.rough_indicator_sum_eq_sieved_card s q]
  have hset : s.filter (fun m => ∀ r : ℕ, r.Prime → (r : ℝ) < q → ¬ r ∣ m) = LeanLab.Languasco2004.Sieve565.sieved s 1 q := by
    ext m
    simp only [LeanLab.Languasco2004.Sieve565.sieved, mem_filter]
    constructor
    · rintro ⟨hm, hR⟩
      refine ⟨hm, ?_⟩
      intro r hr hrz _ hrd
      exact hR r hr hrz hrd
    · rintro ⟨hm, hR⟩
      refine ⟨hm, ?_⟩
      intro r hr hrz hrd
      exact hR r hr hrz (by exact hr.not_dvd_one) hrd
  rw [hset]
set_option maxHeartbeats 2000000 in
theorem rough_count_lower_v4t8z :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ p q : ℕ, p.Prime → q.Prime → Y ^ (41 / 180 : ℝ) < (p : ℝ) → (p : ℝ) ≤ Y ^ (8 / 33 : ℝ) →
      (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) → (q : ℝ) < p → (BuchstabInitial316.buchstabInitial (Real.log (Y / ((p : ℝ) * q)) / Real.log q) - η) *
          (Y / ((p : ℝ) * q * Real.log q)) ≤ (modelSifted Y (p * q) q : ℝ) := by
  intro η hη
  obtain ⟨C, hCpos, hD⟩ := LeanLab.Languasco2004.ModelCount583.rough_density_actual (1 / 3) 2
      (by norm_num) (by norm_num)
  set T : ℝ := 10000 * (C + 1) * (1 / η + 1) with hTdef
  have hC1 : (0 : ℝ) ≤ C + 1 := by linarith
  have hinvη : 0 < 1 / η := one_div_pos.mpr hη
  have hprod : (1 : ℝ) ≤ (C + 1) * (1 / η + 1) := by
    have h3 : 0 ≤ (C + 1) * (1 / η) := mul_nonneg hC1 hinvη.le
    nlinarith
  have hT10000 : (10000 : ℝ) ≤ T := by
    calc (10000 : ℝ) = 10000 * 1 := by ring
      _ ≤ 10000 * ((C + 1) * (1 / η + 1)) := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = T := by rw [hTdef]; ring
  have hTpos : 0 < T := by linarith
  refine ⟨Real.exp T, ?_⟩
  intro Y hY p q hp hq hp1 hp2 hq1 hq2
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos T) hY
  have hY1 : (1 : ℝ) ≤ Y := le_trans (Real.one_le_exp hTpos.le) hY
  have hlogY_low : T ≤ Real.log Y := by
    have h := Real.log_le_log (Real.exp_pos T) hY
    simpa [Real.log_exp] using h
  set L : ℝ := Real.log Y with hLdef
  have hlogY : Real.log Y = L := hLdef.symm
  have hL : T ≤ L := by simpa [hLdef] using hlogY_low
  have hL10000 : (10000 : ℝ) ≤ L := le_trans hT10000 hL
  have hLpos : 0 < L := by linarith
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hpqR : (0 : ℝ) < (p : ℝ) * q := mul_pos hpR hqR
  have hlogp_low : (41 / 180 : ℝ) * L ≤ Real.log (p : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hYpos (41 / 180 : ℝ)) (le_of_lt hp1)
    rw [Real.log_rpow hYpos] at h
    rw [hlogY] at h
    exact h
  have hlogp_high : Real.log (p : ℝ) ≤ (8 / 33 : ℝ) * L := by
    have h := Real.log_le_log hpR hp2
    rw [Real.log_rpow hYpos] at h
    rw [hlogY] at h
    exact h
  have hpq_log_gt : (41 / 90 : ℝ) * L < Real.log (p : ℝ) + Real.log (q : ℝ) := by
    have hlogq_gt : Real.log ((p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ)) < Real.log (q : ℝ) := Real.log_lt_log (mul_pos (inv_pos.mpr hpR) (Real.rpow_pos_of_pos hYpos _)) hq1
    rw [Real.log_mul (inv_ne_zero hpR.ne') (Real.rpow_pos_of_pos hYpos _).ne', Real.log_inv, Real.log_rpow hYpos] at hlogq_gt
    rw [hlogY] at hlogq_gt
    linarith
  have hq_log_low : (211 / 990 : ℝ) * L ≤ Real.log (q : ℝ) := by linarith [hpq_log_gt, hlogp_high]
  have hq_log_high : Real.log (q : ℝ) ≤ (8 / 33 : ℝ) * L := by
    have h := Real.log_le_log hqR (le_of_lt hq2)
    linarith [h, hlogp_high]
  have hlogq_pos : 0 < Real.log (q : ℝ) := by linarith only [hq_log_low, hL10000]
  have hq_log2_le : Real.log 2 / Real.log (q : ℝ) ≤ 1 / 10 := by
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [this]
    have hq100 : (100 : ℝ) ≤ Real.log (q : ℝ) := by linarith only [hq_log_low, hL10000]
    rw [div_le_iff₀ hlogq_pos]
    linarith only [hlog2le, hq100]
  have hq_ge_2 : 2 ≤ q := hq.two_le
  set X : ℝ := Y / ((p : ℝ) * q) with hXdef
  have hXpos : 0 < X := by rw [hXdef]; positivity
  have hlogX_eq : Real.log X = L - Real.log (p : ℝ) - Real.log (q : ℝ) := by
    rw [hXdef, Real.log_div hYpos.ne' hpqR.ne', Real.log_mul hpR.ne' hqR.ne', hlogY]
    ring
  have hlogX_ge : (17 / 33 : ℝ) * L ≤ Real.log X := by
    rw [hlogX_eq]
    linarith [hlogp_high, hq_log_high]
  have hlogX_le : Real.log X ≤ (49 / 90 : ℝ) * L := by
    rw [hlogX_eq]
    linarith [hpq_log_gt]
  have hXbig : (1 : ℝ) < X := by
    have h1 : (50 : ℝ) ≤ Real.log X := by linarith only [hlogX_ge, hL10000]
    have h2 : Real.exp 50 ≤ X := by
      calc Real.exp 50 ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr h1
        _ = X := Real.exp_log hXpos
    have h3 : (1 : ℝ) < Real.exp 50 := by
      have := Real.add_one_le_exp (50 : ℝ)
      linarith only [this]
    linarith only [h2, h3]
  set Xa : ℝ := 4 * X with hXadef
  have hXapos : 0 < Xa := by rw [hXadef]; positivity
  have hXa_ge_X : X ≤ Xa := by rw [hXadef]; linarith
  have hlogXa_eq : Real.log Xa = Real.log 4 + Real.log X := by rw [hXadef, Real.log_mul (by norm_num) hXpos.ne']
  have hlogXa_pos : 0 < Real.log Xa := by
    have h1 : 0 < Real.log X := by linarith only [hlogX_ge, hLpos]
    rw [hlogXa_eq]
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith only [h1, h2]
  have hXaC : C ≤ Xa := by
    have hL_C : 10000 * (C + 1) ≤ L := by
      have hT_C : 10000 * (C + 1) ≤ T := by
        have hplus : (1 : ℝ) ≤ 1 / η + 1 := by linarith
        calc 10000 * (C + 1) = 10000 * (C + 1) * 1 := by ring
          _ ≤ 10000 * (C + 1) * (1 / η + 1) := mul_le_mul_of_nonneg_left hplus (by positivity)
          _ = T := by rw [hTdef]
      exact le_trans hT_C hL
    have hlogX_geC : C ≤ Real.log X := by linarith only [hlogX_ge, hL_C, hCpos]
    calc C ≤ C + 1 := by linarith
      _ ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
      _ ≤ X := by
        have h := Real.exp_le_exp.mpr hlogX_geC
        rwa [Real.exp_log hXpos] at h
      _ ≤ Xa := hXa_ge_X
  have hq_ge_cube : Xa ^ (1 / 3 : ℝ) ≤ (q : ℝ) := by
    by_contra hnot
    have hlt : (q : ℝ) < Xa ^ (1 / 3 : ℝ) := lt_of_not_ge hnot
    have hlog_lt : Real.log (q : ℝ) < Real.log (Xa ^ (1 / 3 : ℝ)) := Real.log_lt_log hqR hlt
    rw [Real.log_rpow hXapos] at hlog_lt
    have hlogXa_le : Real.log Xa ≤ 3 + (49 / 90 : ℝ) * L := by
      rw [hlogXa_eq]
      have hlog4 : Real.log 4 ≤ 3 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
        linarith only [this]
      linarith only [hlogX_le, hlog4]
    have hcontr : (1 / 3 : ℝ) * (3 + (49 / 90 : ℝ) * L) ≤ (211 / 990 : ℝ) * L := by
      have h1 : (1 : ℝ) ≤ (47 / 1485 : ℝ) * L := by
        calc (1 : ℝ) ≤ (47 / 1485 : ℝ) * 10000 := by norm_num
          _ ≤ (47 / 1485 : ℝ) * L := mul_le_mul_of_nonneg_left hL10000 (by norm_num)
      have he : (211 / 990 : ℝ) * L - (1 / 3 : ℝ) * (3 + (49 / 90 : ℝ) * L) = (47 / 1485 : ℝ) * L - 1 := by ring
      linarith only [h1, he]
    linarith only [hlog_lt, hlogXa_le, hcontr, hq_log_low]
  set a : ℕ := ⌊X⌋₊ with hadef
  set b : ℕ := ⌊2 * X⌋₊ with hbdef
  have ha1 : 1 ≤ a := by
    rw [hadef]
    exact Nat.le_floor (by simpa using hXbig.le)
  have hb_le_Xa : (b : ℝ) ≤ Xa := by
    rw [hbdef, hXadef]
    have hb_le : ((⌊2 * X⌋₊ : ℕ) : ℝ) ≤ 2 * X := Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * X)
    linarith only [hb_le, hXpos]
  have hDapp := hD Xa hXaC q hq_ge_cube a b ha1 hb_le_Xa
  set s : Finset ℕ := Ioc a b with hsdef
  have hcard_eq : ((s.card : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
    rw [hsdef, Nat.card_Ioc]
    have hab : a ≤ b := by
      rw [hadef, hbdef]
      have hXle2 : X ≤ 2 * X := by
        calc X = X * 1 := by ring
          _ ≤ X * 2 := mul_le_mul_of_nonneg_left (by norm_num) hXpos.le
          _ = 2 * X := by ring
      exact Nat.floor_le_floor hXle2
    rw [Nat.cast_sub hab]
  have hb_ge : 2 * X - 1 ≤ (b : ℝ) := by
    rw [hbdef]
    have h := Nat.lt_floor_add_one (2 * X)
    have h' : 2 * X < ((⌊2 * X⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast h
    linarith only [h']
  have ha_le : (a : ℝ) ≤ X := by
    rw [hadef]
    exact Nat.floor_le hXpos.le
  have hcard_ge : X - 2 ≤ (s.card : ℝ) := by
    have h1 : X - 1 ≤ (b : ℝ) - (a : ℝ) := by linarith only [hb_ge, ha_le]
    have h2 : X - 2 ≤ X - 1 := by linarith only []
    linarith only [hcard_eq, h1, h2]
  have hb_le_2X : (b : ℝ) ≤ 2 * X := by
    rw [hbdef]
    exact Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * X)
  have hcard_le : (s.card : ℝ) ≤ 2 * X := by
    rw [hcard_eq]
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg _
    linarith only [hb_le_2X, ha0]
  have hmem_bounds : ∀ n ∈ s, X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
    intro n hn
    rw [hsdef] at hn
    obtain ⟨hna, hnb⟩ := mem_Ioc.mp hn
    have h1 : X < (a : ℝ) + 1 := by
      rw [hadef]
      simpa using Nat.lt_floor_add_one X
    have h2 : ((a : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ n)
    have h3 : ((n : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnb
    exact ⟨by linarith only [h1, h2], by linarith only [h3, hb_le_2X]⟩
  have hlogdiff : ∀ n ∈ s, |Real.log (n : ℝ) - Real.log X| ≤ Real.log 2 := by
    intro n hn
    obtain ⟨hXn, hn2X⟩ := hmem_bounds n hn
    have hnpos : 0 < (n : ℝ) := by linarith only [hXn, hXpos]
    have h1 : Real.log X ≤ Real.log (n : ℝ) := Real.log_le_log hXpos hXn.le
    have h2 : Real.log (n : ℝ) ≤ Real.log (2 * X) := Real.log_le_log hnpos hn2X
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXpos.ne'] at h2
    rw [abs_of_nonneg (by linarith only [h1])]
    have hlog2pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith only [h1, h2]
  set u : ℝ := Real.log X / Real.log (q : ℝ) with hudef
  have hu_ge : (17 / 8 : ℝ) ≤ u := by
    rw [hudef, le_div_iff₀ hlogq_pos]
    have h1 := mul_le_mul_of_nonneg_left hq_log_high (by norm_num : (0 : ℝ) ≤ 17 / 8)
    have h2 : (17 / 8 : ℝ) * ((8 / 33 : ℝ) * L) = (17 / 33 : ℝ) * L := by ring
    linarith only [h1, h2, hlogX_ge]
  have hu_le : u ≤ 29 / 10 := by
    have hL_div : L / Real.log (q : ℝ) ≤ 24 / 5 := by
      rw [div_le_iff₀ hlogq_pos]
      have h1 := mul_le_mul_of_nonneg_left hq_log_low (by norm_num : (0 : ℝ) ≤ 24 / 5)
      have h2 : (24 / 5 : ℝ) * ((211 / 990 : ℝ) * L) = ((24 / 5) * (211 / 990)) * L := by ring
      have hcoef : (1 : ℝ) ≤ (24 / 5) * (211 / 990) := by norm_num
      have h3 : L ≤ ((24 / 5) * (211 / 990)) * L := by
        calc L = 1 * L := by ring
          _ ≤ ((24 / 5) * (211 / 990)) * L := mul_le_mul_of_nonneg_right hcoef hLpos.le
      linarith only [h1, h2, h3]
    have hlp_div : (9 / 10 : ℝ) ≤ Real.log (p : ℝ) / Real.log (q : ℝ) := by
      rw [le_div_iff₀ hlogq_pos]
      have h1 := mul_le_mul_of_nonneg_left hq_log_high (by norm_num : (0 : ℝ) ≤ 9 / 10)
      have h2 : (9 / 10 : ℝ) * ((8 / 33 : ℝ) * L) = (12 / 55 : ℝ) * L := by ring
      have h3 : (12 / 55 : ℝ) * L ≤ (41 / 180 : ℝ) * L := by apply mul_le_mul_of_nonneg_right (by norm_num) hLpos.le
      linarith only [h1, h2, h3, hlogp_low]
    have hu_eq : u = L / Real.log (q : ℝ) - 1 - Real.log (p : ℝ) / Real.log (q : ℝ) := by
      rw [hudef, hlogX_eq]
      field_simp [hlogq_pos.ne']
      ring
    linarith only [hu_eq, hL_div, hlp_div]
  have hu1 : 1 ≤ u := by linarith only [hu_ge]
  have hu3 : u ≤ 3 := by linarith only [hu_le]
  have hv_bounds : ∀ n ∈ s, 1 ≤ Real.log (n : ℝ) / Real.log (q : ℝ) ∧ Real.log (n : ℝ) / Real.log (q : ℝ) ≤ 3 := by
    intro n hn
    have hlogdiffn := hlogdiff n hn
    constructor
    · have h1 : Real.log X / Real.log (q : ℝ) ≤ Real.log (n : ℝ) / Real.log (q : ℝ) := div_le_div_of_nonneg_right (Real.log_le_log hXpos (hmem_bounds n hn).1.le) hlogq_pos.le
      have h2 : 1 ≤ u := hu1
      rw [hudef] at h2
      linarith only [h1, h2]
    · have hle2 : Real.log (n : ℝ) - Real.log X ≤ Real.log 2 := (abs_le.mp hlogdiffn).2
      have hdiv : (Real.log (n : ℝ) - Real.log X) / Real.log (q : ℝ) ≤ Real.log 2 / Real.log (q : ℝ) :=
        div_le_div_of_nonneg_right hle2 hlogq_pos.le
      have hv_eq : Real.log (n : ℝ) / Real.log (q : ℝ) = u + (Real.log (n : ℝ) - Real.log X) / Real.log (q : ℝ) := by
        rw [hudef]
        field_simp [hlogq_pos.ne']
        ring
      have hu3' := hu_le
      have hq2le := hq_log2_le
      linarith only [hv_eq, hdiv, hu3', hq2le]
  have hdiff_buch : ∀ n ∈ s,
      |BuchstabInitial316.buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) - BuchstabInitial316.buchstabInitial u| ≤ Real.log 2 / Real.log (q : ℝ) := by
    intro n hn
    have hvb := hv_bounds n hn
    have h1 := sourceBuchstab_eq_buchstabInitial_568_v4t8z hvb.1 hvb.2
    have h2 := sourceBuchstab_eq_buchstabInitial_568_v4t8z hu1 hu3
    have hlip := LeanLab.BHP1997.LowerShortC165.buchstab_lipschitz_abs
      LeanLab.Languasco2004.ModelCount583.sourceBuchstab_isBuchstab
      LeanLab.Languasco2004.ModelCount583.sourceBuchstab_zeroBelowOne hvb.1 hu1
    rw [h1, h2] at hlip
    have hdiff := hlogdiff n hn
    have hvu : |Real.log (n : ℝ) / Real.log (q : ℝ) - u| ≤ Real.log 2 / Real.log (q : ℝ) := by
      rw [hudef, ← sub_div, abs_div, abs_of_pos hlogq_pos]
      exact div_le_div_of_nonneg_right hdiff hlogq_pos.le
    exact hlip.trans hvu
  set R : ℝ := ∑ n ∈ s, LeanLab.BHP1997.Task308.roughIndicator n q with hRdef
  set S : ℝ := ∑ n ∈ s, LeanLab.Languasco2004.ModelCount583.sourceBuchstab
      (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ) with hSdef
  have hS_rewrite : S = ∑ n ∈ s, BuchstabInitial316.buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ) := by
    rw [hSdef]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hvb := hv_bounds n hn
    rw [sourceBuchstab_eq_buchstabInitial_568_v4t8z hvb.1 hvb.2]
  have hS_bound : |S - (s.card : ℝ) * BuchstabInitial316.buchstabInitial u / Real.log (q : ℝ)| ≤ (s.card : ℝ) * (Real.log 2 / (Real.log (q : ℝ)) ^ 2) := by
    have hEq : S - (s.card : ℝ) * BuchstabInitial316.buchstabInitial u / Real.log (q : ℝ) = ∑ n ∈ s, (BuchstabInitial316.buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) -
          BuchstabInitial316.buchstabInitial u) / Real.log (q : ℝ) := by
      rw [hS_rewrite]
      conv_lhs => rw [← Finset.sum_div]
      have hR : (∑ n ∈ s, (BuchstabInitial316.buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) - BuchstabInitial316.buchstabInitial u) / Real.log (q : ℝ)) =
          (∑ n ∈ s, BuchstabInitial316.buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ))) / Real.log (q : ℝ) -
            (s.card : ℝ) * BuchstabInitial316.buchstabInitial u / Real.log (q : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib]
        have hconst : ∑ n ∈ s, BuchstabInitial316.buchstabInitial u = (s.card : ℝ) * BuchstabInitial316.buchstabInitial u := by simp [Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        field_simp [hlogq_pos.ne']
      rw [hR]
    rw [hEq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ s, |(BuchstabInitial316.buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) - BuchstabInitial316.buchstabInitial u) / Real.log (q : ℝ)|
        ≤ ∑ _n ∈ s, (Real.log 2 / (Real.log (q : ℝ)) ^ 2) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [abs_div, abs_of_pos hlogq_pos]
          have hd := hdiff_buch n hn
          have hstep : |BuchstabInitial316.buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) - BuchstabInitial316.buchstabInitial u| / Real.log (q : ℝ) ≤
              (Real.log 2 / Real.log (q : ℝ)) / Real.log (q : ℝ) := div_le_div_of_nonneg_right hd hlogq_pos.le
          refine hstep.trans ?_
          have he : (Real.log 2 / Real.log (q : ℝ)) / Real.log (q : ℝ) = Real.log 2 / (Real.log (q : ℝ)) ^ 2 := by field_simp [hlogq_pos.ne']
          exact le_of_eq he
      _ = (s.card : ℝ) * (Real.log 2 / (Real.log (q : ℝ)) ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hw0_bounds := BuchstabInitial316.buchstabInitial_bounds hu1 hu3
  set w0 : ℝ := BuchstabInitial316.buchstabInitial u with hw0def
  have hw0_low : (1 / 2 : ℝ) ≤ w0 := by rw [hw0def]; exact hw0_bounds.1
  have hw0_le : w0 ≤ 1 := by rw [hw0def]; exact hw0_bounds.2
  have hcardw : X * w0 - 2 ≤ (s.card : ℝ) * w0 := by
    have hwnn : 0 ≤ w0 := by linarith only [hw0_low]
    have h1 : (X - 2) * w0 ≤ (s.card : ℝ) * w0 := mul_le_mul_of_nonneg_right hcard_ge hwnn
    have h2 : 2 * w0 ≤ 2 := by linarith only [hw0_le]
    linarith only [h1, h2]
  have hcardw_div : X * w0 / Real.log (q : ℝ) - 2 / Real.log (q : ℝ) ≤ (s.card : ℝ) * w0 / Real.log (q : ℝ) := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hcardw hlogq_pos.le
  have hS_lower : X * w0 / Real.log (q : ℝ) - (2 / Real.log (q : ℝ) + 2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2) ≤ S := by
    obtain ⟨hSabs1, _⟩ := abs_le.mp hS_bound
    have hE : (s.card : ℝ) * (Real.log 2 / (Real.log (q : ℝ)) ^ 2) ≤ 2 * X * (Real.log 2 / (Real.log (q : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have heq : 2 * X * (Real.log 2 / (Real.log (q : ℝ)) ^ 2) = 2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 := by ring
    rw [hw0def] at hcardw_div
    linarith only [hSabs1, hcardw_div, hE, heq]
  have hD' : |R - S| ≤ C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ)) := by
    have h := hDapp
    rw [show (∑ n ∈ s, (LeanLab.BHP1997.Task308.roughIndicator n q - LeanLab.Languasco2004.ModelCount583.sourceBuchstab
          (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ))) = R - S from by
      rw [hRdef, hSdef, Finset.sum_sub_distrib]] at h
    exact h
  obtain ⟨hD1, _⟩ := abs_le.mp hD'
  have hR_lower : X * w0 / Real.log (q : ℝ) - (2 / Real.log (q : ℝ) + 2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 +
        C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ))) ≤ R := by linarith only [hS_lower, hD1]
  have hηT : 10000 * (C + 1) ≤ η * T := by
    have hηT_eq : η * T = 10000 * (C + 1) * (1 + η) := by
      rw [hTdef]
      field_simp [hη.ne']
    rw [hηT_eq]
    have h1 : (1 : ℝ) ≤ 1 + η := by linarith only [hη]
    calc 10000 * (C + 1) = 10000 * (C + 1) * 1 := by ring
      _ ≤ 10000 * (C + 1) * (1 + η) := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hηL : 10000 ≤ η * L := by
    have h1 : 10000 * (C + 1) ≤ η * L := le_trans hηT (mul_le_mul_of_nonneg_left hL hη.le)
    have h2 : (1 : ℝ) ≤ C + 1 := by linarith only [hCpos]
    have h3 : 10000 ≤ 10000 * (C + 1) := by
      calc (10000 : ℝ) = 10000 * 1 := by ring
        _ ≤ 10000 * (C + 1) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    linarith only [h1, h3]
  have hηX : 6 ≤ η * X := by
    have hηlogX : (5000 : ℝ) ≤ η * Real.log X := by
      have h1 := mul_le_mul_of_nonneg_left hlogX_ge hη.le
      have h3 := mul_le_mul_of_nonneg_left hηL (by norm_num : (0 : ℝ) ≤ 17 / 33)
      have hnum : (5000 : ℝ) ≤ (17 / 33 : ℝ) * 10000 := by norm_num
      have h3' : (5000 : ℝ) ≤ η * ((17 / 33 : ℝ) * L) := by
        have he : η * ((17 / 33 : ℝ) * L) = (17 / 33 : ℝ) * (η * L) := by ring
        rw [he]
        linarith only [h3, hnum]
      linarith only [h3', h1]
    have hXge : 1 + Real.log X ≤ X := by
      have h := Real.add_one_le_exp (Real.log X)
      rw [Real.exp_log hXpos] at h
      linarith only [h]
    have h2 := mul_le_mul_of_nonneg_left hXge hη.le
    have h3 : η * (1 + Real.log X) = η + η * Real.log X := by ring
    linarith only [h2, h3, hηlogX, hη]
  have hpiece1 : 2 / Real.log (q : ℝ) ≤ (η / 3) * (X / Real.log (q : ℝ)) := by
    rw [div_le_iff₀ hlogq_pos]
    have h1 : 2 ≤ (η / 3) * X := by
      have := mul_le_mul_of_nonneg_left hηX (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have he : (1 / 3) * (η * X) = (η / 3) * X := by ring
      linarith only [this, he]
    calc 2 ≤ (η / 3) * X := h1
      _ = (η / 3) * (X / Real.log (q : ℝ)) * Real.log (q : ℝ) := by field_simp [hlogq_pos.ne']
  have hpiece2 : 2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 ≤ (η / 3) * (X / Real.log (q : ℝ)) := by
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [this]
    have hmul := mul_le_mul_of_nonneg_left hq_log_low hη.le
    have hleft : (211 / 990 : ℝ) * 10000 ≤ η * ((211 / 990 : ℝ) * L) := by
      have h := mul_le_mul_of_nonneg_left hηL (by norm_num : (0 : ℝ) ≤ 211 / 990)
      have he : η * ((211 / 990 : ℝ) * L) = (211 / 990 : ℝ) * (η * L) := by ring
      rw [he]
      exact h
    have hge : 6 ≤ η * Real.log (q : ℝ) := by
      have h211 : (6 : ℝ) ≤ (211 / 990 : ℝ) * 10000 := by norm_num
      linarith only [hmul, hleft, h211]
    have h6 : 6 * Real.log 2 ≤ η * Real.log (q : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hlog2le (by norm_num : (0 : ℝ) ≤ 6)
      linarith only [h1, hge]
    have hfac : 0 ≤ X / (3 * (Real.log (q : ℝ)) ^ 2) := by positivity
    have h := mul_le_mul_of_nonneg_right h6 hfac
    have e1 : (6 * Real.log 2) * (X / (3 * (Real.log (q : ℝ)) ^ 2)) = 2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 := by
      field_simp [hlogq_pos.ne']
      ring
    have e2 : (η * Real.log (q : ℝ)) * (X / (3 * (Real.log (q : ℝ)) ^ 2)) = (η / 3) * (X / Real.log (q : ℝ)) := by field_simp [hlogq_pos.ne']
    rwa [e1, e2] at h
  have hpiece3 : C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ)) ≤ (η / 3) * (X / Real.log (q : ℝ)) := by
    have hpow : (Real.log Xa) ^ (-(2 : ℝ)) = 1 / (Real.log Xa) ^ 2 := by rw [Real.rpow_neg hlogXa_pos.le, Real.rpow_two, one_div]
    have hb_le : (b : ℝ) ≤ 2 * X := hb_le_2X
    have hErr_le : C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ)) ≤ 2 * C * X / (Real.log Xa) ^ 2 := by
      rw [hpow]
      have h1 : C * (b : ℝ) * (1 / (Real.log Xa) ^ 2) ≤ C * (2 * X) * (1 / (Real.log Xa) ^ 2) := by
        apply mul_le_mul_of_nonneg_right
        · exact mul_le_mul_of_nonneg_left hb_le hCpos.le
        · positivity
      refine h1.trans_eq ?_
      field_simp [hlogXa_pos.ne']
    refine hErr_le.trans ?_
    have hlogXa_ge : (17 / 33 : ℝ) * L ≤ Real.log Xa := by
      rw [hlogXa_eq]
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      linarith only [hlogX_ge, hlog4]
    have hsq : ((17 / 33 : ℝ) * L) ^ 2 ≤ (Real.log Xa) ^ 2 := by
      have hnon : 0 ≤ (17 / 33 : ℝ) * L := by positivity
      simpa [sq] using mul_self_le_mul_self hnon hlogXa_ge
    have hηsq : η * ((17 / 33 : ℝ) * L) ^ 2 ≤ η * (Real.log Xa) ^ 2 := mul_le_mul_of_nonneg_left hsq hη.le
    have hηLsq : 10000 * (C + 1) * L ≤ η * L * L := by
      have hTL : 10000 * (C + 1) ≤ η * L := le_trans hηT (mul_le_mul_of_nonneg_left hL hη.le)
      have h := mul_le_mul_of_nonneg_right hTL hLpos.le
      linarith only [h]
    have htarget : 6 * C * Real.log (q : ℝ) ≤ η * (Real.log Xa) ^ 2 := by
      have hmulC : 10000 * (C + 1) * L ≤ η * L * L := hηLsq
      have hcoef : (48 / 33 : ℝ) * C * L ≤ η * ((17 / 33 : ℝ) * L) ^ 2 := by
        have hCL : (48 / 33 : ℝ) * C * L ≤ (10000 * (C + 1) * L) * ((17 / 33 : ℝ) ^ 2) := by
          have h1 : (48 / 33 : ℝ) ≤ 10000 * (17 / 33 : ℝ) ^ 2 := by norm_num
          have h2 : 0 ≤ C * L := mul_nonneg hCpos.le hLpos.le
          have h3 : 0 ≤ L := hLpos.le
          have h4 : C * L ≤ (C + 1) * L := by exact mul_le_mul_of_nonneg_right (by linarith only [hCpos]) h3
          calc (48 / 33 : ℝ) * C * L = (48 / 33) * (C * L) := by ring
            _ ≤ (10000 * (17 / 33 : ℝ) ^ 2) * (C * L) := mul_le_mul_of_nonneg_right h1 h2
            _ ≤ (10000 * (17 / 33 : ℝ) ^ 2) * ((C + 1) * L) := mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = (10000 * (C + 1) * L) * ((17 / 33 : ℝ) ^ 2) := by ring
        have hmul := mul_le_mul_of_nonneg_left hmulC (by norm_num : (0 : ℝ) ≤ (17 / 33 : ℝ) ^ 2)
        linarith only [hCL, hmul]
      have hqle := hq_log_high
      have h1 := mul_le_mul_of_nonneg_left hqle (by positivity : (0 : ℝ) ≤ 6 * C)
      have h2 : (6 * C) * ((8 / 33 : ℝ) * L) = (48 / 33 : ℝ) * C * L := by ring
      linarith only [h1, h2, hcoef, hηsq]
    have hfac : 0 ≤ X / (3 * (Real.log Xa) ^ 2 * Real.log (q : ℝ)) := by positivity
    have h := mul_le_mul_of_nonneg_right htarget hfac
    have e1 : (6 * C * Real.log (q : ℝ)) * (X / (3 * (Real.log Xa) ^ 2 * Real.log (q : ℝ))) =
        2 * C * X / (Real.log Xa) ^ 2 := by
      field_simp [hlogq_pos.ne', hlogXa_pos.ne']
      ring
    have e2 : (η * (Real.log Xa) ^ 2) * (X / (3 * (Real.log Xa) ^ 2 * Real.log (q : ℝ))) =
        (η / 3) * (X / Real.log (q : ℝ)) := by field_simp [hlogq_pos.ne', hlogXa_pos.ne']
    rwa [e1, e2] at h
  have hbracket : 2 / Real.log (q : ℝ) + 2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 +
      C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ)) ≤ η * (X / Real.log (q : ℝ)) := by
    have hsum := add_le_add (add_le_add hpiece1 hpiece2) hpiece3
    linarith only [hsum]
  have hR_eq : (modelSifted Y (p * q) q : ℝ) = R := by
    rw [hRdef]
    have hqp : q ≤ p := le_of_lt (by exact_mod_cast hq2)
    have h := modelSifted_eq_roughSum_fsm4_v4t8z Y p q hp hq hqp
    have haeq : a = ⌊Y / ((p : ℝ) * q)⌋₊ := by rw [hadef, hXdef]
    have hbeq : b = ⌊2 * (Y / ((p : ℝ) * q))⌋₊ := by rw [hbdef, hXdef]
    rw [hsdef, haeq, hbeq]
    exact h
  rw [hR_eq]
  have hscale : Y / ((p : ℝ) * q * Real.log (q : ℝ)) = X / Real.log (q : ℝ) := by
    rw [hXdef]
    field_simp [hpR.ne', hqR.ne', hlogq_pos.ne']
  rw [hscale]
  have hfinal : (BuchstabInitial316.buchstabInitial u - η) * (X / Real.log (q : ℝ)) ≤ X * w0 / Real.log (q : ℝ) -
        (2 / Real.log (q : ℝ) + 2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 + C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ))) := by
    have e : (BuchstabInitial316.buchstabInitial u - η) * (X / Real.log (q : ℝ)) = X * w0 / Real.log (q : ℝ) - η * (X / Real.log (q : ℝ)) := by
      rw [hw0def]
      ring
    rw [e]
    linarith only [hbracket]
  exact hfinal.trans hR_lower
theorem pair_weight_upper_v4t8z :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)), ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p), Y / ((p : ℝ) * q * Real.log q) ≤ K * (Y / Real.log Y) := by
  refine ⟨4 * (990 / 211), by norm_num, Real.exp 10000, ?_⟩
  intro Y hY
  have hY1 : 1 < Y := by
    have := Real.add_one_lt_exp (by norm_num : (10000 : ℝ) ≠ 0)
    linarith
  have hY0 : 0 < Y := by linarith
  have hL : 10000 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 10000) hY
    rwa [Real.log_exp] at this
  set L := Real.log Y with hLdef
  have hLpos : 0 < L := by linarith
  set a := Y ^ (211 / 990 : ℝ) with ha
  set b := Y ^ (8 / 33 : ℝ) with hb
  have hapos : 0 < a := Real.rpow_pos_of_pos hY0 _
  have hbpos : 0 < b := Real.rpow_pos_of_pos hY0 _
  have hla : Real.log a = 211 / 990 * L := Real.log_rpow hY0 _
  have hlb : Real.log b = 8 / 33 * L := Real.log_rpow hY0 _
  have hla4 : 4 ≤ Real.log a := by rw [hla]; linarith
  have ha2 : 2 ≤ a := by
    have h1 := Real.exp_log hapos
    have h2 := Real.exp_le_exp.mpr hla4
    have h3 := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num)
  set T := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime with hT
  set S := ∑ n ∈ T, (1 : ℝ) / n with hS
  have hS2 : S ≤ 2 := by
    set y : ℕ := ⌊a⌋₊ with hydef
    set w : ℕ := ⌊b⌋₊ with hwdef
    have hfb := LeanLab.Languasco2004.Decomp564aRoughLeaves.floor_power_log_bounds30 Y (211 / 990) hY1 (by norm_num) hL
    have hfb2 := LeanLab.Languasco2004.Decomp564aRoughLeaves.floor_power_log_bounds30 Y (8 / 33) hY1 (by norm_num) hL
    have hy2 : 2 ≤ y := by simpa [hydef, ha] using hfb.1
    have hw2 : 2 ≤ w := by simpa [hwdef, hb] using hfb2.1
    have hlogy : (211 / 990 : ℝ) * L - Real.log 2 ≤ Real.log y := by simpa [hydef, ha, hLdef] using hfb.2.1
    have hlogy_hi : Real.log y ≤ (211 / 990 : ℝ) * L := by simpa [hydef, ha, hLdef] using hfb.2.2
    have hlogw_hi : Real.log w ≤ (8 / 33 : ℝ) * L := by simpa [hwdef, hb, hLdef] using hfb2.2.2
    have hyw : y ≤ w := by
      rw [hydef, hwdef]
      exact Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num))
    have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlogy_pos : 0 < Real.log y := by
      have h2 : (2 : ℝ) ≤ y := by exact_mod_cast hy2
      exact Real.log_pos (by linarith)
    have hlogw_pos : 0 < Real.log w := by
      have h2 : (2 : ℝ) ≤ w := by exact_mod_cast hw2
      exact Real.log_pos (by linarith)
    have hlogy_lo : 20 ≤ Real.log y := by
      have hlin : (211 / 990 : ℝ) * L - Real.log 2 ≥ 20 := by
        have hL' := mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 211 / 990)
        norm_num at hL'
        linarith
      linarith
    have hratio : Real.log w / Real.log y ≤ 2 := by
      rw [div_le_iff₀ hlogy_pos]
      have h2 : (211 / 990 : ℝ) * L * 2 ≥ (8 / 33 : ℝ) * L := by
        have hL' := mul_le_mul_of_nonneg_left hL (by norm_num : (0 : ℝ) ≤ 182 / 990)
        have he : ((8 / 33 : ℝ) * L) = (211 / 990 : ℝ) * L * 2 - (182 / 990 : ℝ) * L := by ring
        have hpos : (182 / 990 : ℝ) * L ≥ 0 := by positivity
        linarith
      nlinarith
    have hlogratio : Real.log (Real.log w / Real.log y) ≤ Real.log 2 := Real.log_le_log (div_pos hlogw_pos hlogy_pos) hratio
    have hlogdiff : Real.log (Real.log w) - Real.log (Real.log y) = Real.log (Real.log w / Real.log y) := by rw [Real.log_div hlogw_pos.ne' hlogy_pos.ne']
    have h14 : 14 / Real.log y ≤ 1 := by
      rw [div_le_one hlogy_pos]
      linarith
    have hS_eq : S = LeanLab.PNTSieve.Mertens.E w - LeanLab.PNTSieve.Mertens.E y := by
      rw [hS, hT]
      simp only [hydef, hwdef]
      exact (LeanLab.Languasco2004.Decomp564aRoughLeaves.priv_E_block_eq30 y w (by simpa [hydef, hwdef] using hyw)).symm
    have hbnd := (LeanLab.Languasco2004.Decomp564aRoughLeaves.priv_reciprocal_block_bounds30 y w hy2 (by simpa [hydef, hwdef] using hyw)).2
    rw [hlogdiff] at hbnd
    rw [hS_eq]
    linarith [hbnd, hlogratio, hlog2le, h14]
  have hS0 : 0 ≤ S := sum_nonneg (fun _ _ => by positivity)
  set c := 990 / 211 * (Y / L) with hc
  have hc0 : 0 ≤ c := by positivity
  have memT : ∀ n : ℕ, n.Prime → a < n → (n : ℝ) ≤ b → n ∈ T := by
    intro n hn h1 h2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hapos.le).mpr h1, Nat.le_floor h2⟩, hn⟩
  have hab' : a = b⁻¹ * Y ^ (41 / 90 : ℝ) := by
    rw [ha, hb, ← Real.rpow_neg hY0.le, ← Real.rpow_add hY0]
    norm_num
  have hqa : ∀ p q : ℕ, 0 < (p : ℝ) → (p : ℝ) ≤ b → (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < q → a < q := by
    intro p q hp hpb hq
    rw [hab']
    calc b⁻¹ * Y ^ (41 / 90 : ℝ) ≤ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) := mul_le_mul_of_nonneg_right (inv_anti₀ hp hpb) (by positivity)
      _ < q := hq
  have step1 :
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ b),
        ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          Y / ((p : ℝ) * q * Real.log q) ≤ ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ b), c * (1 / (p : ℝ)) * S := by
    apply sum_le_sum
    intro p hp
    obtain ⟨_, hpP, _, hp2⟩ := mem_filter.mp hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
    rw [hS, mul_sum]
    refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    · intro q hq
      obtain ⟨_, hqP, hq1, _⟩ := mem_filter.mp hq
      have hq0 : (0 : ℝ) < q := by exact_mod_cast hqP.pos
      have haq := hqa p q hp0 hp2 hq1
      have hlq : 211 / 990 * L ≤ Real.log q := by rw [← hla]; exact Real.log_le_log hapos haq.le
      have e : c * (1 / (p : ℝ)) * (1 / (q : ℝ)) = Y / ((p : ℝ) * q * (211 / 990 * L)) := by
        have := hp0.ne'; have := hq0.ne'; have := hLpos.ne'
        rw [hc]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left hY0.le (by positivity)
        (mul_le_mul_of_nonneg_left hlq (by positivity))
    · intro q hq
      obtain ⟨_, hqP, hq1, hq2⟩ := mem_filter.mp hq
      exact memT q hqP (hqa p q hp0 hp2 hq1) (hq2.le.trans hp2)
    · intro q _ _
      positivity
  have step2 :
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ b), c * (1 / (p : ℝ)) * S ≤
      ∑ p ∈ T, c * (1 / (p : ℝ)) * S := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨_, hpP, hp1, hp2⟩ := mem_filter.mp hp
      have hA : a ≤ Y ^ (41 / 180 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num)
      exact memT p hpP (hA.trans_lt hp1) hp2
    · intro p _ _
      positivity
  have step3 : ∑ p ∈ T, c * (1 / (p : ℝ)) * S = c * S * S := by rw [← sum_mul, ← mul_sum]
  have hSS : S * S ≤ 4 := by nlinarith
  calc _ ≤ _ := step1
    _ ≤ _ := step2
    _ = c * S * S := step3
    _ ≤ c * 4 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hSS hc0
    _ = 4 * (990 / 211) * (Y / L) := by rw [hc]; ring
set_option maxHeartbeats 1000000 in
private lemma prime_recip_block_ge_v4t8z (Y a b : ℝ) (hY : 1 < Y) (ha1000 : 1 / 1000 ≤ a)
    (hab : a ≤ b) (hb2 : b ≤ 2 * a) (hLbig : 10000 ≤ Real.log Y) :
    Real.log (b / a) - 100 / (a * Real.log Y) ≤ ∑ p ∈ (Ioc ⌊Y ^ a⌋₊ ⌊Y ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
  have hYpos : 0 < Y := by linarith
  have hLpos : 0 < Real.log Y := Real.log_pos hY
  have hapos : 0 < a := by linarith
  have hbpos : 0 < b := lt_of_lt_of_le hapos hab
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hA10 : (10 : ℝ) ≤ a * Real.log Y := by
    have h := mul_le_mul ha1000 hLbig (by norm_num) (by positivity)
    calc (10 : ℝ) = (1 / 1000 : ℝ) * 10000 := by norm_num
      _ ≤ a * Real.log Y := h
  have hApos : 0 < a * Real.log Y := by linarith
  have hBpos : 0 < b * Real.log Y := mul_pos hbpos hLpos
  have hBA : a * Real.log Y ≤ b * Real.log Y := mul_le_mul_of_nonneg_right hab hLpos.le
  have hB2A : b * Real.log Y ≤ 2 * (a * Real.log Y) := by nlinarith [hb2, hLpos]
  have hfb := LeanLab.Languasco2004.Decomp564aRoughLeaves.floor_power_log_bounds30 Y a hY ha1000 hLbig
  have hfb2 := LeanLab.Languasco2004.Decomp564aRoughLeaves.floor_power_log_bounds30 Y b hY (le_trans ha1000 hab) hLbig
  have hy2 : 2 ≤ ⌊Y ^ a⌋₊ := hfb.1
  have hw2 : 2 ≤ ⌊Y ^ b⌋₊ := hfb2.1
  set la : ℝ := Real.log (⌊Y ^ a⌋₊ : ℝ) with hladef
  set lb : ℝ := Real.log (⌊Y ^ b⌋₊ : ℝ) with hlbdef
  have hla_lo : a * Real.log Y - Real.log 2 ≤ la := by rw [hladef]; exact hfb.2.1
  have hla_hi : la ≤ a * Real.log Y := by rw [hladef]; exact hfb.2.2
  have hlb_lo : b * Real.log Y - Real.log 2 ≤ lb := by rw [hlbdef]; exact hfb2.2.1
  have hlb_hi : lb ≤ b * Real.log Y := by rw [hlbdef]; exact hfb2.2.2
  have hla_pos : 0 < la := by
    rw [hladef]
    have h2 : (2 : ℝ) ≤ (⌊Y ^ a⌋₊ : ℝ) := by exact_mod_cast hy2
    exact Real.log_pos (by linarith)
  have hlb_pos : 0 < lb := by
    rw [hlbdef]
    have h2 : (2 : ℝ) ≤ (⌊Y ^ b⌋₊ : ℝ) := by exact_mod_cast hw2
    exact Real.log_pos (by linarith)
  have hyw : ⌊Y ^ a⌋₊ ≤ ⌊Y ^ b⌋₊ := Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hY.le hab)
  have hla_le_lb : la ≤ lb := by
    rw [hladef, hlbdef]
    have hpos : (0 : ℝ) < (⌊Y ^ a⌋₊ : ℝ) := by
      have h2 : (2 : ℝ) ≤ (⌊Y ^ a⌋₊ : ℝ) := by exact_mod_cast hy2
      linarith
    exact Real.log_le_log hpos (by exact_mod_cast hyw)
  have hla_half : (a * Real.log Y) / 2 ≤ la := by nlinarith [hla_lo, hA10, hlog2le]
  have hlb_half : (b * Real.log Y) / 2 ≤ lb := by nlinarith [hlb_lo, hA10, hBA, hlog2le]
  have hratio_lo : (b * Real.log Y - Real.log 2) / (a * Real.log Y) ≤ lb / la := by
    rw [div_le_div_iff₀ hApos hla_pos]
    have hnum : 0 ≤ b * Real.log Y - Real.log 2 := by linarith
    have h1 : (b * Real.log Y - Real.log 2) * la ≤ (b * Real.log Y - Real.log 2) * (a * Real.log Y) := mul_le_mul_of_nonneg_left hla_hi hnum
    have h2 : (b * Real.log Y - Real.log 2) * (a * Real.log Y) ≤ lb * (a * Real.log Y) := mul_le_mul_of_nonneg_right (by linarith) hApos.le
    linarith
  set x := Real.log 2 / (b * Real.log Y) with hxdef
  have hx0 : 0 ≤ x := by rw [hxdef]; positivity
  have hxhalf : x ≤ 1 / 2 := by
    rw [hxdef, div_le_iff₀ hBpos]
    have hprod : Real.log 2 ≤ b * Real.log Y := by linarith
    nlinarith [hprod, hlog2le, hlog2pos, hBpos]
  have hlog_one_sub : -2 * x ≤ Real.log (1 - x) := by
    have hpos : 0 < 1 - x := by linarith
    have hlogz : Real.log (1 / (1 - x)) = - Real.log (1 - x) := by rw [Real.log_div one_ne_zero hpos.ne', Real.log_one, zero_sub]
    have hle := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
    rw [hlogz] at hle
    have heq : 1 / (1 - x) - 1 = x / (1 - x) := by field_simp [hpos.ne']; ring
    have hdiv : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ hpos]; nlinarith [hx0, hxhalf]
    linarith
  have hratio_form : (b * Real.log Y - Real.log 2) / (a * Real.log Y) = (b / a) * (1 - x) := by
    rw [hxdef]
    field_simp [hLpos.ne', hapos.ne', hbpos.ne', hBpos.ne']
  have hba_pos : 0 < b / a := div_pos hbpos hapos
  have hratio_le : (b / a) * (1 - x) ≤ lb / la := by
    rw [← hratio_form]
    exact hratio_lo
  have hl_lower1 : Real.log ((b / a) * (1 - x)) ≤ Real.log (lb / la) := Real.log_le_log (mul_pos hba_pos (by linarith)) hratio_le
  have hxle : x ≤ 1 / (a * Real.log Y) := by
    rw [hxdef, div_le_div_iff₀ hBpos hApos]
    have hprod : Real.log 2 * (a * Real.log Y) ≤ 1 * (b * Real.log Y) := by
      have h1 : Real.log 2 * (a * Real.log Y) ≤ 1 * (a * Real.log Y) := mul_le_mul_of_nonneg_right hlog2le hApos.le
      linarith
    exact hprod
  have hl_lower : Real.log (b / a) - 2 / (a * Real.log Y) ≤ Real.log (lb / la) := by
    have hlogmul : Real.log ((b / a) * (1 - x)) = Real.log (b / a) + Real.log (1 - x) := Real.log_mul hba_pos.ne' (by linarith : 1 - x ≠ 0)
    have h1 : Real.log (b / a) - 2 / (a * Real.log Y) ≤ Real.log (b / a) + Real.log (1 - x) := by
      have hm := mul_le_mul_of_nonneg_left hxle (by norm_num : (0 : ℝ) ≤ 2)
      have he : 2 * (1 / (a * Real.log Y)) = 2 / (a * Real.log Y) := by ring
      linarith
    rw [← hlogmul] at h1
    exact h1.trans hl_lower1
  have hl_nonneg : 0 ≤ Real.log (lb / la) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hla_pos]
    linarith
  have hratio4 : lb / la ≤ 4 := by
    rw [div_le_iff₀ hla_pos]
    nlinarith [hlb_hi, hla_half, hBA, hB2A]
  have hlog4le : Real.log 4 ≤ 2 := by
    have heq : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  have hl_le2 : Real.log (lb / la) ≤ 2 := (Real.log_le_log (div_pos hlb_pos hla_pos) hratio4).trans hlog4le
  set coef := la / (la + Real.log 2) with hcoefdef
  have hdenpos : 0 < la + Real.log 2 := by positivity
  have hcl : Real.log (lb / la) - 2 / (a * Real.log Y) ≤ coef * Real.log (lb / la) := by
    have hfrac_le : Real.log 2 / (la + Real.log 2) ≤ 1 / (a * Real.log Y) := by
      rw [div_le_div_iff₀ hdenpos hApos]
      have h1 : a * Real.log Y ≤ la + Real.log 2 := by linarith
      have hprod : Real.log 2 * (a * Real.log Y) ≤ 1 * (a * Real.log Y) := mul_le_mul_of_nonneg_right hlog2le hApos.le
      linarith
    have hdiff : Real.log (lb / la) - coef * Real.log (lb / la) = Real.log (lb / la) * (Real.log 2 / (la + Real.log 2)) := by
      rw [hcoefdef]
      field_simp [hdenpos.ne']
      ring
    have hm := mul_le_mul hl_le2 hfrac_le (by positivity : 0 ≤ Real.log 2 / (la + Real.log 2)) (by norm_num : (0 : ℝ) ≤ 2)
    have he2 : 2 * (1 / (a * Real.log Y)) = 2 / (a * Real.log Y) := by ring
    linarith [hdiff, hm, he2]
  have herr : 14 / la ≤ 28 / (a * Real.log Y) := by
    rw [div_le_div_iff₀ hla_pos hApos]
    linarith [hla_half]
  have hH : Real.log (b / a) - 100 / (a * Real.log Y) ≤ coef * Real.log (lb / la) - 14 / la := by
    have hlow1 : Real.log (b / a) - 4 / (a * Real.log Y) ≤ coef * Real.log (lb / la) := by
      calc Real.log (b / a) - 4 / (a * Real.log Y) = (Real.log (b / a) - 2 / (a * Real.log Y)) - 2 / (a * Real.log Y) := by ring
        _ ≤ Real.log (lb / la) - 2 / (a * Real.log Y) := sub_le_sub_right hl_lower _
        _ ≤ coef * Real.log (lb / la) := hcl
    have hlow2 : coef * Real.log (lb / la) - 14 / la ≥ Real.log (b / a) - 32 / (a * Real.log Y) := by
      have hsub := sub_le_sub hlow1 herr
      have h1 : Real.log (b / a) - 4 / (a * Real.log Y) - 28 / (a * Real.log Y) = Real.log (b / a) - 32 / (a * Real.log Y) := by ring
      linarith [hsub, h1]
    have h32 : (32 : ℝ) / (a * Real.log Y) ≤ 100 / (a * Real.log Y) := div_le_div_of_nonneg_right (by norm_num) hApos.le
    have hlow3 : Real.log (b / a) - 100 / (a * Real.log Y) ≤ Real.log (b / a) - 32 / (a * Real.log Y) := sub_le_sub_left h32 _
    exact hlow3.trans hlow2
  have hblk := LeanLab.Languasco2004.Decomp564aRoughLeaves.priv_reciprocal_block_bounds30
    ⌊Y ^ a⌋₊ ⌊Y ^ b⌋₊ hy2 hyw
  have hEq := LeanLab.Languasco2004.Decomp564aRoughLeaves.priv_E_block_eq30
    ⌊Y ^ a⌋₊ ⌊Y ^ b⌋₊ hyw
  rw [hEq] at hblk
  have hblk' : coef * Real.log (lb / la) - 14 / la ≤ ∑ p ∈ (Ioc ⌊Y ^ a⌋₊ ⌊Y ^ b⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
    have hlog_eq : Real.log (lb / la) = Real.log lb - Real.log la := Real.log_div hlb_pos.ne' hla_pos.ne'
    rw [hcoefdef, hlog_eq]
    simpa only [hladef, hlbdef] using hblk.1
  exact hH.trans hblk' 
private lemma kernel_summand_eq_v4t8z (Y p q : ℝ) (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q)
    (htl : 41 / 180 ≤ Real.log p / Real.log Y)
    (htu : Real.log p / Real.log Y ≤ 8 / 33)
    (hul : 41 / 90 - Real.log p / Real.log Y ≤ Real.log q / Real.log Y)
    (huu : Real.log q / Real.log Y ≤ Real.log p / Real.log Y) :
    BuchstabInitial316.buchstabInitial (Real.log (Y / (p * q)) / Real.log q) * (Y / (p * q * Real.log q)) = (Y / Real.log Y) *
        (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) /
              (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) *
              (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / (p * q) := by
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  set t : ℝ := Real.log p / Real.log Y with htdef
  set u : ℝ := Real.log q / Real.log Y with hudef
  have ht0 : 0 < t := by
    have : (41 / 180 : ℝ) ≤ t := htl
    linarith
  have hu_le_t : u ≤ t := huu
  have ht_le : t ≤ 8 / 33 := htu
  have hu0 : 0 < u := by
    have : (41 / 90 : ℝ) - t ≤ u := hul
    linarith
  obtain ⟨_, _, hv0, hv2, hv3⟩ := Kernel568.region4_argument t u htl htu hul huu
  have hlp_eq : Real.log p = t * Real.log Y := by rw [htdef]; field_simp [hL.ne']
  have hlq_eq : Real.log q = u * Real.log Y := by rw [hudef]; field_simp [hL.ne']
  have hlogYpq : Real.log (Y / (p * q)) = Real.log Y - Real.log p - Real.log q := by
    rw [Real.log_div hY0.ne' (mul_pos hp hq).ne', Real.log_mul hp.ne' hq.ne']
    ring
  have hv_eq : Real.log (Y / (p * q)) / Real.log q = (1 - t - u) / u := by
    rw [hlogYpq, hlp_eq, hlq_eq]
    field_simp [hL.ne', hu0.ne']
  have h2 : 2 ≤ (1 - t - u) / u := hv2
  have h3 : (1 - t - u) / u ≤ 3 := hv3
  rw [hv_eq, BuchstabInitial316.buchstabInitial_eq_log h2]
  have hvm1 : (1 - t - u) / u - 1 = (1 - t) / u - 2 := by field_simp [hu0.ne']; ring
  rw [hvm1, hlq_eq]
  have h1tu : 1 - t - u ≠ 0 := by linarith [hv0]
  field_simp [hL.ne', h1tu, hu0.ne', ht0.ne', hp.ne', hq.ne']
private lemma kernel_sum_reduce_v4t8z (Y : ℝ) (hY : 1 < Y) :
    (∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
      ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
        BuchstabInitial316.buchstabInitial (Real.log (Y / ((p : ℝ) * q)) / Real.log q) * (Y / ((p : ℝ) * q * Real.log q))) =
    (Y / Real.log Y) * ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)), ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p), (Real.log p / Real.log Y * (Real.log q / Real.log Y) *
            ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) /
              (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) /
            ((p : ℝ) * q) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨_, hpp, hp1, hp2⟩ := Finset.mem_filter.mp hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  obtain ⟨_, hqp, hq1, hq2⟩ := Finset.mem_filter.mp hq
  have hY0 : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
  have htl : 41 / 180 ≤ Real.log (p : ℝ) / Real.log Y := by
    rw [le_div_iff₀ hL]
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) hp1
    rw [Real.log_rpow hY0] at h
    exact le_of_lt h
  have htu : Real.log (p : ℝ) / Real.log Y ≤ 8 / 33 := by
    rw [div_le_iff₀ hL]
    have h := Real.log_le_log hpR hp2
    rw [Real.log_rpow hY0] at h
    exact h
  have hul : 41 / 90 - Real.log (p : ℝ) / Real.log Y ≤ Real.log (q : ℝ) / Real.log Y := by
    have h := Real.log_lt_log
      (mul_pos (inv_pos.mpr hpR) (Real.rpow_pos_of_pos hY0 _)) hq1
    rw [Real.log_mul (inv_ne_zero hpR.ne') (Real.rpow_pos_of_pos hY0 _).ne', Real.log_inv, Real.log_rpow hY0] at h
    rw [le_div_iff₀ hL]
    have he : (41 / 90 - Real.log (p : ℝ) / Real.log Y) * Real.log Y = (41 / 90 : ℝ) * Real.log Y - Real.log (p : ℝ) := by field_simp [hL.ne']
    rw [he]
    linarith
  have huu : Real.log (q : ℝ) / Real.log Y ≤ Real.log (p : ℝ) / Real.log Y := div_le_div_of_nonneg_right (Real.log_le_log hqR (le_of_lt hq2)) hL.le
  have hk := kernel_summand_eq_v4t8z Y (p : ℝ) (q : ℝ) hY hpR hqR htl htu hul huu
  rw [hk]
  ring
private lemma log_one_add_ge_v4t8z {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hpos)
  rw [one_div, Real.log_inv] at h
  have he : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    rw [eq_div_iff hpos.ne', sub_mul, one_mul, inv_mul_cancel₀ hpos.ne']
    ring
  linarith
private lemma kernel_basic_v4t8z {t u : ℝ} (ht : t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33))
    (hu : u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33)) :
    0 < t ∧ 0 < u ∧ 0 < 1 - t - u ∧ 1 ≤ (1 - t) / u - 2 ∧ 0 < (1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)) ∧
    (1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)) ≤ 1000 := by
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨hu1, hu2⟩ := hu
  have htpos : 0 < t := by linarith
  have hupos : 0 < u := by linarith
  have hv : 0 < 1 - t - u := by linarith
  have harg1 : (1 : ℝ) ≤ (1 - t) / u - 2 := by
    have h2 : (1 : ℝ) + 2 ≤ (1 - t) / u := by
      rw [le_div_iff₀ hupos]
      linarith
    linarith
  have harg : 0 < (1 - t) / u - 2 := by linarith
  have hlogpos : 0 ≤ Real.log ((1 - t) / u - 2) := Real.log_nonneg harg1
  have hnumpos : 0 < 1 + Real.log ((1 - t) / u - 2) := by linarith
  have hdenpos : 0 < t * u * (1 - t - u) := by positivity
  refine ⟨htpos, hupos, hv, harg1, div_pos hnumpos hdenpos, ?_⟩
  have hargle : (1 - t) / u - 2 ≤ 1 / u := by
    have h1 : (1 - t) / u ≤ 1 / u := by
      apply div_le_div_of_nonneg_right _ hupos.le
      linarith
    linarith
  have hargle5 : (1 - t) / u - 2 ≤ 5 := by
    have hu_inv : 1 / u ≤ 5 := by
      rw [div_le_iff₀ hupos]
      linarith
    linarith
  have hlogle : Real.log ((1 - t) / u - 2) ≤ 4 := by
    have h1 := Real.log_le_log harg hargle5
    have h2 : Real.log (5 : ℝ) ≤ 4 := by
      have h3 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
      linarith
    linarith
  have hnumle : 1 + Real.log ((1 - t) / u - 2) ≤ 5 := by linarith
  have hdenge : (1 / 100 : ℝ) ≤ t * u * (1 - t - u) := by
    have h1 : (1 / 100 : ℝ) ≤ (41 / 180 : ℝ) * (211 / 990) * (17 / 33) := by norm_num
    have h2 : (41 / 180 : ℝ) * (211 / 990) * (17 / 33) ≤ t * u * (1 - t - u) := by
      have htu : (41 / 180 : ℝ) * (211 / 990) ≤ t * u := mul_le_mul ht1 hu1 (by norm_num) (by linarith)
      exact mul_le_mul htu (by linarith) (by norm_num) (by positivity)
    linarith
  calc (1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u))
      ≤ 5 / (1 / 100) := by apply div_le_div₀ (by linarith) hnumle (by norm_num) hdenge
    _ ≤ 1000 := by norm_num
private lemma kernel_mono_u_v4t8z {t u1 u2 : ℝ} (ht : t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33))
    (hu1 : u1 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33))
    (hu12 : u1 ≤ u2) (hu2 : u2 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33)) :
    (1 + Real.log ((1 - t) / u2 - 2)) / (t * u2 * (1 - t - u2)) ≤ (1 + Real.log ((1 - t) / u1 - 2)) / (t * u1 * (1 - t - u1)) := by
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨hu1a, hu1b⟩ := hu1
  obtain ⟨hu2a, hu2b⟩ := hu2
  obtain ⟨htpos, hupos1, hv1, harg1, hnpos1, _⟩ := kernel_basic_v4t8z ⟨ht1, ht2⟩ ⟨hu1a, hu1b⟩
  obtain ⟨_, hupos2, hv2, harg2, hnpos2, _⟩ := kernel_basic_v4t8z ⟨ht1, ht2⟩ ⟨hu2a, hu2b⟩
  have hden1pos : 0 < t * u1 * (1 - t - u1) := by positivity
  have hden2pos : 0 < t * u2 * (1 - t - u2) := by positivity
  have hnum1nn : 0 ≤ 1 + Real.log ((1 - t) / u1 - 2) := by
    have := Real.log_nonneg harg1
    linarith
  have hnle : 1 + Real.log ((1 - t) / u2 - 2) ≤ 1 + Real.log ((1 - t) / u1 - 2) := by
    have hle : (1 - t) / u2 - 2 ≤ (1 - t) / u1 - 2 := by
      have h1 : (1 - t) / u2 ≤ (1 - t) / u1 := div_le_div_of_nonneg_left (by linarith) (by linarith) hu12
      linarith
    have := Real.log_le_log (by linarith : 0 < (1 - t) / u2 - 2) hle
    linarith
  have hdenle : t * u1 * (1 - t - u1) ≤ t * u2 * (1 - t - u2) := by
    have he : t * u2 * (1 - t - u2) - t * u1 * (1 - t - u1) = t * (u2 - u1) * (1 - t - u1 - u2) := by ring
    have hnn : 0 ≤ t * (u2 - u1) * (1 - t - u1 - u2) := by
      have h1 : 0 ≤ t := by linarith
      have h2 : 0 ≤ u2 - u1 := by linarith
      have h3 : 0 ≤ 1 - t - u1 - u2 := by linarith
      exact mul_nonneg (mul_nonneg h1 h2) h3
    linarith
  rw [div_le_div_iff₀ hden2pos hden1pos]
  calc (1 + Real.log ((1 - t) / u2 - 2)) * (t * u1 * (1 - t - u1))
      ≤ (1 + Real.log ((1 - t) / u1 - 2)) * (t * u1 * (1 - t - u1)) := mul_le_mul_of_nonneg_right hnle hden1pos.le
    _ ≤ (1 + Real.log ((1 - t) / u1 - 2)) * (t * u2 * (1 - t - u2)) := mul_le_mul_of_nonneg_left hdenle hnum1nn
private lemma kernel_mono_t_v4t8z {t1 t2 u : ℝ} (ht1 : t1 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33))
    (ht2 : t2 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33)) (ht12 : t1 ≤ t2)
    (hu : u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33)) :
    (1 + Real.log ((1 - t2) / u - 2)) / (t2 * u * (1 - t2 - u)) ≤ (1 + Real.log ((1 - t1) / u - 2)) / (t1 * u * (1 - t1 - u)) := by
  obtain ⟨ht11, ht12'⟩ := ht1
  obtain ⟨ht21, ht22⟩ := ht2
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨htpos1, hupos, hv1, harg1, hnpos1, _⟩ := kernel_basic_v4t8z ⟨ht11, ht12'⟩ ⟨hu1, hu2⟩
  obtain ⟨htpos2, _, hv2, harg2, hnpos2, _⟩ := kernel_basic_v4t8z ⟨ht21, ht22⟩ ⟨hu1, hu2⟩
  have hden1pos : 0 < t1 * u * (1 - t1 - u) := by positivity
  have hden2pos : 0 < t2 * u * (1 - t2 - u) := by positivity
  have hnum1nn : 0 ≤ 1 + Real.log ((1 - t1) / u - 2) := by
    have := Real.log_nonneg harg1
    linarith
  have hnle : 1 + Real.log ((1 - t2) / u - 2) ≤ 1 + Real.log ((1 - t1) / u - 2) := by
    have hle : (1 - t2) / u - 2 ≤ (1 - t1) / u - 2 := by
      have h1 : (1 - t2) / u ≤ (1 - t1) / u := div_le_div_of_nonneg_right (by linarith) hupos.le
      linarith
    have := Real.log_le_log (by linarith : 0 < (1 - t2) / u - 2) hle
    linarith
  have hdenle : t1 * u * (1 - t1 - u) ≤ t2 * u * (1 - t2 - u) := by
    have he : t2 * u * (1 - t2 - u) - t1 * u * (1 - t1 - u) = u * (t2 - t1) * (1 - u - t1 - t2) := by ring
    have hnn : 0 ≤ u * (t2 - t1) * (1 - u - t1 - t2) := by
      have h1 : 0 ≤ u := by linarith
      have h2 : 0 ≤ t2 - t1 := by linarith
      have h3 : 0 ≤ 1 - u - t1 - t2 := by linarith
      exact mul_nonneg (mul_nonneg h1 h2) h3
    linarith
  rw [div_le_div_iff₀ hden2pos hden1pos]
  calc (1 + Real.log ((1 - t2) / u - 2)) * (t1 * u * (1 - t1 - u))
      ≤ (1 + Real.log ((1 - t1) / u - 2)) * (t1 * u * (1 - t1 - u)) := mul_le_mul_of_nonneg_right hnle hden1pos.le
    _ ≤ (1 + Real.log ((1 - t1) / u - 2)) * (t2 * u * (1 - t2 - u)) := mul_le_mul_of_nonneg_left hdenle hnum1nn
private lemma kernel_continuousOn_v4t8z :
    ContinuousOn (fun p : ℝ × ℝ => (1 + Real.log ((1 - p.1) / p.2 - 2)) / (p.1 * p.2 * (1 - p.1 - p.2)))
      (Set.Icc (41 / 180 : ℝ) (8 / 33) ×ˢ Set.Icc (211 / 990 : ℝ) (8 / 33)) := by
  intro p hp
  obtain ⟨htpos, hupos, hv, harg, hFpos, hFle⟩ := kernel_basic_v4t8z hp.1 hp.2
  have h1 : ContinuousAt (fun q : ℝ × ℝ => (1 - q.1) / q.2 - 2) p := by
    refine ContinuousAt.sub ?_ continuousAt_const
    exact ContinuousAt.div (continuousAt_const.sub continuous_fst.continuousAt)
      continuous_snd.continuousAt hupos.ne'
  have h2 : ContinuousAt (fun q : ℝ × ℝ => 1 + Real.log ((1 - q.1) / q.2 - 2)) p := continuousAt_const.add (h1.log (by linarith : (1 - p.1) / p.2 - 2 ≠ 0))
  have h3 : ContinuousAt (fun q : ℝ × ℝ => q.1 * q.2 * (1 - q.1 - q.2)) p := by
    refine ContinuousAt.mul ?_ ?_
    · exact continuous_fst.continuousAt.mul continuous_snd.continuousAt
    · exact (continuousAt_const.sub continuous_fst.continuousAt).sub continuous_snd.continuousAt
  have h4 : p.1 * p.2 * (1 - p.1 - p.2) ≠ 0 := by have := htpos; have := hupos; have := hv; positivity
  exact (h2.div h3 h4).continuousWithinAt
private lemma kernel_uniform_v4t8z :
    ∀ ε > 0, ∃ δ > 0, ∀ t u t' u' : ℝ, t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) → u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) →
      t' ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) → u' ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) →
      |t - t'| ≤ δ → |u - u'| ≤ δ →
      |(1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)) - (1 + Real.log ((1 - t') / u' - 2)) / (t' * u' * (1 - t' - u'))| ≤ ε := by
  intro ε hε
  have hcomp : IsCompact (Set.Icc (41 / 180 : ℝ) (8 / 33) ×ˢ
      Set.Icc (211 / 990 : ℝ) (8 / 33)) := isCompact_Icc.prod isCompact_Icc
  have hunif := hcomp.uniformContinuousOn_of_continuous kernel_continuousOn_v4t8z
  obtain ⟨δ, hδ, hδb⟩ := (Metric.uniformContinuousOn_iff_le.mp hunif) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro t u t' u' ht hu ht' hu' htd hud
  have hmem1 : (t, u) ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) ×ˢ
      Set.Icc (211 / 990 : ℝ) (8 / 33) := ⟨ht, hu⟩
  have hmem2 : (t', u') ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) ×ˢ
      Set.Icc (211 / 990 : ℝ) (8 / 33) := ⟨ht', hu'⟩
  have hdist : dist (t, u) (t', u') ≤ δ := by
    rw [Prod.dist_eq]
    rw [Real.dist_eq, Real.dist_eq]
    exact max_le htd hud
  have h := hδb (t, u) hmem1 (t', u') hmem2 hdist
  rwa [Real.dist_eq] at h
private lemma block_mul_ge_v4t8z (Y t δ : ℝ) (hY : 1 < Y) (ht : (211 / 990 : ℝ) ≤ t)
    (hδ : 0 < δ) (hδle : δ ≤ t) (hLbig : 10000 ≤ Real.log Y) (h2 : 2 ≤ Y ^ t) :
    δ - δ ^ 2 / (211 / 990 : ℝ) - 100 / Real.log Y ≤ t * (∑ p ∈ (Finset.Ioc ⌊Y ^ t⌋₊ ⌊Y ^ (t + δ)⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) := by
  have hYpos : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have htpos : 0 < t := by linarith
  have hb := prime_recip_block_ge_v4t8z Y t (t + δ) hY (by linarith) (by linarith) (by linarith) hLbig
  have hmult := mul_le_mul_of_nonneg_left hb htpos.le
  have hlog : Real.log ((t + δ) / t) = Real.log (1 + δ / t) := by
    congr 1
    field_simp [htpos.ne']
    try ring
  have hstep : t * (δ / t / (1 + δ / t)) = δ - δ ^ 2 / (t + δ) := by
    have h1 : 1 + δ / t ≠ 0 := by positivity
    field_simp [htpos.ne', h1]
    try ring
  have hloglow : t * (δ / t / (1 + δ / t)) ≤ t * Real.log (1 + δ / t) := by
    apply mul_le_mul_of_nonneg_left _ htpos.le
    exact log_one_add_ge_v4t8z (div_nonneg hδ.le htpos.le)
  have hle : δ ^ 2 / (t + δ) ≤ δ ^ 2 / (211 / 990 : ℝ) := by
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num : (0 : ℝ) < 211 / 990)
    linarith
  have hlogpart : δ - δ ^ 2 / (211 / 990 : ℝ) ≤ t * Real.log ((t + δ) / t) := by
    rw [hlog]
    linarith
  have hsplit : t * (Real.log ((t + δ) / t) - 100 / (t * Real.log Y)) = t * Real.log ((t + δ) / t) - 100 / Real.log Y := by
    field_simp [htpos.ne', hL.ne']
    try ring
  linarith
private lemma block_p_mem_v4t8z (Y : ℝ) (hY : 1 < Y) (N : ℕ) (hN : 1 ≤ N)
    {i p : ℕ} (hi : i ∈ Finset.Ico (451 * N) (480 * N))
    (hp : p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
      ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime) :
    p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)) := by
  obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
  obtain ⟨hplo, hphi⟩ := Finset.mem_Ioc.mp hpI
  have hYpos : 0 < Y := by linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < 1980 * (N : ℝ) := by positivity
  have hi1 : 451 * N ≤ i := (Finset.mem_Ico.mp hi).1
  have hi2 : i < 480 * N := (Finset.mem_Ico.mp hi).2
  have hti_ge : (41 / 180 : ℝ) ≤ (i : ℝ) / (1980 * (N : ℝ)) := by
    rw [le_div_iff₀ hden]
    have h1 : ((451 * N : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have h2 : ((451 * N : ℕ) : ℝ) = 451 * (N : ℝ) := by push_cast; ring
    rw [h2] at h1
    have h3 : (41 / 180 : ℝ) * (1980 * (N : ℝ)) = 451 * (N : ℝ) := by
      field_simp
      try ring
    rw [h3]; exact h1
  have htup_le : (((i : ℝ) + 1) / (1980 * (N : ℝ))) ≤ (8 / 33 : ℝ) := by
    rw [div_le_iff₀ hden]
    have h1 : (i : ℝ) + 1 ≤ 480 * (N : ℝ) := by
      have h2 : i + 1 ≤ 480 * N := by omega
      have h3 : ((i + 1 : ℕ) : ℝ) ≤ ((480 * N : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    have h4 : (8 / 33 : ℝ) * (1980 * (N : ℝ)) = 480 * (N : ℝ) := by
      field_simp
      try ring
    rw [h4]; exact h1
  have hkey1 : Y ^ ((i : ℝ) / (1980 * (N : ℝ))) < (p : ℝ) := by
    have h1 : Y ^ ((i : ℝ) / (1980 * (N : ℝ))) < (⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊ : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by
      have h3 : ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊ + 1 ≤ p := by omega
      exact_mod_cast h3
    linarith
  have hkey2 : (p : ℝ) ≤ Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ))) := le_trans (by exact_mod_cast hphi) (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
  have hlt : Y ^ (41 / 180 : ℝ) < (p : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hY.le hti_ge
    linarith
  have hle : (p : ℝ) ≤ Y ^ (8 / 33 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hY.le htup_le
    linarith
  have hp2Y : (p : ℝ) ≤ 2 * Y := by
    have h1 : Y ^ (8 / 33 : ℝ) ≤ Y := by
      calc Y ^ (8 / 33 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)
        _ = Y := Real.rpow_one Y
    linarith
  have hmem : p ∈ Finset.range (⌊2 * Y⌋₊ + 1) := by
    rw [Finset.mem_range]
    have := Nat.le_floor (by linarith : (p : ℝ) ≤ 2 * Y)
    omega
  exact Finset.mem_filter.mpr ⟨hmem, hpP, hlt, hle⟩
private lemma block_q_mem_v4t8z (Y : ℝ) (hY : 1 < Y) (N : ℕ) (hN : 1 ≤ N)
    {i j p q : ℕ}
    (hi : i ∈ Finset.Ico (451 * N) (480 * N))
    (hj : j ∈ Finset.Ico (902 * N - i) i)
    (hp : p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
      ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime)
    (hq : q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
      ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime) :
    q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < (p : ℝ)) := by
  obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqI, hqP⟩ := Finset.mem_filter.mp hq
  obtain ⟨hplo, hphi⟩ := Finset.mem_Ioc.mp hpI
  obtain ⟨hqlo, hqhi⟩ := Finset.mem_Ioc.mp hqI
  have hYpos : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < 1980 * (N : ℝ) := by positivity
  have hi1 : 451 * N ≤ i := (Finset.mem_Ico.mp hi).1
  have hi2 : i < 480 * N := (Finset.mem_Ico.mp hi).2
  have hj1 : 902 * N - i ≤ j := (Finset.mem_Ico.mp hj).1
  have hj2 : j < i := (Finset.mem_Ico.mp hj).2
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.pos
  have hkeyp1 : Y ^ ((i : ℝ) / (1980 * (N : ℝ))) < (p : ℝ) := by
    have h1 : Y ^ ((i : ℝ) / (1980 * (N : ℝ))) < (⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊ : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by
      have h3 : ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊ + 1 ≤ p := by omega
      exact_mod_cast h3
    linarith
  have hkeyq1 : Y ^ ((j : ℝ) / (1980 * (N : ℝ))) < (q : ℝ) := by
    have h1 : Y ^ ((j : ℝ) / (1980 * (N : ℝ))) < (⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : ((⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊ : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by
      have h3 : ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊ + 1 ≤ q := by omega
      exact_mod_cast h3
    linarith
  have hkeyq2 : (q : ℝ) ≤ Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ))) := le_trans (by exact_mod_cast hqhi) (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
  have hplog_gt : ((i : ℝ) / (1980 * (N : ℝ))) * Real.log Y < Real.log (p : ℝ) := by
    have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hYpos _) hkeyp1
    rwa [Real.log_rpow hYpos] at h1
  have hqlog_le : Real.log (q : ℝ) ≤ (((j : ℝ) + 1) / (1980 * (N : ℝ))) * Real.log Y := by
    have h1 := Real.log_le_log hqR hkeyq2
    rwa [Real.log_rpow hYpos] at h1
  have hqp : (q : ℝ) < (p : ℝ) := by
    have hexp : (((j : ℝ) + 1) / (1980 * (N : ℝ))) ≤ ((i : ℝ) / (1980 * (N : ℝ))) := by
      apply div_le_div_of_nonneg_right _ hden.le
      have h1 : j + 1 ≤ i := by omega
      exact_mod_cast h1
    have h2 : Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ))) ≤ Y ^ ((i : ℝ) / (1980 * (N : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hY.le hexp
    linarith
  have htp_gt : ((i : ℝ) / (1980 * (N : ℝ))) < Real.log (p : ℝ) / Real.log Y := by
    rw [lt_div_iff₀ hL]
    linarith
  have hexp2 : (41 / 90 : ℝ) - Real.log (p : ℝ) / Real.log Y ≤ ((j : ℝ) / (1980 * (N : ℝ))) := by
    have hci : (41 / 90 : ℝ) - ((i : ℝ) / (1980 * (N : ℝ))) = ((902 * N - i : ℕ) : ℝ) / (1980 * (N : ℝ)) := by
      have hile : i ≤ 902 * N := by omega
      have hcast : ((902 * N - i : ℕ) : ℝ) = 902 * (N : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub hile]
        push_cast
        ring
      rw [hcast]
      field_simp
      try ring
    have hjδ : ((902 * N - i : ℕ) : ℝ) / (1980 * (N : ℝ)) ≤ ((j : ℝ) / (1980 * (N : ℝ))) := by
      apply div_le_div_of_nonneg_right _ hden.le
      exact_mod_cast hj1
    linarith
  have hrpow : (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) = Y ^ ((41 / 90 : ℝ) - Real.log (p : ℝ) / Real.log Y) := by
    rw [Real.rpow_sub hYpos]
    have hYtp : Y ^ (Real.log (p : ℝ) / Real.log Y) = (p : ℝ) := by
      rw [Real.rpow_def_of_pos hYpos]
      have h1 : Real.log Y * (Real.log (p : ℝ) / Real.log Y) = Real.log (p : ℝ) := by
        field_simp [hL.ne']
        try ring
      rw [h1, Real.exp_log hpR]
    rw [hYtp]
    field_simp [hpR.ne']
    try ring
  have hpq_lt : (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) := by
    rw [hrpow]
    have := Real.rpow_le_rpow_of_exponent_le hY.le hexp2
    linarith
  have hq_le : (q : ℝ) ≤ 2 * Y := by
    have hexp : (((j : ℝ) + 1) / (1980 * (N : ℝ))) ≤ (8 / 33 : ℝ) := by
      rw [div_le_iff₀ hden]
      have h1 : (j : ℝ) + 1 ≤ 480 * (N : ℝ) := by
        have h2 : j + 1 ≤ 480 * N := by omega
        have h3 : ((j + 1 : ℕ) : ℝ) ≤ ((480 * N : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at h3
        linarith
      have h4 : (8 / 33 : ℝ) * (1980 * (N : ℝ)) = 480 * (N : ℝ) := by
        field_simp
        try ring
      rw [h4]; exact h1
    have h2 : Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ))) ≤ Y := by
      calc Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ))) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
        _ = Y := Real.rpow_one Y
    linarith
  have hmem : q ∈ Finset.range (⌊2 * Y⌋₊ + 1) := by
    rw [Finset.mem_range]
    have := Nat.le_floor (by linarith : (q : ℝ) ≤ 2 * Y)
    omega
  exact Finset.mem_filter.mpr ⟨hmem, hqP, hpq_lt, hqp⟩
private lemma block_disjoint_v4t8z (Y : ℝ) (hY : 1 < Y) (N : ℕ) (hN : 1 ≤ N)
    {j j' q : ℕ}
    (hq : q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
      ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime)
    (hq' : q ∈ (Finset.Ioc ⌊Y ^ ((j' : ℝ) / (1980 * (N : ℝ)))⌋₊
      ⌊Y ^ (((j' : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime) :
    j = j' := by
  obtain ⟨hqI, hqP⟩ := Finset.mem_filter.mp hq
  obtain ⟨hqI', hqP'⟩ := Finset.mem_filter.mp hq'
  obtain ⟨hqlo, hqhi⟩ := Finset.mem_Ioc.mp hqI
  obtain ⟨hqlo', hqhi'⟩ := Finset.mem_Ioc.mp hqI'
  have hYpos : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < 1980 * (N : ℝ) := by positivity
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP.pos
  have hqR' : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqP'.pos
  have mk1 : ∀ k : ℕ, q ∈ (Finset.Ioc ⌊Y ^ ((k : ℝ) / (1980 * (N : ℝ)))⌋₊
      ⌊Y ^ (((k : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime → ((k : ℝ) / (1980 * (N : ℝ))) * Real.log Y < Real.log (q : ℝ) := by
    intro k hk
    obtain ⟨hkI, _⟩ := Finset.mem_filter.mp hk
    obtain ⟨hklo, _⟩ := Finset.mem_Ioc.mp hkI
    have h1 : Y ^ ((k : ℝ) / (1980 * (N : ℝ))) < (q : ℝ) := by
      have h2 : Y ^ ((k : ℝ) / (1980 * (N : ℝ))) < (⌊Y ^ ((k : ℝ) / (1980 * (N : ℝ)))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((⌊Y ^ ((k : ℝ) / (1980 * (N : ℝ)))⌋₊ : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by
        have h4 : ⌊Y ^ ((k : ℝ) / (1980 * (N : ℝ)))⌋₊ + 1 ≤ q := by omega
        exact_mod_cast h4
      linarith
    have := Real.log_lt_log (Real.rpow_pos_of_pos hYpos _) h1
    rwa [Real.log_rpow hYpos] at this
  have mk2 : ∀ k : ℕ, q ∈ (Finset.Ioc ⌊Y ^ ((k : ℝ) / (1980 * (N : ℝ)))⌋₊
      ⌊Y ^ (((k : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime → Real.log (q : ℝ) ≤ (((k : ℝ) + 1) / (1980 * (N : ℝ))) * Real.log Y := by
    intro k hk
    obtain ⟨hkI, _⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, hkhi⟩ := Finset.mem_Ioc.mp hkI
    have h1 : (q : ℝ) ≤ Y ^ (((k : ℝ) + 1) / (1980 * (N : ℝ))) := le_trans (by exact_mod_cast hkhi) (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
    have := Real.log_le_log hqR h1
    rwa [Real.log_rpow hYpos] at this
  have h1 := mk1 j hq
  have h2 := mk2 j hq
  have h3 := mk1 j' hq'
  have h4 := mk2 j' hq'
  have e1 : ((j : ℝ) / (1980 * (N : ℝ))) * Real.log Y < (((j' : ℝ) + 1) / (1980 * (N : ℝ))) * Real.log Y := lt_of_lt_of_le h1 h4
  have e2 : ((j' : ℝ) / (1980 * (N : ℝ))) * Real.log Y < (((j : ℝ) + 1) / (1980 * (N : ℝ))) * Real.log Y := lt_of_lt_of_le h3 h2
  have f1 : ((j : ℝ) / (1980 * (N : ℝ))) < (((j' : ℝ) + 1) / (1980 * (N : ℝ))) := lt_of_mul_lt_mul_right e1 hL.le
  have f2 : ((j' : ℝ) / (1980 * (N : ℝ))) < (((j : ℝ) + 1) / (1980 * (N : ℝ))) := lt_of_mul_lt_mul_right e2 hL.le
  have g1 : (j : ℝ) < (j' : ℝ) + 1 := (div_lt_div_iff_of_pos_right hden).mp f1
  have g2 : (j' : ℝ) < (j : ℝ) + 1 := (div_lt_div_iff_of_pos_right hden).mp f2
  have g1' : j < j' + 1 := by exact_mod_cast g1
  have g2' : j' < j + 1 := by exact_mod_cast g2
  omega
private lemma block_log_bounds_v4t8z (Y : ℝ) (hY : 1 < Y) (N : ℕ) (hN : 1 ≤ N) {k p : ℕ}
    (hp : p ∈ (Finset.Ioc ⌊Y ^ ((k : ℝ) / (1980 * (N : ℝ)))⌋₊
      ⌊Y ^ (((k : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime) :
    ((k : ℝ) / (1980 * (N : ℝ))) < Real.log (p : ℝ) / Real.log Y ∧ Real.log (p : ℝ) / Real.log Y ≤ (((k : ℝ) + 1) / (1980 * (N : ℝ))) ∧
      (0 : ℝ) < (p : ℝ) := by
  obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
  obtain ⟨hplo, hphi⟩ := Finset.mem_Ioc.mp hpI
  have hYpos : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpP.pos
  refine ⟨?_, ?_, hpR⟩
  · have h1 : Y ^ ((k : ℝ) / (1980 * (N : ℝ))) < (p : ℝ) := by
      have h2 : Y ^ ((k : ℝ) / (1980 * (N : ℝ))) < (⌊Y ^ ((k : ℝ) / (1980 * (N : ℝ)))⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((⌊Y ^ ((k : ℝ) / (1980 * (N : ℝ)))⌋₊ : ℕ) : ℝ) + 1 ≤ (p : ℝ) := by
        have h4 : ⌊Y ^ ((k : ℝ) / (1980 * (N : ℝ)))⌋₊ + 1 ≤ p := by omega
        exact_mod_cast h4
      linarith
    have h5 := Real.log_lt_log (Real.rpow_pos_of_pos hYpos _) h1
    rw [Real.log_rpow hYpos] at h5
    rw [lt_div_iff₀ hL]
    linarith
  · have h1 : (p : ℝ) ≤ Y ^ (((k : ℝ) + 1) / (1980 * (N : ℝ))) := le_trans (by exact_mod_cast hphi) (Nat.floor_le (Real.rpow_nonneg hYpos.le _))
    have h5 := Real.log_le_log hpR h1
    rw [Real.log_rpow hYpos] at h5
    rw [div_le_iff₀ hL]
    linarith
private lemma cell_block_lower_v4t8z (Y : ℝ) (hY : 1 < Y) (N : ℕ) (hN : 1 ≤ N)
    (hYd : 2 ≤ Y ^ (211 / 990 : ℝ)) (hLbig : 10000 ≤ Real.log Y)
    (K : ℝ → ℝ → ℝ)
    (hKpos : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), 0 < K t u)
    (hKmonoT : ∀ t1 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ t2 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33),
      t1 ≤ t2 → ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), K t2 u ≤ K t1 u)
    (hKmonoU : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u1 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
      ∀ u2 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), u1 ≤ u2 → K t u2 ≤ K t u1)
    {i j : ℕ} (hi : i ∈ Finset.Ico (451 * N) (480 * N))
    (hj : j ∈ Finset.Ico (902 * N - i) i)
    (hge : 0 ≤ 1 / (1980 * (N : ℝ)) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) :
    K (((i : ℝ) + 1) / (1980 * (N : ℝ))) (((j : ℝ) + 1) / (1980 * (N : ℝ))) * (1 / (1980 * (N : ℝ)) -
        ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) ^ 2 ≤ ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
          ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
            ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (Real.log (p : ℝ) / Real.log Y * (Real.log (q : ℝ) / Real.log Y) *
            K (Real.log (p : ℝ) / Real.log Y) (Real.log (q : ℝ) / Real.log Y)) / ((p : ℝ) * (q : ℝ)) := by
  have hYpos : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden : (0 : ℝ) < 1980 * (N : ℝ) := by positivity
  have hδpos : (0 : ℝ) < 1 / (1980 * (N : ℝ)) := by positivity
  obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
  obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
  have hi_le : i ≤ 902 * N := by omega
  have hti_ge : (41 / 180 : ℝ) ≤ (i : ℝ) / (1980 * (N : ℝ)) := by
    rw [le_div_iff₀ hden]
    have h1 : ((451 * N : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
    have h2 : ((451 * N : ℕ) : ℝ) = 451 * (N : ℝ) := by push_cast; ring
    rw [h2] at h1
    have h3 : (41 / 180 : ℝ) * (1980 * (N : ℝ)) = 451 * (N : ℝ) := by
      field_simp
      try ring
    rw [h3]; exact h1
  have htip1_le : (((i : ℝ) + 1) / (1980 * (N : ℝ))) ≤ (8 / 33 : ℝ) := by
    rw [div_le_iff₀ hden]
    have h1 : (i : ℝ) + 1 ≤ 480 * (N : ℝ) := by
      have h2 : i + 1 ≤ 480 * N := by omega
      have h3 : ((i + 1 : ℕ) : ℝ) ≤ ((480 * N : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    have h4 : (8 / 33 : ℝ) * (1980 * (N : ℝ)) = 480 * (N : ℝ) := by
      field_simp
      try ring
    rw [h4]; exact h1
  have hj_ge : (211 / 990 : ℝ) ≤ (j : ℝ) / (1980 * (N : ℝ)) := by
    rw [le_div_iff₀ hden]
    have hj422 : 422 * N ≤ j := by omega
    have h1 : ((422 * N : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj422
    have h2 : ((422 * N : ℕ) : ℝ) = 422 * (N : ℝ) := by push_cast; ring
    rw [h2] at h1
    have h3 : (211 / 990 : ℝ) * (1980 * (N : ℝ)) = 422 * (N : ℝ) := by
      field_simp
      try ring
    rw [h3]; exact h1
  have hjp1_le : (((j : ℝ) + 1) / (1980 * (N : ℝ))) ≤ (8 / 33 : ℝ) := by
    rw [div_le_iff₀ hden]
    have h1 : (j : ℝ) + 1 ≤ 480 * (N : ℝ) := by
      have h2 : j + 1 ≤ 480 * N := by omega
      have h3 : ((j + 1 : ℕ) : ℝ) ≤ ((480 * N : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    have h4 : (8 / 33 : ℝ) * (1980 * (N : ℝ)) = 480 * (N : ℝ) := by
      field_simp
      try ring
    rw [h4]; exact h1
  have htip1_mem : (((i : ℝ) + 1) / (1980 * (N : ℝ))) ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := by
    refine ⟨le_trans hti_ge ?_, htip1_le⟩
    apply div_le_div_of_nonneg_right _ hden.le
    linarith
  have hujp1_mem : (((j : ℝ) + 1) / (1980 * (N : ℝ))) ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := by
    refine ⟨le_trans hj_ge ?_, hjp1_le⟩
    apply div_le_div_of_nonneg_right _ hden.le
    linarith
  have hjp1_le_i : (((j : ℝ) + 1) / (1980 * (N : ℝ))) ≤ ((i : ℝ) / (1980 * (N : ℝ))) := by
    apply div_le_div_of_nonneg_right _ hden.le
    have h1 : j + 1 ≤ i := by omega
    exact_mod_cast h1
  have hj_le_jp1 : ((j : ℝ) / (1980 * (N : ℝ))) ≤ (((j : ℝ) + 1) / (1980 * (N : ℝ))) := by
    apply div_le_div_of_nonneg_right _ hden.le
    push_cast
    linarith
  have hi_le_ip1 : ((i : ℝ) / (1980 * (N : ℝ))) ≤ (((i : ℝ) + 1) / (1980 * (N : ℝ))) := by
    apply div_le_div_of_nonneg_right _ hden.le
    push_cast
    linarith
  have h2i : (2 : ℝ) ≤ Y ^ ((i : ℝ) / (1980 * (N : ℝ))) := le_trans hYd (Real.rpow_le_rpow_of_exponent_le hY.le
      (by linarith [hti_ge, show (211 / 990 : ℝ) ≤ 41 / 180 by norm_num]))
  have h2j : (2 : ℝ) ≤ Y ^ ((j : ℝ) / (1980 * (N : ℝ))) := le_trans hYd (Real.rpow_le_rpow_of_exponent_le hY.le hj_ge)
  set Ktop : ℝ := K (((i : ℝ) + 1) / (1980 * (N : ℝ)))
    (((j : ℝ) + 1) / (1980 * (N : ℝ))) with hKtopdef
  have hKtop_pos : 0 < Ktop := hKpos _ htip1_mem _ hujp1_mem
  have hδle_i : 1 / (1980 * (N : ℝ)) ≤ (i : ℝ) / (1980 * (N : ℝ)) := by
    apply div_le_div_of_nonneg_right _ hden.le
    have hi1' : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 1 ≤ i)
    linarith
  have hP := block_mul_ge_v4t8z Y ((i : ℝ) / (1980 * (N : ℝ))) (1 / (1980 * (N : ℝ)))
    hY (by linarith [hti_ge, show (211 / 990 : ℝ) ≤ 41 / 180 by norm_num]) hδpos hδle_i hLbig h2i
  have hP' : (1 / (1980 * (N : ℝ)) - (1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) - 100 / Real.log Y) ≤
      ((i : ℝ) / (1980 * (N : ℝ))) * (∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
            ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
    have he : ((i : ℝ) / (1980 * (N : ℝ))) + 1 / (1980 * (N : ℝ)) = ((i : ℝ) + 1) / (1980 * (N : ℝ)) := by
      field_simp
      try ring
    rw [he] at hP
    exact hP
  have hδle_j : 1 / (1980 * (N : ℝ)) ≤ (j : ℝ) / (1980 * (N : ℝ)) := by
    apply div_le_div_of_nonneg_right _ hden.le
    have hj1' : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 1 ≤ j)
    linarith
  have hQ := block_mul_ge_v4t8z Y ((j : ℝ) / (1980 * (N : ℝ))) (1 / (1980 * (N : ℝ)))
    hY hj_ge hδpos hδle_j hLbig h2j
  have hQ' : (1 / (1980 * (N : ℝ)) - (1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) - 100 / Real.log Y) ≤
      ((j : ℝ) / (1980 * (N : ℝ))) * (∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
            ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) := by
    have he : ((j : ℝ) / (1980 * (N : ℝ))) + 1 / (1980 * (N : ℝ)) = ((j : ℝ) + 1) / (1980 * (N : ℝ)) := by
      field_simp
      try ring
    rw [he] at hQ
    exact hQ
  set e : ℝ := (1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y with hedef
  have hPn : 0 ≤ ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
      ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    apply Finset.sum_nonneg
    intro p hp
    have := (Finset.mem_filter.mp hp).2.pos
    positivity
  have hTi : 1 / (1980 * (N : ℝ)) - e ≤ ((i : ℝ) / (1980 * (N : ℝ))) *
        (∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
            ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
    rw [hedef]
    linarith [hP']
  have hTj : 1 / (1980 * (N : ℝ)) - e ≤ ((j : ℝ) / (1980 * (N : ℝ))) *
        (∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
            ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)) := by
    rw [hedef]
    linarith [hQ']
  have hge' : 0 ≤ 1 / (1980 * (N : ℝ)) - e := by rw [hedef]; exact hge
  have hprod : (1 / (1980 * (N : ℝ)) - e) * (1 / (1980 * (N : ℝ)) - e) ≤ (((i : ℝ) / (1980 * (N : ℝ))) *
          (∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
              ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) * (((j : ℝ) / (1980 * (N : ℝ))) *
          (∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
              ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) := mul_le_mul hTi hTj hge' (by positivity)
  have hpull :
      ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
          ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
            ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, Ktop * ((i : ℝ) / (1980 * (N : ℝ))) * ((j : ℝ) / (1980 * (N : ℝ))) /
            ((p : ℝ) * (q : ℝ)) = Ktop * ((i : ℝ) / (1980 * (N : ℝ))) * ((j : ℝ) / (1980 * (N : ℝ))) *
        ((∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
            ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) * (∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
              ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ))) := by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    field_simp
    try ring
  have hterm : ∀ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
        ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∀ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
          ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, Ktop * ((i : ℝ) / (1980 * (N : ℝ))) * ((j : ℝ) / (1980 * (N : ℝ))) /
            ((p : ℝ) * (q : ℝ)) ≤ (Real.log (p : ℝ) / Real.log Y * (Real.log (q : ℝ) / Real.log Y) *
            K (Real.log (p : ℝ) / Real.log Y) (Real.log (q : ℝ) / Real.log Y)) / ((p : ℝ) * (q : ℝ)) := by
    intro p hp q hq
    have hpl := block_log_bounds_v4t8z Y hY N hN hp
    obtain ⟨hplo, hphi, hpR⟩ := hpl
    have hql := block_log_bounds_v4t8z Y hY N hN hq
    obtain ⟨hqlo, hqhi, hqR⟩ := hql
    have htp_mem : Real.log (p : ℝ) / Real.log Y ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := ⟨lt_of_le_of_lt hti_ge hplo |>.le, le_trans hphi htip1_le⟩
    have huq_mem : Real.log (q : ℝ) / Real.log Y ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := ⟨lt_of_le_of_lt hj_ge hqlo |>.le, le_trans hqhi hjp1_le⟩
    have htp_pos : 0 < Real.log (p : ℝ) / Real.log Y := by linarith [hti_ge, hplo]
    have huq_pos : 0 < Real.log (q : ℝ) / Real.log Y := by linarith [hj_ge, hqlo, show (0 : ℝ) ≤ 211 / 990 by norm_num]
    have hKle : Ktop ≤ K (Real.log (p : ℝ) / Real.log Y) (Real.log (q : ℝ) / Real.log Y) := by
      have h1 : K (Real.log (p : ℝ) / Real.log Y) (((j : ℝ) + 1) / (1980 * (N : ℝ))) ≤ K (Real.log (p : ℝ) / Real.log Y) (Real.log (q : ℝ) / Real.log Y) :=
        hKmonoU _ htp_mem _ huq_mem _ hujp1_mem hqhi
      have h2 : Ktop ≤ K (Real.log (p : ℝ) / Real.log Y) (((j : ℝ) + 1) / (1980 * (N : ℝ))) := hKmonoT _ htp_mem _ htip1_mem hphi _ hujp1_mem
      exact le_trans h2 h1
    have hnum : Ktop * ((i : ℝ) / (1980 * (N : ℝ))) * ((j : ℝ) / (1980 * (N : ℝ))) ≤ Real.log (p : ℝ) / Real.log Y * (Real.log (q : ℝ) / Real.log Y) *
          K (Real.log (p : ℝ) / Real.log Y) (Real.log (q : ℝ) / Real.log Y) := by
      have h1 : ((i : ℝ) / (1980 * (N : ℝ))) * ((j : ℝ) / (1980 * (N : ℝ))) ≤ Real.log (p : ℝ) / Real.log Y * (Real.log (q : ℝ) / Real.log Y) :=
        mul_le_mul hplo.le hqlo.le
          (by linarith [hj_ge, show (0 : ℝ) ≤ 211 / 990 by norm_num]) htp_pos.le
      calc Ktop * ((i : ℝ) / (1980 * (N : ℝ))) * ((j : ℝ) / (1980 * (N : ℝ)))
          = (((i : ℝ) / (1980 * (N : ℝ))) * ((j : ℝ) / (1980 * (N : ℝ)))) * Ktop := by ring
        _ ≤ (Real.log (p : ℝ) / Real.log Y * (Real.log (q : ℝ) / Real.log Y)) * K (Real.log (p : ℝ) / Real.log Y) (Real.log (q : ℝ) / Real.log Y) :=
            mul_le_mul h1 hKle (le_of_lt hKtop_pos) (by positivity)
        _ = Real.log (p : ℝ) / Real.log Y * (Real.log (q : ℝ) / Real.log Y) * K (Real.log (p : ℝ) / Real.log Y) (Real.log (q : ℝ) / Real.log Y) := by ring
    exact div_le_div_of_nonneg_right hnum (by positivity)
  calc Ktop * (1 / (1980 * (N : ℝ)) - e) ^ 2
      = Ktop * ((1 / (1980 * (N : ℝ)) - e) * (1 / (1980 * (N : ℝ)) - e)) := by ring
    _ ≤ Ktop * ((((i : ℝ) / (1980 * (N : ℝ))) *
            (∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
                ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) * (((j : ℝ) / (1980 * (N : ℝ))) *
            (∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
                ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (1 : ℝ) / (q : ℝ)))) := mul_le_mul_of_nonneg_left hprod hKtop_pos.le
    _ = ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
          ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
            ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, Ktop * ((i : ℝ) / (1980 * (N : ℝ))) * ((j : ℝ) / (1980 * (N : ℝ))) /
            ((p : ℝ) * (q : ℝ)) := by
        rw [hpull]
        ring
    _ ≤ ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
          ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
            ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (Real.log (p : ℝ) / Real.log Y * (Real.log (q : ℝ) / Real.log Y) *
            K (Real.log (p : ℝ) / Real.log Y) (Real.log (q : ℝ) / Real.log Y)) / ((p : ℝ) * (q : ℝ)) :=
        Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (fun q hq => hterm p hp q hq))
private lemma grid_u_mem_v4t8z (N k : ℕ) (hN : 1 ≤ N) (hk1 : 422 * N ≤ k) (hk2 : k ≤ 480 * N) :
    (k : ℝ) / (1980 * (N : ℝ)) ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hDpos : (0 : ℝ) < 1980 * (N : ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ hDpos]
    have h1 : ((422 * N : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h2 : ((422 * N : ℕ) : ℝ) = 422 * (N : ℝ) := by push_cast; ring
    have h3 : (211 / 990 : ℝ) * (1980 * (N : ℝ)) = 422 * (N : ℝ) := by
      field_simp
      try ring
    linarith [h1, h2, h3]
  · rw [div_le_iff₀ hDpos]
    have h1 : (k : ℝ) ≤ 480 * (N : ℝ) := by
      have h2 : ((k : ℕ) : ℝ) ≤ ((480 * N : ℕ) : ℝ) := by exact_mod_cast hk2
      push_cast at h2
      linarith
    have h4 : (8 / 33 : ℝ) * (1980 * (N : ℝ)) = 480 * (N : ℝ) := by
      field_simp
      try ring
    linarith [h1, h4]
private lemma grid_t_mem_v4t8z (N k : ℕ) (hN : 1 ≤ N) (hk1 : 451 * N ≤ k) (hk2 : k ≤ 480 * N) :
    (k : ℝ) / (1980 * (N : ℝ)) ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hDpos : (0 : ℝ) < 1980 * (N : ℝ) := by positivity
  constructor
  · rw [le_div_iff₀ hDpos]
    have h1 : ((451 * N : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have h2 : ((451 * N : ℕ) : ℝ) = 451 * (N : ℝ) := by push_cast; ring
    have h3 : (41 / 180 : ℝ) * (1980 * (N : ℝ)) = 451 * (N : ℝ) := by
      field_simp
      try ring
    linarith [h1, h2, h3]
  · rw [div_le_iff₀ hDpos]
    have h1 : (k : ℝ) ≤ 480 * (N : ℝ) := by
      have h2 : ((k : ℕ) : ℝ) ≤ ((480 * N : ℕ) : ℝ) := by exact_mod_cast hk2
      push_cast at h2
      linarith
    have h4 : (8 / 33 : ℝ) * (1980 * (N : ℝ)) = 480 * (N : ℝ) := by
      field_simp
      try ring
    linarith [h1, h4]
private lemma kernel_cont_u_v4t8z (K : ℝ → ℝ → ℝ)
    (hKcont : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (41 / 180 : ℝ) (8 / 33) ×ˢ Set.Icc (211 / 990 : ℝ) (8 / 33)))
    {t : ℝ} (ht : t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33)) :
    ContinuousOn (fun u : ℝ => K t u) (Set.Icc (211 / 990 : ℝ) (8 / 33)) := by
  have hmaps : Set.MapsTo (fun u : ℝ => (t, u)) (Set.Icc (211 / 990 : ℝ) (8 / 33))
      (Set.Icc (41 / 180 : ℝ) (8 / 33) ×ˢ Set.Icc (211 / 990 : ℝ) (8 / 33)) := fun u hu => ⟨ht, hu⟩
  have hc : ContinuousOn (fun u : ℝ => (t, u)) (Set.Icc (211 / 990 : ℝ) (8 / 33)) := continuousOn_const.prodMk continuousOn_id
  have h := hKcont.comp hc hmaps
  simpa [Function.comp_def] using h
private lemma u_block_ge_v4t8z (K : ℝ → ℝ → ℝ)
    (hKcont : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (41 / 180 : ℝ) (8 / 33) ×ˢ Set.Icc (211 / 990 : ℝ) (8 / 33)))
    (hmonoU : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u1 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), ∀ u2 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), u1 ≤ u2 → K t u2 ≤ K t u1)
    {t a b : ℝ} (ht : t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33))
    (ha : a ∈ Set.Icc (211 / 990 : ℝ) (8 / 33)) (hb : b ∈ Set.Icc (211 / 990 : ℝ) (8 / 33))
    (hab : a ≤ b) :
    K t b * (b - a) ≤ ∫ u in a..b, K t u := by
  have hcontu : ContinuousOn (fun u : ℝ => K t u) (Set.Icc a b) := (kernel_cont_u_v4t8z K hKcont ht).mono (Set.Icc_subset_Icc ha.1 hb.2)
  have hint : IntervalIntegrable (fun u : ℝ => K t u) MeasureTheory.volume a b := hcontu.intervalIntegrable_of_Icc hab
  have hconst : IntervalIntegrable (fun _ : ℝ => K t b) MeasureTheory.volume a b := intervalIntegrable_const
  have hle : ∫ u in a..b, K t b ≤ ∫ u in a..b, K t u := intervalIntegral.integral_mono_on hab hconst hint
      (fun u hu => hmonoU t ht u (Set.Icc_subset_Icc ha.1 hb.2 hu) b hb hu.2)
  rw [intervalIntegral.integral_const] at hle
  simpa [smul_eq_mul, mul_comm] using hle
private lemma u_sum_le_v4t8z (K : ℝ → ℝ → ℝ) (N i : ℕ) (hN : 1 ≤ N) (ε δ : ℝ)
    (hδ : 0 < δ) (hleδ : 1 / (1980 * (N : ℝ)) ≤ δ)
    (hKcont : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (41 / 180 : ℝ) (8 / 33) ×ˢ Set.Icc (211 / 990 : ℝ) (8 / 33)))
    (hmonoU : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u1 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), ∀ u2 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), u1 ≤ u2 → K t u2 ≤ K t u1)
    (hmonoT : ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), ∀ t1 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ t2 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), t1 ≤ t2 → K t2 u ≤ K t1 u)
    (hKuni : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
      ∀ t' ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u' ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
      |t - t'| ≤ δ → |u - u'| ≤ δ → |K t u - K t' u'| ≤ ε)
    (hi : i ∈ Finset.Ico (451 * N) (480 * N))
    (t : ℝ) (ht : t ∈ Set.Icc ((i : ℝ) / (1980 * (N : ℝ)))
      (((i : ℝ) + 1) / (1980 * (N : ℝ)))) :
    (∫ u in (((902 * N - i : ℕ) : ℝ) / (1980 * (N : ℝ)))..(((i : ℝ) / (1980 * (N : ℝ)))), K t u) ≤ (1 / (1980 * (N : ℝ))) * ∑ j ∈ Finset.Ico (902 * N - i) i,
        (K (((i : ℝ) + 1) / (1980 * (N : ℝ))) (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε) := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
  have hDpos : (0 : ℝ) < 1980 * (N : ℝ) := by positivity
  have htmem : t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := by
    refine ⟨le_trans (grid_t_mem_v4t8z N i hN hi1 (by omega)).1 ht.1, le_trans ht.2 ?_⟩
    have h := (grid_t_mem_v4t8z N (i + 1) hN (by omega) (by omega)).2
    simpa [Nat.cast_add, Nat.cast_one] using h
  have htimem : (i : ℝ) / (1980 * (N : ℝ)) ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := grid_t_mem_v4t8z N i hN hi1 (by omega)
  have htip1mem : (((i : ℝ) + 1) / (1980 * (N : ℝ))) ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := by
    have h := grid_t_mem_v4t8z N (i + 1) hN (by omega) (by omega)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hstep : ∀ j ∈ Finset.Ico (902 * N - i) i, ∫ u in ((j : ℝ) / (1980 * (N : ℝ)))..(((j : ℝ) + 1) / (1980 * (N : ℝ))), K t u ≤
        (1 / (1980 * (N : ℝ))) * (K (((i : ℝ) + 1) / (1980 * (N : ℝ))) (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hjlo : 422 * N ≤ j := by omega
    have hjhi : j + 1 ≤ 480 * N := by omega
    have hu_mem : (j : ℝ) / (1980 * (N : ℝ)) ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := grid_u_mem_v4t8z N j hN hjlo (by omega)
    have hu1_mem : (((j : ℝ) + 1) / (1980 * (N : ℝ))) ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := by
      have h := grid_u_mem_v4t8z N (j + 1) hN (by omega) hjhi
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hab : (j : ℝ) / (1980 * (N : ℝ)) ≤ ((j : ℝ) + 1) / (1980 * (N : ℝ)) := div_le_div_of_nonneg_right (by linarith) hDpos.le
    have hint : IntervalIntegrable (fun u : ℝ => K t u) MeasureTheory.volume
        ((j : ℝ) / (1980 * (N : ℝ))) (((j : ℝ) + 1) / (1980 * (N : ℝ))) := ((kernel_cont_u_v4t8z K hKcont htmem).mono
        (Set.Icc_subset_Icc hu_mem.1 hu1_mem.2)).intervalIntegrable_of_Icc hab
    have hconst : IntervalIntegrable (fun _ : ℝ => K (((i : ℝ) + 1) / (1980 * (N : ℝ)))
        (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε) MeasureTheory.volume
        ((j : ℝ) / (1980 * (N : ℝ))) (((j : ℝ) + 1) / (1980 * (N : ℝ))) := intervalIntegrable_const
    have hpoint : ∀ u ∈ Set.Icc ((j : ℝ) / (1980 * (N : ℝ)))
        (((j : ℝ) + 1) / (1980 * (N : ℝ))), K t u ≤ K (((i : ℝ) + 1) / (1980 * (N : ℝ)))
          (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε := by
      intro u hu
      have humem : u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := ⟨le_trans hu_mem.1 hu.1, le_trans hu.2 hu1_mem.2⟩
      have h1 : K t u ≤ K ((i : ℝ) / (1980 * (N : ℝ))) u := hmonoT u humem ((i : ℝ) / (1980 * (N : ℝ))) htimem t htmem ht.1
      have h2 : K ((i : ℝ) / (1980 * (N : ℝ))) u ≤ K ((i : ℝ) / (1980 * (N : ℝ))) ((j : ℝ) / (1980 * (N : ℝ))) :=
        hmonoU ((i : ℝ) / (1980 * (N : ℝ))) htimem ((j : ℝ) / (1980 * (N : ℝ))) hu_mem u humem hu.1
      have htδ : |((i : ℝ) / (1980 * (N : ℝ))) - (((i : ℝ) + 1) / (1980 * (N : ℝ)))| ≤ δ := by
        have he : ((i : ℝ) / (1980 * (N : ℝ))) - (((i : ℝ) + 1) / (1980 * (N : ℝ))) = -(1 / (1980 * (N : ℝ))) := by ring
        rw [he, abs_neg, abs_of_pos (by positivity)]
        exact hleδ
      have huδ : |((j : ℝ) / (1980 * (N : ℝ))) - (((j : ℝ) + 1) / (1980 * (N : ℝ)))| ≤ δ := by
        have he : ((j : ℝ) / (1980 * (N : ℝ))) - (((j : ℝ) + 1) / (1980 * (N : ℝ))) = -(1 / (1980 * (N : ℝ))) := by ring
        rw [he, abs_neg, abs_of_pos (by positivity)]
        exact hleδ
      have h3 := hKuni ((i : ℝ) / (1980 * (N : ℝ))) htimem ((j : ℝ) / (1980 * (N : ℝ))) hu_mem
        (((i : ℝ) + 1) / (1980 * (N : ℝ))) htip1mem (((j : ℝ) + 1) / (1980 * (N : ℝ))) hu1_mem htδ huδ
      have h4 : K ((i : ℝ) / (1980 * (N : ℝ))) ((j : ℝ) / (1980 * (N : ℝ))) ≤ K (((i : ℝ) + 1) / (1980 * (N : ℝ))) (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε := by
        have := (abs_le.mp h3).2
        linarith
      linarith
    have hle := intervalIntegral.integral_mono_on hab hint hconst hpoint
    rw [intervalIntegral.integral_const] at hle
    have hdiff : ((j : ℝ) + 1) / (1980 * (N : ℝ)) - (j : ℝ) / (1980 * (N : ℝ)) = 1 / (1980 * (N : ℝ)) := by ring
    rw [hdiff] at hle
    simpa [smul_eq_mul] using hle
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hsum
  have hsplit : ∑ j ∈ Finset.Ico (902 * N - i) i, ∫ u in ((j : ℝ) / (1980 * (N : ℝ)))..(((j : ℝ) + 1) / (1980 * (N : ℝ))), K t u =
      ∫ u in (((902 * N - i : ℕ) : ℝ) / (1980 * (N : ℝ)))..(((i : ℝ) / (1980 * (N : ℝ)))), K t u := by
    have hsi := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun u : ℝ => K t u) (μ := MeasureTheory.volume)
      (a := fun k : ℕ => ((902 * N - i + k : ℕ) : ℝ) / (1980 * (N : ℝ)))
      (n := i - (902 * N - i))
      (by
        intro k hk
        have hk1 : 422 * N ≤ 902 * N - i + k := by omega
        have hk2 : 902 * N - i + k + 1 ≤ 480 * N := by omega
        have hmem := grid_u_mem_v4t8z N (902 * N - i + k) hN hk1 (by omega)
        have hmem1 := grid_u_mem_v4t8z N (902 * N - i + k + 1) hN (by omega) hk2
        exact ((kernel_cont_u_v4t8z K hKcont htmem).mono (Set.Icc_subset_Icc hmem.1 hmem1.2)).intervalIntegrable_of_Icc
          (div_le_div_of_nonneg_right (by push_cast; linarith) hDpos.le))
    have h0 : ((902 * N - i + 0 : ℕ) : ℝ) / (1980 * (N : ℝ)) = ((902 * N - i : ℕ) : ℝ) / (1980 * (N : ℝ)) := by simp
    have hn2 : ((902 * N - i + (i - (902 * N - i)) : ℕ) : ℝ) / (1980 * (N : ℝ)) = (i : ℝ) / (1980 * (N : ℝ)) := by
      have hz : 902 * N - i + (i - (902 * N - i)) = i := by omega
      rw [hz]
    rw [h0, hn2] at hsi
    rw [← hsi]
    rw [Finset.sum_Ico_eq_sum_range
      (fun j : ℕ => ∫ u in ((j : ℝ) / (1980 * (N : ℝ)))..(((j : ℝ) + 1) / (1980 * (N : ℝ))), K t u)
      (902 * N - i) i]
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    all_goals (push_cast; ring)
  rw [hsplit] at hsum
  exact hsum
private lemma row_pointwise_v4t8z (K : ℝ → ℝ → ℝ) (N i : ℕ) (hN : 1 ≤ N) (ε δ : ℝ)
    (hδ : 0 < δ) (hleδ : 1 / (1980 * (N : ℝ)) ≤ δ)
    (hKcont : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (41 / 180 : ℝ) (8 / 33) ×ˢ Set.Icc (211 / 990 : ℝ) (8 / 33)))
    (hmonoU : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u1 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), ∀ u2 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), u1 ≤ u2 → K t u2 ≤ K t u1)
    (hmonoT : ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), ∀ t1 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ t2 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), t1 ≤ t2 → K t2 u ≤ K t1 u)
    (hKuni : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
      ∀ t' ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u' ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
      |t - t'| ≤ δ → |u - u'| ≤ δ → |K t u - K t' u'| ≤ ε)
    (hKle : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), K t u ≤ 1000)
    (hi : i ∈ Finset.Ico (451 * N) (480 * N))
    (t : ℝ) (ht : t ∈ Set.Icc ((i : ℝ) / (1980 * (N : ℝ)))
      (((i : ℝ) + 1) / (1980 * (N : ℝ)))) :
    (∫ u in (41 / 90 - t)..(t), K t u) ≤ (1 / (1980 * (N : ℝ))) * ∑ j ∈ Finset.Ico (902 * N - i) i,
        (K (((i : ℝ) + 1) / (1980 * (N : ℝ))) (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε)
      + 2000 * (((i : ℝ) + 1) / (1980 * (N : ℝ)) - (i : ℝ) / (1980 * (N : ℝ))) := by
  obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
  have hDpos : (0 : ℝ) < 1980 * (N : ℝ) := by positivity
  have htmem : t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := by
    refine ⟨le_trans (grid_t_mem_v4t8z N i hN hi1 (by omega)).1 ht.1, le_trans ht.2 ?_⟩
    have h := (grid_t_mem_v4t8z N (i + 1) hN (by omega) (by omega)).2
    simpa [Nat.cast_add, Nat.cast_one] using h
  have htimem : (i : ℝ) / (1980 * (N : ℝ)) ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := grid_t_mem_v4t8z N i hN hi1 (by omega)
  have htip1mem : (((i : ℝ) + 1) / (1980 * (N : ℝ))) ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := by
    have h := grid_t_mem_v4t8z N (i + 1) hN (by omega) (by omega)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hcontu : ContinuousOn (fun u : ℝ => K t u) (Set.Icc (211 / 990 : ℝ) (8 / 33)) := kernel_cont_u_v4t8z K hKcont htmem
  have ht102 : (41 / 180 : ℝ) ≤ t := htmem.1
  have ht233 : t ≤ (8 / 33 : ℝ) := htmem.2
  have hi102 : (41 / 180 : ℝ) ≤ (i : ℝ) / (1980 * (N : ℝ)) := htimem.1
  have hi233 : (i : ℝ) / (1980 * (N : ℝ)) ≤ (8 / 33 : ℝ) := htimem.2
  have hA : (41 / 90 - t) ≤ (41 / 90 - (i : ℝ) / (1980 * (N : ℝ))) := by linarith [ht.1]
  have hB : (41 / 90 - (i : ℝ) / (1980 * (N : ℝ))) ≤ (i : ℝ) / (1980 * (N : ℝ)) := by linarith [hi102, show (41 / 90 : ℝ) = 2 * (41 / 180) by norm_num]
  have hC : (i : ℝ) / (1980 * (N : ℝ)) ≤ t := ht.1
  have hm0 : (41 / 90 - t) ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := by
    constructor
    · linarith [ht233, show (211 / 990 : ℝ) = 41 / 90 - 8 / 33 by norm_num]
    · linarith [ht102, show (211 / 990 : ℝ) ≤ 41 / 180 by norm_num]
  have hm1 : (41 / 90 - (i : ℝ) / (1980 * (N : ℝ))) ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := by
    constructor
    · linarith [hi233, show (211 / 990 : ℝ) = 41 / 90 - 8 / 33 by norm_num]
    · linarith [hi102, show (211 / 990 : ℝ) ≤ 41 / 180 by norm_num]
  have hm2 : (i : ℝ) / (1980 * (N : ℝ)) ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := ⟨by linarith [hi102, show (211 / 990 : ℝ) ≤ 41 / 180 by norm_num], hi233⟩
  have hm3 : t ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := ⟨by linarith [ht102, show (211 / 990 : ℝ) ≤ 41 / 180 by norm_num], ht233⟩
  have hint01 : IntervalIntegrable (fun u : ℝ => K t u) MeasureTheory.volume
      (41 / 90 - t) (41 / 90 - (i : ℝ) / (1980 * (N : ℝ))) := (hcontu.mono (Set.Icc_subset_Icc hm0.1 hm1.2)).intervalIntegrable_of_Icc hA
  have hint12 : IntervalIntegrable (fun u : ℝ => K t u) MeasureTheory.volume
      (41 / 90 - (i : ℝ) / (1980 * (N : ℝ))) ((i : ℝ) / (1980 * (N : ℝ))) := (hcontu.mono (Set.Icc_subset_Icc hm1.1 hm2.2)).intervalIntegrable_of_Icc hB
  have hint02 : IntervalIntegrable (fun u : ℝ => K t u) MeasureTheory.volume
      (41 / 90 - t) ((i : ℝ) / (1980 * (N : ℝ))) := (hcontu.mono (Set.Icc_subset_Icc hm0.1 hm2.2)).intervalIntegrable_of_Icc (le_trans hA hB)
  have hint23 : IntervalIntegrable (fun u : ℝ => K t u) MeasureTheory.volume
      ((i : ℝ) / (1980 * (N : ℝ))) t := (hcontu.mono (Set.Icc_subset_Icc hm2.1 hm3.2)).intervalIntegrable_of_Icc hC
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint01 hint12
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint02 hint23
  have hsum_eq : (∫ u in (41 / 90 - t)..(t), K t u) = (∫ u in (41 / 90 - t)..(41 / 90 - (i : ℝ) / (1980 * (N : ℝ))), K t u) +
      (∫ u in (41 / 90 - (i : ℝ) / (1980 * (N : ℝ)))..((i : ℝ) / (1980 * (N : ℝ))), K t u) + (∫ u in ((i : ℝ) / (1980 * (N : ℝ)))..(t), K t u) := by rw [← hsplit2, ← hsplit1]
  have hb01 : (∫ u in (41 / 90 - t)..(41 / 90 - (i : ℝ) / (1980 * (N : ℝ))), K t u) ≤ 1000 * (t - (i : ℝ) / (1980 * (N : ℝ))) := by
    have hc : IntervalIntegrable (fun _ : ℝ => (1000 : ℝ)) MeasureTheory.volume
        (41 / 90 - t) (41 / 90 - (i : ℝ) / (1980 * (N : ℝ))) := intervalIntegrable_const
    have hle := intervalIntegral.integral_mono_on hA hint01 hc
      (fun u hu => hKle t htmem u ⟨le_trans hm0.1 hu.1, le_trans hu.2 hm1.2⟩)
    rw [intervalIntegral.integral_const] at hle
    have hlen : (41 / 90 - (i : ℝ) / (1980 * (N : ℝ))) - (41 / 90 - t) = t - (i : ℝ) / (1980 * (N : ℝ)) := by ring
    rw [hlen] at hle
    simpa [smul_eq_mul, mul_comm] using hle
  have hb23 : (∫ u in ((i : ℝ) / (1980 * (N : ℝ)))..(t), K t u) ≤ 1000 * (t - (i : ℝ) / (1980 * (N : ℝ))) := by
    have hc : IntervalIntegrable (fun _ : ℝ => (1000 : ℝ)) MeasureTheory.volume
        ((i : ℝ) / (1980 * (N : ℝ))) t := intervalIntegrable_const
    have hle := intervalIntegral.integral_mono_on hC hint23 hc
      (fun u hu => hKle t htmem u ⟨le_trans hm2.1 hu.1, le_trans hu.2 hm3.2⟩)
    rw [intervalIntegral.integral_const] at hle
    simpa [smul_eq_mul, mul_comm] using hle
  have hb12 : (∫ u in (41 / 90 - (i : ℝ) / (1980 * (N : ℝ)))..((i : ℝ) / (1980 * (N : ℝ))), K t u) ≤ (1 / (1980 * (N : ℝ))) * ∑ j ∈ Finset.Ico (902 * N - i) i,
        (K (((i : ℝ) + 1) / (1980 * (N : ℝ))) (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε) := by
    have ha1eq : (41 / 90 - (i : ℝ) / (1980 * (N : ℝ))) = ((902 * N - i : ℕ) : ℝ) / (1980 * (N : ℝ)) := by
      have hsub : ((902 * N - i : ℕ) : ℝ) = 902 * (N : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub (by omega : i ≤ 902 * N)]
        push_cast
        ring
      rw [hsub]
      have h1 : (902 * (N : ℝ) - (i : ℝ)) / (1980 * (N : ℝ)) = 902 * (N : ℝ) / (1980 * (N : ℝ)) - (i : ℝ) / (1980 * (N : ℝ)) := by ring
      rw [h1]
      have h2 : 902 * (N : ℝ) / (1980 * (N : ℝ)) = 41 / 90 := by
        field_simp
        try ring
      rw [h2]
    rw [ha1eq]
    exact u_sum_le_v4t8z K N i hN ε δ hδ hleδ hKcont hmonoU hmonoT hKuni hi t ht
  have hgap : t - (i : ℝ) / (1980 * (N : ℝ)) ≤ ((i : ℝ) + 1) / (1980 * (N : ℝ)) - (i : ℝ) / (1980 * (N : ℝ)) := by linarith [ht.2]
  rw [hsum_eq]
  have hgap2 : 2000 * (t - (i : ℝ) / (1980 * (N : ℝ))) ≤ 2000 * (((i : ℝ) + 1) / (1980 * (N : ℝ)) - (i : ℝ) / (1980 * (N : ℝ))) :=
    mul_le_mul_of_nonneg_left hgap (by norm_num)
  linarith [hb01, hb12, hb23, hgap2]
private lemma riemann_upper_v4t8z (K : ℝ → ℝ → ℝ) (N : ℕ) (hN : 1 ≤ N) (ε δ : ℝ)
    (hε : 0 < ε) (hδ : 0 < δ) (hleδ : 1 / (1980 * (N : ℝ)) ≤ δ)
    (hKcont : ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2)
      (Set.Icc (41 / 180 : ℝ) (8 / 33) ×ˢ Set.Icc (211 / 990 : ℝ) (8 / 33)))
    (hmonoU : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u1 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), ∀ u2 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), u1 ≤ u2 → K t u2 ≤ K t u1)
    (hmonoT : ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), ∀ t1 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ t2 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), t1 ≤ t2 → K t2 u ≤ K t1 u)
    (hKuni : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
      ∀ t' ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u' ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
      |t - t'| ≤ δ → |u - u'| ≤ δ → |K t u - K t' u'| ≤ ε)
    (hKle : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), K t u ≤ 1000)
    (hfcont : ContinuousOn (fun t : ℝ => ∫ u in (41 / 90 - t)..(t), K t u)
      (Set.Icc (41 / 180 : ℝ) (8 / 33))) :
    (∫ t in (41 / 180 : ℝ)..(8 / 33), ∫ u in (41 / 90 - t)..(t), K t u) ≤ (∑ i ∈ Finset.Ico (451 * N) (480 * N),
        ∑ j ∈ Finset.Ico (902 * N - i) i, K (((i : ℝ) + 1) / (1980 * (N : ℝ))) (((j : ℝ) + 1) / (1980 * (N : ℝ)))) *
          (1 / (1980 * (N : ℝ))) ^ 2
      + 2000 * 29 * (N : ℝ) * (1 / (1980 * (N : ℝ))) ^ 2
      + ε * (2000 * (N : ℝ) ^ 2) * (1 / (1980 * (N : ℝ))) ^ 2 := by
  have hDpos : (0 : ℝ) < 1980 * (N : ℝ) := by positivity
  have hsi := intervalIntegral.sum_integral_adjacent_intervals
    (f := fun t : ℝ => ∫ u in (41 / 90 - t)..(t), K t u) (μ := MeasureTheory.volume)
    (a := fun k : ℕ => ((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ)))
    (n := 29 * N)
    (by
      intro k hk
      have hk1 : 451 * N ≤ 451 * N + k := by omega
      have hk2 : 451 * N + k + 1 ≤ 480 * N := by omega
      have hmem := grid_t_mem_v4t8z N (451 * N + k) hN hk1 (by omega)
      have hmem2 := grid_t_mem_v4t8z N (451 * N + k + 1) hN (by omega) hk2
      exact (hfcont.mono (Set.Icc_subset_Icc hmem.1 hmem2.2)).intervalIntegrable_of_Icc
        (by
          apply div_le_div_of_nonneg_right _ hDpos.le
          push_cast
          linarith))
  have h0 : ((451 * N + 0 : ℕ) : ℝ) / (1980 * (N : ℝ)) = 41 / 180 := by
    simp only [Nat.add_zero]
    have hcast : ((451 * N : ℕ) : ℝ) = 451 * (N : ℝ) := by push_cast; ring
    rw [hcast]
    field_simp
    try ring
  have hn2 : ((451 * N + 29 * N : ℕ) : ℝ) / (1980 * (N : ℝ)) = 8 / 33 := by
    have hk : 451 * N + 29 * N = 480 * N := by ring
    rw [hk]
    have hcast : ((480 * N : ℕ) : ℝ) = 480 * (N : ℝ) := by push_cast; ring
    rw [hcast]
    field_simp
    try ring
  rw [h0, hn2] at hsi
  rw [← hsi]
  have hrow : ∀ k ∈ Finset.range (29 * N), (∫ t in (((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ)))..(((451 * N + k + 1 : ℕ) : ℝ) / (1980 * (N : ℝ))), ∫ u in (41 / 90 - t)..(t), K t u) ≤
      (1 / (1980 * (N : ℝ))) * ((1 / (1980 * (N : ℝ))) * ∑ j ∈ Finset.Ico (902 * N - (451 * N + k)) (451 * N + k),
          (K ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)))
              (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε)
        + 2000 * ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)) - ((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ)))) := by
    intro k hk
    have hk29 : k < 29 * N := Finset.mem_range.mp hk
    have hmem_i : 451 * N + k ≤ 480 * N := by omega
    have hmem_i1 : 451 * N + k + 1 ≤ 480 * N := by omega
    have hm := grid_t_mem_v4t8z N (451 * N + k) hN (by omega) hmem_i
    have hm1 := grid_t_mem_v4t8z N (451 * N + k + 1) hN (by omega) hmem_i1
    have hab : (((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ))) ≤ (((451 * N + k + 1 : ℕ) : ℝ) / (1980 * (N : ℝ))) := by
      apply div_le_div_of_nonneg_right _ hDpos.le
      push_cast
      linarith
    have hint : IntervalIntegrable (fun t : ℝ => ∫ u in (41 / 90 - t)..(t), K t u)
        MeasureTheory.volume (((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ)))
          (((451 * N + k + 1 : ℕ) : ℝ) / (1980 * (N : ℝ))) := (hfcont.mono (Set.Icc_subset_Icc hm.1 hm1.2)).intervalIntegrable_of_Icc hab
    have hconst : IntervalIntegrable (fun _ : ℝ => (1 / (1980 * (N : ℝ))) *
          ∑ j ∈ Finset.Ico (902 * N - (451 * N + k)) (451 * N + k), (K ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)))
                (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε)
          + 2000 * ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)) - ((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ)))) MeasureTheory.volume
        (((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ)))
          (((451 * N + k + 1 : ℕ) : ℝ) / (1980 * (N : ℝ))) := intervalIntegrable_const
    have hpoint : ∀ t ∈ Set.Icc (((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ)))
        (((451 * N + k + 1 : ℕ) : ℝ) / (1980 * (N : ℝ))), (∫ u in (41 / 90 - t)..(t), K t u) ≤
        (1 / (1980 * (N : ℝ))) * ∑ j ∈ Finset.Ico (902 * N - (451 * N + k)) (451 * N + k),
            (K ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)))
                (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε)
          + 2000 * ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)) - ((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ))) := by
      intro t ht
      have ht' : t ∈ Set.Icc (((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ)))
          ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ))) := by
        refine ⟨ht.1, le_trans ht.2 ?_⟩
        apply div_le_div_of_nonneg_right _ hDpos.le
        push_cast
        linarith
      exact row_pointwise_v4t8z K N (451 * N + k) hN ε δ hδ hleδ hKcont hmonoU hmonoT hKuni hKle
        (by simp only [Finset.mem_Ico]; omega) t ht'
    have hle := intervalIntegral.integral_mono_on hab hint hconst hpoint
    rw [intervalIntegral.integral_const] at hle
    have hdiff : (((451 * N + k + 1 : ℕ) : ℝ) / (1980 * (N : ℝ))) - (((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ))) = 1 / (1980 * (N : ℝ)) := by
      push_cast
      ring
    rw [hdiff] at hle
    simpa [smul_eq_mul] using hle
  have hsum : (∑ k ∈ Finset.range (29 * N), ∫ t in (((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ)))..(((451 * N + (k + 1) : ℕ) : ℝ) / (1980 * (N : ℝ))),
        ∫ u in (41 / 90 - t)..(t), K t u) ≤ ∑ k ∈ Finset.range (29 * N),
        ((1 / (1980 * (N : ℝ))) * ((1 / (1980 * (N : ℝ))) * ∑ j ∈ Finset.Ico (902 * N - (451 * N + k)) (451 * N + k),
            (K ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)))
                (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε)
          + 2000 * ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)) - ((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ))))) := by
    apply Finset.sum_le_sum
    intro k hk
    have he := hrow k hk
    simpa only [Nat.add_assoc] using he
  have hterm : ∀ k ∈ Finset.range (29 * N), (1 / (1980 * (N : ℝ))) * ((1 / (1980 * (N : ℝ))) *
        ∑ j ∈ Finset.Ico (902 * N - (451 * N + k)) (451 * N + k), (K ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)))
              (((j : ℝ) + 1) / (1980 * (N : ℝ))) + ε)
        + 2000 * ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)) - ((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ))))
      = (1 / (1980 * (N : ℝ))) ^ 2 * (∑ j ∈ Finset.Ico (902 * N - (451 * N + k)) (451 * N + k),
            K ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)))
              (((j : ℝ) + 1) / (1980 * (N : ℝ))))
        + (1 / (1980 * (N : ℝ))) ^ 2 * (∑ j ∈ Finset.Ico (902 * N - (451 * N + k)) (451 * N + k), ε)
        + 2000 * (1 / (1980 * (N : ℝ))) * ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)) -
              ((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ))) := by
    intro k hk
    rw [Finset.sum_add_distrib]
    ring
  rw [Finset.sum_congr rfl hterm] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hA : ∑ k ∈ Finset.range (29 * N), (1 / (1980 * (N : ℝ))) ^ 2 *
        ∑ j ∈ Finset.Ico (902 * N - (451 * N + k)) (451 * N + k), K ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)))
            (((j : ℝ) + 1) / (1980 * (N : ℝ)))
      = (1 / (1980 * (N : ℝ))) ^ 2 * ∑ i ∈ Finset.Ico (451 * N) (480 * N),
          ∑ j ∈ Finset.Ico (902 * N - i) i, K (((i : ℝ) + 1) / (1980 * (N : ℝ))) (((j : ℝ) + 1) / (1980 * (N : ℝ))) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range
      (fun i : ℕ => ∑ j ∈ Finset.Ico (902 * N - i) i, K (((i : ℝ) + 1) / (1980 * (N : ℝ))) (((j : ℝ) + 1) / (1980 * (N : ℝ))))
      (451 * N) (480 * N)]
    have hn : 480 * N - 451 * N = 29 * N := by omega
    rw [hn]
  have hB : ∑ k ∈ Finset.range (29 * N), (1 / (1980 * (N : ℝ))) ^ 2 *
        (∑ j ∈ Finset.Ico (902 * N - (451 * N + k)) (451 * N + k), ε) ≤ ε * (2000 * (N : ℝ) ^ 2) * (1 / (1980 * (N : ℝ))) ^ 2 := by
    have h1 : ∀ k ∈ Finset.range (29 * N), (∑ j ∈ Finset.Ico (902 * N - (451 * N + k)) (451 * N + k), ε) =
          ε * (((451 * N + k) - (902 * N - (451 * N + k)) : ℕ) : ℝ) := by
      intro k hk
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      push_cast
      ring
    have hB1 : ∑ k ∈ Finset.range (29 * N), (1 / (1980 * (N : ℝ))) ^ 2 *
          (∑ j ∈ Finset.Ico (902 * N - (451 * N + k)) (451 * N + k), ε) = ∑ k ∈ Finset.range (29 * N),
          (1 / (1980 * (N : ℝ))) ^ 2 * (ε * (((451 * N + k) - (902 * N - (451 * N + k)) : ℕ) : ℝ)) :=
      Finset.sum_congr rfl (fun k hk => by rw [h1 k hk])
    rw [hB1]
    have h2 : ∑ k ∈ Finset.range (29 * N), (1 / (1980 * (N : ℝ))) ^ 2 * (ε * (((451 * N + k) - (902 * N - (451 * N + k)) : ℕ) : ℝ))
        = (1 / (1980 * (N : ℝ))) ^ 2 * ε * ∑ k ∈ Finset.range (29 * N), (((451 * N + k) - (902 * N - (451 * N + k)) : ℕ) : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    rw [h2]
    have h3 : ∑ k ∈ Finset.range (29 * N), (((451 * N + k) - (902 * N - (451 * N + k)) : ℕ) : ℝ) =
        ∑ k ∈ Finset.range (29 * N), ((2 * k : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k < 29 * N := Finset.mem_range.mp hk
      have he : (451 * N + k) - (902 * N - (451 * N + k)) = 2 * k := by omega
      rw [he]
    rw [h3]
    have h4 : ∑ k ∈ Finset.range (29 * N), ((2 * k : ℕ) : ℝ) ≤ ∑ k ∈ Finset.range (29 * N), ((2 * (29 * N) : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k < 29 * N := Finset.mem_range.mp hk
      exact_mod_cast (show 2 * k ≤ 2 * (29 * N) by omega)
    have h5 : ∑ k ∈ Finset.range (29 * N), ((2 * (29 * N) : ℕ) : ℝ) = (29 * (N : ℝ)) * (2 * (29 * (N : ℝ))) := by
      rw [Finset.sum_const, Finset.card_range]
      push_cast
      ring
    have h6 : (29 * (N : ℝ)) * (2 * (29 * (N : ℝ))) ≤ 2000 * (N : ℝ) ^ 2 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith [hN1]
    have h7 : (0 : ℝ) ≤ (1 / (1980 * (N : ℝ))) ^ 2 := by positivity
    have h8 : 0 ≤ ε := le_of_lt hε
    calc (1 / (1980 * (N : ℝ))) ^ 2 * ε * ∑ k ∈ Finset.range (29 * N), ((2 * k : ℕ) : ℝ)
        ≤ (1 / (1980 * (N : ℝ))) ^ 2 * ε * (2000 * (N : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [h4, h5, h6]
      _ = ε * (2000 * (N : ℝ) ^ 2) * (1 / (1980 * (N : ℝ))) ^ 2 := by ring
  have hC : ∑ k ∈ Finset.range (29 * N), 2000 * (1 / (1980 * (N : ℝ))) *
        ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)) - ((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ))) =
      2000 * 29 * (N : ℝ) * (1 / (1980 * (N : ℝ))) ^ 2 := by
    have hg : ∀ k ∈ Finset.range (29 * N), ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)) -
            ((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ))) = 1 / (1980 * (N : ℝ)) := by
      intro k hk
      push_cast
      ring
    have hC1 : ∑ k ∈ Finset.range (29 * N), 2000 * (1 / (1980 * (N : ℝ))) *
          ((((451 * N + k : ℕ) : ℝ) + 1) / (1980 * (N : ℝ)) - ((451 * N + k : ℕ) : ℝ) / (1980 * (N : ℝ))) =
        ∑ k ∈ Finset.range (29 * N), 2000 * (1 / (1980 * (N : ℝ))) * (1 / (1980 * (N : ℝ))) := Finset.sum_congr rfl (fun k hk => by rw [hg k hk])
    rw [hC1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  linarith [hsum, hA, hB, hC]
private lemma filter1_bounds_v4t8z {Y : ℝ} (hY : 1 < Y) {p : ℕ}
    (hp : p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ))) :
    p.Prime ∧ 0 < (p : ℝ) ∧ 41 / 180 ≤ Real.log (p : ℝ) / Real.log Y ∧ Real.log (p : ℝ) / Real.log Y ≤ 8 / 33 := by
  obtain ⟨_, hpp, hp1, hp2⟩ := Finset.mem_filter.mp hp
  have hYpos : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  refine ⟨hpp, hpR, ?_, ?_⟩
  · rw [le_div_iff₀ hL]
    have h := Real.log_lt_log (Real.rpow_pos_of_pos hYpos _) hp1
    rw [Real.log_rpow hYpos] at h
    exact le_of_lt h
  · rw [div_le_iff₀ hL]
    have h := Real.log_le_log hpR hp2
    rw [Real.log_rpow hYpos] at h
    exact h
private lemma filter2_bounds_v4t8z {Y : ℝ} (hY : 1 < Y) {p q : ℕ}
    (hq : q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p)) :
    q.Prime ∧ 0 < (q : ℝ) ∧ 41 / 90 - Real.log (p : ℝ) / Real.log Y ≤ Real.log (q : ℝ) / Real.log Y ∧
      Real.log (q : ℝ) / Real.log Y ≤ Real.log (p : ℝ) / Real.log Y := by
  obtain ⟨_, hqp, hq1, hq2⟩ := Finset.mem_filter.mp hq
  have hYpos : 0 < Y := by linarith
  have hL : 0 < Real.log Y := Real.log_pos hY
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqp.pos
  have hpR : (0 : ℝ) < (p : ℝ) := lt_trans hqR hq2
  refine ⟨hqp, hqR, ?_, ?_⟩
  · have h := Real.log_lt_log (mul_pos (inv_pos.mpr hpR) (Real.rpow_pos_of_pos hYpos _)) hq1
    rw [Real.log_mul (inv_ne_zero hpR.ne') (Real.rpow_pos_of_pos hYpos _).ne', Real.log_inv, Real.log_rpow hYpos] at h
    rw [le_div_iff₀ hL]
    have he : (41 / 90 - Real.log (p : ℝ) / Real.log Y) * Real.log Y = (41 / 90 : ℝ) * Real.log Y - Real.log (p : ℝ) := by
      field_simp [hL.ne']
      try ring
    rw [he]
    linarith
  · exact div_le_div_of_nonneg_right (Real.log_le_log hqR (le_of_lt hq2)) hL.le
private lemma summand_nonneg_v4t8z {Y p q : ℝ} (hY : 1 < Y) (hp : 0 < p) (hq : 0 < q)
    (htl : 41 / 180 ≤ Real.log p / Real.log Y) (htu : Real.log p / Real.log Y ≤ 8 / 33)
    (hul : 41 / 90 - Real.log p / Real.log Y ≤ Real.log q / Real.log Y)
    (huu : Real.log q / Real.log Y ≤ Real.log p / Real.log Y) :
    (0 : ℝ) ≤ (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) /
        (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / (p * q) := by
  have htmem : Real.log p / Real.log Y ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := ⟨htl, htu⟩
  have humem : Real.log q / Real.log Y ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := by
    constructor
    · linarith [hul, htu, show (211 / 990 : ℝ) = 41 / 90 - 8 / 33 by norm_num]
    · linarith [huu, htu]
  obtain ⟨ht0, hu0, hv0, harg, hKpos, hKle⟩ := kernel_basic_v4t8z htmem humem
  exact le_of_lt (div_pos (mul_pos (mul_pos ht0 hu0) hKpos) (mul_pos hp hq))
private lemma integral4_le_v4t8z : integral4 ≤ 1000 := by
  have hinner : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), Numeric568.inner4 t ≤ 1000 := by
    intro t ht
    have ht102 : (41 / 180 : ℝ) ≤ t := ht.1
    have ht233 : t ≤ (8 / 33 : ℝ) := ht.2
    have hab : 41 / 90 - t ≤ t := by linarith [ht102, show (41 / 90 : ℝ) = 2 * (41 / 180) by norm_num]
    have hcontu : ContinuousOn
        (fun u : ℝ => (1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)))
        (Set.Icc (41 / 90 - t) t) := by
      have hmem1 : (41 / 90 - t) ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := by
        constructor
        · linarith [ht233, show (211 / 990 : ℝ) = 41 / 90 - 8 / 33 by norm_num]
        · linarith [ht102, show (211 / 990 : ℝ) ≤ 41 / 180 by norm_num]
      have hmem2 : t ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := ⟨by linarith [ht102, show (211 / 990 : ℝ) ≤ 41 / 180 by norm_num], ht233⟩
      exact (kernel_cont_u_v4t8z
        (fun a b : ℝ => (1 + Real.log ((1 - a) / b - 2)) / (a * b * (1 - a - b)))
        kernel_continuousOn_v4t8z ht).mono (Set.Icc_subset_Icc hmem1.1 hmem2.2)
    have hint : IntervalIntegrable
        (fun u : ℝ => (1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)))
        MeasureTheory.volume (41 / 90 - t) t := hcontu.intervalIntegrable_of_Icc hab
    have hc : IntervalIntegrable (fun _ : ℝ => (1000 : ℝ)) MeasureTheory.volume
        (41 / 90 - t) t := intervalIntegrable_const
    have hle := intervalIntegral.integral_mono_on hab hint hc (fun u hu => by
      have hmem1 : (41 / 90 - t) ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := by
        constructor
        · linarith [ht233, show (211 / 990 : ℝ) = 41 / 90 - 8 / 33 by norm_num]
        · linarith [ht102, show (211 / 990 : ℝ) ≤ 41 / 180 by norm_num]
      have hmem2 : t ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := ⟨by linarith [ht102, show (211 / 990 : ℝ) ≤ 41 / 180 by norm_num], ht233⟩
      have humem : u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := ⟨le_trans hmem1.1 hu.1, le_trans hu.2 hmem2.2⟩
      exact (kernel_basic_v4t8z ⟨ht102, ht233⟩ humem).2.2.2.2.2)
    rw [intervalIntegral.integral_const] at hle
    have hlen : t - (41 / 90 - t) = 2 * t - 41 / 90 := by ring
    have hbound : 2 * t - 41 / 90 ≤ 1 := by linarith [ht233]
    rw [hlen] at hle
    have h1 : 1000 * (2 * t - 41 / 90) ≤ 1000 * 1 := mul_le_mul_of_nonneg_left hbound (by norm_num)
    have h2 : (2 * t - 41 / 90) • (1000 : ℝ) ≤ 1000 * (2 * t - 41 / 90) := by rw [smul_eq_mul]; ring_nf; norm_num
    exact le_trans (le_trans hle h2) (by linarith [h1])
  have hint : IntervalIntegrable Numeric568.inner4 MeasureTheory.volume (41 / 180 : ℝ) (8 / 33) := Numeric568.inner4_continuousOn.intervalIntegrable_of_Icc (by norm_num)
  have hc : IntervalIntegrable (fun _ : ℝ => (1000 : ℝ)) MeasureTheory.volume (41 / 180 : ℝ) (8 / 33) := intervalIntegrable_const
  have hle := intervalIntegral.integral_mono_on (by norm_num : (41 / 180 : ℝ) ≤ 8 / 33)
    hint hc hinner
  rw [intervalIntegral.integral_const] at hle
  have hle' : (8 / 33 - (41 / 180 : ℝ)) • (1000 : ℝ) ≤ 1000 := by
    rw [smul_eq_mul]
    norm_num
  calc integral4 = ∫ t in (41 / 180 : ℝ)..(8 / 33), Numeric568.inner4 t := rfl
    _ ≤ 1000 := le_trans hle hle'
private lemma q_blocks_le_v4t8z (Y : ℝ) (hY : 1 < Y) (N i p : ℕ) (hN : 1 ≤ N)
    (hi : i ∈ Finset.Ico (451 * N) (480 * N))
    (hp : p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
        ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime) :
    ∑ j ∈ Finset.Ico (902 * N - i) i, ∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
              ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)
      ≤ ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
        (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q) := by
  have hpd : Set.PairwiseDisjoint (↑(Finset.Ico (902 * N - i) i))
      (fun j : ℕ => (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
        ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime) := by
    intro j hj j' hj' hne
    refine Finset.disjoint_left.mpr ?_
    intro q hq hq'
    exact hne (block_disjoint_v4t8z Y hY N hN hq hq')
  rw [← Finset.sum_biUnion hpd]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨j, hj, hqj⟩ := hq
    exact block_q_mem_v4t8z Y hY N hN hi hj hp hqj
  · intro q hq _
    obtain ⟨hqp, hqR, hqlo, hqhi⟩ := filter2_bounds_v4t8z (p := p) hY hq
    obtain ⟨hplo, hphi, hpR⟩ := block_log_bounds_v4t8z Y hY N hN hp
    have hi1' : 451 * N ≤ i := (Finset.mem_Ico.mp hi).1
    have hi2' : i < 480 * N := (Finset.mem_Ico.mp hi).2
    have hp_grid : (41 / 180 : ℝ) ≤ Real.log (p : ℝ) / Real.log Y := by refine le_trans (grid_t_mem_v4t8z N i hN hi1' (by omega)).1 (le_of_lt hplo)
    have hp_hi : Real.log (p : ℝ) / Real.log Y ≤ 8 / 33 := by
      refine le_trans hphi ?_
      have h := (grid_t_mem_v4t8z N (i + 1) hN (by omega) (by omega)).2
      simpa [Nat.cast_add, Nat.cast_one] using h
    exact summand_nonneg_v4t8z hY hpR hqR hp_grid hp_hi hqlo hqhi
private lemma p_blocks_le_v4t8z (Y : ℝ) (hY : 1 < Y) (N : ℕ) (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
        ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p), (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)
    ≤ ∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q) := by
  have hpd : Set.PairwiseDisjoint (↑(Finset.Ico (451 * N) (480 * N)))
      (fun i : ℕ => (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
        ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime) := by
    intro i hi i' hi' hne
    refine Finset.disjoint_left.mpr ?_
    intro p hp hp'
    exact hne (block_disjoint_v4t8z Y hY N hN hp hp')
  rw [← Finset.sum_biUnion hpd]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [Finset.mem_biUnion] at hp
    obtain ⟨i, hi, hpi⟩ := hp
    exact block_p_mem_v4t8z Y hY N hN hi hpi
  · intro p hp _
    obtain ⟨hpp, hpR, hplo, hphi⟩ := filter1_bounds_v4t8z hY hp
    exact Finset.sum_nonneg (fun q hq => by
      obtain ⟨hqp, hqR, hqlo, hqhi⟩ := filter2_bounds_v4t8z (p := p) hY hq
      exact summand_nonneg_v4t8z hY hpR hqR hplo hphi hqlo hqhi)
private lemma cells_card_le_v4t8z (N : ℕ) :
    (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i, (1 : ℝ)) ≤ 29000 * (N : ℝ) ^ 2 := by
  have h1 : ∀ i ∈ Finset.Ico (451 * N) (480 * N), (∑ j ∈ Finset.Ico (902 * N - i) i, (1 : ℝ)) = ((i - (902 * N - i) : ℕ) : ℝ) := by
    intro i hi
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    ring
  rw [Finset.sum_congr rfl h1]
  have h2 : ∀ i ∈ Finset.Ico (451 * N) (480 * N), (i - (902 * N - i) : ℕ) ≤ 1000 * N := by
    intro i hi
    have := Finset.mem_Ico.mp hi
    omega
  have h3 : ∑ i ∈ Finset.Ico (451 * N) (480 * N), ((i - (902 * N - i) : ℕ) : ℝ) ≤ ∑ i ∈ Finset.Ico (451 * N) (480 * N), ((1000 * N : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro i hi
    exact_mod_cast h2 i hi
  have h4 : ∑ i ∈ Finset.Ico (451 * N) (480 * N), ((1000 * N : ℕ) : ℝ) = ((29 * N : ℕ) : ℝ) * ((1000 * N : ℕ) : ℝ) := by
    rw [Finset.sum_const, Nat.card_Ico]
    have hcard : 480 * N - 451 * N = 29 * N := by omega
    rw [hcard]
    simp [nsmul_eq_mul]
  have h5 : ((29 * N : ℕ) : ℝ) * ((1000 * N : ℕ) : ℝ) ≤ 29000 * (N : ℝ) ^ 2 := by
    push_cast
    ring_nf
    exact le_rfl
  linarith [h3, h4, h5]
private lemma cells_block_lower_v4t8z (Y : ℝ) (hY : 1 < Y) (N : ℕ) (hN : 1 ≤ N)
    (hYd : (2 : ℝ) ≤ Y ^ (211 / 990 : ℝ)) (hLbig : 10000 ≤ Real.log Y)
    (hge : 0 ≤ 1 / (1980 * (N : ℝ)) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) :
    (1 / (1980 * (N : ℝ)) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) ^ 2 * (∑ i ∈ Finset.Ico (451 * N) (480 * N),
        ∑ j ∈ Finset.Ico (902 * N - i) i, (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) /
              (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) / (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) *
              (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ)))))
      ≤ ∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i,
          ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
        ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
              ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q) := by
  have hpt := Finset.sum_le_sum (s := Finset.Ico (451 * N) (480 * N)) (fun i hi => Finset.sum_le_sum (s := Finset.Ico (902 * N - i) i) (fun j hj =>
      cell_block_lower_v4t8z Y hY N hN hYd hLbig
        (fun t u : ℝ => (1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)))
        (fun t ht u hu => (kernel_basic_v4t8z ht hu).2.2.2.2.1)
        (fun t1 ht1 t2 ht2 hle u hu => kernel_mono_t_v4t8z ht1 ht2 hle hu)
        (fun t ht u1 hu1 u2 hu2 hle => kernel_mono_u_v4t8z ht hu1 hle hu2)
        hi hj hge))
  have hlhs : (1 / (1980 * (N : ℝ)) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) ^ 2 * (∑ i ∈ Finset.Ico (451 * N) (480 * N),
        ∑ j ∈ Finset.Ico (902 * N - i) i, (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) /
              (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) / (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) *
              (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) = ∑ i ∈ Finset.Ico (451 * N) (480 * N),
        ∑ j ∈ Finset.Ico (902 * N - i) i, (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) /
              (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) / (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) *
              (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ)))) * (1 / (1980 * (N : ℝ)) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hlhs]
  exact hpt
set_option maxHeartbeats 4000000 in
theorem kernel_sum_lower_v4t8z :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → (integral4 - η) * (Y / Real.log Y) ≤
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          BuchstabInitial316.buchstabInitial (Real.log (Y / ((p : ℝ) * q)) / Real.log q) * (Y / ((p : ℝ) * q * Real.log q)) := by
  intro η hη
  by_cases hbig : (1000 : ℝ) ≤ η
  · refine ⟨2, fun Y hY => ?_⟩
    have hY1 : 1 < Y := by linarith
    have hYpos : 0 < Y := by linarith
    have hL : 0 < Real.log Y := Real.log_pos hY1
    rw [kernel_sum_reduce_v4t8z Y hY1]
    have hnonneg : 0 ≤ (∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)) := by
      apply Finset.sum_nonneg
      intro p hp
      apply Finset.sum_nonneg
      intro q hq
      obtain ⟨hpp, hpR, hplo, hphi⟩ := filter1_bounds_v4t8z hY1 hp
      obtain ⟨hqp, hqR, hqlo, hqhi⟩ := filter2_bounds_v4t8z (p := p) hY1 hq
      exact summand_nonneg_v4t8z hY1 hpR hqR hplo hphi hqlo hqhi
    have hle : integral4 - η ≤ 0 := by linarith [integral4_le_v4t8z]
    have hfac : 0 ≤ Y / Real.log Y := div_nonneg hYpos.le hL.le
    calc (integral4 - η) * (Y / Real.log Y) ≤ 0 * (Y / Real.log Y) := mul_le_mul_of_nonneg_right hle hfac
      _ = 0 := by ring
      _ ≤ (Y / Real.log Y) * (∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)) := mul_nonneg hfac hnonneg
  · push_neg at hbig
    set ε0 : ℝ := η / 12 with hε0def
    have hε0 : 0 < ε0 := by positivity
    obtain ⟨δ, hδpos, hδb⟩ := kernel_uniform_v4t8z ε0 hε0
    set N : ℕ := Nat.ceil (100 / η) + Nat.ceil (1 / (1980 * δ)) + 1 with hNdef
    have hN1 : 1 ≤ N := by
      have h1 : 0 ≤ Nat.ceil (100 / η) := Nat.zero_le _
      have h2 : 0 ≤ Nat.ceil (1 / (1980 * δ)) := Nat.zero_le _
      rw [hNdef]; omega
    have hceil1 : 100 / η ≤ (Nat.ceil (100 / η) : ℝ) := Nat.le_ceil _
    have hceil2 : 1 / (1980 * δ) ≤ (Nat.ceil (1 / (1980 * δ)) : ℝ) := Nat.le_ceil _
    have hNsplit : (N : ℝ) = (Nat.ceil (100 / η) : ℝ) + (Nat.ceil (1 / (1980 * δ)) : ℝ) + 1 := by rw [hNdef]; push_cast; ring
    have hN_eta : 100 / η ≤ (N : ℝ) := by
      have h0 : (0 : ℝ) ≤ (Nat.ceil (1 / (1980 * δ)) : ℝ) := Nat.cast_nonneg _
      linarith [hceil1, hNsplit]
    have hN_delta : 1 / (1980 * δ) ≤ (N : ℝ) := by
      have h0 : (0 : ℝ) ≤ (Nat.ceil (100 / η) : ℝ) := Nat.cast_nonneg _
      linarith [hceil2, hNsplit]
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hleδ : 1 / (1980 * (N : ℝ)) ≤ δ := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 1980 * (N : ℝ))]
      have h := mul_le_mul_of_nonneg_left hN_delta (by positivity : (0 : ℝ) ≤ 1980 * δ)
      have h2 : 1980 * δ * (1 / (1980 * δ)) = 1 := by field_simp
      have h3 : 1 ≤ (1980 * δ) * (N : ℝ) := by rw [← h2]; exact h
      nlinarith [h3]
    refine ⟨Real.exp (max 100 (1000000000 * ((N : ℝ) + 1) / η)), fun Y hY => ?_⟩
    have hlog_big : max 100 (1000000000 * ((N : ℝ) + 1) / η) ≤ Real.log Y := by
      have h := Real.log_le_log (Real.exp_pos _) hY
      rwa [Real.log_exp] at h
    have hlog100 : (100 : ℝ) ≤ Real.log Y := le_trans (le_max_left _ _) hlog_big
    have hlogC : 1000000000 * ((N : ℝ) + 1) / η ≤ Real.log Y := le_trans (le_max_right _ _) hlog_big
    have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hY
    have hY1 : 1 < Y := by
      have h100 : (1 : ℝ) < Real.exp 100 := by
        have := Real.add_one_lt_exp (x := (100 : ℝ)) (by norm_num)
        linarith
      have h := Real.exp_le_exp.mpr hlog100
      have hYeq : Real.exp (Real.log Y) = Y := Real.exp_log hYpos
      linarith
    have hL : 0 < Real.log Y := Real.log_pos hY1
    rw [kernel_sum_reduce_v4t8z Y hY1]
    have hYfac : 0 < Y / Real.log Y := div_pos hYpos hL
    suffices hmain : integral4 - η ≤ (∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)) by
      have hle := mul_le_mul_of_nonneg_right hmain hYfac.le
      calc (integral4 - η) * (Y / Real.log Y) ≤ (∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)) * (Y / Real.log Y) := hle
        _ = (Y / Real.log Y) * (∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)) := by ring
    have hNprod : (100 : ℝ) ≤ η * (N : ℝ) := by
      have h := mul_le_mul_of_nonneg_right hN_eta hη.le
      have h2 : (100 / η) * η = 100 := by field_simp
      linarith [h, h2]
    have hNinv : 1 / (N : ℝ) ≤ η / 100 := by
      rw [div_le_div_iff₀ hNpos (by norm_num)]
      linarith
    have hlogC' : 1000000000 * ((N : ℝ) + 1) ≤ η * Real.log Y := by
      have h := mul_le_mul_of_nonneg_left hlogC hη.le
      have h2 : η * (1000000000 * ((N : ℝ) + 1) / η) = 1000000000 * ((N : ℝ) + 1) := by field_simp
      linarith [h, h2]
    have hN_over_log : (N : ℝ) / Real.log Y ≤ η / 1000000000 := by
      rw [div_le_div_iff₀ hL (by norm_num)]
      nlinarith [hlogC', hNpos]
    have hHpos : (0 : ℝ) < 1 / (1980 * (N : ℝ)) := by positivity
    have hHle : 1 / (1980 * (N : ℝ)) ≤ 1 / 1980 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hN1' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      nlinarith
    have hlog_ge : 400000 * (N : ℝ) ≤ Real.log Y := by
      have h1 : 1000000000 * ((N : ℝ) + 1) / η ≥ 500000 * ((N : ℝ) + 1) := by
        rw [ge_iff_le, le_div_iff₀ hη]
        nlinarith [hη, hbig, hNpos]
      nlinarith [hlogC, h1, hNpos]
    have hYd : (2 : ℝ) ≤ Y ^ (211 / 990 : ℝ) := by
      rw [Real.rpow_def_of_pos hYpos]
      have h1 : 100 * (211 / 990 : ℝ) ≤ Real.log Y * (211 / 990) := mul_le_mul_of_nonneg_right hlog100 (by norm_num)
      have h2 : (2 : ℝ) ≤ Real.exp (100 * (211 / 990 : ℝ)) := by
        have h3 := Real.add_one_le_exp (100 * (211 / 990 : ℝ))
        have h4 : (100 * (211 / 990 : ℝ)) = 2110 / 99 := by norm_num
        rw [h4] at h3
        linarith [h3, show (2 : ℝ) ≤ 1 + 2110 / 99 by norm_num]
      exact le_trans h2 (Real.exp_le_exp.mpr h1)
    have he_le : (1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y ≤ 1 / (1980 * (N : ℝ)) := by
      have h1 : (1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) ≤ (1 / (1980 * (N : ℝ))) / 2 := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 211 / 990)]
        have heq : (1 / (1980 * (N : ℝ))) ^ 2 = (1 / (1980 * (N : ℝ))) * (1 / (1980 * (N : ℝ))) := by ring
        rw [heq]
        have hb : (1 / (1980 * (N : ℝ))) * (1 / (1980 * (N : ℝ))) ≤ (1 / (1980 * (N : ℝ))) * (1 / 1980) :=
          mul_le_mul_of_nonneg_left hHle (le_of_lt hHpos)
        have hc : (1 / (1980 * (N : ℝ))) * (1 / 1980) ≤ (1 / (1980 * (N : ℝ))) / 2 * (211 / 990) := by
          have hcoef : (1 / 1980 : ℝ) ≤ (1 / 2) * (211 / 990) := by norm_num
          have := mul_le_mul_of_nonneg_left hcoef (le_of_lt hHpos)
          linarith
        linarith [hb, hc]
      have h2 : 100 / Real.log Y ≤ (1 / (1980 * (N : ℝ))) / 2 := by
        have he1 : (1 / (1980 * (N : ℝ))) / 2 = 1 / (3960 * (N : ℝ)) := by
          field_simp
          ring
        rw [he1, div_le_div_iff₀ hL (by positivity)]
        nlinarith [hlog_ge]
      linarith [h1, h2]
    have hge : 0 ≤ 1 / (1980 * (N : ℝ)) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y) := by linarith [he_le]
    have hKcont : ContinuousOn (fun p : ℝ × ℝ => (1 + Real.log ((1 - p.1) / p.2 - 2)) / (p.1 * p.2 * (1 - p.1 - p.2)))
        (Set.Icc (41 / 180 : ℝ) (8 / 33) ×ˢ Set.Icc (211 / 990 : ℝ) (8 / 33)) := kernel_continuousOn_v4t8z
    have hKpos : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
        0 < (1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)) := fun t ht u hu => (kernel_basic_v4t8z ht hu).2.2.2.2.1
    have hKle : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
        (1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)) ≤ 1000 := fun t ht u hu => (kernel_basic_v4t8z ht hu).2.2.2.2.2
    have hmonoU : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u1 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
        ∀ u2 ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), u1 ≤ u2 → (1 + Real.log ((1 - t) / u2 - 2)) / (t * u2 * (1 - t - u2)) ≤
          (1 + Real.log ((1 - t) / u1 - 2)) / (t * u1 * (1 - t - u1)) := fun t ht u1 hu1 u2 hu2 hle => kernel_mono_u_v4t8z ht hu1 hle hu2
    have hmonoT : ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33), ∀ t1 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33),
        ∀ t2 ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), t1 ≤ t2 → (1 + Real.log ((1 - t2) / u - 2)) / (t2 * u * (1 - t2 - u)) ≤
          (1 + Real.log ((1 - t1) / u - 2)) / (t1 * u * (1 - t1 - u)) := fun u hu t1 ht1 t2 ht2 hle => kernel_mono_t_v4t8z ht1 ht2 hle hu
    have hKuni : ∀ t ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
        ∀ t' ∈ Set.Icc (41 / 180 : ℝ) (8 / 33), ∀ u' ∈ Set.Icc (211 / 990 : ℝ) (8 / 33),
        |t - t'| ≤ δ → |u - u'| ≤ δ →
        |(1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)) - (1 + Real.log ((1 - t') / u' - 2)) / (t' * u' * (1 - t' - u'))| ≤ ε0 := by
      intro t ht u hu t' ht' u' hu' h1 h2
      exact hδb t u t' u' ht hu ht' hu' h1 h2
    have hfcont : ContinuousOn (fun t : ℝ => ∫ u in (41 / 90 - t)..(t), (1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)))
        (Set.Icc (41 / 180 : ℝ) (8 / 33)) := Numeric568.inner4_continuousOn
    have hriem := riemann_upper_v4t8z
      (fun t u : ℝ => (1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)))
      N hN1 ε0 δ hε0 hδpos hleδ hKcont hmonoU hmonoT hKuni hKle hfcont
    have hint_eq : integral4 = ∫ t in (41 / 180 : ℝ)..(8 / 33), ∫ u in (41 / 90 - t)..(t), (1 + Real.log ((1 - t) / u - 2)) / (t * u * (1 - t - u)) := rfl
    have hriem' : integral4 ≤ (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i,
          (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) / (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) /
            (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) * (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) * (1 / (1980 * (N : ℝ))) ^ 2
        + 2000 * 29 * (N : ℝ) * (1 / (1980 * (N : ℝ))) ^ 2
        + ε0 * (2000 * (N : ℝ) ^ 2) * (1 / (1980 * (N : ℝ))) ^ 2 := by
      rw [hint_eq]
      exact hriem
    have hLbig : 10000 ≤ Real.log Y := by
      have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      nlinarith [hlog_ge, hNge1]
    have hcell_raw := cells_block_lower_v4t8z Y hY1 N hN1 hYd hLbig hge
    have hswap : (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i,
            ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
        ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
              ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)) =
        ∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
        ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∑ j ∈ Finset.Ico (902 * N - i) i,
              ∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
              ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
    have hstep1 : (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
        ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∑ j ∈ Finset.Ico (902 * N - i) i,
              ∑ q ∈ (Finset.Ioc ⌊Y ^ ((j : ℝ) / (1980 * (N : ℝ)))⌋₊
              ⌊Y ^ (((j : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)) ≤ ∑ i ∈ Finset.Ico (451 * N) (480 * N),
          ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
        ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p), (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q) := Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun p hp =>
        q_blocks_le_v4t8z Y hY1 N i p hN1 hi hp))
    have hstep2 : (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ p ∈ (Finset.Ioc ⌊Y ^ ((i : ℝ) / (1980 * (N : ℝ)))⌋₊
        ⌊Y ^ (((i : ℝ) + 1) / (1980 * (N : ℝ)))⌋₊).filter Nat.Prime, ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p), (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)) ≤ (∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)) := p_blocks_le_v4t8z Y hY1 N hN1
    have hSc_le : (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i,
          (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) / (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) /
            (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) * (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) ≤ 1000 * (29000 * (N : ℝ) ^ 2) := by
      have h1 : (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i,
          (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) / (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) /
            (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) * (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) ≤
          ∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i, (1000 : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        have hiI := Finset.mem_Ico.mp hi
        have hjI := Finset.mem_Ico.mp hj
        have hmem1 : (((i : ℝ) + 1) / (1980 * (N : ℝ))) ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := by
          have h := grid_t_mem_v4t8z N (i + 1) hN1 (by omega) (by omega)
          simpa [Nat.cast_add, Nat.cast_one] using h
        have hmem2 : (((j : ℝ) + 1) / (1980 * (N : ℝ))) ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := by
          have h := grid_u_mem_v4t8z N (j + 1) hN1 (by omega) (by omega)
          simpa [Nat.cast_add, Nat.cast_one] using h
        exact hKle _ hmem1 _ hmem2
      have h2 : (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i, (1000 : ℝ)) =
          1000 * (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i, (1 : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      have h3 := cells_card_le_v4t8z N
      nlinarith [h1, h2, h3]
    have hSc_nn : 0 ≤ (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i,
          (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) / (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) /
            (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) * (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) := by
      apply Finset.sum_nonneg
      intro i hi
      apply Finset.sum_nonneg
      intro j hj
      have hiI := Finset.mem_Ico.mp hi
      have hjI := Finset.mem_Ico.mp hj
      have hmem1 : (((i : ℝ) + 1) / (1980 * (N : ℝ))) ∈ Set.Icc (41 / 180 : ℝ) (8 / 33) := by
        have h := grid_t_mem_v4t8z N (i + 1) hN1 (by omega) (by omega)
        simpa [Nat.cast_add, Nat.cast_one] using h
      have hmem2 : (((j : ℝ) + 1) / (1980 * (N : ℝ))) ∈ Set.Icc (211 / 990 : ℝ) (8 / 33) := by
        have h := grid_u_mem_v4t8z N (j + 1) hN1 (by omega) (by omega)
        simpa [Nat.cast_add, Nat.cast_one] using h
      exact le_of_lt (hKpos _ hmem1 _ hmem2)
    have hcell : (1 / (1980 * (N : ℝ)) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) ^ 2 * (∑ i ∈ Finset.Ico (451 * N) (480 * N),
        ∑ j ∈ Finset.Ico (902 * N - i) i, (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) /
              (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) / (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) *
              (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) ≤ (∑ p ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
        Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)), ∑ q ∈ (Finset.range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p), (Real.log p / Real.log Y * (Real.log q / Real.log Y) * ((1 + Real.log ((1 - Real.log p / Real.log Y) / (Real.log q / Real.log Y) - 2)) / (Real.log p / Real.log Y * (Real.log q / Real.log Y) * (1 - Real.log p / Real.log Y - Real.log q / Real.log Y)))) / ((p : ℝ) * q)) := by
      refine le_trans hcell_raw ?_
      exact le_trans (le_of_eq hswap) (le_trans hstep1 hstep2)
    have herr1a : 2000 * 29 * (N : ℝ) * (1 / (1980 * (N : ℝ))) ^ 2 ≤ η / 6 := by
      have heq : 2000 * 29 * (N : ℝ) * (1 / (1980 * (N : ℝ))) ^ 2 = (58000 / 3920400 : ℝ) * (1 / (N : ℝ)) := by
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        field_simp
        ring
      rw [heq]
      have h1 : (58000 / 3920400 : ℝ) * (1 / (N : ℝ)) ≤ (58000 / 3920400 : ℝ) * (η / 100) :=
        mul_le_mul_of_nonneg_left hNinv (by norm_num)
      have h2 : (58000 / 3920400 : ℝ) * (η / 100) ≤ η / 6 := by
        have h3 : (58000 / 3920400 : ℝ) * (η / 100) = (58000 / 3920400 / 100 : ℝ) * η := by ring
        rw [h3]
        have h4 : (58000 / 3920400 / 100 : ℝ) ≤ 1 / 6 := by norm_num
        nlinarith [hη, h4]
      linarith [h1, h2]
    have herr1b : ε0 * (2000 * (N : ℝ) ^ 2) * (1 / (1980 * (N : ℝ))) ^ 2 ≤ η / 12 := by
      have heq : ε0 * (2000 * (N : ℝ) ^ 2) * (1 / (1980 * (N : ℝ))) ^ 2 = ε0 * (2000 / 3920400 : ℝ) := by
        have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
        field_simp
        ring
      rw [heq]
      have h3 : ε0 * (2000 / 3920400 : ℝ) ≤ ε0 := by
        have := mul_le_mul_of_nonneg_left (show (2000 / 3920400 : ℝ) ≤ 1 by norm_num) hε0.le
        simpa using this
      have h4 : ε0 = η / 12 := hε0def
      linarith [h3, h4]
    have hcorr : ((1 / (1980 * (N : ℝ))) ^ 2 - (1 / (1980 * (N : ℝ)) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) +
            100 / Real.log Y)) ^ 2) * (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i,
          (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) / (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) /
            (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) * (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) ≤ η / 6 := by
      have hEpos : 0 < (1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y := by
        have h1 : (0 : ℝ) < (1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) := by positivity
        have h2 : (0 : ℝ) < 100 / Real.log Y := by positivity
        linarith
      have hdiff : (1 / (1980 * (N : ℝ))) ^ 2 - (1 / (1980 * (N : ℝ)) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) +
            100 / Real.log Y)) ^ 2 = ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y) *
            (2 * (1 / (1980 * (N : ℝ))) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) := by ring
      rw [hdiff]
      have hfac : ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y) * (2 * (1 / (1980 * (N : ℝ))) -
              ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) ≤ 2 * (1 / (1980 * (N : ℝ))) *
            ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y) := by
        have hsq : 0 ≤ ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y) ^ 2 := sq_nonneg _
        nlinarith [hsq]
      have h1 : ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y) * (2 * (1 / (1980 * (N : ℝ))) -
              ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) * (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i,
          (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) / (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) /
            (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) * (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) ≤
          2 * (1 / (1980 * (N : ℝ))) * ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y) * (∑ i ∈ Finset.Ico (451 * N) (480 * N),
        ∑ j ∈ Finset.Ico (902 * N - i) i, (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) /
              (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) / (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) *
              (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) := mul_le_mul_of_nonneg_right hfac hSc_nn
      have h2 : 2 * (1 / (1980 * (N : ℝ))) * ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y) * (∑ i ∈ Finset.Ico (451 * N) (480 * N),
        ∑ j ∈ Finset.Ico (902 * N - i) i, (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) /
              (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) / (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) *
              (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) ≤ 2 * (1 / (1980 * (N : ℝ))) *
            ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y) * (1000 * (29000 * (N : ℝ) ^ 2)) := by
        apply mul_le_mul_of_nonneg_left hSc_le
        positivity
      have h3 : 2 * (1 / (1980 * (N : ℝ))) * ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y) *
            (1000 * (29000 * (N : ℝ) ^ 2)) ≤ η / 6 := by
        have hsplit : 2 * (1 / (1980 * (N : ℝ))) * ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y) *
            (1000 * (29000 * (N : ℝ) ^ 2)) = 2 * (1 / (1980 * (N : ℝ))) * ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ)) *
              (1000 * (29000 * (N : ℝ) ^ 2)) + 2 * (1 / (1980 * (N : ℝ))) * (100 / Real.log Y) * (1000 * (29000 * (N : ℝ) ^ 2)) := by ring
        rw [hsplit]
        have hA : 2 * (1 / (1980 * (N : ℝ))) * ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ)) * (1000 * (29000 * (N : ℝ) ^ 2)) ≤ η / 12 := by
          have heq : 2 * (1 / (1980 * (N : ℝ))) * ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ)) * (1000 * (29000 * (N : ℝ) ^ 2)) =
              (58000000 / (1980 ^ 3 * (211 / 990))) * (1 / (N : ℝ)) := by
            have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
            field_simp
            ring
          rw [heq]
          have hc : (58000000 / (1980 ^ 3 * (211 / 990)) : ℝ) ≤ 1 / 20 := by norm_num
          have hm := mul_le_mul hc hNinv (by positivity) (by norm_num)
          have e2 : (1 / 20 : ℝ) * (η / 100) ≤ η / 12 := by
            have : (1 / 20 : ℝ) * (η / 100) = η / 2000 := by ring
            rw [this]
            exact div_le_div_of_nonneg_left hη.le (by norm_num) (by norm_num)
          linarith [hm, e2]
        have hB : 2 * (1 / (1980 * (N : ℝ))) * (100 / Real.log Y) * (1000 * (29000 * (N : ℝ) ^ 2)) ≤ η / 12 := by
          have heq : 2 * (1 / (1980 * (N : ℝ))) * (100 / Real.log Y) * (1000 * (29000 * (N : ℝ) ^ 2)) = (5800000000 / 1980) * ((N : ℝ) / Real.log Y) := by
            field_simp
            ring
          rw [heq]
          have hc : (5800000000 / 1980 : ℝ) ≤ 3000000 := by norm_num
          have h1 : (5800000000 / 1980 : ℝ) * ((N : ℝ) / Real.log Y) ≤ 3000000 * ((N : ℝ) / Real.log Y) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
          have h2 : 3000000 * ((N : ℝ) / Real.log Y) ≤ 3000000 * (η / 1000000000) := mul_le_mul_of_nonneg_left hN_over_log (by norm_num)
          have h3 : 3000000 * (η / 1000000000) ≤ η / 12 := by
            have : 3000000 * (η / 1000000000) = (3000000 / 1000000000 : ℝ) * η := by ring
            rw [this]
            have hc2 : (3000000 / 1000000000 : ℝ) ≤ 1 / 12 := by norm_num
            nlinarith [hη, hc2]
          linarith [h1, h2, h3]
        linarith [hA, hB]
      linarith [h1, h2, h3]
    have hsplit : (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i,
          (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) / (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) /
            (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) * (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) * (1 / (1980 * (N : ℝ))) ^ 2 =
        (1 / (1980 * (N : ℝ)) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) ^ 2 * (∑ i ∈ Finset.Ico (451 * N) (480 * N), ∑ j ∈ Finset.Ico (902 * N - i) i,
          (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) / (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) /
            (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) * (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) +
        ((1 / (1980 * (N : ℝ))) ^ 2 - (1 / (1980 * (N : ℝ)) - ((1 / (1980 * (N : ℝ))) ^ 2 / (211 / 990 : ℝ) + 100 / Real.log Y)) ^ 2) * (∑ i ∈ Finset.Ico (451 * N) (480 * N),
        ∑ j ∈ Finset.Ico (902 * N - i) i, (1 + Real.log ((1 - ((i : ℝ) + 1) / (1980 * (N : ℝ))) /
              (((j : ℝ) + 1) / (1980 * (N : ℝ))) - 2)) / (((i : ℝ) + 1) / (1980 * (N : ℝ)) * (((j : ℝ) + 1) / (1980 * (N : ℝ))) *
              (1 - ((i : ℝ) + 1) / (1980 * (N : ℝ)) - ((j : ℝ) + 1) / (1980 * (N : ℝ))))) := by ring
    linarith [hriem', hsplit, hcell, hcorr, herr1a, herr1b]
theorem model4_asymptotic :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      (integral4 - η) * (Y / Real.log Y) ≤ model4 Y := by
  intro η hη
  obtain ⟨K, hK, Y1, hW⟩ := pair_weight_upper_v4t8z
  obtain ⟨Y2, hM⟩ := kernel_sum_lower_v4t8z (η / 2) (by positivity)
  have hη' : 0 < η / (2 * (K + 1)) := by positivity
  obtain ⟨Y3, hR⟩ := rough_count_lower_v4t8z (η / (2 * (K + 1))) hη'
  refine ⟨max 1 (max Y1 (max Y2 Y3)), ?_⟩
  intro Y hY
  have hY0 : 1 ≤ Y := (le_max_left _ _).trans hY
  have hY1 : Y1 ≤ Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY)
  have hY2 : Y2 ≤ Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hY))
  have hY3 : Y3 ≤ Y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hY))
  set e := η / (2 * (K + 1)) with he
  have hpair :
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          (BuchstabInitial316.buchstabInitial (Real.log (Y / ((p : ℝ) * q)) / Real.log q) - e) *
            (Y / ((p : ℝ) * q * Real.log q)) ≤ model4 Y := by
    unfold model4
    apply sum_le_sum
    intro p hp
    obtain ⟨_, hpP, hp1, hp2⟩ := mem_filter.mp hp
    apply sum_le_sum
    intro q hq
    obtain ⟨_, hqP, hq1, hq2⟩ := mem_filter.mp hq
    exact hR Y hY3 p q hpP hqP hp1 hp2 hq1 hq2
  have hexp :
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          (BuchstabInitial316.buchstabInitial (Real.log (Y / ((p : ℝ) * q)) / Real.log q) - e) *
            (Y / ((p : ℝ) * q * Real.log q)) =
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          BuchstabInitial316.buchstabInitial (Real.log (Y / ((p : ℝ) * q)) / Real.log q) *
            (Y / ((p : ℝ) * q * Real.log q)) -
      e * ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          Y / ((p : ℝ) * q * Real.log q) := by
    simp only [sub_mul, sum_sub_distrib, mul_sum]
  have hWY := hW Y hY1
  have hMY := hM Y hY2
  have hs : 0 ≤ Y / Real.log Y := div_nonneg (by linarith) (Real.log_nonneg hY0)
  have heK : e * K ≤ η / 2 := by
    rw [he, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hfin := mul_le_mul_of_nonneg_left hWY hη'.le
  have hfin2 := mul_le_mul_of_nonneg_right heK hs
  rw [hexp] at hpair
  nlinarith
/-- LEAF. Pages 277 to 279, displays 53 to 56 and the exception convention
before display 48 on page 263. This is the prime to integer model transfer.
The written proof uses Lemmas 13, 17, 18 and 19 and the Iwaniec sieve.
The discrepancy exceptional set is bounded before any numerical coefficient is used. -/
theorem region4_transfer_exception :
    ∀ η : ℝ, 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n =>
        η * scale N (localization N ε) n <
        |pieceSum 3 4 true N (localization N ε) n -
          singular n / Real.log N * model4 (localization N ε)|)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by sorry

/-- Page 279 numerical support: the coefficient has a half micro unit reserve. -/
theorem integral4_reserve : (0.0096365 : ℝ) ≤ integral4 := region4_numeric_margin

/-- LEAF. Page 279: localization eventually exceeds every fixed model threshold. -/
theorem localization_eventually (ε T : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → T ≤ localization N ε  := by
  have h := tendsto_rpow_atTop (by linarith : (0 : ℝ) < 7 / 12 + ε)
  exact Filter.eventually_atTop.mp (h.eventually (Filter.eventually_ge_atTop T))


/-- Page 279: the exact sealed region4_lower statement follows from
its model asymptotic, its prime transfer and the proved numerical reserve.
CONDITIONAL ON the two OPEN analytic leaves above. -/
theorem region4_lower_from_parts :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε B : ℝ, 0 < ε → ε < ε₀ → 0 < B →
    ∃ C N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      (((window N ε).filter (fun n => pieceSum 3 4 true N (localization N ε) n <
        0.009636 * scale N (localization N ε) n)).card : ℝ) ≤
      C * windowLength N ε / Real.log N ^ B := by
  obtain ⟨e, he, htransfer⟩ := region4_transfer_exception 0.00000025 (by norm_num)
  refine ⟨e, he, ?_⟩
  intro ε B hε heε hB
  obtain ⟨C, N1, hC⟩ := htransfer ε B hε heε hB
  obtain ⟨Y0, hY0⟩ := model4_asymptotic 0.00000025 (by norm_num)
  obtain ⟨N2, hN2⟩ := localization_eventually ε Y0 hε
  refine ⟨C, max 2 (max N1 N2), ?_⟩
  intro N hN
  have hN1 : N1 ≤ N := (le_max_left N1 N2).trans ((le_max_right _ _).trans hN)
  have hN2' : N2 ≤ N := (le_max_right N1 N2).trans ((le_max_right _ _).trans hN)
  have hNpos : 1 < N := by have := (le_max_left 2 (max N1 N2)).trans hN; linarith
  have hY : 1 ≤ localization N ε := Real.one_le_rpow hNpos.le (by linarith : (0 : ℝ) ≤ 7 / 12 + ε)
  have hsub : (window N ε).filter (fun n => pieceSum 3 4 true N (localization N ε) n <
      0.009636 * scale N (localization N ε) n) ⊆
      (window N ε).filter (fun n => 0.00000025 * scale N (localization N ε) n <
        |pieceSum 3 4 true N (localization N ε) n -
          singular n / Real.log N * model4 (localization N ε)|) := by
    intro n hn
    obtain ⟨hnw, hn⟩ := mem_filter.mp hn
    refine mem_filter.mpr ⟨hnw, ?_⟩
    by_contra h
    push Not at h
    have hl := (abs_le.mp h).1
    have hm := mul_le_mul_of_nonneg_left (hY0 _ (hN2 _ hN2'))
      (div_nonneg (singular_nonneg n) (Real.log_nonneg hNpos.le))
    have heq : singular n / Real.log N * ((integral4 - 0.00000025) *
        (localization N ε / Real.log (localization N ε))) =
        (integral4 - 0.00000025) * scale N (localization N ε) n := by
      unfold scale
      ring
    rw [heq] at hm
    have hs := scale_nonneg n hNpos.le hY
    have hi := mul_le_mul_of_nonneg_right integral4_reserve hs
    nlinarith
  exact (show (((window N ε).filter (fun n => pieceSum 3 4 true N (localization N ε) n <
      0.009636 * scale N (localization N ε) n)).card : ℝ) ≤ _ by exact_mod_cast card_le_card hsub).trans (hC N hN1)

#print axioms integral4_reserve
#print axioms localization_eventually
#print axioms model4_asymptotic
#print axioms region4_transfer_exception
#print axioms region4_lower_from_parts
end
end LeanLab.Languasco2004.Decomp568a
