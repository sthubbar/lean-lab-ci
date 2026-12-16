/-
Jia 1996 pages 262 and 279, Lemma 21 and the Omega4 model after displays 53 to 56:
split of `Decomp568a.model4_asymptotic` into the uniform rough count, the weight bound
and the prime double sum against the Buchstab integral.
Source https://doi.org/10.4064/aa-77-3-207-287.
AI wrote the Lean code. Goldbach is open.
pair_weight_upper is PROVED from the explicit Mertens block bound of Decomp1528b.
The LEAF inputs rough_count_lower and kernel_sum_lower remain OPEN; the assembly below is
proved from the three leaves.
-/
import LeanLab.Languasco2004.Decomp568a
import LeanLab.AlmostPrimes.Decomp1528b
import LeanLab.Languasco2004.ModelCount583

namespace LeanLab.Languasco2004.Feed568aModel4
open Finset Real Decomp568a BuchstabInitial316
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The initial Buchstab segment agrees with the source solution used by the density input. -/
private lemma sourceBuchstab_eq_buchstabInitial_568 {u : ℝ} (h1 : 1 ≤ u) (h3 : u ≤ 3) :
    LeanLab.Languasco2004.ModelCount583.sourceBuchstab u = buchstabInitial u := by
  by_cases h2 : u ≤ 2
  · have hu : ¬ u < 1 := by linarith
    rw [LeanLab.Languasco2004.ModelCount583.sourceBuchstab, if_neg hu,
      LeanLab.Languasco2004.Buchstab578.buchstab_initial u h1 h2,
      BuchstabInitial316.buchstabInitial_eq_inv h2]
  · have h2' : 2 ≤ u := le_of_not_ge h2
    have hu : ¬ u < 1 := by linarith
    rw [LeanLab.Languasco2004.ModelCount583.sourceBuchstab, if_neg hu,
      LeanLab.Languasco2004.Buchstab578.buchstab_two_three u h2' h3,
      BuchstabInitial316.buchstabInitial_eq_log h2']

/-- Multiplication by a rough positive divisor identifies sifted multiples with rough cofactors. -/
private lemma sifted_multiples_card_fsm4 (L U d : ℕ) (z : ℝ) (hd : 0 < d)
    (hrough : ∀ r : ℕ, r.Prime → (r : ℝ) < z → ¬ r ∣ d) :
    ((Ioc L U).filter (fun a => d ∣ a ∧
      ∀ r : ℕ, r.Prime → (r : ℝ) < z → ¬ r ∣ a)).card =
    ((Ioc (L / d) (U / d)).filter (fun m =>
      ∀ r : ℕ, r.Prime → (r : ℝ) < z → ¬ r ∣ m)).card := by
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

/-- The Omega4 integer model is exactly the rough cofactor count. -/
private lemma modelSifted_eq_cofactor_fsm4 (Y : ℝ) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) :
    modelSifted Y (p * q) q =
      ((Ioc ⌊Y / ((p * q : ℕ) : ℝ)⌋₊ ⌊2 * (Y / ((p * q : ℕ) : ℝ))⌋₊).filter
        (fun m => ∀ r : ℕ, r.Prime → (r : ℝ) < q → ¬ r ∣ m)).card := by
  have hrough : ∀ r : ℕ, r.Prime → (r : ℝ) < q → ¬ r ∣ p * q := by
    intro r hr hrq hrd
    have hrq' : r < q := by exact_mod_cast hrq
    rcases hr.dvd_mul.mp hrd with hrp | hrq
    · have he : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp hrp
      omega
    · have he : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      omega
  have hc := sifted_multiples_card_fsm4 ⌊Y⌋₊ ⌊2 * Y⌋₊ (p * q) q
    (Nat.mul_pos hp.pos hq.pos) hrough
  change modelSifted Y (p * q) q = _ at hc
  simpa only [← mul_div_assoc, Nat.floor_div_natCast] using hc

/-- The integer model equals the sum of the rough indicator over its cofactor interval. -/
private lemma modelSifted_eq_roughSum_fsm4 (Y : ℝ) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≤ p) :
    (modelSifted Y (p * q) q : ℝ) =
      ∑ m ∈ Ioc ⌊Y / ((p : ℝ) * q)⌋₊ ⌊2 * (Y / ((p : ℝ) * q))⌋₊,
        LeanLab.BHP1997.Task308.roughIndicator m q := by
  have hco := modelSifted_eq_cofactor_fsm4 Y p q hp hq hqp
  have hcast : ((p * q : ℕ) : ℝ) = (p : ℝ) * q := by push_cast; ring
  set s : Finset ℕ := Ioc ⌊Y / ((p : ℝ) * q)⌋₊
    ⌊2 * (Y / ((p : ℝ) * q))⌋₊ with hsdef
  have hco' : modelSifted Y (p * q) q =
      (s.filter (fun m => ∀ r : ℕ, r.Prime → (r : ℝ) < q → ¬ r ∣ m)).card := by
    simpa [hsdef, hcast] using hco
  rw [hco', LeanLab.Languasco2004.ModelCount583.rough_indicator_sum_eq_sieved_card s q]
  have hset : s.filter (fun m => ∀ r : ℕ, r.Prime → (r : ℝ) < q → ¬ r ∣ m) =
      LeanLab.Languasco2004.Sieve565.sieved s 1 q := by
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
/-- LEAF: Jia page 262, Lemma 21, the Buchstab asymptotic for rough integers,
applied uniformly to the Omega4 pairs of page 279. HARD.
For q < p primes of the Omega4 domain, the multiples a of p q in the interval Y to 2Y
free of primes below q are m p q with m in the interval Y / p q to 2 Y / p q free of
primes below q; the exponent log of Y / p q over log q lies in 17/8 to 3, where the
explicit initial Buchstab formula holds, so the count is at least the main term
minus η times Y / p q log q for all large Y, uniformly in the pair. -/
theorem rough_count_lower :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y → ∀ p q : ℕ, p.Prime → q.Prime →
      Y ^ (41 / 180 : ℝ) < (p : ℝ) → (p : ℝ) ≤ Y ^ (8 / 33 : ℝ) →
      (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) → (q : ℝ) < p →
      (buchstabInitial (Real.log (Y / ((p : ℝ) * q)) / Real.log q) - η) *
          (Y / ((p : ℝ) * q * Real.log q)) ≤ (modelSifted Y (p * q) q : ℝ) := by
  intro η hη
  obtain ⟨C, hCpos, hD⟩ :=
    LeanLab.Languasco2004.ModelCount583.rough_density_actual (1 / 3) 2
      (by norm_num) (by norm_num)
  set T : ℝ := 10000 * (C + 1) * (1 / η + 1) with hTdef
  have hC1 : (0 : ℝ) ≤ C + 1 := by linarith
  have hinvη : 0 < 1 / η := one_div_pos.mpr hη
  have hprod : (1 : ℝ) ≤ (C + 1) * (1 / η + 1) := by
    have h3 : 0 ≤ (C + 1) * (1 / η) := mul_nonneg hC1 hinvη.le
    nlinarith
  have hT10000 : (10000 : ℝ) ≤ T := by
    calc (10000 : ℝ) = 10000 * 1 := by ring
      _ ≤ 10000 * ((C + 1) * (1 / η + 1)) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ = T := by rw [hTdef]; ring
  have hTpos : 0 < T := by linarith
  refine ⟨Real.exp T, ?_⟩
  intro Y hY p q hp hq hp1 hp2 hq1 hq2
  have hYpos : 0 < Y := lt_of_lt_of_le (Real.exp_pos T) hY
  have hY1 : (1 : ℝ) ≤ Y :=
    le_trans (Real.one_le_exp hTpos.le) hY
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
    have hlogq_gt : Real.log ((p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ)) < Real.log (q : ℝ) :=
      Real.log_lt_log (mul_pos (inv_pos.mpr hpR) (Real.rpow_pos_of_pos hYpos _)) hq1
    rw [Real.log_mul (inv_ne_zero hpR.ne') (Real.rpow_pos_of_pos hYpos _).ne',
      Real.log_inv, Real.log_rpow hYpos] at hlogq_gt
    rw [hlogY] at hlogq_gt
    linarith
  have hq_log_low : (211 / 990 : ℝ) * L ≤ Real.log (q : ℝ) := by
    linarith [hpq_log_gt, hlogp_high]
  have hq_log_high : Real.log (q : ℝ) ≤ (8 / 33 : ℝ) * L := by
    have h := Real.log_le_log hqR (le_of_lt hq2)
    linarith [h, hlogp_high]
  have hlogq_pos : 0 < Real.log (q : ℝ) := by
    linarith only [hq_log_low, hL10000]
  have hq_log2_le : Real.log 2 / Real.log (q : ℝ) ≤ 1 / 10 := by
    have hlog2le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith only [this]
    have hq100 : (100 : ℝ) ≤ Real.log (q : ℝ) := by
      linarith only [hq_log_low, hL10000]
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
    have h1 : (50 : ℝ) ≤ Real.log X := by
      linarith only [hlogX_ge, hL10000]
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
  have hlogXa_eq : Real.log Xa = Real.log 4 + Real.log X := by
    rw [hXadef, Real.log_mul (by norm_num) hXpos.ne']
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
          _ ≤ 10000 * (C + 1) * (1 / η + 1) :=
            mul_le_mul_of_nonneg_left hplus (by positivity)
          _ = T := by rw [hTdef]
      exact le_trans hT_C hL
    have hlogX_geC : C ≤ Real.log X := by
      linarith only [hlogX_ge, hL_C, hCpos]
    calc C ≤ C + 1 := by linarith
      _ ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
      _ ≤ X := by
        have h := Real.exp_le_exp.mpr hlogX_geC
        rwa [Real.exp_log hXpos] at h
      _ ≤ Xa := hXa_ge_X
  have hq_ge_cube : Xa ^ (1 / 3 : ℝ) ≤ (q : ℝ) := by
    by_contra hnot
    have hlt : (q : ℝ) < Xa ^ (1 / 3 : ℝ) := lt_of_not_ge hnot
    have hlog_lt : Real.log (q : ℝ) < Real.log (Xa ^ (1 / 3 : ℝ)) :=
      Real.log_lt_log hqR hlt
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
          _ ≤ (47 / 1485 : ℝ) * L :=
            mul_le_mul_of_nonneg_left hL10000 (by norm_num)
      have he : (211 / 990 : ℝ) * L -
          (1 / 3 : ℝ) * (3 + (49 / 90 : ℝ) * L) = (47 / 1485 : ℝ) * L - 1 := by
        ring
      linarith only [h1, he]
    linarith only [hlog_lt, hlogXa_le, hcontr, hq_log_low]
  set a : ℕ := ⌊X⌋₊ with hadef
  set b : ℕ := ⌊2 * X⌋₊ with hbdef
  have ha1 : 1 ≤ a := by
    rw [hadef]
    exact Nat.le_floor (by simpa using hXbig.le)
  have hb_le_Xa : (b : ℝ) ≤ Xa := by
    rw [hbdef, hXadef]
    have hb_le : ((⌊2 * X⌋₊ : ℕ) : ℝ) ≤ 2 * X :=
      Nat.floor_le (by positivity : (0 : ℝ) ≤ 2 * X)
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
  -- the n in the interval lie between X and 2 X
  have hmem_bounds : ∀ n ∈ s, X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
    intro n hn
    rw [hsdef] at hn
    obtain ⟨hna, hnb⟩ := mem_Ioc.mp hn
    have h1 : X < (a : ℝ) + 1 := by
      rw [hadef]
      simpa using Nat.lt_floor_add_one X
    have h2 : ((a : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast (by omega : a + 1 ≤ n)
    have h3 : ((n : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hnb
    exact ⟨by linarith only [h1, h2], by linarith only [h3, hb_le_2X]⟩
  have hlogdiff : ∀ n ∈ s, |Real.log (n : ℝ) - Real.log X| ≤ Real.log 2 := by
    intro n hn
    obtain ⟨hXn, hn2X⟩ := hmem_bounds n hn
    have hnpos : 0 < (n : ℝ) := by linarith only [hXn, hXpos]
    have h1 : Real.log X ≤ Real.log (n : ℝ) :=
      Real.log_le_log hXpos hXn.le
    have h2 : Real.log (n : ℝ) ≤ Real.log (2 * X) :=
      Real.log_le_log hnpos hn2X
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
          _ ≤ ((24 / 5) * (211 / 990)) * L :=
            mul_le_mul_of_nonneg_right hcoef hLpos.le
      linarith only [h1, h2, h3]
    have hlp_div : (9 / 10 : ℝ) ≤ Real.log (p : ℝ) / Real.log (q : ℝ) := by
      rw [le_div_iff₀ hlogq_pos]
      have h1 := mul_le_mul_of_nonneg_left hq_log_high (by norm_num : (0 : ℝ) ≤ 9 / 10)
      have h2 : (9 / 10 : ℝ) * ((8 / 33 : ℝ) * L) = (12 / 55 : ℝ) * L := by ring
      have h3 : (12 / 55 : ℝ) * L ≤ (41 / 180 : ℝ) * L := by
        apply mul_le_mul_of_nonneg_right (by norm_num) hLpos.le
      linarith only [h1, h2, h3, hlogp_low]
    have hu_eq : u = L / Real.log (q : ℝ) - 1 - Real.log (p : ℝ) / Real.log (q : ℝ) := by
      rw [hudef, hlogX_eq]
      field_simp [hlogq_pos.ne']
      ring
    linarith only [hu_eq, hL_div, hlp_div]
  have hu1 : 1 ≤ u := by linarith only [hu_ge]
  have hu3 : u ≤ 3 := by linarith only [hu_le]
  have hv_bounds : ∀ n ∈ s, 1 ≤ Real.log (n : ℝ) / Real.log (q : ℝ) ∧
      Real.log (n : ℝ) / Real.log (q : ℝ) ≤ 3 := by
    intro n hn
    have hlogdiffn := hlogdiff n hn
    constructor
    · have h1 : Real.log X / Real.log (q : ℝ) ≤ Real.log (n : ℝ) / Real.log (q : ℝ) :=
        div_le_div_of_nonneg_right (Real.log_le_log hXpos (hmem_bounds n hn).1.le) hlogq_pos.le
      have h2 : 1 ≤ u := hu1
      rw [hudef] at h2
      linarith only [h1, h2]
    · have hle2 : Real.log (n : ℝ) - Real.log X ≤ Real.log 2 := (abs_le.mp hlogdiffn).2
      have hdiv : (Real.log (n : ℝ) - Real.log X) / Real.log (q : ℝ) ≤
          Real.log 2 / Real.log (q : ℝ) :=
        div_le_div_of_nonneg_right hle2 hlogq_pos.le
      have hv_eq : Real.log (n : ℝ) / Real.log (q : ℝ) =
          u + (Real.log (n : ℝ) - Real.log X) / Real.log (q : ℝ) := by
        rw [hudef]
        field_simp [hlogq_pos.ne']
        ring
      have hu3' := hu_le
      have hq2le := hq_log2_le
      linarith only [hv_eq, hdiv, hu3', hq2le]
  have hdiff_buch : ∀ n ∈ s,
      |buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) - buchstabInitial u| ≤
        Real.log 2 / Real.log (q : ℝ) := by
    intro n hn
    have hvb := hv_bounds n hn
    have h1 := sourceBuchstab_eq_buchstabInitial_568 hvb.1 hvb.2
    have h2 := sourceBuchstab_eq_buchstabInitial_568 hu1 hu3
    have hlip := LeanLab.BHP1997.LowerShortC165.buchstab_lipschitz_abs
      LeanLab.Languasco2004.ModelCount583.sourceBuchstab_isBuchstab
      LeanLab.Languasco2004.ModelCount583.sourceBuchstab_zeroBelowOne hvb.1 hu1
    rw [h1, h2] at hlip
    have hdiff := hlogdiff n hn
    have hvu : |Real.log (n : ℝ) / Real.log (q : ℝ) - u| ≤
        Real.log 2 / Real.log (q : ℝ) := by
      rw [hudef, ← sub_div, abs_div, abs_of_pos hlogq_pos]
      exact div_le_div_of_nonneg_right hdiff hlogq_pos.le
    exact hlip.trans hvu
  -- the sum of rough indicators over s
  set R : ℝ := ∑ n ∈ s, LeanLab.BHP1997.Task308.roughIndicator n q with hRdef
  set S : ℝ := ∑ n ∈ s,
    LeanLab.Languasco2004.ModelCount583.sourceBuchstab
      (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ) with hSdef
  have hS_rewrite : S = ∑ n ∈ s,
      buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ) := by
    rw [hSdef]
    refine Finset.sum_congr rfl ?_
    intro n hn
    have hvb := hv_bounds n hn
    rw [sourceBuchstab_eq_buchstabInitial_568 hvb.1 hvb.2]
  have hS_bound : |S - (s.card : ℝ) * buchstabInitial u / Real.log (q : ℝ)| ≤
      (s.card : ℝ) * (Real.log 2 / (Real.log (q : ℝ)) ^ 2) := by
    have hEq : S - (s.card : ℝ) * buchstabInitial u / Real.log (q : ℝ) =
        ∑ n ∈ s, (buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) -
          buchstabInitial u) / Real.log (q : ℝ) := by
      rw [hS_rewrite]
      conv_lhs => rw [← Finset.sum_div]
      have hR : (∑ n ∈ s, (buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) -
            buchstabInitial u) / Real.log (q : ℝ)) =
          (∑ n ∈ s, buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ))) /
              Real.log (q : ℝ) -
            (s.card : ℝ) * buchstabInitial u / Real.log (q : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_sub_distrib]
        have hconst : ∑ n ∈ s, buchstabInitial u =
            (s.card : ℝ) * buchstabInitial u := by
          simp [Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        field_simp [hlogq_pos.ne']
      rw [hR]
    rw [hEq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ s, |(buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) -
            buchstabInitial u) / Real.log (q : ℝ)|
        ≤ ∑ _n ∈ s, (Real.log 2 / (Real.log (q : ℝ)) ^ 2) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [abs_div, abs_of_pos hlogq_pos]
          have hd := hdiff_buch n hn
          have hstep : |buchstabInitial (Real.log (n : ℝ) / Real.log (q : ℝ)) -
              buchstabInitial u| / Real.log (q : ℝ) ≤
              (Real.log 2 / Real.log (q : ℝ)) / Real.log (q : ℝ) :=
            div_le_div_of_nonneg_right hd hlogq_pos.le
          refine hstep.trans ?_
          have he : (Real.log 2 / Real.log (q : ℝ)) / Real.log (q : ℝ) =
              Real.log 2 / (Real.log (q : ℝ)) ^ 2 := by
            field_simp [hlogq_pos.ne']
          exact le_of_eq he
      _ = (s.card : ℝ) * (Real.log 2 / (Real.log (q : ℝ)) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hw0_bounds := BuchstabInitial316.buchstabInitial_bounds hu1 hu3
  set w0 : ℝ := buchstabInitial u with hw0def
  have hw0_low : (1 / 2 : ℝ) ≤ w0 := by rw [hw0def]; exact hw0_bounds.1
  have hw0_le : w0 ≤ 1 := by rw [hw0def]; exact hw0_bounds.2
  have hcardw : X * w0 - 2 ≤ (s.card : ℝ) * w0 := by
    have hwnn : 0 ≤ w0 := by linarith only [hw0_low]
    have h1 : (X - 2) * w0 ≤ (s.card : ℝ) * w0 :=
      mul_le_mul_of_nonneg_right hcard_ge hwnn
    have h2 : 2 * w0 ≤ 2 := by linarith only [hw0_le]
    linarith only [h1, h2]
  have hcardw_div : X * w0 / Real.log (q : ℝ) - 2 / Real.log (q : ℝ) ≤
      (s.card : ℝ) * w0 / Real.log (q : ℝ) := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hcardw hlogq_pos.le
  have hS_lower : X * w0 / Real.log (q : ℝ) -
      (2 / Real.log (q : ℝ) + 2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2) ≤ S := by
    obtain ⟨hSabs1, _⟩ := abs_le.mp hS_bound
    have hE : (s.card : ℝ) * (Real.log 2 / (Real.log (q : ℝ)) ^ 2) ≤
        2 * X * (Real.log 2 / (Real.log (q : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right hcard_le (by positivity)
    have heq : 2 * X * (Real.log 2 / (Real.log (q : ℝ)) ^ 2) =
        2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 := by ring
    rw [hw0def] at hcardw_div
    linarith only [hSabs1, hcardw_div, hE, heq]
  have hD' : |R - S| ≤ C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ)) := by
    have h := hDapp
    rw [show (∑ n ∈ s, (LeanLab.BHP1997.Task308.roughIndicator n q -
        LeanLab.Languasco2004.ModelCount583.sourceBuchstab
          (Real.log (n : ℝ) / Real.log (q : ℝ)) / Real.log (q : ℝ))) = R - S from by
      rw [hRdef, hSdef, Finset.sum_sub_distrib]] at h
    exact h
  obtain ⟨hD1, _⟩ := abs_le.mp hD'
  have hR_lower : X * w0 / Real.log (q : ℝ) -
      (2 / Real.log (q : ℝ) + 2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 +
        C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ))) ≤ R := by
    linarith only [hS_lower, hD1]
  -- absorption of the three error terms
  have hηT : 10000 * (C + 1) ≤ η * T := by
    have hηT_eq : η * T = 10000 * (C + 1) * (1 + η) := by
      rw [hTdef]
      field_simp [hη.ne']
    rw [hηT_eq]
    have h1 : (1 : ℝ) ≤ 1 + η := by linarith only [hη]
    calc 10000 * (C + 1) = 10000 * (C + 1) * 1 := by ring
      _ ≤ 10000 * (C + 1) * (1 + η) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  have hηL : 10000 ≤ η * L := by
    have h1 : 10000 * (C + 1) ≤ η * L :=
      le_trans hηT (mul_le_mul_of_nonneg_left hL hη.le)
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
      _ = (η / 3) * (X / Real.log (q : ℝ)) * Real.log (q : ℝ) := by
        field_simp [hlogq_pos.ne']
  have hpiece2 : 2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 ≤
      (η / 3) * (X / Real.log (q : ℝ)) := by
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
    have e1 : (6 * Real.log 2) * (X / (3 * (Real.log (q : ℝ)) ^ 2)) =
        2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 := by
      field_simp [hlogq_pos.ne']
      ring
    have e2 : (η * Real.log (q : ℝ)) * (X / (3 * (Real.log (q : ℝ)) ^ 2)) =
        (η / 3) * (X / Real.log (q : ℝ)) := by
      field_simp [hlogq_pos.ne']
    rwa [e1, e2] at h
  have hpiece3 : C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ)) ≤
      (η / 3) * (X / Real.log (q : ℝ)) := by
    have hpow : (Real.log Xa) ^ (-(2 : ℝ)) = 1 / (Real.log Xa) ^ 2 := by
      rw [Real.rpow_neg hlogXa_pos.le, Real.rpow_two, one_div]
    have hb_le : (b : ℝ) ≤ 2 * X := hb_le_2X
    have hErr_le : C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ)) ≤
        2 * C * X / (Real.log Xa) ^ 2 := by
      rw [hpow]
      have h1 : C * (b : ℝ) * (1 / (Real.log Xa) ^ 2) ≤
          C * (2 * X) * (1 / (Real.log Xa) ^ 2) := by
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
    have hηsq : η * ((17 / 33 : ℝ) * L) ^ 2 ≤ η * (Real.log Xa) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hη.le
    have hηLsq : 10000 * (C + 1) * L ≤ η * L * L := by
      have hTL : 10000 * (C + 1) ≤ η * L := le_trans hηT (mul_le_mul_of_nonneg_left hL hη.le)
      have h := mul_le_mul_of_nonneg_right hTL hLpos.le
      linarith only [h]
    have htarget : 6 * C * Real.log (q : ℝ) ≤ η * (Real.log Xa) ^ 2 := by
      have hmulC : 10000 * (C + 1) * L ≤ η * L * L := hηLsq
      have hcoef : (48 / 33 : ℝ) * C * L ≤
          η * ((17 / 33 : ℝ) * L) ^ 2 := by
        have hCL : (48 / 33 : ℝ) * C * L ≤
            (10000 * (C + 1) * L) * ((17 / 33 : ℝ) ^ 2) := by
          have h1 : (48 / 33 : ℝ) ≤ 10000 * (17 / 33 : ℝ) ^ 2 := by norm_num
          have h2 : 0 ≤ C * L := mul_nonneg hCpos.le hLpos.le
          have h3 : 0 ≤ L := hLpos.le
          have h4 : C * L ≤ (C + 1) * L := by
            exact mul_le_mul_of_nonneg_right (by linarith only [hCpos]) h3
          calc (48 / 33 : ℝ) * C * L = (48 / 33) * (C * L) := by ring
            _ ≤ (10000 * (17 / 33 : ℝ) ^ 2) * (C * L) :=
              mul_le_mul_of_nonneg_right h1 h2
            _ ≤ (10000 * (17 / 33 : ℝ) ^ 2) * ((C + 1) * L) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = (10000 * (C + 1) * L) * ((17 / 33 : ℝ) ^ 2) := by ring
        have hmul := mul_le_mul_of_nonneg_left hmulC (by norm_num : (0 : ℝ) ≤ (17 / 33 : ℝ) ^ 2)
        linarith only [hCL, hmul]
      have hqle := hq_log_high
      have h1 := mul_le_mul_of_nonneg_left hqle (by positivity : (0 : ℝ) ≤ 6 * C)
      have h2 : (6 * C) * ((8 / 33 : ℝ) * L) = (48 / 33 : ℝ) * C * L := by ring
      linarith only [h1, h2, hcoef, hηsq]
    have hfac : 0 ≤ X / (3 * (Real.log Xa) ^ 2 * Real.log (q : ℝ)) := by positivity
    have h := mul_le_mul_of_nonneg_right htarget hfac
    have e1 : (6 * C * Real.log (q : ℝ)) *
        (X / (3 * (Real.log Xa) ^ 2 * Real.log (q : ℝ))) =
        2 * C * X / (Real.log Xa) ^ 2 := by
      field_simp [hlogq_pos.ne', hlogXa_pos.ne']
      ring
    have e2 : (η * (Real.log Xa) ^ 2) *
        (X / (3 * (Real.log Xa) ^ 2 * Real.log (q : ℝ))) =
        (η / 3) * (X / Real.log (q : ℝ)) := by
      field_simp [hlogq_pos.ne', hlogXa_pos.ne']
    rwa [e1, e2] at h
  have hbracket : 2 / Real.log (q : ℝ) +
      2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 +
      C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ)) ≤
      η * (X / Real.log (q : ℝ)) := by
    have hsum := add_le_add (add_le_add hpiece1 hpiece2) hpiece3
    linarith only [hsum]
  have hR_eq : (modelSifted Y (p * q) q : ℝ) = R := by
    rw [hRdef]
    have hqp : q ≤ p := le_of_lt (by exact_mod_cast hq2)
    have h := modelSifted_eq_roughSum_fsm4 Y p q hp hq hqp
    have haeq : a = ⌊Y / ((p : ℝ) * q)⌋₊ := by
      rw [hadef, hXdef]
    have hbeq : b = ⌊2 * (Y / ((p : ℝ) * q))⌋₊ := by
      rw [hbdef, hXdef]
    rw [hsdef, haeq, hbeq]
    exact h
  rw [hR_eq]
  have hscale : Y / ((p : ℝ) * q * Real.log (q : ℝ)) = X / Real.log (q : ℝ) := by
    rw [hXdef]
    field_simp [hpR.ne', hqR.ne', hlogq_pos.ne']
  rw [hscale]
  have hfinal : (buchstabInitial u - η) * (X / Real.log (q : ℝ)) ≤
      X * w0 / Real.log (q : ℝ) -
        (2 / Real.log (q : ℝ) + 2 * X * Real.log 2 / (Real.log (q : ℝ)) ^ 2 +
          C * (b : ℝ) * (Real.log Xa) ^ (-(2 : ℝ))) := by
    have e : (buchstabInitial u - η) * (X / Real.log (q : ℝ)) =
        X * w0 / Real.log (q : ℝ) - η * (X / Real.log (q : ℝ)) := by
      rw [hw0def]
      ring
    rw [e]
    linarith only [hbracket]
  exact hfinal.trans hR_lower


/-- LEAF: Jia page 279, the error weights of Lemma 21 summed over the Omega4 pairs are
of the order Y / log Y. HARD.
Here log q is at least 211/990 log Y and the reciprocal prime sums over the dyadic
ranges of p and q are bounded by Mertens' theorem. -/
theorem pair_weight_upper :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          Y / ((p : ℝ) * q * Real.log q) ≤ K * (Y / Real.log Y) := by
  refine ⟨4 * (990 / 211), by norm_num, Real.exp 19, ?_⟩
  intro Y hY
  have hY1 : 1 < Y := by
    have := Real.add_one_lt_exp (by norm_num : (19 : ℝ) ≠ 0)
    linarith
  have hY0 : 0 < Y := by linarith
  have hL : 19 ≤ Real.log Y := by
    have := Real.log_le_log (Real.exp_pos 19) hY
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
    have h := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block ha2 hab
    have h1 := (abs_le.mp h).2
    have hll : Real.log (Real.log b) - Real.log (Real.log a) ≤ 1 := by
      rw [← Real.log_div (by rw [hlb]; positivity) (by rw [hla]; positivity), hlb, hla]
      have e : 8 / 33 * L / (211 / 990 * L) = 240 / 211 := by
        have := hLpos.ne'; field_simp; ring
      rw [e]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 240 / 211)
      linarith
    have h4 : 4 / Real.log a ≤ 1 := by rw [div_le_one (by linarith)]; exact hla4
    linarith
  have hS0 : 0 ≤ S := sum_nonneg (fun _ _ => by positivity)
  set c := 990 / 211 * (Y / L) with hc
  have hc0 : 0 ≤ c := by positivity
  have memT : ∀ n : ℕ, n.Prime → a < n → (n : ℝ) ≤ b → n ∈ T := by
    intro n hn h1 h2
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.floor_lt hapos.le).mpr h1, Nat.le_floor h2⟩, hn⟩
  have hab' : a = b⁻¹ * Y ^ (41 / 90 : ℝ) := by
    rw [ha, hb, ← Real.rpow_neg hY0.le, ← Real.rpow_add hY0]
    norm_num
  have hqa : ∀ p q : ℕ, 0 < (p : ℝ) → (p : ℝ) ≤ b →
      (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < q → a < q := by
    intro p q hp hpb hq
    rw [hab']
    calc b⁻¹ * Y ^ (41 / 90 : ℝ) ≤ (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hp hpb) (by positivity)
      _ < q := hq
  have step1 :
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ b),
        ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          Y / ((p : ℝ) * q * Real.log q) ≤
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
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
      have hlq : 211 / 990 * L ≤ Real.log q := by
        rw [← hla]; exact Real.log_le_log hapos haq.le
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
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ b), c * (1 / (p : ℝ)) * S ≤
      ∑ p ∈ T, c * (1 / (p : ℝ)) * S := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨_, hpP, hp1, hp2⟩ := mem_filter.mp hp
      have hA : a ≤ Y ^ (41 / 180 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hY1.le (by norm_num)
      exact memT p hpP (hA.trans_lt hp1) hp2
    · intro p _ _
      positivity
  have step3 : ∑ p ∈ T, c * (1 / (p : ℝ)) * S = c * S * S := by
    rw [← sum_mul, ← mul_sum]
  have hSS : S * S ≤ 4 := by nlinarith
  calc _ ≤ _ := step1
    _ ≤ _ := step2
    _ = c * S * S := step3
    _ ≤ c * 4 := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hSS hc0
    _ = 4 * (990 / 211) * (Y / L) := by rw [hc]; ring

/-- LEAF: Jia page 279 after displays 53 to 56, the prime double sum of the Buchstab main
terms is at least the Omega4 integral times Y / log Y for large Y. HARD.
With t = log p / log Y and u = log q / log Y the summand is Y / log Y times
the kernel of `Kernel568.region4_kernel` divided by p q, and the prime number theorem
with partial summation turns the double reciprocal prime sum into the integral `integral4`. -/
theorem kernel_sum_lower :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      (integral4 - η) * (Y / Real.log Y) ≤
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          buchstabInitial (Real.log (Y / ((p : ℝ) * q)) / Real.log q) *
            (Y / ((p : ℝ) * q * Real.log q)) := by
  sorry

/-- Jia page 279: the exact statement of `Decomp568a.model4_asymptotic`, proved from the
LEAF inputs `rough_count_lower`, `pair_weight_upper` and `kernel_sum_lower`. -/
theorem model4_asymptotic_from_leaves :
    ∀ η : ℝ, 0 < η → ∃ Y₀ : ℝ, ∀ Y : ℝ, Y₀ ≤ Y →
      (integral4 - η) * (Y / Real.log Y) ≤ model4 Y := by
  intro η hη
  obtain ⟨K, hK, Y1, hW⟩ := pair_weight_upper
  obtain ⟨Y2, hM⟩ := kernel_sum_lower (η / 2) (by positivity)
  have hη' : 0 < η / (2 * (K + 1)) := by positivity
  obtain ⟨Y3, hR⟩ := rough_count_lower (η / (2 * (K + 1))) hη'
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
          (buchstabInitial (Real.log (Y / ((p : ℝ) * q)) / Real.log q) - e) *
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
          (buchstabInitial (Real.log (Y / ((p : ℝ) * q)) / Real.log q) - e) *
            (Y / ((p : ℝ) * q * Real.log q)) =
      ∑ p ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧
          Y ^ (41 / 180 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ Y ^ (8 / 33 : ℝ)),
        ∑ q ∈ (range (⌊2 * Y⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧
          (p : ℝ)⁻¹ * Y ^ (41 / 90 : ℝ) < (q : ℝ) ∧ (q : ℝ) < p),
          buchstabInitial (Real.log (Y / ((p : ℝ) * q)) / Real.log q) *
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

#print axioms rough_count_lower
#print axioms pair_weight_upper
#print axioms kernel_sum_lower
#print axioms model4_asymptotic_from_leaves
end
end LeanLab.Languasco2004.Feed568aModel4
