import LeanLab.Cai2002.SPLIT_leaf118TwoF_card_four_simplex_approx_helpersA

open Finset Real
open MeasureTheory

noncomputable section
namespace LeanLab.Cai2002

section ApproxPrelude

private lemma inv_window_log_div_le {K D : ℝ} (hK : 0 < K) (hD : 1 < D)
    {PP : Finset ℕ} {g : ℕ → ℝ}
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    {q : ℕ} (hq : q ∈ PP) :
    (∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p))⁻¹ ≤
      (1 / (2 * (Real.log q / Real.log D))) *
        (1 + K / ((Real.log q / Real.log D) * Real.log D)) := by
  have hpq := hPP q hq
  have hq2 : 2 ≤ q := hpq.1.two_le
  have hq0 : (0 : ℝ) < q := by positivity
  have hD0 : (0 : ℝ) < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  set t : ℝ := Real.log q / Real.log D with htdef
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hDt : D ^ t = (q : ℝ) := by
    rw [htdef, Real.rpow_def_of_pos hD0]
    have hc : Real.log D * (Real.log q / Real.log D) = Real.log q := by field_simp
    rw [hc, Real.exp_log hq0]
  have ht2 : 2 ≤ D ^ t := by
    rw [hDt]
    exact_mod_cast hq2
  have ht : t < 1 / 2 := by
    have hlt : Real.log q < Real.log (Real.sqrt D) := Real.log_lt_log hq0 hpq.2
    rw [Real.log_sqrt hD0.le] at hlt
    have hdiv := (div_lt_div_of_pos_right hlt hlogD)
    calc t = Real.log q / Real.log D := htdef
      _ < (Real.log D / 2) / Real.log D := hdiv
      _ = 1 / 2 := by field_simp
  have h := tailFourHalf_inv_V_rpow_window_le hK hD hg hA ht0 ht2 ht
  have hfilter : PP.filter (fun p : ℕ => D ^ t ≤ (p : ℝ) ∧ (p : ℝ) < Real.sqrt D) =
      PP.filter (fun p => q ≤ p) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      refine ⟨hp, ?_⟩
      rw [hDt] at hlo
      exact_mod_cast hlo
    · rintro ⟨hp, hqp⟩
      refine ⟨hp, ?_, (hPP p hp).2⟩
      rw [hDt]
      exact_mod_cast hqp
  rw [hfilter] at h
  exact h
section ApproxBin
private lemma two_mul_rpow_third_le_sqrt {D : ℝ} (hD : 64 ≤ D) :
    2 * D ^ (1 / 3 : ℝ) ≤ Real.sqrt D := by
  have hD0 : 0 < D := by linarith
  have h4 : (4 : ℝ) ≤ D ^ (1 / 3 : ℝ) := by
    have h64 : ((64 : ℝ)) ^ (1 / 3 : ℝ) ≤ D ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hD (by norm_num)
    have heq : ((64 : ℝ)) ^ (1 / 3 : ℝ) = 4 := by
      have h1 : (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) := by norm_num
      rw [h1, ← Real.rpow_natCast]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    linarith
  have hpow : (D ^ (1 / 3 : ℝ)) ^ 2 = D ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have h16 : (16 : ℝ) ≤ (D ^ (1 / 3 : ℝ)) ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) h4 2
    norm_num at this ⊢
    linarith
  have hcube : (D ^ (1 / 3 : ℝ)) ^ 3 = D := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD0.le]; norm_num
  have hsq : (2 * D ^ (1 / 3 : ℝ)) ^ 2 ≤ (Real.sqrt D) ^ 2 := by
    rw [Real.sq_sqrt hD0.le, mul_pow]
    have hx0 : 0 ≤ D ^ (1 / 3 : ℝ) := Real.rpow_nonneg hD0.le _
    have hx2 : 4 * (D ^ (1 / 3 : ℝ)) ^ 2 ≤ (D ^ (1 / 3 : ℝ)) * (D ^ (1 / 3 : ℝ)) ^ 2 := by
      nlinarith [h4, sq_nonneg (D ^ (1 / 3 : ℝ))]
    have : 4 * (D ^ (1 / 3 : ℝ)) ^ 2 ≤ D := by
      calc 4 * (D ^ (1 / 3 : ℝ)) ^ 2 ≤ (D ^ (1 / 3 : ℝ)) * (D ^ (1 / 3 : ℝ)) ^ 2 := hx2
        _ = (D ^ (1 / 3 : ℝ)) ^ 3 := by ring
        _ = D := hcube
    norm_num
    linarith
  nlinarith [hsq, hD0, Real.sqrt_nonneg D, Real.rpow_nonneg hD0.le (1/3:ℝ)]
private lemma bin_mass_le {K D ρ ηb : ℝ} (hK : 0 < K) (hD : (2:ℝ) ^ 45 ≤ D) (hρ : 1 < ρ)
    (hηb : 0 < ηb) {PP : Finset ℕ} {g : ℕ → ℝ}
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    (hg : ∀ p ∈ PP, 0 ≤ g p ∧ g p < 1)
    (hA : ∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
      ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
        Real.log z' / Real.log w * (1 + K / Real.log w))
    (k : ℕ) (hb : (1 / 45 : ℝ) * ρ ^ (k + 1) ≤ 1 / 3)
    (hsmall : (1 + ((Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2)) *
        (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) ≤ (1 + ηb) * Real.log ρ) :
    ∑ p ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / Real.log D ∧
        Real.log p / Real.log D < (1 / 45 : ℝ) * ρ ^ (k + 1)),
      g p / (1 - g p) ≤ (1 + ηb) * Real.log ρ := by
  have hD0 : 0 < D := by positivity
  have hD1 : 1 < D := by
    have : (2:ℝ) ^ 45 ≥ 2 := by norm_num
    linarith
  have hD64 : (64:ℝ) ≤ D := by
    have : (2:ℝ)^45 ≥ 64 := by norm_num
    linarith
  have hL : 0 < Real.log D := Real.log_pos hD1
  set a : ℝ := (1 / 45) * ρ ^ k with hadef
  set b : ℝ := (1 / 45) * ρ ^ (k + 1) with hbdef
  have hρpos : 0 < ρ := by linarith
  have hρk : 0 < ρ ^ k := pow_pos hρpos k
  have ha0 : 0 < a := by rw [hadef]; positivity
  have hb0 : 0 < b := by rw [hbdef]; positivity
  have hab : a < b := by
    rw [hadef, hbdef, pow_succ]
    have h1 : (1/45:ℝ) * ρ ^ k > 0 := by positivity
    nlinarith [hρk, hρpos]
  have ha_ge : (1 : ℝ) / 45 ≤ a := by
    rw [hadef]
    have h1 : (1 : ℝ) ≤ ρ ^ k := one_le_pow₀ hρ.le
    nlinarith [h1]
  set w : ℝ := D ^ a with hwdef
  set z' : ℝ := D ^ b with hzdef
  have hwpos : 0 < w := Real.rpow_pos_of_pos hD0 a
  have hzpos : 0 < z' := Real.rpow_pos_of_pos hD0 b
  have hlogw : Real.log w = a * Real.log D := Real.log_rpow hD0 a
  have hlogz : Real.log z' = b * Real.log D := Real.log_rpow hD0 b
  have hw2 : 2 ≤ w := by
    rw [hwdef]
    have h1 : D ^ ((1 : ℝ) / 45) ≤ D ^ a :=
      Real.rpow_le_rpow_of_exponent_le hD1.le ha_ge
    have h2 : (2 : ℝ) ≤ D ^ ((1 : ℝ) / 45) := by
      have hbase : ((2:ℝ) ^ 45) ^ ((1:ℝ)/45) ≤ D ^ ((1:ℝ)/45) :=
        Real.rpow_le_rpow (by positivity) hD (by norm_num)
      have heq : ((2:ℝ) ^ 45) ^ ((1:ℝ)/45) = 2 := by
        rw [← Real.rpow_natCast (2:ℝ) 45, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
      linarith
    linarith
  have hwlt : w < z' := by
    rw [hwdef, hzdef]
    exact Real.rpow_lt_rpow_of_exponent_lt hD1 hab
  have hzle : 2 * z' ≤ Real.sqrt D := by
    have hb13 : b ≤ 1 / 3 := by rw [hbdef]; exact hb
    have h1 : z' ≤ D ^ (1 / 3 : ℝ) := by
      rw [hzdef]
      exact Real.rpow_le_rpow_of_exponent_le hD1.le hb13
    have h2 := two_mul_rpow_third_le_sqrt hD64
    linarith
  have hfilter : PP.filter (fun p : ℕ => a ≤ Real.log p / Real.log D ∧
      Real.log p / Real.log D < b) =
      PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z') := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp, hlo, hhi⟩
      have hp0 : (0 : ℝ) < p := by
        have := (hPP p hp).1.two_le
        exact_mod_cast (by omega : 0 < p)
      refine ⟨hp, ?_, ?_⟩
      · rw [← Real.log_le_log_iff hwpos hp0, hlogw]
        have := (le_div_iff₀ hL).mp hlo
        linarith
      · rw [← Real.log_lt_log_iff hp0 hzpos, hlogz]
        have := (div_lt_iff₀ hL).mp hhi
        linarith
    · rintro ⟨hp, hlo, hhi⟩
      have hp0 : (0 : ℝ) < p := by
        have := (hPP p hp).1.two_le
        exact_mod_cast (by omega : 0 < p)
      refine ⟨hp, ?_, ?_⟩
      · rw [← Real.log_le_log_iff hwpos hp0, hlogw] at hlo
        rw [le_div_iff₀ hL]; linarith
      · rw [← Real.log_lt_log_iff hp0 hzpos, hlogz] at hhi
        rw [div_lt_iff₀ hL]; linarith
  rw [hfilter]
  have hratio : Real.log z' / Real.log w = ρ := by
    rw [hlogw, hlogz]
    have h1 : a = (1 / 45) * ρ ^ k := hadef
    have h2 : b = (1 / 45) * ρ ^ (k + 1) := hbdef
    rw [h1, h2]
    field_simp [hL.ne', hρk.ne']
    ring
  have h := tailFourHalf_x_window_sum_le hK hg hA hw2 hwlt hzle
  have hlogratio : Real.log (Real.log z' / Real.log w) = Real.log ρ := by rw [hratio]
  rw [hlogratio] at h
  have hlogw_ge : Real.log D / 45 ≤ Real.log w := by
    rw [hlogw]
    have : (1 / 45 : ℝ) ≤ a := ha_ge
    nlinarith
  have hBw : (Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2 ≤
      (Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2 := by
    have h1 : (Real.log 2 + K) / Real.log w ≤ (Real.log 2 + K) / (Real.log D / 45) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlogw_ge
    have hsq : (Real.log D / 45) ^ 2 ≤ (Real.log w) ^ 2 := by nlinarith
    have h2 : (Real.log 2 * K) / (Real.log w) ^ 2 ≤
        (Real.log 2 * K) / (Real.log D / 45) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    linarith
  have hE : Real.log (1 + K / Real.log w) ≤ Real.log (1 + K / (Real.log D / 45)) := by
    apply Real.log_le_log
    · have : 0 < K / Real.log w := by
        have hlogw0 : 0 < Real.log w := by rw [hlogw]; positivity
        positivity
      linarith
    · have h := div_le_div_of_nonneg_left hK.le (by positivity : 0 < Real.log D / 45) hlogw_ge
      linarith
  have hlogw0 : 0 < Real.log w := by rw [hlogw]; positivity
  have hBw0 : 0 ≤ 1 + ((Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2) := by
    positivity
  have hsum : (Real.log ρ + Real.log (1 + K / Real.log w)) *
      (1 + ((Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2)) ≤
      (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) *
      (1 + ((Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2)) := by
    have hlogρ0 : 0 ≤ Real.log ρ := Real.log_nonneg hρ.le
    have hlogE0 : 0 ≤ Real.log (1 + K / Real.log w) := by
      apply Real.log_nonneg
      have : 0 < K / Real.log w := by positivity
      linarith
    have hsum1 : Real.log ρ + Real.log (1 + K / Real.log w) ≤
        Real.log ρ + Real.log (1 + K / (Real.log D / 45)) := by linarith
    have hsum1_0 : 0 ≤ Real.log ρ + Real.log (1 + K / Real.log w) := by linarith
    have hB2 : 1 + ((Real.log 2 + K) / Real.log w + (Real.log 2 * K) / (Real.log w) ^ 2) ≤
        1 + ((Real.log 2 + K) / (Real.log D / 45) +
          (Real.log 2 * K) / (Real.log D / 45) ^ 2) := by linarith
    have hsum2_0 : 0 ≤ Real.log ρ + Real.log (1 + K / (Real.log D / 45)) := by
      have h2 : 0 ≤ Real.log (1 + K / (Real.log D / 45)) := by
        apply Real.log_nonneg
        have : 0 < K / (Real.log D / 45) := by positivity
        linarith
      linarith
    exact mul_le_mul hsum1 hB2 hBw0 hsum2_0
  have hsmall' : (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) *
      (1 + ((Real.log 2 + K) / (Real.log D / 45) +
        (Real.log 2 * K) / (Real.log D / 45) ^ 2)) ≤ (1 + ηb) * Real.log ρ := by
    simpa [mul_comm] using hsmall
  exact h.trans (hsum.trans hsmall')
end ApproxBin
private lemma bin_mass_eventually {K ρ ηb : ℝ} (hK : 0 < K) (hρ : 1 < ρ) (hηb : 0 < ηb) :
    ∃ D0 : ℝ, (2 : ℝ) ^ 45 ≤ D0 ∧ ∀ D : ℝ, D0 ≤ D →
      (1 + ((Real.log 2 + K) / (Real.log D / 45) + (Real.log 2 * K) / (Real.log D / 45) ^ 2)) *
        (Real.log ρ + Real.log (1 + K / (Real.log D / 45))) ≤ (1 + ηb) * Real.log ρ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogρ : 0 < Real.log ρ := Real.log_pos hρ
  set η : ℝ := min ηb 1 with hηdef
  have hη0 : 0 < η := lt_min hηb one_pos
  have hηb_le : η ≤ ηb := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  set s0 : ℝ := 180 * (Real.log 2 + K) / η + 16200 * Real.log 2 * K / η +
    180 * K / (η * Real.log ρ) + 1 with hs0def
  have hs0pos : 0 < s0 := by rw [hs0def]; positivity
  refine ⟨max ((2 : ℝ) ^ 45) (Real.exp s0), le_max_left _ _, ?_⟩
  intro D hD
  have hD45 : (2 : ℝ) ^ 45 ≤ D := le_trans (le_max_left _ _) hD
  have hD1 : 1 < D := by
    have h2 : (2 : ℝ) ^ 45 ≥ 2 := by norm_num
    linarith
  have hDs : s0 ≤ Real.log D := by
    have := Real.log_le_log (Real.exp_pos s0) (le_trans (le_max_right _ _) hD)
    rwa [Real.log_exp] at this
  set s : ℝ := Real.log D with hsdef
  have hDs' : 180 * (Real.log 2 + K) / η + 16200 * Real.log 2 * K / η +
      180 * K / (η * Real.log ρ) + 1 ≤ s := by rwa [hs0def] at hDs
  have hp1 : 0 ≤ 180 * (Real.log 2 + K) / η := by positivity
  have hp2 : 0 ≤ 16200 * Real.log 2 * K / η := by positivity
  have hp3 : 0 ≤ 180 * K / (η * Real.log ρ) := by positivity
  have hs1 : 1 ≤ s := by linarith [hDs', hp1, hp2, hp3]
  have hs0 : 0 < s := by linarith [hDs', hp1, hp2, hp3]
  have hspos : 0 < s / 45 := by positivity
  have hB1 : (Real.log 2 + K) / (s / 45) ≤ η / 4 := by
    rw [div_le_iff₀ hspos]
    have h := (div_le_iff₀ hη0).mp (by linarith [hDs', hp2, hp3] : 180 * (Real.log 2 + K) / η ≤ s)
    nlinarith [h]
  have hB2 : (Real.log 2 * K) / (s / 45) ^ 2 ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity : 0 < (s / 45) ^ 2)]
    have h := (div_le_iff₀ hη0).mp (by linarith [hDs', hp1, hp3] : 16200 * Real.log 2 * K / η ≤ s)
    have hsq : (s / 45) ^ 2 = s * s / 2025 := by ring
    rw [hsq]
    have hss : s ≤ s * s := by nlinarith [hs1]
    have hmul : η * s ≤ η * (s * s) := mul_le_mul_of_nonneg_left hss hη0.le
    nlinarith [h, hmul]
  have hBle : (Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2 ≤ η / 2 := by
    linarith
  have hE : Real.log (1 + K / (s / 45)) ≤ η * Real.log ρ / 4 := by
    have hle1 : Real.log (1 + K / (s / 45)) ≤ K / (s / 45) := by
      have hpos : 0 < 1 + K / (s / 45) := by positivity
      have := Real.log_le_sub_one_of_pos hpos
      linarith
    have hk : K / (s / 45) ≤ η * Real.log ρ / 4 := by
      rw [div_le_iff₀ hspos]
      have h := (div_le_iff₀ (by positivity : 0 < η * Real.log ρ)).mp
        (by linarith [hDs', hp1, hp2] : 180 * K / (η * Real.log ρ) ≤ s)
      nlinarith [h, hη0, hlogρ]
    linarith
  have hE0 : 0 ≤ Real.log (1 + K / (s / 45)) := by
    apply Real.log_nonneg
    have : 0 < K / (s / 45) := by positivity
    linarith
  have hprod : (1 + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2)) *
      (Real.log ρ + Real.log (1 + K / (s / 45))) ≤ (1 + ηb) * Real.log ρ := by
    have hBe : ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) *
        Real.log (1 + K / (s / 45)) ≤ η * Real.log ρ / 4 := by
      have h1 := mul_le_mul hBle hE hE0 (by positivity : 0 ≤ η / 2)
      nlinarith [h1, hη0, hη1, hlogρ]
    have hBρ : ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log ρ
        ≤ η * Real.log ρ / 2 := by
      have := mul_le_mul_of_nonneg_right hBle hlogρ.le; linarith
    have hstep : (1 + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2)) *
        (Real.log ρ + Real.log (1 + K / (s / 45))) =
        Real.log ρ + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log ρ
          + Real.log (1 + K / (s / 45))
          + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) *
              Real.log (1 + K / (s / 45)) := by ring
    rw [hstep]
    have hsum : Real.log ρ + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log ρ
        + Real.log (1 + K / (s / 45))
        + ((Real.log 2 + K) / (s / 45) + (Real.log 2 * K) / (s / 45) ^ 2) * Real.log (1 + K / (s / 45))
        ≤ (1 + η) * Real.log ρ := by linarith
    have hle : (1 + η) * Real.log ρ ≤ (1 + ηb) * Real.log ρ := by
      have := mul_le_mul_of_nonneg_right (by linarith : 1 + η ≤ 1 + ηb) hlogρ.le
      linarith
    linarith
  simpa [hsdef] using hprod

end ApproxPrelude




private lemma grid_scale_le {η0 ηb δ K L : ℝ}
    (hη0pos : 0 < η0) (hη0le : η0 ≤ 1 / 2) (hηbpos : 0 < ηb)
    (hηb2 : ηb ≤ η0 / 100) (hδ3 : δ ≤ η0 / 40) (hδ0 : 0 ≤ δ)
    (hKpos : 0 < K) (hLpos : 0 < L) (h45 : 45 * K / L ≤ ηb) :
    (1 + ηb) ^ 5 * (1 + 45 * K / L) * (1 + δ) ≤ 1 + η0 := by
  have hb0 : 0 ≤ ηb := le_of_lt hηbpos
  have hb1 : ηb ≤ 1 := by linarith
  have h2 : ηb ^ 2 ≤ ηb := by nlinarith
  have h3 : ηb ^ 3 ≤ ηb := by
    calc ηb ^ 3 = ηb ^ 2 * ηb := by ring
      _ ≤ ηb * 1 := mul_le_mul h2 hb1 hb0 hb0
      _ = ηb := by ring
  have h4 : ηb ^ 4 ≤ ηb := by
    calc ηb ^ 4 = ηb ^ 3 * ηb := by ring
      _ ≤ ηb * 1 := mul_le_mul h3 hb1 hb0 hb0
      _ = ηb := by ring
  have h5 : ηb ^ 5 ≤ ηb := by
    calc ηb ^ 5 = ηb ^ 4 * ηb := by ring
      _ ≤ ηb * 1 := mul_le_mul h4 hb1 hb0 hb0
      _ = ηb := by ring
  have hpow5 : (1 + ηb) ^ 5 ≤ 1 + 31 * ηb := by
    have e : (1 + ηb) ^ 5 = 1 + 5 * ηb + 10 * ηb ^ 2 + 10 * ηb ^ 3 +
        5 * ηb ^ 4 + ηb ^ 5 := by ring
    nlinarith [e, h2, h3, h4, h5, hb0]
  have hx_le : 45 * K / L ≤ η0 / 100 := by linarith
  have hprod_le : (1 + 31 * ηb) * (1 + 45 * K / L) * (1 + δ) ≤
      (1 + 31 * (η0 / 100)) * (1 + η0 / 100) * (1 + η0 / 40) := by
    gcongr <;> linarith
  have hfinal : (1 + 31 * (η0 / 100)) * (1 + η0 / 100) * (1 + η0 / 40) ≤ 1 + η0 := by
    nlinarith [hη0pos, hη0le, sq_nonneg η0, pow_nonneg (le_of_lt hη0pos) 3]
  calc (1 + ηb) ^ 5 * (1 + 45 * K / L) * (1 + δ)
      ≤ (1 + 31 * ηb) * (1 + 45 * K / L) * (1 + δ) := by gcongr
    _ ≤ (1 + 31 * (η0 / 100)) * (1 + η0 / 100) * (1 + η0 / 40) := hprod_le
    _ ≤ 1 + η0 := hfinal

private lemma valid118_t_bounds (D : ℝ) (hD : 1 < D) {PP : Finset ℕ}
    (hPP : ∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D)
    {q a b c d : ℕ} (hq : q ∈ PP) (ha : a ∈ PP) (hb : b ∈ PP)
    (hc : c ∈ PP) (hd : d ∈ PP)
    (hqa : q < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hross : rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ))
    (hle : D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3) :
    let L := Real.log D;
    (1 / 45 : ℝ) ≤ Real.log q / L ∧ Real.log q / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log a / L ∧ Real.log a / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log b / L ∧ Real.log b / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log c / L ∧ Real.log c / L < 1 / 3 ∧
    (1 / 45 : ℝ) ≤ Real.log d / L ∧ Real.log d / L < 1 / 3 := by
  intro L
  have hL : 0 < L := Real.log_pos hD
  have hq0N : 0 < q := by
    have := (hPP q hq).1.two_le; omega
  have ha0N : 0 < a := by have := (hPP a ha).1.two_le; omega
  have hb0N : 0 < b := by have := (hPP b hb).1.two_le; omega
  have hc0N : 0 < c := by have := (hPP c hc).1.two_le; omega
  have hd0N : 0 < d := by have := (hPP d hd).1.two_le; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq0N
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha0N
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb0N
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc0N
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd0N
  have hq1 : 1 < q := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP q hq).1.two_le
  have ha1 : 1 < a := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP a ha).1.two_le
  have hb1 : 1 < b := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP b hb).1.two_le
  have hc1 : 1 < c := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP c hc).1.two_le
  have hd1 : 1 < d := lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (hPP d hd).1.two_le
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq1)
  have hloga : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha1)
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb1)
  have hlogc : 0 < Real.log c := Real.log_pos (by exact_mod_cast hc1)
  have hlogd : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd1)
  have hlt_qa : Real.log q < Real.log a := Real.log_lt_log hq0 (by exact_mod_cast hqa)
  have hlt_ab : Real.log a < Real.log b := Real.log_lt_log ha0 (by exact_mod_cast hab)
  have hlt_bc : Real.log b < Real.log c := Real.log_lt_log hb0 (by exact_mod_cast hbc)
  have hlt_cd : Real.log c < Real.log d := Real.log_lt_log hc0 (by exact_mod_cast hcd)
  have hR := (tailFourHalf_rosserUpper118TwoI_card_four D a b c d hab hbc hcd).mp hross
  have hd3 : (d : ℝ) ^ 3 < D := hR.1
  have hb3 : (b : ℝ) ^ 3 * (c : ℝ) * (d : ℝ) < D := hR.2
  have hlogd3 : 3 * Real.log d < L := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < (d : ℝ)^3) hd3
    rw [Real.log_pow] at h
    simpa [L, Nat.cast_ofNat] using h
  have hlogb3 : 3 * Real.log b + Real.log c + Real.log d < L := by
    have h := Real.log_lt_log (by positivity : (0 : ℝ) < (b : ℝ)^3 * (c : ℝ) * (d : ℝ)) hb3
    have e : Real.log ((b : ℝ)^3 * (c : ℝ) * (d : ℝ)) =
        3 * Real.log b + Real.log c + Real.log d := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      ring
    rw [e] at h
    simpa [L] using h
  rw [tailFourHalf_prod_card_four_cast a b c d hab hbc hcd] at hle
  have hlogs : L ≤ Real.log d + Real.log c + Real.log b + Real.log a + 3 * Real.log q := by
    have h := Real.log_le_log (by linarith : (0 : ℝ) < D) hle
    have e : Real.log ((a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ) * (q : ℝ)^3) =
        Real.log d + Real.log c + Real.log b + Real.log a + 3 * Real.log q := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      ring
    rw [e] at h
    simpa [L] using h
  set t1 : ℝ := Real.log d / L with ht1
  set t2 : ℝ := Real.log c / L with ht2
  set t3 : ℝ := Real.log b / L with ht3
  set t4 : ℝ := Real.log a / L with ht4
  set t5 : ℝ := Real.log q / L with ht5
  have ht5pos : 0 < t5 := by rw [ht5]; positivity
  have ht54 : t5 < t4 := by
    rw [ht5, ht4]; exact div_lt_div_of_pos_right hlt_qa hL
  have ht43 : t4 < t3 := by
    rw [ht4, ht3]; exact div_lt_div_of_pos_right hlt_ab hL
  have ht32 : t3 < t2 := by
    rw [ht3, ht2]; exact div_lt_div_of_pos_right hlt_bc hL
  have ht21 : t2 < t1 := by
    rw [ht2, ht1]; exact div_lt_div_of_pos_right hlt_cd hL
  have ht13 : 3 * t1 < 1 := by
    rw [ht1, mul_div_assoc', div_lt_one hL]; exact hlogd3
  have ht12 : t1 < 1 / 2 := by linarith
  have ht123 : t1 + t2 + 3 * t3 < 1 := by
    rw [ht1, ht2, ht3]
    have e : Real.log d / L + Real.log c / L + 3 * (Real.log b / L) =
        (3 * Real.log b + Real.log c + Real.log d) / L := by ring
    rw [e, div_lt_one hL]; exact hlogb3
  have htlower : 1 ≤ t1 + t2 + t3 + t4 + 3 * t5 := by
    rw [ht1, ht2, ht3, ht4, ht5]
    have e : Real.log d / L + Real.log c / L + Real.log b / L + Real.log a / L +
        3 * (Real.log q / L) =
        (Real.log d + Real.log c + Real.log b + Real.log a + 3 * Real.log q) / L := by ring
    rw [e, le_div_iff₀ hL]; simpa using hlogs
  have hcube := leaf118_region_mem_cube_weak
    ⟨ht5pos, ht54, ht43, ht32, ht21, ht12, ht13, ht123, htlower⟩
  rcases hcube with ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h5a
  · exact h5b
  · exact h4a
  · exact h4b
  · exact h3a
  · exact h3b
  · exact h2a
  · exact h2b
  · exact h1a
  · exact h1b




set_option maxHeartbeats 2000000
open Classical in
/-- LEAF: Bound the contribution of the rank-five chains whose four selected primes multiply to a number below D to the two thirds power by the low-product part of the model integral, using a quarter of epsilon. -/
theorem leaf118Four_low_product_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    let FA : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
            t1 + t2 + t3 + t4 < 2 / 3 then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (FA + ε / 4) := by
  dsimp only
  set FA : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
          t1 + t2 + t3 + t4 < 2 / 3 then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFAdef
  let Cgrid : ℝ := 40000 * (Real.log 15) ^ 3 + 1
  have hCgrid_pos : 0 < Cgrid := by dsimp [Cgrid]; positivity
  let η0 : ℝ := min (1 / 2) (ε / (256 * (|FA| + 1)))
  have hη0pos : 0 < η0 := by
    apply lt_min; norm_num; positivity
  have hη0le : η0 ≤ 1 / 2 := min_le_left _ _
  have hη0eq : η0 ≤ ε / (256 * (|FA| + 1)) := min_le_right _ _
  have hη0FA : η0 * |FA| ≤ ε / 256 := by
    have hden : 0 < |FA| + 1 := by positivity
    have h1 : η0 * |FA| ≤ (ε / (256 * (|FA| + 1))) * |FA| :=
      mul_le_mul_of_nonneg_right hη0eq (abs_nonneg FA)
    have h2 : (ε / (256 * (|FA| + 1))) * |FA| ≤ ε / 256 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg FA, hε]
    linarith
  let δ : ℝ := min (1 / 2) (min (1 / 90) (min (η0 / 40) (ε / (256 * (Cgrid + 1)))))
  have hδpos : 0 < δ := by
    apply lt_min; norm_num
    apply lt_min; norm_num
    apply lt_min <;> positivity
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδ90 : δ ≤ 1 / 90 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδη : δ ≤ η0 / 40 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδε : δ ≤ ε / (256 * (Cgrid + 1)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδle : δ ≤ 1 / 2 := hδhalf
  have hCgridδ : Cgrid * δ ≤ ε / 256 := by
    have h1 : Cgrid * δ ≤ Cgrid * (ε / (256 * (Cgrid + 1))) :=
      mul_le_mul_of_nonneg_left hδε hCgrid_pos.le
    have h2 : Cgrid * (ε / (256 * (Cgrid + 1))) ≤ ε / 256 := by
      have hdiv : Cgrid / (Cgrid + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have heq : Cgrid * (ε / (256 * (Cgrid + 1))) =
          (Cgrid / (Cgrid + 1)) * (ε / 256) := by field_simp
      rw [heq]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ ε / 256)
    linarith
  obtain ⟨N, ρ, hN1, hρgt, hρle, hρN, hlogρ, hNge, hNub⟩ :=
    exists_geometric_grid δ hδpos hδhalf
  have hρpos : 0 < ρ := by linarith
  have hδρlt : ρ - 1 < 1 / 45 := by linarith
  let ηb : ℝ := min (1 / 2) (η0 / 100)
  have hηbpos : 0 < ηb := by apply lt_min; norm_num; positivity
  have hηble1 : ηb ≤ 1 / 2 := min_le_left _ _
  have hηb2 : ηb ≤ η0 / 100 := min_le_right _ _
  obtain ⟨Dbin, hDbin45, hDbin⟩ := bin_mass_eventually (K := K) (ρ := ρ) (ηb := ηb) hK hρgt hηbpos
  let D0 : ℝ := max (max Dbin ((2 : ℝ) ^ 45))
    (Real.exp (max 1 (45 * K / ηb + 1)))
  refine ⟨D0, fun D hD PP hPP g hg hA => ?_⟩
  have hDbin_le : Dbin ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD)
  have hD45 : (2 : ℝ) ^ 45 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD)
  have hDexp : Real.exp (max 1 (45 * K / ηb + 1)) ≤ D := le_trans (le_max_right _ _) hD
  have hD1 : 1 < D := by
    have : (2 : ℝ) ^ 45 ≥ 2 := by norm_num
    linarith
  have hDpos : (0 : ℝ) < D := by linarith
  let L : ℝ := Real.log D
  have hLpos : 0 < L := Real.log_pos hD1
  have hLge : max 1 (45 * K / ηb + 1) ≤ L := by
    dsimp [L]
    have hmaxeq : max 1 (45 * K / ηb + 1) =
        Real.log (Real.exp (max 1 (45 * K / ηb + 1))) := by rw [Real.log_exp]
    rw [hmaxeq]
    exact Real.log_le_log (Real.exp_pos _) hDexp
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLge
  have h45K : 45 * K / L ≤ ηb := by
    have hle : 45 * K / ηb ≤ L := by
      have h := le_max_right (1 : ℝ) (45 * K / ηb + 1)
      linarith only [hLge, h]
    have hmul := (div_le_iff₀ hηbpos).mp hle
    rw [div_le_iff₀ hLpos]
    nlinarith only [hmul]
  have hsmall := hDbin D hDbin_le
  have hδ0 : 0 ≤ δ := le_of_lt hδpos
  have hscale : (1 + ηb) ^ 5 * (1 + ηb) * (1 + δ) ≤ 1 + η0 := by
    have hK'pos : 0 < ηb * L / 45 := by positivity
    have h45' : 45 * (ηb * L / 45) / L ≤ ηb := by
      have hLne : L ≠ 0 := hLpos.ne'
      field_simp [hLne]; ring_nf; linarith
    have hEq : 45 * (ηb * L / 45) / L = ηb := by
      have hLne : L ≠ 0 := hLpos.ne'
      field_simp [hLne]
    simpa only [hEq] using grid_scale_le hη0pos hη0le hηbpos hηb2 hδη hδ0 hK'pos hLpos h45'
  -- define FA as region integral
  set Rlow : Set (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) := {z |
    0 < z.2.2.2.2 ∧ z.2.2.2.2 < z.2.2.2.1 ∧ z.2.2.2.1 < z.2.2.1 ∧
    z.2.2.1 < z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < 1 / 2 ∧ 3 * z.1 < 1 ∧
    z.1 + z.2.1 + 3 * z.2.2.1 < 1 ∧
    1 < z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 + 3 * z.2.2.2.2 ∧
    z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 < 2 / 3} with hRlow
  have hRmeas : MeasurableSet Rlow := by
    rw [hRlow]
    simp only [Set.setOf_and]
    repeat' apply MeasurableSet.inter
    all_goals first
      | exact measurableSet_lt (by fun_prop) (by fun_prop)
      | exact measurableSet_le (by fun_prop) (by fun_prop)
  have hcubeR : ∀ z ∈ Rlow, (1 / 45 : ℝ) < z.1 ∧ z.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.1 ∧ z.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.1 ∧ z.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.1 ∧ z.2.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.2 ∧ z.2.2.2.2 < 1 / 3 := by
    intro z hz
    rw [hRlow] at hz
    simp only [Set.mem_setOf_eq] at hz
    rcases hz with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    exact leaf118_region_mem_cube ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  let raw : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ := fun z =>
    (1 / 2 : ℝ) * (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹
  let lam : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ := fun z =>
    @ite ℝ (z ∈ Rlow) (Classical.propDecidable _) (raw z) 0
  have hintR : MeasureTheory.Integrable lam MeasureTheory.volume :=
    integrable_cube_piece Rlow hRmeas hcubeR
  have hFAeq : FA = ∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      @ite ℝ (z ∈ Rlow) (Classical.propDecidable _)
        ((1 / 2 : ℝ) * (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹) 0
      ∂MeasureTheory.volume := by
    change FA = ∫ z, lam z
    rw [hFAdef]
    have hFub := integrate_prod5 lam hintR
    rw [hFub]
    simp_rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t2
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t3
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t4
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t5
    simp only [lam, raw, hRlow, Set.mem_setOf_eq, Prod.fst, Prod.snd]
    split_ifs <;> ring

  let a : ℕ → ℝ := fun k => (1 / 45 : ℝ) * ρ ^ k
  have ha_pos : ∀ k, 0 < a k := by intro k; dsimp [a]; positivity
  have ha_succ : ∀ k, a (k + 1) = ρ * a k := by
    intro k; dsimp [a]; rw [pow_succ]; ring
  have ha_mono : ∀ i j, i ≤ j → a i ≤ a j := by
    intro i j hij
    dsimp [a]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρgt.le hij) (by norm_num)
  have ha_lt : ∀ i j, i < j → a i < a j := by
    intro i j hij
    dsimp [a]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hρgt hij) (by norm_num)
  have haN : a N = 1 / 3 := by
    dsimp [a]; rw [hρN]; norm_num
  have ha_le3 : ∀ k < N, a (k + 1) ≤ 1 / 3 := by
    intro k hk
    rw [← haN]
    exact ha_mono (k + 1) N (Nat.succ_le_of_lt hk)
  let Tlo : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun k1 k2 k3 k4 k5 =>
    k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
    a k1 + a k2 + 3 * a k3 < 1 ∧
    1 < a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) + 3 * a (k5 + 1) ∧
    a k1 + a k2 + a k3 + a k4 < 2 / 3
  let GoodLo : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun k1 k2 k3 k4 k5 =>
    k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5 ∧
    a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) ≤ 1 ∧
    1 ≤ a k1 + a k2 + a k3 + a k4 + 3 * a k5 ∧
    a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) ≤ 2 / 3
  have hbs1 : ∀ k1 k2 k3, a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) =
      ρ * (a k1 + a k2 + 3 * a k3) := by
    intro k1 k2 k3; rw [ha_succ k1, ha_succ k2, ha_succ k3]; ring
  have hbs2 : ∀ k1 k2 k3 k4 k5, a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) +
      3 * a (k5 + 1) = ρ * (a k1 + a k2 + a k3 + a k4 + 3 * a k5) := by
    intro k1 k2 k3 k4 k5
    rw [ha_succ k1, ha_succ k2, ha_succ k3, ha_succ k4, ha_succ k5]; ring
  have hbs3 : ∀ k1 k2 k3 k4, a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) =
      ρ * (a k1 + a k2 + a k3 + a k4) := by
    intro k1 k2 k3 k4
    rw [ha_succ k1, ha_succ k2, ha_succ k3, ha_succ k4]; ring
  have hTg : ∀ k1 k2 k3 k4 k5, GoodLo k1 k2 k3 k4 k5 → Tlo k1 k2 k3 k4 k5 := by
    intro k1 k2 k3 k4 k5 h
    dsimp [GoodLo] at h
    rcases h with ⟨h12,h23,h34,h45,hup,hlo,htop⟩
    refine ⟨le_of_lt h12, le_of_lt h23, le_of_lt h34, le_of_lt h45, ?_, ?_, ?_⟩
    · have hpos : 0 < a k1 + a k2 + 3 * a k3 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; positivity
      rw [hbs1 k1 k2 k3] at hup
      nlinarith only [hup, hρgt, hpos]
    · have hpos : 0 < a k1 + a k2 + a k3 + a k4 + 3 * a k5 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3
        have := ha_pos k4; have := ha_pos k5; positivity
      rw [hbs2 k1 k2 k3 k4 k5]
      nlinarith only [hlo, hρgt, hpos]
    · have hpos : 0 < a k1 + a k2 + a k3 + a k4 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; have := ha_pos k4
        positivity
      rw [hbs3 k1 k2 k3 k4] at htop
      nlinarith only [htop, hρgt, hpos]
  have hbox : ∀ k1 k2 k3 k4 k5, k1 < N → k2 < N → k3 < N → k4 < N → k5 < N →
      GoodLo k1 k2 k3 k4 k5 →
      ∀ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      (1 / 45 : ℝ) * ρ ^ k1 < z.1 ∧ z.1 < (1 / 45 : ℝ) * ρ ^ (k1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k2 < z.2.1 ∧ z.2.1 < (1 / 45 : ℝ) * ρ ^ (k2 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k3 < z.2.2.1 ∧ z.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k3 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k4 < z.2.2.2.1 ∧ z.2.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k4 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k5 < z.2.2.2.2 ∧ z.2.2.2.2 < (1 / 45 : ℝ) * ρ ^ (k5 + 1) → z ∈ Rlow := by
    intro k1 k2 k3 k4 k5 hk1 hk2 hk3 hk4 hk5 hG z hz
    dsimp [GoodLo] at hG
    rcases hG with ⟨h12,h23,h34,h45,hup,hlo,htop⟩
    dsimp [a] at hup hlo htop
    rcases hz with ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩
    rw [hRlow]
    simp only [Set.mem_setOf_eq]
    have h12le : k2 + 1 ≤ k1 := Nat.succ_le_of_lt h12
    have h23le : k3 + 1 ≤ k2 := Nat.succ_le_of_lt h23
    have h34le : k4 + 1 ≤ k3 := Nat.succ_le_of_lt h34
    have h45le : k5 + 1 ≤ k4 := Nat.succ_le_of_lt h45
    have hpow1 : ρ ^ (k2 + 1) ≤ ρ ^ k1 := pow_le_pow_right₀ hρgt.le h12le
    have hpow2 : ρ ^ (k3 + 1) ≤ ρ ^ k2 := pow_le_pow_right₀ hρgt.le h23le
    have hpow3 : ρ ^ (k4 + 1) ≤ ρ ^ k3 := pow_le_pow_right₀ hρgt.le h34le
    have hpow4 : ρ ^ (k5 + 1) ≤ ρ ^ k4 := pow_le_pow_right₀ hρgt.le h45le
    have hc1 : (1/45:ℝ)*ρ^(k2+1) ≤ (1/45)*ρ^k1 := by gcongr
    have hc2 : (1/45:ℝ)*ρ^(k3+1) ≤ (1/45)*ρ^k2 := by gcongr
    have hc3 : (1/45:ℝ)*ρ^(k4+1) ≤ (1/45)*ρ^k3 := by gcongr
    have hc4 : (1/45:ℝ)*ρ^(k5+1) ≤ (1/45)*ρ^k4 := by gcongr
    have hk1le : (1/45:ℝ)*ρ^(k1+1) ≤ 1 / 3 := by
      simpa [a] using ha_le3 k1 hk1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ha5 : 0 < (1/45:ℝ)*ρ^k5 := by positivity
      linarith only [ha5, h5a]
    · linarith only [h5b, hc4, h4a]
    · linarith only [h4b, hc3, h3a]
    · linarith only [h3b, hc2, h2a]
    · linarith only [h2b, hc1, h1a]
    · linarith only [h1b, hk1le]
    · linarith only [h1b, hk1le]
    · linarith only [h1b, h2b, h3b, hup]
    · linarith only [h1a, h2a, h3a, h4a, h5a, hlo]
    · linarith only [h1b, h2b, h3b, h4b, htop]
  -- derive bad implication
  have hbad : ∀ k1 k2 k3 k4 k5, Tlo k1 k2 k3 k4 k5 → ¬GoodLo k1 k2 k3 k4 k5 →
      ((1 / ρ < a k1 + (a k2 + 3 * a k3) ∧ a k1 + (a k2 + 3 * a k3) ≤ 1) ∨
       (1 / ρ < a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ∧
         a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ≤ 1) ∨
       (2 / (3 * ρ) < a k1 + (a k2 + a k3 + a k4) ∧
         a k1 + (a k2 + a k3 + a k4) ≤ 2 / 3) ∨
       (k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
         ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5))) := by
    intro k1 k2 k3 k4 k5 hT hNG
    dsimp [Tlo] at hT
    rcases hT with ⟨hk12,hk23,hk34,hk45,hupT,hloT,htopT⟩
    by_cases hstrict : k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5
    · rcases hstrict with ⟨hs12,hs23,hs34,hs45⟩
      by_cases hup : a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) ≤ 1
      · by_cases hlow : 1 ≤ a k1 + a k2 + a k3 + a k4 + 3 * a k5
        · by_cases htop : a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) ≤ 2 / 3
          · exfalso; apply hNG; dsimp [GoodLo]
            exact ⟨hs12,hs23,hs34,hs45,hup,hlow,htop⟩
          · right; right; left
            have hpos : 0 < a k1 + a k2 + a k3 + a k4 := by
              have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; have := ha_pos k4
              positivity
            rw [hbs3 k1 k2 k3 k4] at htop
            have htop' : (2 / 3 : ℝ) < ρ * (a k1 + a k2 + a k3 + a k4) := lt_of_not_ge htop
            constructor
            · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ρ)]; nlinarith only [htop']
            · simpa only [add_assoc] using le_of_lt htopT
        · right; left
          have hlt : a k1 + a k2 + a k3 + a k4 + 3 * a k5 < 1 := lt_of_not_ge hlow
          have hpos : 0 < a k1 + a k2 + a k3 + a k4 + 3 * a k5 := by
            have := ha_pos k1; have := ha_pos k2; have := ha_pos k3
            have := ha_pos k4; have := ha_pos k5; positivity
          rw [hbs2 k1 k2 k3 k4 k5] at hloT
          constructor
          · rw [div_lt_iff₀ hρpos]; nlinarith only [hloT]
          · simpa only [add_assoc] using le_of_lt hlt
      · left
        have hgt : 1 < a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) := lt_of_not_ge hup
        have hpos : 0 < a k1 + a k2 + 3 * a k3 := by
          have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; positivity
        rw [hbs1 k1 k2 k3] at hgt
        constructor
        · rw [div_lt_iff₀ hρpos]; nlinarith only [hgt]
        · simpa only [add_assoc] using le_of_lt hupT
    · right; right; right
      exact ⟨hk12,hk23,hk34,hk45,hstrict⟩
  have hbin_sum_le : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
      ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if Tlo k1 k2 k3 k4 k5 then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹)) else 0)
      ≤ FA + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
    have h := bin_sum_le_region N ρ hρgt hδρlt hρN Rlow hRmeas FA hFAeq hcubeR
      Tlo GoodLo hTg hbox hbad
    simpa only [a, ite_to_propDec] using h

  -- normalized sum bound
  let Qlo : Finset ℕ → Prop := fun T =>
    ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)
  let x : ℕ → ℝ := fun p => g p / (1 - g p)
  let W : ℕ → ℝ := fun q => ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)
  have hchain_raw := chain_sum_le_normalized D PP hPP g hg Qlo
  have hchain : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
      ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Qlo T),
        ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) *
        (∑ q ∈ PP, x q * (W q)⁻¹ *
          ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
            if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
                D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
                Qlo {a, b, c, d} then
              x a * x b * x c * x d else 0) := by
    simpa only [Qlo, x, W, ite_to_propDec] using hchain_raw
  let PPgood : Finset ℕ := PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
    Real.log p / L < 1 / 3)
  let binOf : ℕ → ℕ := fun p : ℕ =>
    if h : (1 / 45 : ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1 / 3 then
      Classical.choose (exists_binIndex N ρ hρgt hρN h.1 h.2)
    else 0
  have hbin_prop : ∀ p ∈ PPgood, binOf p < N ∧ a (binOf p) ≤ Real.log p / L ∧
      Real.log p / L < a (binOf p + 1) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hd : (1 / 45 : ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1 / 3 := hp'.2
    have hspec := Classical.choose_spec (exists_binIndex N ρ hρgt hρN hd.1 hd.2)
    simpa only [binOf, a, dif_pos hd] using hspec
  have hbin_mem : ∀ p ∈ PPgood, binOf p ∈ Finset.range N := fun p hp =>
    Finset.mem_range.mpr (hbin_prop p hp).1
  have hx_nonneg : ∀ p ∈ PP, 0 ≤ x p := by
    intro p hp
    have := hg p hp
    have hpos : 0 ≤ 1 - g p := by linarith only [this.2]
    exact div_nonneg this.1 (by linarith only [this.2])
  have hW_pos : ∀ q, 0 < W q := by
    intro q
    exact Finset.prod_pos (fun p hp => by
      have := hg p (Finset.mem_filter.mp hp).1; linarith only [this.2])
  have hWinv_nonneg : ∀ q, 0 ≤ (W q)⁻¹ := fun q => inv_nonneg.mpr (hW_pos q).le
  let P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun q a b c d =>
    q ∈ PP ∧ a ∈ PP ∧ b ∈ PP ∧ c ∈ PP ∧ d ∈ PP ∧ q < a ∧ a < b ∧ b < c ∧ c < d ∧
    rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
    D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
    Qlo {a, b, c, d}
  have hP_good : ∀ q u v w zz, P q u v w zz →
      q ∈ PPgood ∧ u ∈ PPgood ∧ v ∈ PPgood ∧ w ∈ PPgood ∧ zz ∈ PPgood ∧
      Tlo (binOf zz) (binOf w) (binOf v) (binOf u) (binOf q) := by
    intro q u v w zz hP
    dsimp [P] at hP
    rcases hP with ⟨hq,ha,hb,hc,hd,hqa,hab,hbc,hcd,hross,hle,hQ⟩
    have hq0 : 0 < q := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP q hq).1.two_le
    have ha0N : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP u ha).1.two_le
    have hb0N : 0 < v := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP v hb).1.two_le
    have hc0N : 0 < w := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP w hc).1.two_le
    have hd0N : 0 < zz := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP zz hd).1.two_le
    have hq0R : (0:ℝ) < q := by exact_mod_cast hq0
    have ha0R : (0:ℝ) < u := by exact_mod_cast ha0N
    have hb0R : (0:ℝ) < v := by exact_mod_cast hb0N
    have hc0R : (0:ℝ) < w := by exact_mod_cast hc0N
    have hd0R : (0:ℝ) < zz := by exact_mod_cast hd0N
    have htb := valid118_t_bounds D hD1 hPP hq ha hb hc hd hqa hab hbc hcd hross hle
    dsimp only at htb
    rcases htb with ⟨hq1,hq2,ha1,ha2,hb1,hb2,hc1,hc2,hd1,hd2⟩
    have hqgood : q ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hq, hq1, hq2⟩
    have hagood : u ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨ha, ha1, ha2⟩
    have hbgood : v ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hb, hb1, hb2⟩
    have hcgood : w ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hc, hc1, hc2⟩
    have hdgood : zz ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hd, hd1, hd2⟩
    have hQlog : Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L < 2 / 3 := by
      have hu0 : (u : ℝ) ≠ 0 := ne_of_gt ha0R
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hprodpos : (0 : ℝ) < ((∏ p ∈ ({u, v, w, zz} : Finset ℕ), p : ℕ) : ℝ) := by
        rw [tailFourHalf_prod_card_four_cast u v w zz hab hbc hcd]
        exact mul_pos (mul_pos (mul_pos ha0R hb0R) hc0R) hd0R
      have hQ' := Real.log_lt_log hprodpos hQ
      rw [tailFourHalf_prod_card_four_cast u v w zz hab hbc hcd] at hQ'
      have hlogprod : Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ)) =
          Real.log u + Real.log v + Real.log w + Real.log zz := by
        rw [Real.log_mul (mul_ne_zero (mul_ne_zero hu0 hv0) hw0) hz0,
          Real.log_mul (mul_ne_zero hu0 hv0) hw0, Real.log_mul hu0 hv0]
      rw [hlogprod, Real.log_rpow hDpos] at hQ'
      have hlt : Real.log u + Real.log v + Real.log w + Real.log zz <
          ((2 : ℝ) / 3) * Real.log D := hQ'
      have hlt2 : (Real.log u + Real.log v + Real.log w + Real.log zz) / L < 2 / 3 := by
        rw [div_lt_iff₀ hLpos]; linarith only [hlt, hLpos]
      have heq : (Real.log u + Real.log v + Real.log w + Real.log zz) / L =
          Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L := by ring
      linarith only [hlt2, heq]
    have hbd := hbin_prop zz hdgood
    have hbc := hbin_prop w hcgood
    have hbb := hbin_prop v hbgood
    have hba := hbin_prop u hagood
    have hbq := hbin_prop q hqgood
    obtain ⟨hbdN, hbda, hbdb⟩ := hbd
    obtain ⟨hbcN, hbca, hbcb⟩ := hbc
    obtain ⟨hbbN, hbba, hbbb⟩ := hbb
    obtain ⟨hbaN, hbaa, hbab⟩ := hba
    obtain ⟨hbqN, hbqa, hbqb⟩ := hbq
    have hord1 : binOf zz ≥ binOf w := by
      by_contra hlt
      have hlt' : binOf zz < binOf w := Nat.lt_of_not_le hlt
      have h2 : Real.log w / L < a (binOf w + 1) := hbcb
      have h3 : a (binOf w) ≤ Real.log w / L := hbca
      have h4 : a (binOf zz + 1) ≤ a (binOf w) := ha_mono _ _ (Nat.succ_le_of_lt hlt')
      have h5 : Real.log zz / L < a (binOf zz + 1) := hbdb
      have h6 : Real.log w / L < Real.log zz / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hc0R (by exact_mod_cast hcd)
      linarith only [h3, h4, h5, h6]
    have hord2 : binOf w ≥ binOf v := by
      by_contra hlt
      have hle : binOf w < binOf v := Nat.lt_of_not_le hlt
      have h2 : Real.log v / L < a (binOf v + 1) := hbbb
      have h3 : Real.log w / L < a (binOf w + 1) := hbcb
      have h4 : a (binOf w + 1) ≤ a (binOf v) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf v) ≤ Real.log v / L := hbba
      have h6 : Real.log v / L < Real.log w / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hb0R (by exact_mod_cast hbc)
      linarith only [h3, h4, h5, h6]
    have hord3 : binOf v ≥ binOf u := by
      by_contra hlt
      have hle : binOf v < binOf u := Nat.lt_of_not_le hlt
      have h2 : Real.log u / L < a (binOf u + 1) := hbab
      have h3 : Real.log v / L < a (binOf v + 1) := hbbb
      have h4 : a (binOf v + 1) ≤ a (binOf u) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf u) ≤ Real.log u / L := hbaa
      have h6 : Real.log u / L < Real.log v / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log ha0R (by exact_mod_cast hab)
      linarith only [h3, h4, h5, h6]
    have hord4 : binOf u ≥ binOf q := by
      by_contra hlt
      have hle : binOf u < binOf q := Nat.lt_of_not_le hlt
      have h2 : Real.log q / L < a (binOf q + 1) := hbqb
      have h3 : Real.log u / L < a (binOf u + 1) := hbab
      have h4 : a (binOf u + 1) ≤ a (binOf q) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf q) ≤ Real.log q / L := hbqa
      have h6 : Real.log q / L < Real.log u / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hq0R (by exact_mod_cast hqa)
      linarith only [h3, h4, h5, h6]
    have hR := (tailFourHalf_rosserUpper118TwoI_card_four D u v w zz hab hbc hcd).mp hross
    have hlogd3 : 3 * (Real.log zz / L) < 1 := by
      have h := Real.log_lt_log (pow_pos hd0R 3) hR.1
      rw [Real.log_pow] at h
      have h' : (3 : ℝ) * Real.log zz < L := by simpa using h
      rw [mul_div_assoc', div_lt_one hLpos]; exact h'
    have hlogb3 : Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) < 1 := by
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hpos : (0 : ℝ) < (v : ℝ)^3 * (w : ℝ) * (zz : ℝ) :=
        mul_pos (mul_pos (pow_pos hb0R 3) hc0R) hd0R
      have h := Real.log_lt_log hpos hR.2
      have e : Real.log ((v : ℝ)^3 * (w : ℝ) * (zz : ℝ)) =
          3 * Real.log v + Real.log w + Real.log zz := by
        rw [Real.log_mul (mul_ne_zero (pow_ne_zero 3 hv0) hw0) hz0,
          Real.log_mul (pow_ne_zero 3 hv0) hw0, Real.log_pow]
        try ring
      rw [e] at h
      have h' : 3 * Real.log v + Real.log w + Real.log zz < L := h
      have e2 : Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) =
          (3 * Real.log v + Real.log w + Real.log zz) / L := by ring
      rw [e2, div_lt_one hLpos]; simpa only [one_mul] using h'
    have hloglow : 1 ≤ Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L +
        3 * (Real.log q / L) := by
      have hu0 : (u : ℝ) ≠ 0 := ne_of_gt ha0R
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hq0' : (q : ℝ) ≠ 0 := ne_of_gt hq0R
      rw [tailFourHalf_prod_card_four_cast u v w zz hab hbc hcd] at hle
      have h := Real.log_le_log hDpos hle
      have huvw : ((u : ℝ) * (v : ℝ) * (w : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hu0 hv0) hw0
      have huvwz : ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ)) ≠ 0 :=
        mul_ne_zero huvw hz0
      have hq3 : (q : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hq0'
      have e : Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ) * (q : ℝ)^3) =
          Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q := by
        rw [Real.log_mul huvwz hq3, Real.log_mul huvw hz0,
          Real.log_mul (mul_ne_zero hu0 hv0) hw0, Real.log_mul hu0 hv0,
          Real.log_pow]
        try ring
      rw [e] at h
      have h' : L ≤ Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q := h
      have e2 : Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L + 3 * (Real.log q / L) =
          (Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q) / L := by ring
      rw [e2, le_div_iff₀ hLpos]; simpa only [one_mul] using h'
    have hda := hbda; have hca := hbca; have hbaa' := hbba; have haa := hbaa; have hqa := hbqa
    refine ⟨hqgood, hagood, hbgood, hcgood, hdgood, ?_⟩
    dsimp [Tlo]
    refine ⟨hord1, hord2, hord3, hord4, ?_, ?_, ?_⟩
    · have hsum1 : a (binOf zz) + a (binOf w) + 3 * a (binOf v) ≤
          Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) := by
        linarith only [hbda, hbca, hbba]
      linarith only [hsum1, hlogb3]
    · have hsum2 : 1 < a (binOf zz + 1) + a (binOf w + 1) + a (binOf v + 1) + a (binOf u + 1) + 3 * a (binOf q + 1) := by
        have hdb := hbdb; have hcb := hbcb; have hbb' := hbbb; have hab' := hbab; have hqb := hbqb
        have hle1 : a (binOf w + 1) ≤ a (binOf zz + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord1)
        have hle2 : a (binOf v + 1) ≤ a (binOf w + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord2)
        have hle3 : a (binOf u + 1) ≤ a (binOf v + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord3)
        have hle4 : a (binOf q + 1) ≤ a (binOf u + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord4)
        -- use t lower bound and t_i < a(bin+1)
        have ht : Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L + 3 * (Real.log q / L) <
            a (binOf zz + 1) + a (binOf w + 1) + a (binOf v + 1) + a (binOf u + 1) + 3 * a (binOf q + 1) := by
          nlinarith only [hbdb, hbcb, hbbb, hbab, hbqb]
        linarith only [ht, hloglow]
      exact hsum2
    · have hsum3 : a (binOf zz) + a (binOf w) + a (binOf v) + a (binOf u) ≤
          Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L := by
        linarith only [hbda, hbca, hbba, hbaa]
      linarith only [hsum3, hQlog]

  -- restrict normalized sum to PPgood and apply five_sum_le_bin_sum
  let NS : ℝ := ∑ q ∈ PP, x q * (W q)⁻¹ *
      ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
            D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
            Qlo {a, b, c, d} then
          x a * x b * x c * x d else 0
  have hsum_restrict : ∀ (F : ℕ → ℝ), (∀ p ∈ PP, p ∉ PPgood → F p = 0) →
      ∑ p ∈ PP, F p = ∑ p ∈ PPgood, F p := by
    intro F hF
    have hfilter : PP.filter (fun p => p ∈ PPgood) = PPgood := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, hp⟩; exact hp
      · intro hp
        have hp' := hp
        simp only [PPgood, Finset.mem_filter] at hp'
        exact ⟨hp'.1, hp⟩
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p hp
    by_cases h : p ∈ PPgood
    · simp [h]
    · simp [h, hF p hp h]
  have hPzero : ∀ q a b c d, P q a b c d → q ∈ PPgood ∧ a ∈ PPgood ∧ b ∈ PPgood ∧ c ∈ PPgood ∧ d ∈ PPgood := by
    intro q a b c d hP
    exact ⟨(hP_good q a b c d hP).1, (hP_good q a b c d hP).2.1, (hP_good q a b c d hP).2.2.1,
      (hP_good q a b c d hP).2.2.2.1, (hP_good q a b c d hP).2.2.2.2.1⟩
  have hNSrew : NS = ∑ q ∈ PP, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
      if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0 := by
    dsimp only [NS]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    apply Finset.sum_congr rfl; intro q hq
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a ha
    by_cases hqa : q < a
    · simp only [hqa, if_true]
      apply Finset.sum_congr rfl; intro b hb
      apply Finset.sum_congr rfl; intro c hc
      apply Finset.sum_congr rfl; intro d hd
      by_cases hcond : a < b ∧ b < c ∧ c < d ∧
          rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
          D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
          Qlo {a, b, c, d}
      · rw [if_pos hcond]
        have hP : P q a b c d := by
          simp only [P]
          exact ⟨hq, ha, hb, hc, hd, hqa, hcond.1, hcond.2.1, hcond.2.2.1,
            hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2⟩
        rw [if_pos hP]
      · rw [if_neg hcond]
        have hP : ¬ P q a b c d := by
          intro hP
          apply hcond
          simp only [P] at hP
          exact ⟨hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1,
            hP.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2⟩
        rw [if_neg hP]
    · simp only [hqa, if_false]
      symm
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      rw [if_neg]
      intro hP
      exact hqa hP.2.2.2.2.2.1
  have hNS_le_good : NS ≤ ∑ q ∈ PPgood, ∑ a ∈ PPgood, ∑ b ∈ PPgood,
      ∑ c ∈ PPgood, ∑ d ∈ PPgood,
        if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0 := by
    rw [hNSrew]
    have h1 : ∑ q ∈ PP, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ q ∈ PPgood, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro q hq hqnot
      apply Finset.sum_eq_zero; intro a ha
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hqnot (hPzero q a b c d hP).1
      simp [this]
    rw [h1]
    apply Finset.sum_le_sum; intro q hq
    have h2 : ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ a ∈ PPgood, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro a ha hanot
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hanot (hPzero q a b c d hP).2.1
      simp [this]
    rw [h2]
    apply Finset.sum_le_sum; intro a ha
    have h3 : ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ b ∈ PPgood, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro b hb hbnot
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hbnot (hPzero q a b c d hP).2.2.1
      simp [this]
    rw [h3]
    apply Finset.sum_le_sum; intro b hb
    have h4 : ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ c ∈ PPgood, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro c hc hcnot
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hcnot (hPzero q a b c d hP).2.2.2.1
      simp [this]
    rw [h4]
    apply Finset.sum_le_sum; intro c hc
    have h5 : ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ d ∈ PPgood,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro d hd hdnot
      have : ¬ P q a b c d := fun hP => hdnot (hPzero q a b c d hP).2.2.2.2
      simp [this]
    rw [h5]
  have hfive := five_sum_le_bin_sum N PPgood binOf hbin_mem
    (fun p => x p) (fun p => x p) (fun p => x p) (fun p => x p)
    (fun q => x q * (W q)⁻¹)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun q hq => mul_nonneg (hx_nonneg q (Finset.mem_filter.mp hq).1) (hWinv_nonneg q))
    P Tlo (fun q a b c d hP => (hP_good q a b c d hP).2.2.2.2.2)
  have hprodcomm : ∀ q a b c d : ℕ,
      (x q * (W q)⁻¹) * (x a * x b * x c * x d) =
        (x q * (W q)⁻¹) * x a * x b * x c * x d := by
      intro q a b c d
      simp only [mul_assoc]
  simp_rw [hprodcomm] at hNS_le_good
  have hNS_bin : NS ≤ ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
      ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if Tlo k1 k2 k3 k4 k5 then
          (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
          (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
          (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
          (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
          (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) else 0 := by
    refine hNS_le_good.trans ?_
    -- hfive has weight order W5 q * W4 a * W3 b * W2 c * W1 d = (x q/Wq)*x a*x b*x c*x d
    simpa only [P, mul_assoc, ite_to_propDec] using hfive
  -- bound bin masses
  let U : ℕ → ℝ := fun k => (1 + ηb) * Real.log ρ
  let U5 : ℕ → ℝ := fun k => ((1 / (2 * a k)) * (1 + K / (a k * L))) * U k
  have hU_nonneg : ∀ k, 0 ≤ U k := by
    intro k; dsimp [U]
    exact mul_nonneg (by linarith only [hηbpos]) (Real.log_nonneg hρgt.le)
  have hU5_nonneg : ∀ k, 0 ≤ U5 k := by
    intro k; dsimp [U5]
    have hA : 0 ≤ 1 / (2 * a k) :=
      div_nonneg (by norm_num) (le_of_lt (mul_pos (by norm_num) (ha_pos k)))
    have hB : 0 ≤ 1 + K / (a k * L) :=
      add_nonneg (by norm_num) (div_nonneg hK.le (le_of_lt (mul_pos (ha_pos k) hLpos)))
    exact mul_nonneg (mul_nonneg hA hB) (hU_nonneg k)
  have hfilt_bin : ∀ k < N,
      PPgood.filter (fun p => binOf p = k) =
        PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
          Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)) := by
    intro k hk
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpG, hbk⟩
      have hpG' := hpG
      rw [show PPgood = PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
        Real.log p / L < 1 / 3) from rfl, Finset.mem_filter] at hpG'
      have hbp := hbin_prop p hpG
      refine ⟨hpG'.1, ?_, ?_⟩
      · rw [← hbk]; exact hbp.2.1
      · rw [← hbk]; exact hbp.2.2
    · rintro ⟨hpPP, hp1, hp2⟩
      have hpow1 : (1 : ℝ) ≤ ρ ^ k := one_le_pow₀ hρgt.le
      have hbase : (1 / 45 : ℝ) ≤ (1 / 45) * ρ ^ k := by nlinarith only [hpow1]
      have hp1' : (1 / 45 : ℝ) ≤ Real.log p / L := le_trans hbase hp1
      have hp2' : Real.log p / L < 1 / 3 := by
        have hlt : Real.log p / L < a (k + 1) := by simpa [a] using hp2
        exact lt_of_lt_of_le hlt (ha_le3 k hk)
      have hpG : p ∈ PPgood := by
        rw [show PPgood = PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
          Real.log p / L < 1 / 3) from rfl, Finset.mem_filter]
        exact ⟨hpPP, hp1', hp2'⟩
      have hbp := hbin_prop p hpG
      refine ⟨hpG, ?_⟩
      apply binIndex_unique ρ hρgt
      · exact ⟨by simpa [a] using hbp.2.1, by simpa [a] using hbp.2.2⟩
      · exact ⟨hp1, hp2⟩
  have hM_le : ∀ k < N,
      (∑ p ∈ PPgood.filter (fun p => binOf p = k), x p) ≤ U k := by
    intro k hk
    have hfilt := hfilt_bin k hk
    rw [hfilt]
    have hb := bin_mass_le hK (le_trans (by norm_num : (2:ℝ)^45 ≤ (2:ℝ)^45) hD45) hρgt hηbpos
      hPP hg hA k (le_trans (by simpa [a] using ha_le3 k hk) (by norm_num : (1/3:ℝ) ≤ 1/3)) hsmall
    simpa [U, x] using hb
  have hMq_le : ∀ k < N,
      (∑ q ∈ PPgood.filter (fun p => binOf p = k), x q * (W q)⁻¹) ≤ U5 k := by
    intro k hk
    have hfilt := hfilt_bin k hk
    rw [hfilt]
    have hsumM := hM_le k hk
    rw [hfilt] at hsumM
    have hterm : ∀ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
          Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)),
        x q * (W q)⁻¹ ≤ x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) := by
      intro q hq
      have hqPP := (Finset.mem_filter.mp hq).1
      have hqbin := (Finset.mem_filter.mp hq).2
      have hxq := hx_nonneg q hqPP
      have hinv := inv_window_log_div_le hK hD1 hPP hg hA hqPP
      have htq : (1 / 45 : ℝ) * ρ ^ k ≤ Real.log q / L := by simpa [a] using hqbin.1
      have htqpos : 0 < Real.log q / L := by
        have hpa : 0 < (1 / 45 : ℝ) * ρ ^ k := by positivity
        linarith only [htq, hpa]
      have h1 : (1 / (2 * (Real.log q / L))) ≤ (1 / (2 * a k)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        simpa only [one_mul, a, mul_assoc, mul_comm, mul_left_comm] using
          (mul_le_mul_of_nonneg_left htq (by norm_num : (0 : ℝ) ≤ 2))
      have h2 : 1 + K / ((Real.log q / L) * L) ≤ 1 + K / (a k * L) := by
        have hden1 : 0 < (Real.log q / L) * L := by positivity
        have hden2 : 0 < a k * L := by have := ha_pos k; positivity
        have hle : a k ≤ Real.log q / L := by simpa [a] using htq
        have hdiv : K / ((Real.log q / L) * L) ≤ K / (a k * L) :=
          div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith only [hle, hLpos])
        linarith only [hdiv]
      have hprodnonneg : 0 ≤ (1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L)) := by positivity
      have hadd : (1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L)) ≤
          (1 / (2 * a k)) * (1 + K / (a k * L)) := by
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      calc x q * (W q)⁻¹ ≤ x q * ((1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L))) := by
            exact mul_le_mul_of_nonneg_left hinv hxq
        _ ≤ x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) :=
            mul_le_mul_of_nonneg_left hadd hxq
    calc (∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
            Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)), x q * (W q)⁻¹)
        ≤ ∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
            Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)),
            x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) := Finset.sum_le_sum hterm
      _ = ((1 / (2 * a k)) * (1 + K / (a k * L))) *
            (∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
              Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)), x q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        exact mul_comm (x q) ((1 / (2 * a k)) * (1 + K / (a k * L)))
      _ ≤ ((1 / (2 * a k)) * (1 + K / (a k * L))) * U k := by
            apply mul_le_mul_of_nonneg_left hsumM
            have := ha_pos k; positivity
      _ = U5 k := rfl

  have hbin_sum_le2 : NS ≤ (1 + η0) *
      (FA + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) := by
    let BI : ℕ → ℝ := fun k => (1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
      (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹)
    have hBI_nonneg : ∀ k, 0 ≤ BI k := by
      intro k
      have hlog4 : (0 : ℝ) ≤ (Real.log ρ) ^ 4 := by positivity
      have hle : ((1 / 45 : ℝ) * ρ ^ k)⁻¹ ≥ ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹ := by
        have hApos : 0 < (1 / 45 : ℝ) * ρ ^ k := by
          exact mul_pos (by norm_num) (pow_pos hρpos k)
        have hAB : (1 / 45 : ℝ) * ρ ^ k ≤ (1 / 45 : ℝ) * ρ ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρgt.le (Nat.le_succ k)) (by norm_num)
        exact inv_anti₀ hApos hAB
      dsimp [BI]
      exact mul_nonneg (mul_nonneg (by norm_num) hlog4) (sub_nonneg.mpr hle)
    have hscalepoint : ∀ k < N,
        U k * U k * U k * U k * U5 k ≤ (1 + η0) * BI k := by
      intro k hk
      have hak : 0 < a k := ha_pos k
      have hratio : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρpos
      have hC5 : Real.log ρ / (1 - 1 / ρ) ≤ 1 + δ := by
        have h1ρ : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp
        rw [h1ρ, div_div_eq_mul_div, div_le_iff₀ (by positivity : 0 < ρ - 1)]
        nlinarith only [hρle, hratio, hρgt]
      have hKrel : K / (a k * L) ≤ 45 * K / L := by
        have hage : (1 / 45 : ℝ) ≤ a k := by dsimp [a]; exact ha_mono 0 k (Nat.zero_le k) |> fun h => by simpa [a] using h
        have hden1 : 0 < a k * L := by have := ha_pos k; positivity
        have hden2 : 0 < (1/45 : ℝ) * L := by positivity
        calc K / (a k * L) ≤ K / ((1 / 45 : ℝ) * L) :=
              div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith only [hage, hLpos])
          _ = 45 * K / L := by field_simp
      have hfac : U k * U k * U k * U k * U5 k =
          (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L)) := by
        dsimp [U, U5]; field_simp [hak.ne']
      rw [hfac]
      have hBIeq : BI k = (1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ)) := by
        dsimp [BI, a]
        have hk2 : (1 / 45 : ℝ) * ρ ^ (k + 1) = ρ * ((1 / 45 : ℝ) * ρ ^ k) := by rw [pow_succ]; ring
        rw [hk2]
        have hne : ((1 / 45 : ℝ) * ρ ^ k) ≠ 0 := by positivity
        field_simp [hne]
      rw [hBIeq]
      have hlogpos : 0 < Real.log ρ := Real.log_pos hρgt
      have hprod_nonneg : 0 ≤ (1 + η0) := by linarith only [hη0pos]
      have hBInn := hBI_nonneg k
      have hstep : (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L)) ≤
          ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
            ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by
        have h1 : 1 + K / (a k * L) ≤ 1 + ηb := by linarith only [hKrel, h45K]
        have h2 : Real.log ρ / (1 - 1 / ρ) ≤ 1 + δ := hC5
        have hkpos : 0 < a k := hak
        have hdenpos : 0 < a k * (1 - 1 / ρ) := by
          have : 0 < 1 - 1 / ρ := by
            rw [sub_pos]; exact (div_lt_one hρpos).mpr hρgt
          positivity
        calc (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L))
            = ((1 + ηb) ^ 5 * (1 + K / (a k * L))) *
                ((Real.log ρ) ^ 4 / (2 * a k)) * Real.log ρ := by ring
          _ ≤ ((1 + ηb) ^ 5 * (1 + ηb)) * ((Real.log ρ) ^ 4 / (2 * a k)) * Real.log ρ := by
                have hLL : 0 ≤ (Real.log ρ) ^ 4 / (2 * a k) := by positivity
                have hRL : 0 ≤ Real.log ρ := hlogpos.le
                gcongr
          _ ≤ ((1 + ηb) ^ 5 * (1 + ηb)) * ((Real.log ρ) ^ 4 / (2 * a k)) *
                ((1 - 1 / ρ) * (1 + δ)) := by
                have hposden : 0 < 1 - 1 / ρ := by
                  rw [sub_pos]; exact (div_lt_one hρpos).mpr hρgt
                have hA' : Real.log ρ ≤ (1 - 1 / ρ) * (1 + δ) := by
                  calc Real.log ρ = (1 - 1 / ρ) * (Real.log ρ / (1 - 1 / ρ)) :=
                        (mul_div_cancel₀ (Real.log ρ) hposden.ne').symm
                    _ ≤ (1 - 1 / ρ) * (1 + δ) := mul_le_mul_of_nonneg_left h2 hposden.le
                have hB : 0 ≤ (1 + ηb) ^ 5 * (1 + ηb) * ((Real.log ρ) ^ 4 / (2 * a k)) := by
                  have h1 : 0 ≤ (1 + ηb) ^ 5 := pow_nonneg (by linarith only [hηbpos]) 5
                  have h2 : 0 ≤ (1 + ηb) := by linarith only [hηbpos]
                  have h3 : 0 ≤ (Real.log ρ) ^ 4 / (2 * a k) :=
                    div_nonneg (pow_nonneg hlogpos.le 4)
                      (le_of_lt (mul_pos (by norm_num) (ha_pos k)))
                  exact mul_nonneg (mul_nonneg h1 h2) h3
                exact mul_le_mul_of_nonneg_left hA' hB
          _ = ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
                ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by ring
      calc (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L))
          ≤ ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
              ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := hstep
        _ ≤ (1 + η0) * ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by
            have hle : (1 + ηb) ^ 5 * (1 + ηb) * (1 + δ) ≤ 1 + η0 := hscale
            have hR1 : 0 ≤ (1 / a k) := by
              exact div_nonneg (by norm_num) (ha_pos k).le
            have hR2 : 0 ≤ 1 - 1 / ρ := by
              rw [sub_nonneg]; exact (div_le_one hρpos).mpr hρgt.le
            have hR : 0 ≤ (1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ)) :=
              mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlogpos.le 4))
                (mul_nonneg hR1 hR2)
            exact mul_le_mul_of_nonneg_right hle hR
    have hstep_sum : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if Tlo k1 k2 k3 k4 k5 then
            (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
            (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
            (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
            (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
            (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) else 0)
        ≤ ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if Tlo k1 k2 k3 k4 k5 then (1 + η0) * BI k5 else 0 := by
      apply Finset.sum_le_sum; intro k1 hk1
      apply Finset.sum_le_sum; intro k2 hk2
      apply Finset.sum_le_sum; intro k3 hk3
      apply Finset.sum_le_sum; intro k4 hk4
      apply Finset.sum_le_sum; intro k5 hk5
      rw [Finset.mem_range] at hk1 hk2 hk3 hk4 hk5
      by_cases hT : Tlo k1 k2 k3 k4 k5
      · rw [if_pos hT, if_pos hT]
        have hm1 := hM_le k1 hk1; have hm2 := hM_le k2 hk2
        have hm3 := hM_le k3 hk3; have hm4 := hM_le k4 hk4
        have hm5 := hMq_le k5 hk5
        have hp1 : 0 ≤ U k1 := hU_nonneg k1
        have hp2 : 0 ≤ U k2 := hU_nonneg k2
        have hp3 : 0 ≤ U k3 := hU_nonneg k3
        have hp4 : 0 ≤ U k4 := hU_nonneg k4
        have hp5 : 0 ≤ U5 k5 := hU5_nonneg k5
        have s1 : 0 ≤ (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s2 : 0 ≤ (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s3 : 0 ≤ (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s4 : 0 ≤ (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s5 : 0 ≤ (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) := Finset.sum_nonneg (fun q hq => mul_nonneg (hx_nonneg q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (hWinv_nonneg q))
        have hprodlev : (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
            (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
            (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
            (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
            (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹)
            ≤ U k1 * U k2 * U k3 * U k4 * U5 k5 := by
          have h12 := mul_le_mul hm1 hm2 s2 (le_trans s1 hm1)
          have h123 := mul_le_mul h12 hm3 s3 (mul_nonneg hp1 hp2)
          have h1234 := mul_le_mul h123 hm4 s4 (mul_nonneg (mul_nonneg hp1 hp2) hp3)
          have h12345 := mul_le_mul h1234 hm5 s5
            (mul_nonneg (mul_nonneg (mul_nonneg hp1 hp2) hp3) hp4)
          simpa only [mul_assoc] using h12345
        have hsc := hscalepoint k5 hk5
        exact hprodlev.trans hsc
      · rw [if_neg hT, if_neg hT]
    calc NS ≤ _ := hNS_bin
      _ ≤ _ := hstep_sum
      _ = (1 + η0) * ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
          ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
            if Tlo k1 k2 k3 k4 k5 then BI k5 else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k1 hk1
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k2 hk2
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k3 hk3
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k4 hk4
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k5 hk5
          by_cases hT : Tlo k1 k2 k3 k4 k5
          · rw [if_pos hT, if_pos hT]
          · rw [if_neg hT, if_neg hT]; ring
      _ ≤ (1 + η0) * (FA + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) := by
          apply mul_le_mul_of_nonneg_left ?_ (by linarith only [hη0pos])
          simpa only [BI] using hbin_sum_le
  have hgrid_le : 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := by
    have hlog15pos : 0 < Real.log 15 := Real.log_pos (by norm_num)
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN1
    have hlogρpos : 0 < Real.log ρ := Real.log_pos hρgt
    have hpow : (Real.log ρ) ^ 4 = (Real.log 15) ^ 4 / (N : ℝ) ^ 4 := by
      rw [hlogρ, div_pow]
    have hNge' : 2 * Real.log 15 / δ ≤ (N : ℝ) := hNge
    have h1 : (N : ℝ) ^ 3 * (Real.log ρ) ^ 4 ≤ (Real.log 15) ^ 3 * δ / 2 := by
      rw [hpow]
      field_simp [hNpos.ne']
      have hposδ : 0 < δ := hδpos
      have hmul := (div_le_iff₀ hposδ).mp hNge'
      nlinarith only [hmul, hlog15pos, hNpos, hδpos]
    have h2 : 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤
        148 * 21 * ((Real.log 15) ^ 3 * δ / 2) := by
      calc 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)
          = 148 * 21 * ((N : ℝ) ^ 3 * (Real.log ρ) ^ 4) := by ring
        _ ≤ 148 * 21 * ((Real.log 15) ^ 3 * δ / 2) := by
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 148 * 21 * ((Real.log 15) ^ 3 * δ / 2) ≤ Cgrid * δ := by
      dsimp [Cgrid]
      have hlog15nn : 0 ≤ Real.log 15 := (Real.log_pos (by norm_num : (1:ℝ) < 15)).le
      have hlog153 : 0 ≤ (Real.log 15) ^ 3 := by positivity
      have hδnn : 0 ≤ δ := le_of_lt hδpos
      nlinarith only [hlog153, hδnn]
    linarith only [h2, h3, hCgridδ]
  have hNS_final : NS ≤ FA + ε / 4 := by
    have h := hbin_sum_le2
    have hgrid : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := by
      have h148 : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤
          148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
        have hnonneg : 0 ≤ (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
          have hlog : 0 ≤ Real.log ρ := Real.log_pos hρgt |>.le
          positivity
        nlinarith only [hnonneg]
      linarith only [hgrid_le, h148]
    have heq : (1 + η0) * (FA + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) ≤ FA + ε / 4 := by
      have h1 : η0 * FA ≤ ε / 256 := le_trans (mul_le_mul_of_nonneg_left (le_abs_self FA) (le_of_lt hη0pos)) hη0FA
      have h2 : η0 * (142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) ≤ ε / 256 := by
        have hnonneg : 0 ≤ 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
          have hlog : 0 ≤ Real.log ρ := Real.log_pos hρgt |>.le
          positivity
        have hle : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := hgrid
        nlinarith only [hη0le, hnonneg, hε, hle, hη0pos]
      linarith only [h1, h2, hgrid, hη0pos, hε]
    exact h.trans heq
  have hV_nonneg : 0 ≤ ∏ p ∈ PP, (1 - g p) :=
    Finset.prod_nonneg (fun p hp => by have := hg p hp; linarith only [this.2])
  calc (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
          ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) * NS := by
        simpa only [NS, Qlo] using hchain
    _ ≤ (∏ p ∈ PP, (1 - g p)) * (FA + ε / 4) :=
        mul_le_mul_of_nonneg_left hNS_final hV_nonneg


open Classical in
/-- LEAF: Bound the contribution of the rank-five chains whose four selected primes multiply to a number at least D to the two thirds power by the high-product part of the model integral, using a quarter of epsilon. -/
theorem leaf118Four_high_product_half (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    let FB : ℝ := (1 / 2) *
      (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
        if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
            3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
            1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
            ¬ (t1 + t2 + t3 + t4 < 2 / 3) then
          (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
        else 0);
    ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ,
      (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) →
      ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) →
      (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D →
        ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤
          Real.log z' / Real.log w * (1 + K / Real.log w)) →
      ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
            ∏ p ∈ T, g p ≤
        (∏ p ∈ PP, (1 - g p)) * (FB + ε / 4) := by
  dsimp only
  set FB : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
          ¬ (t1 + t2 + t3 + t4 < 2 / 3) then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFBdef
  let Cgrid : ℝ := 40000 * (Real.log 15) ^ 3 + 1
  have hCgrid_pos : 0 < Cgrid := by dsimp [Cgrid]; positivity
  let η0 : ℝ := min (1 / 2) (ε / (256 * (|FB| + 1)))
  have hη0pos : 0 < η0 := by
    apply lt_min; norm_num; positivity
  have hη0le : η0 ≤ 1 / 2 := min_le_left _ _
  have hη0eq : η0 ≤ ε / (256 * (|FB| + 1)) := min_le_right _ _
  have hη0FB : η0 * |FB| ≤ ε / 256 := by
    have hden : 0 < |FB| + 1 := by positivity
    have h1 : η0 * |FB| ≤ (ε / (256 * (|FB| + 1))) * |FB| :=
      mul_le_mul_of_nonneg_right hη0eq (abs_nonneg FB)
    have h2 : (ε / (256 * (|FB| + 1))) * |FB| ≤ ε / 256 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg FB, hε]
    linarith
  let δ : ℝ := min (1 / 2) (min (1 / 90) (min (η0 / 40) (ε / (256 * (Cgrid + 1)))))
  have hδpos : 0 < δ := by
    apply lt_min; norm_num
    apply lt_min; norm_num
    apply lt_min <;> positivity
  have hδhalf : δ ≤ 1 / 2 := min_le_left _ _
  have hδ90 : δ ≤ 1 / 90 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδη : δ ≤ η0 / 40 := le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδε : δ ≤ ε / (256 * (Cgrid + 1)) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have hδle : δ ≤ 1 / 2 := hδhalf
  have hCgridδ : Cgrid * δ ≤ ε / 256 := by
    have h1 : Cgrid * δ ≤ Cgrid * (ε / (256 * (Cgrid + 1))) :=
      mul_le_mul_of_nonneg_left hδε hCgrid_pos.le
    have h2 : Cgrid * (ε / (256 * (Cgrid + 1))) ≤ ε / 256 := by
      have hdiv : Cgrid / (Cgrid + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have heq : Cgrid * (ε / (256 * (Cgrid + 1))) =
          (Cgrid / (Cgrid + 1)) * (ε / 256) := by field_simp
      rw [heq]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hdiv (by positivity : (0 : ℝ) ≤ ε / 256)
    linarith
  obtain ⟨N, ρ, hN1, hρgt, hρle, hρN, hlogρ, hNge, hNub⟩ :=
    exists_geometric_grid δ hδpos hδhalf
  have hρpos : 0 < ρ := by linarith
  have hδρlt : ρ - 1 < 1 / 45 := by linarith
  let ηb : ℝ := min (1 / 2) (η0 / 100)
  have hηbpos : 0 < ηb := by apply lt_min; norm_num; positivity
  have hηble1 : ηb ≤ 1 / 2 := min_le_left _ _
  have hηb2 : ηb ≤ η0 / 100 := min_le_right _ _
  obtain ⟨Dbin, hDbin45, hDbin⟩ := bin_mass_eventually (K := K) (ρ := ρ) (ηb := ηb) hK hρgt hηbpos
  let D0 : ℝ := max (max Dbin ((2 : ℝ) ^ 45))
    (Real.exp (max 1 (45 * K / ηb + 1)))
  refine ⟨D0, fun D hD PP hPP g hg hA => ?_⟩
  have hDbin_le : Dbin ≤ D := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hD)
  have hD45 : (2 : ℝ) ^ 45 ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hD)
  have hDexp : Real.exp (max 1 (45 * K / ηb + 1)) ≤ D := le_trans (le_max_right _ _) hD
  have hD1 : 1 < D := by
    have : (2 : ℝ) ^ 45 ≥ 2 := by norm_num
    linarith
  have hDpos : (0 : ℝ) < D := by linarith
  let L : ℝ := Real.log D
  have hLpos : 0 < L := Real.log_pos hD1
  have hLge : max 1 (45 * K / ηb + 1) ≤ L := by
    dsimp [L]
    have hmaxeq : max 1 (45 * K / ηb + 1) =
        Real.log (Real.exp (max 1 (45 * K / ηb + 1))) := by rw [Real.log_exp]
    rw [hmaxeq]
    exact Real.log_le_log (Real.exp_pos _) hDexp
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hLge
  have h45K : 45 * K / L ≤ ηb := by
    have hle : 45 * K / ηb ≤ L := by
      have h := le_max_right (1 : ℝ) (45 * K / ηb + 1)
      linarith only [hLge, h]
    have hmul := (div_le_iff₀ hηbpos).mp hle
    rw [div_le_iff₀ hLpos]
    nlinarith only [hmul]
  have hsmall := hDbin D hDbin_le
  have hδ0 : 0 ≤ δ := le_of_lt hδpos
  have hscale : (1 + ηb) ^ 5 * (1 + ηb) * (1 + δ) ≤ 1 + η0 := by
    have hK'pos : 0 < ηb * L / 45 := by positivity
    have h45' : 45 * (ηb * L / 45) / L ≤ ηb := by
      have hLne : L ≠ 0 := hLpos.ne'
      field_simp [hLne]; ring_nf; linarith
    have hEq : 45 * (ηb * L / 45) / L = ηb := by
      have hLne : L ≠ 0 := hLpos.ne'
      field_simp [hLne]
    simpa only [hEq] using grid_scale_le hη0pos hη0le hηbpos hηb2 hδη hδ0 hK'pos hLpos h45'
  -- define FB as region integral
  set Rlow : Set (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) := {z |
    0 < z.2.2.2.2 ∧ z.2.2.2.2 < z.2.2.2.1 ∧ z.2.2.2.1 < z.2.2.1 ∧
    z.2.2.1 < z.2.1 ∧ z.2.1 < z.1 ∧ z.1 < 1 / 2 ∧ 3 * z.1 < 1 ∧
    z.1 + z.2.1 + 3 * z.2.2.1 < 1 ∧
    1 < z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 + 3 * z.2.2.2.2 ∧
    ¬ (z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1 < 2 / 3)} with hRlow
  have hRmeas : MeasurableSet Rlow := by
    rw [hRlow]
    simp only [Set.setOf_and]
    repeat' apply MeasurableSet.inter
    all_goals first
      | exact measurableSet_lt (by fun_prop) (by fun_prop)
      | exact measurableSet_le (by fun_prop) (by fun_prop)
      | simpa only [Set.compl_setOf] using
          (measurableSet_lt
            (f := fun z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) =>
              z.1 + z.2.1 + z.2.2.1 + z.2.2.2.1)
            (g := fun _ : ℝ × (ℝ × (ℝ × (ℝ × ℝ))) => (2 / 3 : ℝ))
            (by fun_prop) (by fun_prop)).compl
  have hcubeR : ∀ z ∈ Rlow, (1 / 45 : ℝ) < z.1 ∧ z.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.1 ∧ z.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.1 ∧ z.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.1 ∧ z.2.2.2.1 < 1 / 3 ∧
      (1 / 45 : ℝ) < z.2.2.2.2 ∧ z.2.2.2.2 < 1 / 3 := by
    intro z hz
    rw [hRlow] at hz
    simp only [Set.mem_setOf_eq] at hz
    rcases hz with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    exact leaf118_region_mem_cube ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  let raw : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ := fun z =>
    (1 / 2 : ℝ) * (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹
  let lam : (ℝ × (ℝ × (ℝ × (ℝ × ℝ)))) → ℝ := fun z =>
    @ite ℝ (z ∈ Rlow) (Classical.propDecidable _) (raw z) 0
  have hintR : MeasureTheory.Integrable lam MeasureTheory.volume :=
    integrable_cube_piece Rlow hRmeas hcubeR
  have hFBeq : FB = ∫ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      @ite ℝ (z ∈ Rlow) (Classical.propDecidable _)
        ((1 / 2 : ℝ) * (z.1 * z.2.1 * z.2.2.1 * z.2.2.2.1 * z.2.2.2.2 ^ 2)⁻¹) 0
      ∂MeasureTheory.volume := by
    change FB = ∫ z, lam z
    rw [hFBdef]
    have hFub := integrate_prod5 lam hintR
    rw [hFub]
    simp_rw [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t1
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t2
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t3
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t4
    apply MeasureTheory.integral_congr_ae
    filter_upwards with t5
    simp only [lam, raw, hRlow, Set.mem_setOf_eq, Prod.fst, Prod.snd]
    split_ifs <;> ring

  let a : ℕ → ℝ := fun k => (1 / 45 : ℝ) * ρ ^ k
  have ha_pos : ∀ k, 0 < a k := by intro k; dsimp [a]; positivity
  have ha_succ : ∀ k, a (k + 1) = ρ * a k := by
    intro k; dsimp [a]; rw [pow_succ]; ring
  have ha_mono : ∀ i j, i ≤ j → a i ≤ a j := by
    intro i j hij
    dsimp [a]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρgt.le hij) (by norm_num)
  have ha_lt : ∀ i j, i < j → a i < a j := by
    intro i j hij
    dsimp [a]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hρgt hij) (by norm_num)
  have haN : a N = 1 / 3 := by
    dsimp [a]; rw [hρN]; norm_num
  have ha_le3 : ∀ k < N, a (k + 1) ≤ 1 / 3 := by
    intro k hk
    rw [← haN]
    exact ha_mono (k + 1) N (Nat.succ_le_of_lt hk)
  let Tlo : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun k1 k2 k3 k4 k5 =>
    k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
    a k1 + a k2 + 3 * a k3 < 1 ∧
    1 < a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) + 3 * a (k5 + 1) ∧
    2 / 3 < a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1)
  let GoodLo : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun k1 k2 k3 k4 k5 =>
    k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5 ∧
    a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) ≤ 1 ∧
    1 ≤ a k1 + a k2 + a k3 + a k4 + 3 * a k5 ∧
    2 / 3 ≤ a k1 + a k2 + a k3 + a k4
  have hbs1 : ∀ k1 k2 k3, a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) =
      ρ * (a k1 + a k2 + 3 * a k3) := by
    intro k1 k2 k3; rw [ha_succ k1, ha_succ k2, ha_succ k3]; ring
  have hbs2 : ∀ k1 k2 k3 k4 k5, a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) +
      3 * a (k5 + 1) = ρ * (a k1 + a k2 + a k3 + a k4 + 3 * a k5) := by
    intro k1 k2 k3 k4 k5
    rw [ha_succ k1, ha_succ k2, ha_succ k3, ha_succ k4, ha_succ k5]; ring
  have hbs3 : ∀ k1 k2 k3 k4, a (k1 + 1) + a (k2 + 1) + a (k3 + 1) + a (k4 + 1) =
      ρ * (a k1 + a k2 + a k3 + a k4) := by
    intro k1 k2 k3 k4
    rw [ha_succ k1, ha_succ k2, ha_succ k3, ha_succ k4]; ring
  have hTg : ∀ k1 k2 k3 k4 k5, GoodLo k1 k2 k3 k4 k5 → Tlo k1 k2 k3 k4 k5 := by
    intro k1 k2 k3 k4 k5 h
    dsimp [GoodLo] at h
    rcases h with ⟨h12,h23,h34,h45,hup,hlo,htop⟩
    refine ⟨le_of_lt h12, le_of_lt h23, le_of_lt h34, le_of_lt h45, ?_, ?_, ?_⟩
    · have hpos : 0 < a k1 + a k2 + 3 * a k3 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; positivity
      rw [hbs1 k1 k2 k3] at hup
      nlinarith only [hup, hρgt, hpos]
    · have hpos : 0 < a k1 + a k2 + a k3 + a k4 + 3 * a k5 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3
        have := ha_pos k4; have := ha_pos k5; positivity
      rw [hbs2 k1 k2 k3 k4 k5]
      nlinarith only [hlo, hρgt, hpos]
    · have hpos : 0 < a k1 + a k2 + a k3 + a k4 := by
        have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; have := ha_pos k4
        positivity
      rw [hbs3 k1 k2 k3 k4]
      nlinarith only [htop, hρgt, hpos]
  have hbox : ∀ k1 k2 k3 k4 k5, k1 < N → k2 < N → k3 < N → k4 < N → k5 < N →
      GoodLo k1 k2 k3 k4 k5 →
      ∀ z : ℝ × (ℝ × (ℝ × (ℝ × ℝ))),
      (1 / 45 : ℝ) * ρ ^ k1 < z.1 ∧ z.1 < (1 / 45 : ℝ) * ρ ^ (k1 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k2 < z.2.1 ∧ z.2.1 < (1 / 45 : ℝ) * ρ ^ (k2 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k3 < z.2.2.1 ∧ z.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k3 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k4 < z.2.2.2.1 ∧ z.2.2.2.1 < (1 / 45 : ℝ) * ρ ^ (k4 + 1) ∧
      (1 / 45 : ℝ) * ρ ^ k5 < z.2.2.2.2 ∧ z.2.2.2.2 < (1 / 45 : ℝ) * ρ ^ (k5 + 1) → z ∈ Rlow := by
    intro k1 k2 k3 k4 k5 hk1 hk2 hk3 hk4 hk5 hG z hz
    dsimp [GoodLo] at hG
    rcases hG with ⟨h12,h23,h34,h45,hup,hlo,htop⟩
    dsimp [a] at hup hlo htop
    rcases hz with ⟨h1a,h1b,h2a,h2b,h3a,h3b,h4a,h4b,h5a,h5b⟩
    rw [hRlow]
    simp only [Set.mem_setOf_eq]
    have h12le : k2 + 1 ≤ k1 := Nat.succ_le_of_lt h12
    have h23le : k3 + 1 ≤ k2 := Nat.succ_le_of_lt h23
    have h34le : k4 + 1 ≤ k3 := Nat.succ_le_of_lt h34
    have h45le : k5 + 1 ≤ k4 := Nat.succ_le_of_lt h45
    have hpow1 : ρ ^ (k2 + 1) ≤ ρ ^ k1 := pow_le_pow_right₀ hρgt.le h12le
    have hpow2 : ρ ^ (k3 + 1) ≤ ρ ^ k2 := pow_le_pow_right₀ hρgt.le h23le
    have hpow3 : ρ ^ (k4 + 1) ≤ ρ ^ k3 := pow_le_pow_right₀ hρgt.le h34le
    have hpow4 : ρ ^ (k5 + 1) ≤ ρ ^ k4 := pow_le_pow_right₀ hρgt.le h45le
    have hc1 : (1/45:ℝ)*ρ^(k2+1) ≤ (1/45)*ρ^k1 := by gcongr
    have hc2 : (1/45:ℝ)*ρ^(k3+1) ≤ (1/45)*ρ^k2 := by gcongr
    have hc3 : (1/45:ℝ)*ρ^(k4+1) ≤ (1/45)*ρ^k3 := by gcongr
    have hc4 : (1/45:ℝ)*ρ^(k5+1) ≤ (1/45)*ρ^k4 := by gcongr
    have hk1le : (1/45:ℝ)*ρ^(k1+1) ≤ 1 / 3 := by
      simpa [a] using ha_le3 k1 hk1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ha5 : 0 < (1/45:ℝ)*ρ^k5 := by positivity
      linarith only [ha5, h5a]
    · linarith only [h5b, hc4, h4a]
    · linarith only [h4b, hc3, h3a]
    · linarith only [h3b, hc2, h2a]
    · linarith only [h2b, hc1, h1a]
    · linarith only [h1b, hk1le]
    · linarith only [h1b, hk1le]
    · linarith only [h1b, h2b, h3b, hup]
    · linarith only [h1a, h2a, h3a, h4a, h5a, hlo]
    · exact not_lt.mpr (by linarith only [h1a, h2a, h3a, h4a, htop])
  -- derive bad implication
  have hbad : ∀ k1 k2 k3 k4 k5, Tlo k1 k2 k3 k4 k5 → ¬GoodLo k1 k2 k3 k4 k5 →
      ((1 / ρ < a k1 + (a k2 + 3 * a k3) ∧ a k1 + (a k2 + 3 * a k3) ≤ 1) ∨
       (1 / ρ < a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ∧
         a k1 + (a k2 + a k3 + a k4 + 3 * a k5) ≤ 1) ∨
       (2 / (3 * ρ) < a k1 + (a k2 + a k3 + a k4) ∧
         a k1 + (a k2 + a k3 + a k4) ≤ 2 / 3) ∨
       (k1 ≥ k2 ∧ k2 ≥ k3 ∧ k3 ≥ k4 ∧ k4 ≥ k5 ∧
         ¬ (k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5))) := by
    intro k1 k2 k3 k4 k5 hT hNG
    dsimp [Tlo] at hT
    rcases hT with ⟨hk12,hk23,hk34,hk45,hupT,hloT,htopT⟩
    by_cases hstrict : k1 > k2 ∧ k2 > k3 ∧ k3 > k4 ∧ k4 > k5
    · rcases hstrict with ⟨hs12,hs23,hs34,hs45⟩
      by_cases hup : a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) ≤ 1
      · by_cases hlow : 1 ≤ a k1 + a k2 + a k3 + a k4 + 3 * a k5
        · by_cases htop : (2 : ℝ) / 3 ≤ a k1 + a k2 + a k3 + a k4
          · exfalso; apply hNG; dsimp [GoodLo]
            exact ⟨hs12,hs23,hs34,hs45,hup,hlow,htop⟩
          · right; right; left
            have htop' : (2 / 3 : ℝ) < ρ * (a k1 + a k2 + a k3 + a k4) := by
              rw [hbs3 k1 k2 k3 k4] at htopT
              exact htopT
            constructor
            · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ρ)]; nlinarith only [htop']
            · simpa only [add_assoc] using le_of_lt (not_le.mp htop)
        · right; left
          have hlt : a k1 + a k2 + a k3 + a k4 + 3 * a k5 < 1 := lt_of_not_ge hlow
          have hpos : 0 < a k1 + a k2 + a k3 + a k4 + 3 * a k5 := by
            have := ha_pos k1; have := ha_pos k2; have := ha_pos k3
            have := ha_pos k4; have := ha_pos k5; positivity
          rw [hbs2 k1 k2 k3 k4 k5] at hloT
          constructor
          · rw [div_lt_iff₀ hρpos]; nlinarith only [hloT]
          · simpa only [add_assoc] using le_of_lt hlt
      · left
        have hgt : 1 < a (k1 + 1) + a (k2 + 1) + 3 * a (k3 + 1) := lt_of_not_ge hup
        have hpos : 0 < a k1 + a k2 + 3 * a k3 := by
          have := ha_pos k1; have := ha_pos k2; have := ha_pos k3; positivity
        rw [hbs1 k1 k2 k3] at hgt
        constructor
        · rw [div_lt_iff₀ hρpos]; nlinarith only [hgt]
        · simpa only [add_assoc] using le_of_lt hupT
    · right; right; right
      exact ⟨hk12,hk23,hk34,hk45,hstrict⟩
  have hbin_sum_le : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
      ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if Tlo k1 k2 k3 k4 k5 then
          ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
            (((1 / 45 : ℝ) * ρ ^ k5)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k5 + 1))⁻¹)) else 0)
      ≤ FB + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
    have h := bin_sum_le_region N ρ hρgt hδρlt hρN Rlow hRmeas FB hFBeq hcubeR
      Tlo GoodLo hTg hbox hbad
    simpa only [a, ite_to_propDec] using h

  -- normalized sum bound
  let Qlo : Finset ℕ → Prop := fun T =>
    ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))
  let x : ℕ → ℝ := fun p => g p / (1 - g p)
  let W : ℕ → ℝ := fun q => ∏ p ∈ PP.filter (fun p => q ≤ p), (1 - g p)
  have hchain_raw := chain_sum_le_normalized D PP hPP g hg Qlo
  have hchain : (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
      ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧ Qlo T),
        ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) *
        (∑ q ∈ PP, x q * (W q)⁻¹ *
          ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
            if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
                D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
                Qlo {a, b, c, d} then
              x a * x b * x c * x d else 0) := by
    simpa only [Qlo, x, W, ite_to_propDec] using hchain_raw
  let PPgood : Finset ℕ := PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
    Real.log p / L < 1 / 3)
  let binOf : ℕ → ℕ := fun p : ℕ =>
    if h : (1 / 45 : ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1 / 3 then
      Classical.choose (exists_binIndex N ρ hρgt hρN h.1 h.2)
    else 0
  have hbin_prop : ∀ p ∈ PPgood, binOf p < N ∧ a (binOf p) ≤ Real.log p / L ∧
      Real.log p / L < a (binOf p + 1) := by
    intro p hp
    have hp' := Finset.mem_filter.mp hp
    have hd : (1 / 45 : ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1 / 3 := hp'.2
    have hspec := Classical.choose_spec (exists_binIndex N ρ hρgt hρN hd.1 hd.2)
    simpa only [binOf, a, dif_pos hd] using hspec
  have hbin_mem : ∀ p ∈ PPgood, binOf p ∈ Finset.range N := fun p hp =>
    Finset.mem_range.mpr (hbin_prop p hp).1
  have hx_nonneg : ∀ p ∈ PP, 0 ≤ x p := by
    intro p hp
    have := hg p hp
    have hpos : 0 ≤ 1 - g p := by linarith only [this.2]
    exact div_nonneg this.1 (by linarith only [this.2])
  have hW_pos : ∀ q, 0 < W q := by
    intro q
    exact Finset.prod_pos (fun p hp => by
      have := hg p (Finset.mem_filter.mp hp).1; linarith only [this.2])
  have hWinv_nonneg : ∀ q, 0 ≤ (W q)⁻¹ := fun q => inv_nonneg.mpr (hW_pos q).le
  let P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop := fun q a b c d =>
    q ∈ PP ∧ a ∈ PP ∧ b ∈ PP ∧ c ∈ PP ∧ d ∈ PP ∧ q < a ∧ a < b ∧ b < c ∧ c < d ∧
    rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
    D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
    Qlo {a, b, c, d}
  have hP_good : ∀ q u v w zz, P q u v w zz →
      q ∈ PPgood ∧ u ∈ PPgood ∧ v ∈ PPgood ∧ w ∈ PPgood ∧ zz ∈ PPgood ∧
      Tlo (binOf zz) (binOf w) (binOf v) (binOf u) (binOf q) := by
    intro q u v w zz hP
    dsimp [P] at hP
    rcases hP with ⟨hq,ha,hb,hc,hd,hqa,hab,hbc,hcd,hross,hle,hQ⟩
    have hq0 : 0 < q := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP q hq).1.two_le
    have ha0N : 0 < u := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP u ha).1.two_le
    have hb0N : 0 < v := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP v hb).1.two_le
    have hc0N : 0 < w := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP w hc).1.two_le
    have hd0N : 0 < zz := lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hPP zz hd).1.two_le
    have hq0R : (0:ℝ) < q := by exact_mod_cast hq0
    have ha0R : (0:ℝ) < u := by exact_mod_cast ha0N
    have hb0R : (0:ℝ) < v := by exact_mod_cast hb0N
    have hc0R : (0:ℝ) < w := by exact_mod_cast hc0N
    have hd0R : (0:ℝ) < zz := by exact_mod_cast hd0N
    have htb := valid118_t_bounds D hD1 hPP hq ha hb hc hd hqa hab hbc hcd hross hle
    dsimp only at htb
    rcases htb with ⟨hq1,hq2,ha1,ha2,hb1,hb2,hc1,hc2,hd1,hd2⟩
    have hqgood : q ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hq, hq1, hq2⟩
    have hagood : u ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨ha, ha1, ha2⟩
    have hbgood : v ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hb, hb1, hb2⟩
    have hcgood : w ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hc, hc1, hc2⟩
    have hdgood : zz ∈ PPgood := by
      rw [show PPgood = PP.filter (fun p : ℕ => (1/45:ℝ) ≤ Real.log p / L ∧ Real.log p / L < 1/3) from rfl,
        Finset.mem_filter]
      exact ⟨hd, hd1, hd2⟩
    have hQlog : (2 : ℝ) / 3 ≤
        Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L := by
      have hu0 : (u : ℝ) ≠ 0 := ne_of_gt ha0R
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hq : D ^ ((2 : ℝ) / 3) ≤ ((∏ p ∈ ({u, v, w, zz} : Finset ℕ), p : ℕ) : ℝ) :=
        le_of_not_gt hQ
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hDpos _) hq
      rw [Real.log_rpow hDpos, tailFourHalf_prod_card_four_cast u v w zz hab hbc hcd] at h1
      have hlogprod : Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ)) =
          Real.log u + Real.log v + Real.log w + Real.log zz := by
        rw [Real.log_mul (mul_ne_zero (mul_ne_zero hu0 hv0) hw0) hz0,
          Real.log_mul (mul_ne_zero hu0 hv0) hw0, Real.log_mul hu0 hv0]
      rw [hlogprod] at h1
      have h1' : ((2 : ℝ) / 3) * L ≤ Real.log u + Real.log v + Real.log w + Real.log zz := by
        simpa only [L] using h1
      have hle2 : (2 / 3 : ℝ) ≤
          (Real.log u + Real.log v + Real.log w + Real.log zz) / L := by
        rw [le_div_iff₀ hLpos]; linarith only [h1']
      have heq : (Real.log u + Real.log v + Real.log w + Real.log zz) / L =
          Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L := by ring
      linarith only [hle2, heq]
    have hbd := hbin_prop zz hdgood
    have hbc := hbin_prop w hcgood
    have hbb := hbin_prop v hbgood
    have hba := hbin_prop u hagood
    have hbq := hbin_prop q hqgood
    obtain ⟨hbdN, hbda, hbdb⟩ := hbd
    obtain ⟨hbcN, hbca, hbcb⟩ := hbc
    obtain ⟨hbbN, hbba, hbbb⟩ := hbb
    obtain ⟨hbaN, hbaa, hbab⟩ := hba
    obtain ⟨hbqN, hbqa, hbqb⟩ := hbq
    have hord1 : binOf zz ≥ binOf w := by
      by_contra hlt
      have hlt' : binOf zz < binOf w := Nat.lt_of_not_le hlt
      have h2 : Real.log w / L < a (binOf w + 1) := hbcb
      have h3 : a (binOf w) ≤ Real.log w / L := hbca
      have h4 : a (binOf zz + 1) ≤ a (binOf w) := ha_mono _ _ (Nat.succ_le_of_lt hlt')
      have h5 : Real.log zz / L < a (binOf zz + 1) := hbdb
      have h6 : Real.log w / L < Real.log zz / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hc0R (by exact_mod_cast hcd)
      linarith only [h3, h4, h5, h6]
    have hord2 : binOf w ≥ binOf v := by
      by_contra hlt
      have hle : binOf w < binOf v := Nat.lt_of_not_le hlt
      have h2 : Real.log v / L < a (binOf v + 1) := hbbb
      have h3 : Real.log w / L < a (binOf w + 1) := hbcb
      have h4 : a (binOf w + 1) ≤ a (binOf v) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf v) ≤ Real.log v / L := hbba
      have h6 : Real.log v / L < Real.log w / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hb0R (by exact_mod_cast hbc)
      linarith only [h3, h4, h5, h6]
    have hord3 : binOf v ≥ binOf u := by
      by_contra hlt
      have hle : binOf v < binOf u := Nat.lt_of_not_le hlt
      have h2 : Real.log u / L < a (binOf u + 1) := hbab
      have h3 : Real.log v / L < a (binOf v + 1) := hbbb
      have h4 : a (binOf v + 1) ≤ a (binOf u) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf u) ≤ Real.log u / L := hbaa
      have h6 : Real.log u / L < Real.log v / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log ha0R (by exact_mod_cast hab)
      linarith only [h3, h4, h5, h6]
    have hord4 : binOf u ≥ binOf q := by
      by_contra hlt
      have hle : binOf u < binOf q := Nat.lt_of_not_le hlt
      have h2 : Real.log q / L < a (binOf q + 1) := hbqb
      have h3 : Real.log u / L < a (binOf u + 1) := hbab
      have h4 : a (binOf u + 1) ≤ a (binOf q) := ha_mono _ _ (Nat.succ_le_of_lt hle)
      have h5 : a (binOf q) ≤ Real.log q / L := hbqa
      have h6 : Real.log q / L < Real.log u / L := by
        apply div_lt_div_of_pos_right _ hLpos
        exact Real.log_lt_log hq0R (by exact_mod_cast hqa)
      linarith only [h3, h4, h5, h6]
    have hR := (tailFourHalf_rosserUpper118TwoI_card_four D u v w zz hab hbc hcd).mp hross
    have hlogd3 : 3 * (Real.log zz / L) < 1 := by
      have h := Real.log_lt_log (pow_pos hd0R 3) hR.1
      rw [Real.log_pow] at h
      have h' : (3 : ℝ) * Real.log zz < L := by simpa using h
      rw [mul_div_assoc', div_lt_one hLpos]; exact h'
    have hlogb3 : Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) < 1 := by
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hpos : (0 : ℝ) < (v : ℝ)^3 * (w : ℝ) * (zz : ℝ) :=
        mul_pos (mul_pos (pow_pos hb0R 3) hc0R) hd0R
      have h := Real.log_lt_log hpos hR.2
      have e : Real.log ((v : ℝ)^3 * (w : ℝ) * (zz : ℝ)) =
          3 * Real.log v + Real.log w + Real.log zz := by
        rw [Real.log_mul (mul_ne_zero (pow_ne_zero 3 hv0) hw0) hz0,
          Real.log_mul (pow_ne_zero 3 hv0) hw0, Real.log_pow]
        try ring
      rw [e] at h
      have h' : 3 * Real.log v + Real.log w + Real.log zz < L := h
      have e2 : Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) =
          (3 * Real.log v + Real.log w + Real.log zz) / L := by ring
      rw [e2, div_lt_one hLpos]; simpa only [one_mul] using h'
    have hloglow : 1 ≤ Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L +
        3 * (Real.log q / L) := by
      have hu0 : (u : ℝ) ≠ 0 := ne_of_gt ha0R
      have hv0 : (v : ℝ) ≠ 0 := ne_of_gt hb0R
      have hw0 : (w : ℝ) ≠ 0 := ne_of_gt hc0R
      have hz0 : (zz : ℝ) ≠ 0 := ne_of_gt hd0R
      have hq0' : (q : ℝ) ≠ 0 := ne_of_gt hq0R
      rw [tailFourHalf_prod_card_four_cast u v w zz hab hbc hcd] at hle
      have h := Real.log_le_log hDpos hle
      have huvw : ((u : ℝ) * (v : ℝ) * (w : ℝ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hu0 hv0) hw0
      have huvwz : ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ)) ≠ 0 :=
        mul_ne_zero huvw hz0
      have hq3 : (q : ℝ) ^ 3 ≠ 0 := pow_ne_zero 3 hq0'
      have e : Real.log ((u : ℝ) * (v : ℝ) * (w : ℝ) * (zz : ℝ) * (q : ℝ)^3) =
          Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q := by
        rw [Real.log_mul huvwz hq3, Real.log_mul huvw hz0,
          Real.log_mul (mul_ne_zero hu0 hv0) hw0, Real.log_mul hu0 hv0,
          Real.log_pow]
        try ring
      rw [e] at h
      have h' : L ≤ Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q := h
      have e2 : Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L + 3 * (Real.log q / L) =
          (Real.log zz + Real.log w + Real.log v + Real.log u + 3 * Real.log q) / L := by ring
      rw [e2, le_div_iff₀ hLpos]; simpa only [one_mul] using h'
    have hda := hbda; have hca := hbca; have hbaa' := hbba; have haa := hbaa; have hqa := hbqa
    refine ⟨hqgood, hagood, hbgood, hcgood, hdgood, ?_⟩
    dsimp [Tlo]
    refine ⟨hord1, hord2, hord3, hord4, ?_, ?_, ?_⟩
    · have hsum1 : a (binOf zz) + a (binOf w) + 3 * a (binOf v) ≤
          Real.log zz / L + Real.log w / L + 3 * (Real.log v / L) := by
        linarith only [hbda, hbca, hbba]
      linarith only [hsum1, hlogb3]
    · have hsum2 : 1 < a (binOf zz + 1) + a (binOf w + 1) + a (binOf v + 1) + a (binOf u + 1) + 3 * a (binOf q + 1) := by
        have hdb := hbdb; have hcb := hbcb; have hbb' := hbbb; have hab' := hbab; have hqb := hbqb
        have hle1 : a (binOf w + 1) ≤ a (binOf zz + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord1)
        have hle2 : a (binOf v + 1) ≤ a (binOf w + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord2)
        have hle3 : a (binOf u + 1) ≤ a (binOf v + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord3)
        have hle4 : a (binOf q + 1) ≤ a (binOf u + 1) :=
          ha_mono _ _ (Nat.succ_le_succ hord4)
        -- use t lower bound and t_i < a(bin+1)
        have ht : Real.log zz / L + Real.log w / L + Real.log v / L + Real.log u / L + 3 * (Real.log q / L) <
            a (binOf zz + 1) + a (binOf w + 1) + a (binOf v + 1) + a (binOf u + 1) + 3 * a (binOf q + 1) := by
          nlinarith only [hbdb, hbcb, hbbb, hbab, hbqb]
        linarith only [ht, hloglow]
      exact hsum2
    · have hsum3 : (2 : ℝ) / 3 <
          a (binOf zz + 1) + a (binOf w + 1) + a (binOf v + 1) + a (binOf u + 1) := by
        nlinarith only [hQlog, hbdb, hbcb, hbbb, hbab]
      exact hsum3

  -- restrict normalized sum to PPgood and apply five_sum_le_bin_sum
  let NS : ℝ := ∑ q ∈ PP, x q * (W q)⁻¹ *
      ∑ a ∈ PP.filter (fun p => q < p), ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        if a < b ∧ b < c ∧ c < d ∧ rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
            D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
            Qlo {a, b, c, d} then
          x a * x b * x c * x d else 0
  have hsum_restrict : ∀ (F : ℕ → ℝ), (∀ p ∈ PP, p ∉ PPgood → F p = 0) →
      ∑ p ∈ PP, F p = ∑ p ∈ PPgood, F p := by
    intro F hF
    have hfilter : PP.filter (fun p => p ∈ PPgood) = PPgood := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨_, hp⟩; exact hp
      · intro hp
        have hp' := hp
        simp only [PPgood, Finset.mem_filter] at hp'
        exact ⟨hp'.1, hp⟩
    rw [← hfilter, Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p hp
    by_cases h : p ∈ PPgood
    · simp [h]
    · simp [h, hF p hp h]
  have hPzero : ∀ q a b c d, P q a b c d → q ∈ PPgood ∧ a ∈ PPgood ∧ b ∈ PPgood ∧ c ∈ PPgood ∧ d ∈ PPgood := by
    intro q a b c d hP
    exact ⟨(hP_good q a b c d hP).1, (hP_good q a b c d hP).2.1, (hP_good q a b c d hP).2.2.1,
      (hP_good q a b c d hP).2.2.2.1, (hP_good q a b c d hP).2.2.2.2.1⟩
  have hNSrew : NS = ∑ q ∈ PP, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
      if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0 := by
    dsimp only [NS]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    apply Finset.sum_congr rfl; intro q hq
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a ha
    by_cases hqa : q < a
    · simp only [hqa, if_true]
      apply Finset.sum_congr rfl; intro b hb
      apply Finset.sum_congr rfl; intro c hc
      apply Finset.sum_congr rfl; intro d hd
      by_cases hcond : a < b ∧ b < c ∧ c < d ∧
          rosserUpper118TwoI D ({a, b, c, d} : Finset ℕ) ∧
          D ≤ ((∏ p ∈ ({a, b, c, d} : Finset ℕ), p : ℕ) : ℝ) * (q : ℝ) ^ 3 ∧
          Qlo {a, b, c, d}
      · rw [if_pos hcond]
        have hP : P q a b c d := by
          simp only [P]
          exact ⟨hq, ha, hb, hc, hd, hqa, hcond.1, hcond.2.1, hcond.2.2.1,
            hcond.2.2.2.1, hcond.2.2.2.2.1, hcond.2.2.2.2.2⟩
        rw [if_pos hP]
      · rw [if_neg hcond]
        have hP : ¬ P q a b c d := by
          intro hP
          apply hcond
          simp only [P] at hP
          exact ⟨hP.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.1,
            hP.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.1, hP.2.2.2.2.2.2.2.2.2.2.2⟩
        rw [if_neg hP]
    · simp only [hqa, if_false]
      symm
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      rw [if_neg]
      intro hP
      exact hqa hP.2.2.2.2.2.1
  have hNS_le_good : NS ≤ ∑ q ∈ PPgood, ∑ a ∈ PPgood, ∑ b ∈ PPgood,
      ∑ c ∈ PPgood, ∑ d ∈ PPgood,
        if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0 := by
    rw [hNSrew]
    have h1 : ∑ q ∈ PP, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ q ∈ PPgood, ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro q hq hqnot
      apply Finset.sum_eq_zero; intro a ha
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hqnot (hPzero q a b c d hP).1
      simp [this]
    rw [h1]
    apply Finset.sum_le_sum; intro q hq
    have h2 : ∑ a ∈ PP, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ a ∈ PPgood, ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro a ha hanot
      apply Finset.sum_eq_zero; intro b hb
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hanot (hPzero q a b c d hP).2.1
      simp [this]
    rw [h2]
    apply Finset.sum_le_sum; intro a ha
    have h3 : ∑ b ∈ PP, ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ b ∈ PPgood, ∑ c ∈ PP, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro b hb hbnot
      apply Finset.sum_eq_zero; intro c hc
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hbnot (hPzero q a b c d hP).2.2.1
      simp [this]
    rw [h3]
    apply Finset.sum_le_sum; intro b hb
    have h4 : ∑ c ∈ PP, ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ c ∈ PPgood, ∑ d ∈ PP,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro c hc hcnot
      apply Finset.sum_eq_zero; intro d hd
      have : ¬ P q a b c d := fun hP => hcnot (hPzero q a b c d hP).2.2.2.1
      simp [this]
    rw [h4]
    apply Finset.sum_le_sum; intro c hc
    have h5 : ∑ d ∈ PP,
        (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0)
        = ∑ d ∈ PPgood,
          (if P q a b c d then (x q * (W q)⁻¹) * (x a * x b * x c * x d) else 0) := by
      apply hsum_restrict; intro d hd hdnot
      have : ¬ P q a b c d := fun hP => hdnot (hPzero q a b c d hP).2.2.2.2
      simp [this]
    rw [h5]
  have hfive := five_sum_le_bin_sum N PPgood binOf hbin_mem
    (fun p => x p) (fun p => x p) (fun p => x p) (fun p => x p)
    (fun q => x q * (W q)⁻¹)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun p hp => hx_nonneg p (Finset.mem_filter.mp hp).1)
    (fun q hq => mul_nonneg (hx_nonneg q (Finset.mem_filter.mp hq).1) (hWinv_nonneg q))
    P Tlo (fun q a b c d hP => (hP_good q a b c d hP).2.2.2.2.2)
  have hprodcomm : ∀ q a b c d : ℕ,
      (x q * (W q)⁻¹) * (x a * x b * x c * x d) =
        (x q * (W q)⁻¹) * x a * x b * x c * x d := by
      intro q a b c d
      simp only [mul_assoc]
  simp_rw [hprodcomm] at hNS_le_good
  have hNS_bin : NS ≤ ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N,
      ∑ k3 ∈ Finset.range N, ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
        if Tlo k1 k2 k3 k4 k5 then
          (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
          (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
          (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
          (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
          (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) else 0 := by
    refine hNS_le_good.trans ?_
    -- hfive has weight order W5 q * W4 a * W3 b * W2 c * W1 d = (x q/Wq)*x a*x b*x c*x d
    simpa only [P, mul_assoc, ite_to_propDec] using hfive
  -- bound bin masses
  let U : ℕ → ℝ := fun k => (1 + ηb) * Real.log ρ
  let U5 : ℕ → ℝ := fun k => ((1 / (2 * a k)) * (1 + K / (a k * L))) * U k
  have hU_nonneg : ∀ k, 0 ≤ U k := by
    intro k; dsimp [U]
    exact mul_nonneg (by linarith only [hηbpos]) (Real.log_nonneg hρgt.le)
  have hU5_nonneg : ∀ k, 0 ≤ U5 k := by
    intro k; dsimp [U5]
    have hA : 0 ≤ 1 / (2 * a k) :=
      div_nonneg (by norm_num) (le_of_lt (mul_pos (by norm_num) (ha_pos k)))
    have hB : 0 ≤ 1 + K / (a k * L) :=
      add_nonneg (by norm_num) (div_nonneg hK.le (le_of_lt (mul_pos (ha_pos k) hLpos)))
    exact mul_nonneg (mul_nonneg hA hB) (hU_nonneg k)
  have hfilt_bin : ∀ k < N,
      PPgood.filter (fun p => binOf p = k) =
        PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
          Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)) := by
    intro k hk
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpG, hbk⟩
      have hpG' := hpG
      rw [show PPgood = PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
        Real.log p / L < 1 / 3) from rfl, Finset.mem_filter] at hpG'
      have hbp := hbin_prop p hpG
      refine ⟨hpG'.1, ?_, ?_⟩
      · rw [← hbk]; exact hbp.2.1
      · rw [← hbk]; exact hbp.2.2
    · rintro ⟨hpPP, hp1, hp2⟩
      have hpow1 : (1 : ℝ) ≤ ρ ^ k := one_le_pow₀ hρgt.le
      have hbase : (1 / 45 : ℝ) ≤ (1 / 45) * ρ ^ k := by nlinarith only [hpow1]
      have hp1' : (1 / 45 : ℝ) ≤ Real.log p / L := le_trans hbase hp1
      have hp2' : Real.log p / L < 1 / 3 := by
        have hlt : Real.log p / L < a (k + 1) := by simpa [a] using hp2
        exact lt_of_lt_of_le hlt (ha_le3 k hk)
      have hpG : p ∈ PPgood := by
        rw [show PPgood = PP.filter (fun p : ℕ => (1 / 45 : ℝ) ≤ Real.log p / L ∧
          Real.log p / L < 1 / 3) from rfl, Finset.mem_filter]
        exact ⟨hpPP, hp1', hp2'⟩
      have hbp := hbin_prop p hpG
      refine ⟨hpG, ?_⟩
      apply binIndex_unique ρ hρgt
      · exact ⟨by simpa [a] using hbp.2.1, by simpa [a] using hbp.2.2⟩
      · exact ⟨hp1, hp2⟩
  have hM_le : ∀ k < N,
      (∑ p ∈ PPgood.filter (fun p => binOf p = k), x p) ≤ U k := by
    intro k hk
    have hfilt := hfilt_bin k hk
    rw [hfilt]
    have hb := bin_mass_le hK (le_trans (by norm_num : (2:ℝ)^45 ≤ (2:ℝ)^45) hD45) hρgt hηbpos
      hPP hg hA k (le_trans (by simpa [a] using ha_le3 k hk) (by norm_num : (1/3:ℝ) ≤ 1/3)) hsmall
    simpa [U, x] using hb
  have hMq_le : ∀ k < N,
      (∑ q ∈ PPgood.filter (fun p => binOf p = k), x q * (W q)⁻¹) ≤ U5 k := by
    intro k hk
    have hfilt := hfilt_bin k hk
    rw [hfilt]
    have hsumM := hM_le k hk
    rw [hfilt] at hsumM
    have hterm : ∀ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
          Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)),
        x q * (W q)⁻¹ ≤ x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) := by
      intro q hq
      have hqPP := (Finset.mem_filter.mp hq).1
      have hqbin := (Finset.mem_filter.mp hq).2
      have hxq := hx_nonneg q hqPP
      have hinv := inv_window_log_div_le hK hD1 hPP hg hA hqPP
      have htq : (1 / 45 : ℝ) * ρ ^ k ≤ Real.log q / L := by simpa [a] using hqbin.1
      have htqpos : 0 < Real.log q / L := by
        have hpa : 0 < (1 / 45 : ℝ) * ρ ^ k := by positivity
        linarith only [htq, hpa]
      have h1 : (1 / (2 * (Real.log q / L))) ≤ (1 / (2 * a k)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        simpa only [one_mul, a, mul_assoc, mul_comm, mul_left_comm] using
          (mul_le_mul_of_nonneg_left htq (by norm_num : (0 : ℝ) ≤ 2))
      have h2 : 1 + K / ((Real.log q / L) * L) ≤ 1 + K / (a k * L) := by
        have hden1 : 0 < (Real.log q / L) * L := by positivity
        have hden2 : 0 < a k * L := by have := ha_pos k; positivity
        have hle : a k ≤ Real.log q / L := by simpa [a] using htq
        have hdiv : K / ((Real.log q / L) * L) ≤ K / (a k * L) :=
          div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith only [hle, hLpos])
        linarith only [hdiv]
      have hprodnonneg : 0 ≤ (1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L)) := by positivity
      have hadd : (1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L)) ≤
          (1 / (2 * a k)) * (1 + K / (a k * L)) := by
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      calc x q * (W q)⁻¹ ≤ x q * ((1 / (2 * (Real.log q / L))) * (1 + K / ((Real.log q / L) * L))) := by
            exact mul_le_mul_of_nonneg_left hinv hxq
        _ ≤ x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) :=
            mul_le_mul_of_nonneg_left hadd hxq
    calc (∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
            Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)), x q * (W q)⁻¹)
        ≤ ∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
            Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)),
            x q * ((1 / (2 * a k)) * (1 + K / (a k * L))) := Finset.sum_le_sum hterm
      _ = ((1 / (2 * a k)) * (1 + K / (a k * L))) *
            (∑ q ∈ PP.filter (fun p : ℕ => (1 / 45 : ℝ) * ρ ^ k ≤ Real.log p / L ∧
              Real.log p / L < (1 / 45 : ℝ) * ρ ^ (k + 1)), x q) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        exact mul_comm (x q) ((1 / (2 * a k)) * (1 + K / (a k * L)))
      _ ≤ ((1 / (2 * a k)) * (1 + K / (a k * L))) * U k := by
            apply mul_le_mul_of_nonneg_left hsumM
            have := ha_pos k; positivity
      _ = U5 k := rfl

  have hbin_sum_le2 : NS ≤ (1 + η0) *
      (FB + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) := by
    let BI : ℕ → ℝ := fun k => (1 / 2 : ℝ) * (Real.log ρ) ^ 4 *
      (((1 / 45 : ℝ) * ρ ^ k)⁻¹ - ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹)
    have hBI_nonneg : ∀ k, 0 ≤ BI k := by
      intro k
      have hlog4 : (0 : ℝ) ≤ (Real.log ρ) ^ 4 := by positivity
      have hle : ((1 / 45 : ℝ) * ρ ^ k)⁻¹ ≥ ((1 / 45 : ℝ) * ρ ^ (k + 1))⁻¹ := by
        have hApos : 0 < (1 / 45 : ℝ) * ρ ^ k := by
          exact mul_pos (by norm_num) (pow_pos hρpos k)
        have hAB : (1 / 45 : ℝ) * ρ ^ k ≤ (1 / 45 : ℝ) * ρ ^ (k + 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hρgt.le (Nat.le_succ k)) (by norm_num)
        exact inv_anti₀ hApos hAB
      dsimp [BI]
      exact mul_nonneg (mul_nonneg (by norm_num) hlog4) (sub_nonneg.mpr hle)
    have hscalepoint : ∀ k < N,
        U k * U k * U k * U k * U5 k ≤ (1 + η0) * BI k := by
      intro k hk
      have hak : 0 < a k := ha_pos k
      have hratio : Real.log ρ ≤ ρ - 1 := Real.log_le_sub_one_of_pos hρpos
      have hC5 : Real.log ρ / (1 - 1 / ρ) ≤ 1 + δ := by
        have h1ρ : 1 - 1 / ρ = (ρ - 1) / ρ := by field_simp
        rw [h1ρ, div_div_eq_mul_div, div_le_iff₀ (by positivity : 0 < ρ - 1)]
        nlinarith only [hρle, hratio, hρgt]
      have hKrel : K / (a k * L) ≤ 45 * K / L := by
        have hage : (1 / 45 : ℝ) ≤ a k := by dsimp [a]; exact ha_mono 0 k (Nat.zero_le k) |> fun h => by simpa [a] using h
        have hden1 : 0 < a k * L := by have := ha_pos k; positivity
        have hden2 : 0 < (1/45 : ℝ) * L := by positivity
        calc K / (a k * L) ≤ K / ((1 / 45 : ℝ) * L) :=
              div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith only [hage, hLpos])
          _ = 45 * K / L := by field_simp
      have hfac : U k * U k * U k * U k * U5 k =
          (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L)) := by
        dsimp [U, U5]; field_simp [hak.ne']
      rw [hfac]
      have hBIeq : BI k = (1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ)) := by
        dsimp [BI, a]
        have hk2 : (1 / 45 : ℝ) * ρ ^ (k + 1) = ρ * ((1 / 45 : ℝ) * ρ ^ k) := by rw [pow_succ]; ring
        rw [hk2]
        have hne : ((1 / 45 : ℝ) * ρ ^ k) ≠ 0 := by positivity
        field_simp [hne]
      rw [hBIeq]
      have hlogpos : 0 < Real.log ρ := Real.log_pos hρgt
      have hprod_nonneg : 0 ≤ (1 + η0) := by linarith only [hη0pos]
      have hBInn := hBI_nonneg k
      have hstep : (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L)) ≤
          ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
            ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by
        have h1 : 1 + K / (a k * L) ≤ 1 + ηb := by linarith only [hKrel, h45K]
        have h2 : Real.log ρ / (1 - 1 / ρ) ≤ 1 + δ := hC5
        have hkpos : 0 < a k := hak
        have hdenpos : 0 < a k * (1 - 1 / ρ) := by
          have : 0 < 1 - 1 / ρ := by
            rw [sub_pos]; exact (div_lt_one hρpos).mpr hρgt
          positivity
        calc (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L))
            = ((1 + ηb) ^ 5 * (1 + K / (a k * L))) *
                ((Real.log ρ) ^ 4 / (2 * a k)) * Real.log ρ := by ring
          _ ≤ ((1 + ηb) ^ 5 * (1 + ηb)) * ((Real.log ρ) ^ 4 / (2 * a k)) * Real.log ρ := by
                have hLL : 0 ≤ (Real.log ρ) ^ 4 / (2 * a k) := by positivity
                have hRL : 0 ≤ Real.log ρ := hlogpos.le
                gcongr
          _ ≤ ((1 + ηb) ^ 5 * (1 + ηb)) * ((Real.log ρ) ^ 4 / (2 * a k)) *
                ((1 - 1 / ρ) * (1 + δ)) := by
                have hposden : 0 < 1 - 1 / ρ := by
                  rw [sub_pos]; exact (div_lt_one hρpos).mpr hρgt
                have hA' : Real.log ρ ≤ (1 - 1 / ρ) * (1 + δ) := by
                  calc Real.log ρ = (1 - 1 / ρ) * (Real.log ρ / (1 - 1 / ρ)) :=
                        (mul_div_cancel₀ (Real.log ρ) hposden.ne').symm
                    _ ≤ (1 - 1 / ρ) * (1 + δ) := mul_le_mul_of_nonneg_left h2 hposden.le
                have hB : 0 ≤ (1 + ηb) ^ 5 * (1 + ηb) * ((Real.log ρ) ^ 4 / (2 * a k)) := by
                  have h1 : 0 ≤ (1 + ηb) ^ 5 := pow_nonneg (by linarith only [hηbpos]) 5
                  have h2 : 0 ≤ (1 + ηb) := by linarith only [hηbpos]
                  have h3 : 0 ≤ (Real.log ρ) ^ 4 / (2 * a k) :=
                    div_nonneg (pow_nonneg hlogpos.le 4)
                      (le_of_lt (mul_pos (by norm_num) (ha_pos k)))
                  exact mul_nonneg (mul_nonneg h1 h2) h3
                exact mul_le_mul_of_nonneg_left hA' hB
          _ = ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
                ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by ring
      calc (1 + ηb) ^ 5 * (Real.log ρ) ^ 5 / (2 * a k) * (1 + K / (a k * L))
          ≤ ((1 + ηb) ^ 5 * (1 + ηb) * (1 + δ)) *
              ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := hstep
        _ ≤ (1 + η0) * ((1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ))) := by
            have hle : (1 + ηb) ^ 5 * (1 + ηb) * (1 + δ) ≤ 1 + η0 := hscale
            have hR1 : 0 ≤ (1 / a k) := by
              exact div_nonneg (by norm_num) (ha_pos k).le
            have hR2 : 0 ≤ 1 - 1 / ρ := by
              rw [sub_nonneg]; exact (div_le_one hρpos).mpr hρgt.le
            have hR : 0 ≤ (1 / 2 : ℝ) * (Real.log ρ) ^ 4 * ((1 / a k) * (1 - 1 / ρ)) :=
              mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hlogpos.le 4))
                (mul_nonneg hR1 hR2)
            exact mul_le_mul_of_nonneg_right hle hR
    have hstep_sum : (∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if Tlo k1 k2 k3 k4 k5 then
            (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
            (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
            (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
            (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
            (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) else 0)
        ≤ ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
        ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
          if Tlo k1 k2 k3 k4 k5 then (1 + η0) * BI k5 else 0 := by
      apply Finset.sum_le_sum; intro k1 hk1
      apply Finset.sum_le_sum; intro k2 hk2
      apply Finset.sum_le_sum; intro k3 hk3
      apply Finset.sum_le_sum; intro k4 hk4
      apply Finset.sum_le_sum; intro k5 hk5
      rw [Finset.mem_range] at hk1 hk2 hk3 hk4 hk5
      by_cases hT : Tlo k1 k2 k3 k4 k5
      · rw [if_pos hT, if_pos hT]
        have hm1 := hM_le k1 hk1; have hm2 := hM_le k2 hk2
        have hm3 := hM_le k3 hk3; have hm4 := hM_le k4 hk4
        have hm5 := hMq_le k5 hk5
        have hp1 : 0 ≤ U k1 := hU_nonneg k1
        have hp2 : 0 ≤ U k2 := hU_nonneg k2
        have hp3 : 0 ≤ U k3 := hU_nonneg k3
        have hp4 : 0 ≤ U k4 := hU_nonneg k4
        have hp5 : 0 ≤ U5 k5 := hU5_nonneg k5
        have s1 : 0 ≤ (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s2 : 0 ≤ (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s3 : 0 ≤ (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s4 : 0 ≤ (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) := Finset.sum_nonneg (fun p hp => hx_nonneg p (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1)
        have s5 : 0 ≤ (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹) := Finset.sum_nonneg (fun q hq => mul_nonneg (hx_nonneg q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1) (hWinv_nonneg q))
        have hprodlev : (∑ d ∈ PPgood.filter (fun p => binOf p = k1), x d) *
            (∑ c ∈ PPgood.filter (fun p => binOf p = k2), x c) *
            (∑ b ∈ PPgood.filter (fun p => binOf p = k3), x b) *
            (∑ a ∈ PPgood.filter (fun p => binOf p = k4), x a) *
            (∑ q ∈ PPgood.filter (fun p => binOf p = k5), x q * (W q)⁻¹)
            ≤ U k1 * U k2 * U k3 * U k4 * U5 k5 := by
          have h12 := mul_le_mul hm1 hm2 s2 (le_trans s1 hm1)
          have h123 := mul_le_mul h12 hm3 s3 (mul_nonneg hp1 hp2)
          have h1234 := mul_le_mul h123 hm4 s4 (mul_nonneg (mul_nonneg hp1 hp2) hp3)
          have h12345 := mul_le_mul h1234 hm5 s5
            (mul_nonneg (mul_nonneg (mul_nonneg hp1 hp2) hp3) hp4)
          simpa only [mul_assoc] using h12345
        have hsc := hscalepoint k5 hk5
        exact hprodlev.trans hsc
      · rw [if_neg hT, if_neg hT]
    calc NS ≤ _ := hNS_bin
      _ ≤ _ := hstep_sum
      _ = (1 + η0) * ∑ k1 ∈ Finset.range N, ∑ k2 ∈ Finset.range N, ∑ k3 ∈ Finset.range N,
          ∑ k4 ∈ Finset.range N, ∑ k5 ∈ Finset.range N,
            if Tlo k1 k2 k3 k4 k5 then BI k5 else 0 := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k1 hk1
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k2 hk2
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k3 hk3
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k4 hk4
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k5 hk5
          by_cases hT : Tlo k1 k2 k3 k4 k5
          · rw [if_pos hT, if_pos hT]
          · rw [if_neg hT, if_neg hT]; ring
      _ ≤ (1 + η0) * (FB + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) := by
          apply mul_le_mul_of_nonneg_left ?_ (by linarith only [hη0pos])
          simpa only [BI] using hbin_sum_le
  have hgrid_le : 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := by
    have hlog15pos : 0 < Real.log 15 := Real.log_pos (by norm_num)
    have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN1
    have hlogρpos : 0 < Real.log ρ := Real.log_pos hρgt
    have hpow : (Real.log ρ) ^ 4 = (Real.log 15) ^ 4 / (N : ℝ) ^ 4 := by
      rw [hlogρ, div_pow]
    have hNge' : 2 * Real.log 15 / δ ≤ (N : ℝ) := hNge
    have h1 : (N : ℝ) ^ 3 * (Real.log ρ) ^ 4 ≤ (Real.log 15) ^ 3 * δ / 2 := by
      rw [hpow]
      field_simp [hNpos.ne']
      have hposδ : 0 < δ := hδpos
      have hmul := (div_le_iff₀ hposδ).mp hNge'
      nlinarith only [hmul, hlog15pos, hNpos, hδpos]
    have h2 : 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤
        148 * 21 * ((Real.log 15) ^ 3 * δ / 2) := by
      calc 148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)
          = 148 * 21 * ((N : ℝ) ^ 3 * (Real.log ρ) ^ 4) := by ring
        _ ≤ 148 * 21 * ((Real.log 15) ^ 3 * δ / 2) := by
            exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 148 * 21 * ((Real.log 15) ^ 3 * δ / 2) ≤ Cgrid * δ := by
      dsimp [Cgrid]
      have hlog15nn : 0 ≤ Real.log 15 := (Real.log_pos (by norm_num : (1:ℝ) < 15)).le
      have hlog153 : 0 ≤ (Real.log 15) ^ 3 := by positivity
      have hδnn : 0 ≤ δ := le_of_lt hδpos
      nlinarith only [hlog153, hδnn]
    linarith only [h2, h3, hCgridδ]
  have hNS_final : NS ≤ FB + ε / 4 := by
    have h := hbin_sum_le2
    have hgrid : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := by
      have h148 : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤
          148 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
        have hnonneg : 0 ≤ (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
          have hlog : 0 ≤ Real.log ρ := Real.log_pos hρgt |>.le
          positivity
        nlinarith only [hnonneg]
      linarith only [hgrid_le, h148]
    have heq : (1 + η0) * (FB + 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) ≤ FB + ε / 4 := by
      have h1 : η0 * FB ≤ ε / 256 := le_trans (mul_le_mul_of_nonneg_left (le_abs_self FB) (le_of_lt hη0pos)) hη0FB
      have h2 : η0 * (142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4)) ≤ ε / 256 := by
        have hnonneg : 0 ≤ 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) := by
          have hlog : 0 ≤ Real.log ρ := Real.log_pos hρgt |>.le
          positivity
        have hle : 142 * (N : ℝ) ^ 3 * (21 * (Real.log ρ) ^ 4) ≤ ε / 256 := hgrid
        nlinarith only [hη0le, hnonneg, hε, hle, hη0pos]
      linarith only [h1, h2, hgrid, hη0pos, hε]
    exact h.trans heq
  have hV_nonneg : 0 ≤ ∏ p ∈ PP, (1 - g p) :=
    Finset.prod_nonneg (fun p hp => by have := hg p hp; linarith only [this.2])
  calc (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
          ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) * NS := by
        simpa only [NS, Qlo] using hchain
    _ ≤ (∏ p ∈ PP, (1 - g p)) * (FB + ε / 4) :=
        mul_le_mul_of_nonneg_left hNS_final hV_nonneg

open Classical in
/-- Helper identity splitting the inner chain sum into its low-product and high-product parts. -/
private theorem leaf118Four_inner_sum_split (D : ℝ) (q : ℕ) (PP : Finset ℕ) (g : ℕ → ℝ) :
    ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
        (rosserUpper118TwoI D T ∧ Even T.card ∧
          D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4),
        ∏ p ∈ T, g p
      = (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
          ∏ p ∈ T, g p)
        + (∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
          ∏ p ∈ T, g p) := by
  rw [← Finset.sum_filter_add_sum_filter_not
    ((PP.filter (fun p => q < p)).powerset.filter (fun T =>
      (rosserUpper118TwoI D T ∧ Even T.card ∧
        D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4))
    (fun T => ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)) (fun T => ∏ p ∈ T, g p)]
  congr 1
  · apply Finset.sum_congr
    · ext T
      simp only [Finset.mem_filter]
      tauto
    · intro T _
      rfl
  · apply Finset.sum_congr
    · ext T
      simp only [Finset.mem_filter]
      tauto
    · intro T _
      rfl

open Classical in
/-- Assembly of the two complementary product-range estimates and the model-integral split into the exact rank-five statement. -/
theorem leaf118TwoF_card_four_simplex_approx_split (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) : let F : ℝ := (1 / 2) * (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ, if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧ 3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧ 1 < t1 + t2 + t3 + t4 + 3 * t5 then (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹ else 0); ∃ D0 : ℝ, ∀ D : ℝ, D0 ≤ D → ∀ PP : Finset ℕ, (∀ p ∈ PP, p.Prime ∧ (p : ℝ) < Real.sqrt D) → ∀ g : ℕ → ℝ, (∀ p ∈ PP, 0 ≤ g p ∧ g p < 1) → (∀ w z' : ℝ, 2 ≤ w → w < z' → z' ≤ Real.sqrt D → ∏ p ∈ PP.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z'), (1 - g p)⁻¹ ≤ Real.log z' / Real.log w * (1 + K / Real.log w)) → ∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q * ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T => (rosserUpper118TwoI D T ∧ Even T.card ∧ D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4), ∏ p ∈ T, g p ≤ (∏ p ∈ PP, (1 - g p)) * (F + ε / 2) := by
  dsimp only
  set F : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFdef
  set FA : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
          t1 + t2 + t3 + t4 < 2 / 3 then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFAdef
  set FB : ℝ := (1 / 2) *
    (∫ t1 : ℝ, ∫ t2 : ℝ, ∫ t3 : ℝ, ∫ t4 : ℝ, ∫ t5 : ℝ,
      if 0 < t5 ∧ t5 < t4 ∧ t4 < t3 ∧ t3 < t2 ∧ t2 < t1 ∧ t1 < 1 / 2 ∧
          3 * t1 < 1 ∧ t1 + t2 + 3 * t3 < 1 ∧
          1 < t1 + t2 + t3 + t4 + 3 * t5 ∧
          ¬ (t1 + t2 + t3 + t4 < 2 / 3) then
        (t1 * t2 * t3 * t4 * t5 ^ 2)⁻¹
      else 0) with hFBdef
  obtain ⟨DA, hA⟩ := leaf118Four_low_product_half K hK ε hε
  obtain ⟨DB, hB⟩ := leaf118Four_high_product_half K hK ε hε
  have hF : F = FA + FB := by
    simpa only [hFdef, hFAdef, hFBdef] using leaf118Four_region_split_identity
  refine ⟨max DA DB, fun D hD PP hPP g hg hAgrow => ?_⟩
  have hA' := hA D (le_trans (le_max_left _ _) hD) PP hPP g hg hAgrow
  have hB' := hB D (le_trans (le_max_right _ _) hD) PP hPP g hg hAgrow
  simp only [← hFAdef] at hA'
  simp only [← hFBdef] at hB'
  have hsum :
      (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4),
          ∏ p ∈ T, g p)
      = (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
            ∏ p ∈ T, g p)
        + (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
          ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
            (rosserUpper118TwoI D T ∧ Even T.card ∧
              D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
              ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
            ∏ p ∈ T, g p) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    rw [leaf118Four_inner_sum_split D q PP g, mul_add]
  rw [hsum]
  calc
    (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3)),
          ∏ p ∈ T, g p) +
      (∑ q ∈ PP, (∏ p ∈ PP.filter (fun p => p < q), (1 - g p)) * g q *
        ∑ T ∈ (PP.filter (fun p => q < p)).powerset.filter (fun T =>
          (rosserUpper118TwoI D T ∧ Even T.card ∧
            D ≤ ((∏ p ∈ T, p : ℕ) : ℝ) * (q : ℝ) ^ 3) ∧ T ≠ ∅ ∧ T.card = 4 ∧
            ¬ (((∏ p ∈ T, p : ℕ) : ℝ) < D ^ ((2 : ℝ) / 3))),
          ∏ p ∈ T, g p)
      ≤ (∏ p ∈ PP, (1 - g p)) * (FA + ε / 4) +
        (∏ p ∈ PP, (1 - g p)) * (FB + ε / 4) := add_le_add hA' hB'
    _ = (∏ p ∈ PP, (1 - g p)) * (F + ε / 2) := by
      rw [hF]
      ring

end LeanLab.Cai2002
