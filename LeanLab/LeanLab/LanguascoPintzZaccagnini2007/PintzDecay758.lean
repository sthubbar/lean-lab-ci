import LeanLab.LanguascoPintzZaccagnini2007.PintzGaussSize758
import LeanLab.LanguascoPintzZaccagnini2007.PintzLocalDecay758
import LeanLab.LanguascoPintzZaccagnini2007.PintzSharp758
import LeanLab.Perelli1996.TotientRatio320

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, page 5, displays 1.21 and 1.22.
The gauss bound, local factors and the logarithmic totient estimate give decay
of the supplementary singular series in the conductor parameter.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset DirichletCharacter

/-- The five entries of Pintz's conductor parameter in display 1.22 are
controlled by the reduced modulus and the two conductor quotients. -/
theorem pintz_conductor_scale758 {r₁ r₂ : ℕ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (n : ℕ) :
    let q := Nat.lcm r₁ r₂
    let Q := q / Nat.gcd q n
    let e₁ := r₁ / Nat.gcd r₁ r₂
    let e₂ := r₂ / Nat.gcd r₁ r₂
    let c := (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor
    let U := pintzU1129 χ₁ χ₂ n
    c ∣ Q → U ≤ (Q : ℝ) * e₁ * e₂ ∧ (Q : ℝ) ≤ U ^ 2 := by
  dsimp only
  intro hc
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let G := Nat.gcd r₁ r₂
  let e₁ := r₁ / G
  let e₂ := r₂ / G
  let d₁ := r₁ / Nat.gcd r₁ n
  let d₂ := r₂ / Nat.gcd r₂ n
  let c := (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor
  have hq : 0 < q := Nat.lcm_pos hr₁ hr₂
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hr₁
  have h₁₀ : 0 < e₁ := Nat.div_pos (Nat.gcd_le_left _ hr₁) hG
  have h₂₀ : 0 < e₂ := Nat.div_pos (Nat.gcd_le_right _ hr₂) hG
  obtain ⟨he₁, he₂⟩ := pintz_conductor_quotients_dvd758 hr₁ hr₂ χ₁ χ₂ h₁ h₂
  obtain ⟨hd₁, hd₂, hd₁₂⟩ := pintz_reduced_lcm_bounds758 (n := n) hr₁ hr₂
  have e₁Q : (e₁ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ (he₁.trans hc)
  have e₂Q : (e₂ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ (he₂.trans hc)
  have e₁one : (1 : ℝ) ≤ e₁ := by exact_mod_cast h₁₀
  have e₂one : (1 : ℝ) ≤ e₂ := by exact_mod_cast h₂₀
  have d₁Q : (d₁ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hd₁
  have d₂Q : (d₂ : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hd₂
  have cQ : (c : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hc
  have hM : (Q : ℝ) ≤ (d₁ : ℝ) * d₂ := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos
      (Nat.div_pos (Nat.gcd_le_left _ hr₁) (Nat.gcd_pos_of_pos_left _ hr₁))
      (Nat.div_pos (Nat.gcd_le_left _ hr₂) (Nat.gcd_pos_of_pos_left _ hr₂))) hd₁₂
  have cast_ratio {a b : ℕ} (ha : 0 < a) :
      ((a / Nat.gcd a b : ℕ) : ℝ) = (a : ℝ) / Nat.gcd a b := by
    apply (eq_div_iff (by exact_mod_cast (Nat.gcd_pos_of_pos_left b ha).ne')).mpr
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hU : pintzU1129 χ₁ χ₂ n =
      max ((e₁ : ℝ) ^ 2) (max ((e₂ : ℝ) ^ 2) (max (d₁ : ℝ) (max (d₂ : ℝ) (c : ℝ)))) := by
    have he₂' : (r₂ : ℝ) / (Nat.gcd r₁ r₂ : ℝ) = (e₂ : ℝ) := by
      simpa only [e₂, G, Nat.gcd_comm r₂ r₁] using (cast_ratio (b := r₁) hr₂).symm
    unfold pintzU1129
    rw [← div_pow, ← div_pow, Nat.gcd_comm n r₁, Nat.gcd_comm n r₂,
      ← cast_ratio (b := r₂) hr₁, he₂', ← cast_ratio (b := n) hr₁,
      ← cast_ratio (b := n) hr₂]
  rw [hU]
  constructor
  · have hQR : (0 : ℝ) ≤ Q := by positivity
    have h₀ : (Q : ℝ) ≤ (Q : ℝ) * e₁ * e₂ := by
      calc
        _ ≤ (Q : ℝ) * e₁ := le_mul_of_one_le_right hQR e₁one
        _ ≤ _ := le_mul_of_one_le_right (by positivity) e₂one
    refine max_le ?_ (max_le ?_ (max_le (d₁Q.trans h₀) (max_le (d₂Q.trans h₀) (cQ.trans h₀))))
    · calc
        (e₁ : ℝ) ^ 2 ≤ (Q : ℝ) * e₁ := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right e₁Q (by positivity)
        _ ≤ _ := le_mul_of_one_le_right (by positivity) e₂one
    · calc
        (e₂ : ℝ) ^ 2 ≤ (Q : ℝ) * e₂ := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right e₂Q (by positivity)
        _ = (Q : ℝ) * 1 * e₂ := by ring
        _ ≤ _ := by gcongr
  · rw [sq]
    exact hM.trans (mul_le_mul (by exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
      (by exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
      (by positivity) (by positivity))

/-- The decay comparison of Pintz page 5 display 1.21 with an explicit constant
and threshold. This supplies the sealed form of the existing cited input. -/
theorem pintz_sing_decay758 :
    ∃ C U₁ : ℝ, 0 ≤ C ∧
      ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
        1 ≤ r₁ → 1 ≤ r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive →
        ∀ n : ℕ, Even n → 1 ≤ n → U₁ ≤ pintzU1129 χ₁ χ₂ n →
          ‖pintzSing1129 χ₁ χ₂ n‖ ≤
            C * Sing n * Real.log (pintzU1129 χ₁ χ₂ n) ^ 2 /
              Real.sqrt (pintzU1129 χ₁ χ₂ n) := by
  refine ⟨72, Real.exp 1, by norm_num, ?_⟩
  intro r₁ r₂ χ₁ χ₂ hr₁ hr₂ h₁ h₂ n hev hn hU
  let q := Nat.lcm r₁ r₂
  let Q := q / Nat.gcd q n
  let G := Nat.gcd r₁ r₂
  let e₁ := r₁ / G
  let e₂ := r₂ / G
  let c := (changeLevel (Nat.dvd_lcm_left r₁ r₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right r₁ r₂) χ₂).conductor
  let U := pintzU1129 χ₁ χ₂ n
  have hq : 0 < q := Nat.lcm_pos hr₁ hr₂
  have hQ : 0 < Q := Nat.div_pos (Nat.gcd_le_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
  have hUR : 0 < U := (Real.exp_pos 1).trans_le hU
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hQφ : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hsU : 0 < Real.sqrt U := Real.sqrt_pos.mpr hUR
  obtain ⟨hvanish, hbound⟩ := pintz_base_term_gauss_bound758 hr₁ hr₂ χ₁ χ₂ n
  rw [pintz_sing_factor758 hr₁ hr₂, norm_mul]
  let R := ‖∑' t : ℕ, if q.Coprime t then
    pintzCterm1129 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t (n : ℤ) else 0‖
  change ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ * R ≤ 72 * Sing n * Real.log U ^ 2 / Real.sqrt U
  by_cases hc : c ∣ Q
  · obtain ⟨hupper, hlower⟩ := pintz_conductor_scale758 hr₁ hr₂ χ₁ χ₂ h₁ h₂ n hc
    have hcQ : (c : ℝ) ≤ Q := by exact_mod_cast Nat.le_of_dvd hQ hc
    have hlogU : 1 ≤ Real.log U := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hU
    have hlogQ : Real.log Q ≤ 2 * Real.log U := by
      have h := Real.log_le_log hQR hlower
      simpa only [Real.log_pow, Nat.cast_ofNat] using h
    have hratiolog : (Q : ℝ) / Q.totient ≤ 6 * Real.log U := by
      have h := LeanLab.Perelli1996.TotientRatio320.ratio_le_log Q hQ
      linarith
    have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hr₁
    have hfactor₁ : (e₁ : ℝ) * G = r₁ := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left r₁ r₂)
    have hfactor₂ : (e₂ : ℝ) * G = r₂ := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right r₁ r₂)
    have hfactor₃ : (G : ℝ) * q = (r₁ : ℝ) * r₂ := by exact_mod_cast Nat.gcd_mul_lcm r₁ r₂
    have hfactor₄ : (G : ℝ) ≠ 0 := by exact_mod_cast hG.ne'
    have hqq : (r₁ : ℝ) * r₂ * e₁ * e₂ = (q : ℝ) ^ 2 := by
      have h₀ : (q : ℝ) = (e₁ : ℝ) * e₂ * G := by
        apply mul_left_cancel₀ hfactor₄
        calc
          (G : ℝ) * q = (r₁ : ℝ) * r₂ := hfactor₃
          _ = ((e₁ : ℝ) * G) * ((e₂ : ℝ) * G) := by rw [hfactor₁, hfactor₂]
          _ = _ := by ring
      rw [← hfactor₁, ← hfactor₂, h₀]
      ring
    have harith : (r₁ : ℝ) * r₂ * c * U ≤ ((q : ℝ) * Q) ^ 2 := by
      calc
        _ ≤ (r₁ : ℝ) * r₂ * Q * (Q * e₁ * e₂) := by gcongr
        _ = ((r₁ : ℝ) * r₂ * e₁ * e₂) * Q ^ 2 := by ring
        _ = _ := by rw [hqq]; ring
    have hsize : Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c /
        ((q : ℝ) * Q) ≤ 1 / Real.sqrt U := by
      apply (div_le_div_iff₀ (mul_pos hqR hQR) hsU).mpr
      rw [one_mul]
      have hsq : (Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c * Real.sqrt U) ^ 2 ≤
          ((q : ℝ) * Q) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt hUR.le]
        exact harith
      exact le_of_sq_le_sq hsq (mul_nonneg hqR.le hQR.le)
    let L := ∏ p ∈ q.primeFactors,
      if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
    have hlowerL : (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q) ≤ L :=
      pintz_local_product_lower758 hq hev
    have hL : 0 ≤ L := (by positivity : 0 ≤ (1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q)).trans hlowerL
    have hterm : ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ ≤
        (72 * L * Real.log U ^ 2) / Real.sqrt U := by
      calc
        _ ≤ Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c /
            ((q.totient : ℝ) * (Q.totient : ℝ)) := hbound
        _ = ((1 / 2 : ℝ) * (q : ℝ) / q.totient * ((Q.totient : ℝ) / Q)) *
            (2 * ((Q : ℝ) / Q.totient) ^ 2) *
            (Real.sqrt r₁ * Real.sqrt r₂ * Real.sqrt c / ((q : ℝ) * Q)) := by
          field_simp
        _ ≤ L * (2 * (6 * Real.log U) ^ 2) * (1 / Real.sqrt U) := by gcongr
        _ = _ := by ring
    have hfull : L * R = Sing n := pintz_pole_coprime_factor758 q n hq hn
    calc
      _ ≤ (72 * L * Real.log U ^ 2 / Real.sqrt U) * R :=
        mul_le_mul_of_nonneg_right hterm (norm_nonneg _)
      _ = _ := by rw [← hfull]; ring
  · rw [hvanish hc, norm_zero, zero_mul]
    exact div_nonneg (by positivity [Sing_nonneg131 n]) (Real.sqrt_nonneg _)

/-- Pintz page 35 after display 10.21. The intermediate range is negligible
because the conductor ratios are large. The threshold depends only on ε. -/
theorem pintz_intermediate_series_bound758 (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 1 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁) (χ₂ : DirichletCharacter ℂ r₂),
        1 ≤ r₁ → 1 ≤ r₂ → χ₁.IsPrimitive → χ₂.IsPrimitive →
        X ^ (3 * ε) * ((min r₁ r₂ : ℕ) : ℝ) ≤ (Nat.lcm r₁ r₂ : ℝ) * X ^ ε →
        ∀ n : ℕ, 1 ≤ n → Even n →
          ‖pintzSing1129 χ₁ χ₂ n‖ ≤ Sing n * X ^ (-ε) := by
  obtain ⟨C, U₁, hC, hdecay⟩ := pintz_sing_decay758
  obtain ⟨U₂, _, hlogdecay⟩ := pintz_log_decay1129 C hC
  obtain ⟨Y, hY⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 4 * ε)).eventually_ge_atTop (max U₁ U₂))
  refine ⟨max 1 Y, le_max_left _ _, fun X hX r₁ r₂ χ₁ χ₂ hr₁ hr₂ hp₁ hp₂ hgap n hn hev => ?_⟩
  have hX₁ : 1 ≤ X := (le_max_left _ _).trans hX
  have hX₀ : 0 < X := zero_lt_one.trans_le hX₁
  let G := Nat.gcd r₁ r₂
  let q := Nat.lcm r₁ r₂
  let U := pintzU1129 χ₁ χ₂ n
  have hG₀ : (0 : ℝ) < G := by
    exact_mod_cast Nat.gcd_pos_of_pos_left r₂ (show 0 < r₁ from hr₁)
  have hqG : (G : ℝ) * q = (r₁ : ℝ) * r₂ := by exact_mod_cast Nat.gcd_mul_lcm r₁ r₂
  have hpow : X ^ (2 * ε) * X ^ ε = X ^ (3 * ε) := by
    rw [← Real.rpow_add hX₀, show 2 * ε + ε = 3 * ε by ring]
  have hmin : X ^ (2 * ε) * ((min r₁ r₂ : ℕ) : ℝ) ≤ (q : ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hX₀ ε)
    calc
      _ = X ^ (3 * ε) * ((min r₁ r₂ : ℕ) : ℝ) := by rw [mul_right_comm, hpow]
      _ ≤ _ := hgap
  have hqDiv : (q : ℝ) = ((r₁ : ℝ) * r₂) / G :=
    (eq_div_iff hG₀.ne').mpr (by simpa only [mul_comm (q : ℝ) (G : ℝ)] using hqG)
  have hratio : X ^ (2 * ε) ≤ max ((r₁ : ℝ) / G) ((r₂ : ℝ) / G) := by
    rcases le_total r₁ r₂ with hr | hr
    · have hr₀ : (0 : ℝ) < r₁ := by exact_mod_cast (show 0 < r₁ from hr₁)
      rw [min_eq_left hr] at hmin
      have hq' : (q : ℝ) = ((r₂ : ℝ) / G) * r₁ := by rw [hqDiv]; ring
      rw [hq'] at hmin
      exact (le_of_mul_le_mul_right hmin hr₀).trans (le_max_right _ _)
    · have hr₀ : (0 : ℝ) < r₂ := by exact_mod_cast (show 0 < r₂ from hr₂)
      rw [min_eq_right hr] at hmin
      have hq' : (q : ℝ) = ((r₁ : ℝ) / G) * r₂ := by rw [hqDiv]; ring
      rw [hq'] at hmin
      exact (le_of_mul_le_mul_right hmin hr₀).trans (le_max_left _ _)
  have hU₄ : X ^ (4 * ε) ≤ U := by
    have hs : (X ^ (2 * ε)) ^ 2 = X ^ (4 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hX₀.le]
      norm_num
      congr 1
      ring
    rcases le_max_iff.mp hratio with h₁ | h₂
    · exact hs ▸ (pow_le_pow_left₀ (by positivity) h₁ 2).trans
        (by unfold U pintzU1129; rw [div_pow]; exact le_max_left _ _)
    · exact hs ▸ (pow_le_pow_left₀ (by positivity) h₂ 2).trans
        (by unfold U pintzU1129; rw [div_pow]; exact le_max_of_le_right (le_max_left _ _))
  have hU₁₂ : max U₁ U₂ ≤ U := (hY X ((le_max_right _ _).trans hX)).trans hU₄
  have hpow' : (X ^ (-ε)) ^ (-3 : ℤ) ≤ U := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul hX₀.le]
    norm_num
    exact (Real.rpow_le_rpow_of_exponent_le hX₁ (by linarith)).trans hU₄
  have hd := hdecay r₁ r₂ χ₁ χ₂ hr₁ hr₂ hp₁ hp₂ n hev hn
    ((le_max_left _ _).trans hU₁₂)
  have hlog := hlogdecay U ((le_max_right _ _).trans hU₁₂) _ (Real.rpow_pos_of_pos hX₀ _) hpow'
  calc
    _ ≤ C * Sing n * Real.log U ^ 2 / Real.sqrt U := hd
    _ = Sing n * (C * Real.log U ^ 2 / Real.sqrt U) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlog (Sing_nonneg131 n)

end LeanLab.LPZ2007
