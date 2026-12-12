import LeanLab.Halupczok2012.Decomp329e
import LeanLab.Halupczok2012.U1495PPS
import LeanLab.Halupczok2012.AuthorReply

/-!
Halupczok journal pages 332 and 342, Theorem 1.1.
Source is https://doi.org/10.5802/jtnb.839.
AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012

open Finset

/-- Halupczok page 332 Theorem 1.1. The ternary prime sum with both
progression conditions and equal interval lengths. -/
noncomputable def ternSumTwoAP (n : ℕ) (X₁ X₂ Y : ℝ) (q₁ q₂ : ℕ) (a₁ a₂ : ℤ) : ℝ :=
  ∑ x ∈ ((range (n + 1)) ×ˢ (range (n + 1))).filter (fun x =>
      x.1.Prime ∧ x.2.Prime ∧ x.1 + x.2 ≤ n ∧ (n - x.1 - x.2).Prime ∧
      X₁ < x.1 ∧ (x.1 : ℝ) ≤ X₁ + Y ∧ X₂ < x.2 ∧ (x.2 : ℝ) ≤ X₂ + Y ∧
      (x.1 : ℤ) ≡ a₁ [ZMOD q₁] ∧ (x.2 : ℤ) ≡ a₂ [ZMOD q₂]),
    Real.log x.1 * Real.log x.2 * Real.log ((n - x.1 - x.2 : ℕ) : ℝ)

/-- Halupczok page 342, the local factors in the Euler product after the
definition of G. The common divisor obstruction is part of the full series. -/
noncomputable def twoAPLocalFactor (n q₁ q₂ : ℕ) (a₁ a₂ : ℤ) (p : Nat.Primes) : ℝ :=
  if ((p : ℕ) ∣ n ∧ ¬ (p : ℕ) ∣ q₁ ∧ ¬ (p : ℕ) ∣ q₂) ∨
      (¬ ((p : ℕ) : ℤ) ∣ (n - a₁) ∧ (p : ℕ) ∣ q₁ ∧ ¬ (p : ℕ) ∣ q₂) ∨
      (¬ ((p : ℕ) : ℤ) ∣ (n - a₂) ∧ (p : ℕ) ∣ q₂ ∧ ¬ (p : ℕ) ∣ q₁) then
    1 - 1 / ((p : ℝ) - 1) ^ 2
  else if ¬ (p : ℕ) ∣ n ∧ ¬ (p : ℕ) ∣ q₁ ∧ ¬ (p : ℕ) ∣ q₂ then
    1 + 1 / ((p : ℝ) - 1) ^ 3
  else (p : ℝ) / ((p : ℝ) - 1)

/-- Halupczok page 342, the displayed Euler product for Theorem 1.1.
The series is zero when the three way gcd exceeds one. -/
noncomputable def twoAPSingularSeries (n q₁ q₂ : ℕ) (a₁ a₂ : ℤ) : ℝ :=
  if 1 < Int.gcd (q₁.gcd q₂ : ℤ) (n - (a₁ + a₂)) then 0
  else (1 / (2 * (q₁.totient : ℝ) * (q₂.totient : ℝ))) *
    ∏' p : Nat.Primes, twoAPLocalFactor n q₁ q₂ a₁ a₂ p

/-- Halupczok page 332 Theorem 1.1 with the Euler product printed on page 342.
The residues and size conditions are those displayed in the theorem. -/
def Theorem11TwoProgressions : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧
    ∀ ε₁ ε₂ : ℝ, 0 < ε₁ → 0 < ε₂ → ∀ c : Fin 5 → ℝ, (∀ i, 0 < c i) → ∀ a₁ a₂ : ℤ,
      ∃ C Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ (n : ℕ) (X₁ X₂ Y Q₁ Q₂ : ℝ),
        Y₀ ≤ Y → Odd n → X₁ + X₂ + 2 * Y ≤ n →
        (n : ℝ) ≤ c 0 * X₁ * Y → Y ≤ X₂ →
        c 1 * ((n : ℝ) - X₁) ^ (2 / 3 + ε₁) ≤ Y →
        Y ≤ X₁ → c 2 * X₁ ^ (3 / 5 + ε₂) ≤ Y →
        1 ≤ Q₁ → Q₁ ≤ c 3 * Y * X₁ ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
        1 ≤ Q₂ → Q₂ ≤ c 4 * Y * X₂ ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
        (a₁ : ℝ) ≤ (n : ℝ) - X₁ - Y →
        (∑ q₁ ∈ Icc 1 ⌊Q₁⌋₊, ∑ q₂ ∈ Icc 1 ⌊Q₂⌋₊,
          |ternSumTwoAP n X₁ X₂ Y q₁ q₂ a₁ a₂ -
            twoAPSingularSeries n q₁ q₂ a₁ a₂ * Y ^ 2|) ≤
          C * Y ^ 2 * Real.log Y ^ (-A)

/-- Halupczok pages 332 and 333. A modulus of one on the second prime leaves
the one progression prime sum with equal interval lengths. -/
theorem ternSumTwoAP_mod_one (n : ℕ) (X₁ X₂ Y : ℝ) (q : ℕ) (a₁ a₂ : ℤ) :
    ternSumTwoAP n X₁ X₂ Y q 1 a₁ a₂ = ternSum n X₁ Y X₂ Y q a₁ := by
  simp [ternSumTwoAP, ternSum, Int.modEq_one]

/-- Halupczok page 332, the first progression has no primes when it is
non-reduced and its modulus is at most the first left endpoint. -/
theorem ternSumTwoAP_left_noncoprime {n q₁ q₂ : ℕ} {X₁ X₂ Y : ℝ} {a₁ a₂ : ℤ}
    (hq₁ : 1 ≤ q₁) (hg : Int.gcd a₁ q₁ ≠ 1) (hX : (q₁ : ℝ) ≤ X₁) :
    ternSumTwoAP n X₁ X₂ Y q₁ q₂ a₁ a₂ = 0 := by
  obtain ⟨d, hd, hdg⟩ := Nat.exists_prime_and_dvd hg
  have hdq : (d : ℤ) ∣ (q₁ : ℤ) :=
    (Int.natCast_dvd_natCast.mpr hdg).trans (Int.gcd_dvd_right a₁ q₁)
  have hda : (d : ℤ) ∣ a₁ :=
    (Int.natCast_dvd_natCast.mpr hdg).trans (Int.gcd_dvd_left a₁ q₁)
  unfold ternSumTwoAP
  apply sum_eq_zero
  intro x hx
  obtain ⟨_, hp, _, _, _, hx₁, _, _, _, hmod, _⟩ := mem_filter.mp hx
  have hxd := prime_cong_noncoprime hp hd hmod (Int.natCast_dvd_natCast.mp hdq) hda
  have hdle := Nat.le_of_dvd (by omega : 0 < q₁) (Int.natCast_dvd_natCast.mp hdq)
  have hxle : (x.1 : ℝ) ≤ q₁ := by rw [hxd]; exact_mod_cast hdle
  exact ((hxle.trans hX).not_gt hx₁).elim

/-- Halupczok page 342. The printed series at first modulus and residue three
and second modulus one is bounded below by a positive constant for odd n. -/
theorem twoAPSingularSeries_three_lower {n : ℕ} (hn : Odd n) :
    twinC / 4 ≤ twoAPSingularSeries n 3 1 3 0 := by
  let F (p : Nat.Primes) := twoAPLocalFactor n 3 1 3 0 p
  let G (p : ℕ) := if hp : p.Prime then F ⟨p, hp⟩ else 1
  have htwo (p : Nat.Primes) (hp : (p : ℕ) = 2) : F p = 2 := by
    have hd : ¬ 2 ∣ n := by
      rw [← even_iff_two_dvd]
      exact Nat.not_even_iff_odd.mpr hn
    norm_num [F, twoAPLocalFactor, hp, hd]
  have hlocal (p : Nat.Primes) :
      |F p - 1| ≤ 1 / ((p : ℝ) - 1) ^ 2 + (if (p : ℕ) ∣ 3 then 1 else 0) := by
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.two_le
    have hr : 0 < (p : ℝ) - 1 := by linarith
    have hr1 : 1 ≤ (p : ℝ) - 1 := by linarith
    have hsq : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    have hneg : |1 - 1 / ((p : ℝ) - 1) ^ 2 - 1| =
        1 / ((p : ℝ) - 1) ^ 2 := by
      rw [show 1 - 1 / ((p : ℝ) - 1) ^ 2 - 1 = -(1 / ((p : ℝ) - 1) ^ 2) by ring,
        abs_neg, abs_of_nonneg hsq]
    by_cases hq : (p : ℕ) ∣ 3
    · have he : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by
        field_simp <;> ring
      by_cases hd : ((p : ℕ) : ℤ) ∣ (n - 3)
      · have hval : F p = (p : ℝ) / ((p : ℝ) - 1) := by
          simp [F, twoAPLocalFactor, p.property.ne_one, hq, hd]
        rw [hval, he, abs_of_nonneg (div_nonneg zero_le_one hr.le), ite_eq_left hq]
        linarith [(div_le_one hr).2 hr1]
      · have hval : F p = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
          simp [F, twoAPLocalFactor, p.property.ne_one, hq, hd]
        rw [hval, hneg, ite_eq_left hq]
        linarith
    · by_cases hd : (p : ℕ) ∣ n
      · have hval : F p = 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
          simp [F, twoAPLocalFactor, p.property.ne_one, hq, hd]
        rw [hval, hneg, ite_eq_right hq, add_zero]
      · have hpow : ((p : ℝ) - 1) ^ 2 ≤ ((p : ℝ) - 1) ^ 3 :=
          pow_le_pow_right₀ hr1 (by norm_num)
        have hle := one_div_le_one_div_of_le (show 0 < ((p : ℝ) - 1) ^ 2 by positivity) hpow
        have hval : F p = 1 + 1 / ((p : ℝ) - 1) ^ 3 := by
          simp [F, twoAPLocalFactor, p.property.ne_one, hq, hd]
        rw [hval, add_sub_cancel_left,
          abs_of_nonneg (div_nonneg zero_le_one (pow_nonneg hr.le 3)), ite_eq_right hq, add_zero]
        exact hle
  have hG := summable_pert G (q := 3) (by norm_num) (fun k hk => by
    simpa [G, hk] using hlocal ⟨k, hk⟩)
  have hFs : Summable (fun p : Nat.Primes => F p - 1) := by
    refine (hG.subtype Nat.Prime).congr (fun p => ?_)
    change (if (p : ℕ).Prime then G p - 1 else 0) = F p - 1
    simp [G, p.property]
  have hfsNat := summable_pert f2 (q := 1) one_pos (fun k hk => by
    have hnonneg : 0 ≤ 1 / ((k : ℝ) - 1) ^ 2 := by positivity
    have hnot : ¬ k ∣ 1 := fun h => hk.ne_one (Nat.dvd_one.mp h)
    by_cases h2 : k = 2
    · simp [f2, h2]
    · simp only [f2, ite_eq_right h2, ite_eq_right hnot, add_zero]
      rw [show 1 - 1 / ((k : ℝ) - 1) ^ 2 - 1 = -(1 / ((k : ℝ) - 1) ^ 2) by ring,
        abs_neg, abs_of_nonneg hnonneg])
  have hfs : Summable (fun p : Nat.Primes => f2 p - 1) := by
    refine (hfsNat.subtype Nat.Prime).congr (fun p => ?_)
    change (if (p : ℕ).Prime then f2 p - 1 else 0) = f2 p - 1
    rw [ite_eq_left p.property]
  have hle (p : Nat.Primes) : f2 p ≤ F p := by
    by_cases hp : (p : ℕ) = 2
    · rw [htwo p hp, f2, ite_eq_left hp]
      norm_num
    rw [f2, ite_eq_right hp]
    have hp2 : (2 : ℝ) ≤ (p : ℕ) := by exact_mod_cast p.property.two_le
    have hsq : 0 ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    unfold F twoAPLocalFactor
    split_ifs
    · exact le_rfl
    · have h : 0 ≤ 1 / ((p : ℝ) - 1) ^ 3 := by
        apply div_nonneg zero_le_one (pow_nonneg (by linarith) _)
      linarith
    · have hr : 0 < (p : ℝ) - 1 := by linarith
      have h : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := (le_div_iff₀ hr).2 (by linarith)
      linarith
  have hpos (p : Nat.Primes) : 0 < f2 p := by
    by_cases hp : (p : ℕ) = 2
    · simp [f2, hp]
    have hp3 : (3 : ℝ) ≤ (p : ℕ) := by
      exact_mod_cast (show 3 ≤ (p : ℕ) by have := p.property.two_le; omega)
    have hr : 1 < ((p : ℝ) - 1) ^ 2 := by nlinarith
    rw [f2, ite_eq_right hp]
    exact sub_pos.mpr ((div_lt_one (by linarith)).2 hr)
  have hFpos (p : Nat.Primes) : 0 < F p := (hpos p).trans_le (hle p)
  have hflog : Summable (fun p : Nat.Primes => Real.log (f2 p)) :=
    (Real.summable_log_one_add_of_summable hfs).congr (fun p => by congr 1; ring)
  have hFlog : Summable (fun p : Nat.Primes => Real.log (F p)) :=
    (Real.summable_log_one_add_of_summable hFs).congr (fun p => by congr 1; ring)
  have hc : twinC ≤ ∏' p : Nat.Primes, F p := by
    change (∏' p : Nat.Primes, f2 p) ≤ ∏' p : Nat.Primes, F p
    rw [← Real.rexp_tsum_eq_tprod hpos hflog, ← Real.rexp_tsum_eq_tprod hFpos hFlog]
    exact Real.exp_le_exp.mpr (hflog.tsum_le_tsum (fun p => Real.log_le_log (hpos p) (hle p)) hFlog)
  change twinC / 4 ≤ twoAPSingularSeries n 3 1 3 0
  have he : twoAPSingularSeries n 3 1 3 0 = (1 / 4) * ∏' p : Nat.Primes, F p := by
    simp [twoAPSingularSeries, F]
    norm_num [Nat.totient_prime (by decide : Nat.Prime 3)]
  rw [he]
  linarith


/-- Halupczok pages 332 and 342. In the displayed unrestricted residue
reading of Theorem 1.1, the first class can be three modulo three.
The prime sum then vanishes and the printed series stays positive. -/
theorem not_theorem11TwoProgressions : ¬ Theorem11TwoProgressions := by
  intro h
  obtain ⟨B, _, hB⟩ := h 1 (by norm_num)
  obtain ⟨C, Y₀, hY₀, hC⟩ := hB (1 / 12) (1 / 10) (by norm_num) (by norm_num)
    (fun _ => 1) (fun _ => by norm_num) 3 0
  have htw : 0 < twinC / 4 := by
    exact div_pos Decomp329e.twinC_pos (by norm_num)
  let d := twinC / 4
  obtain ⟨X₀, hX₀⟩ := pps_Q_one_eventually (B + 1)
  let m := ⌈max (max X₀ Y₀) (max 64 (Real.exp (max 3 (|C| / d + 1))))⌉₊
  let y : ℝ := m
  let n := 4 * m + 1
  have hm : max (max X₀ Y₀) (max 64 (Real.exp (max 3 (|C| / d + 1)))) ≤ y :=
    Nat.le_ceil _
  have hy0 : Y₀ ≤ y := (le_max_right _ _).trans ((le_max_left _ _).trans hm)
  have hy64 : 64 ≤ y := (le_max_left _ _).trans ((le_max_right _ _).trans hm)
  have hy : 0 < y := by linarith
  have hXle : X₀ ≤ y := (le_max_left _ _).trans ((le_max_left _ _).trans hm)
  have hyExp : Real.exp (max 3 (|C| / d + 1)) ≤ y :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hm)
  have hlog := (Real.le_log_iff_exp_le hy).2 hyExp
  have hlog3 : 3 ≤ Real.log y := (le_max_left _ _).trans hlog
  have hL : 0 < Real.log y := by linarith
  have hQ : 3 ≤ y * y ^ (-(1 / 2) : ℝ) * Real.log y ^ (-B) := calc
    3 ≤ Real.log y := hlog3
    _ ≤ (y * y ^ (-(1 / 2) : ℝ) * Real.log y ^ (-(B + 1))) * Real.log y := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hX₀ y hXle) hL.le
    _ = _ := by
      have he : Real.log y ^ (-(B + 1)) * Real.log y = Real.log y ^ (-B) := calc
        _ = Real.log y ^ (-(B + 1)) * Real.log y ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hL]; ring_nf
      rw [mul_assoc, he]
  have hn : Odd n := ⟨2 * m, by dsimp [n]; omega⟩
  have hnR : (n : ℝ) = 4 * y + 1 := by
    dsimp [n, y]
    push_cast
    ring
  have hpow : ((n : ℝ) - y) ^ (2 / 3 + 1 / 12 : ℝ) ≤ y := by
    rw [show (2 / 3 + 1 / 12 : ℝ) = 3 / 4 by norm_num]
    calc
      _ ≤ (4 * y) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by rw [hnR]; linarith) (by rw [hnR]; linarith) (by norm_num)
      _ = (4 : ℝ) ^ (3 / 4 : ℝ) * y ^ (3 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) hy.le
      _ ≤ y ^ (1 / 4 : ℝ) * y ^ (3 / 4 : ℝ) := by
        gcongr
        calc
          (4 : ℝ) ^ (3 / 4 : ℝ) = (64 : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) by norm_num,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
            norm_num
          _ ≤ _ := Real.rpow_le_rpow (by norm_num) hy64 (by norm_num)
      _ = _ := by rw [← Real.rpow_add hy, show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hpow' : y ^ (3 / 5 + 1 / 10 : ℝ) ≤ y := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y)
        (by norm_num : (3 / 5 + 1 / 10 : ℝ) ≤ 1)
  have hest := hC n y y y 3 1 hy0 hn (by rw [hnR]; linarith)
    (by rw [hnR]; nlinarith [sq_nonneg (y - 3)]) le_rfl (by simpa using hpow) le_rfl
    (by simpa using hpow') (by norm_num) (by simpa using hQ) le_rfl
    (by simpa using (by norm_num : (1 : ℝ) ≤ 3).trans hQ) (by rw [hnR]; norm_num; linarith)
  have hmem3 : (3 : ℕ) ∈ Finset.Icc 1 ⌊(3 : ℝ)⌋₊ := by norm_num
  have hmem1 : Finset.Icc 1 ⌊(1 : ℝ)⌋₊ = ({1} : Finset ℕ) := by norm_num
  rw [hmem1] at hest
  simp only [Finset.sum_singleton] at hest
  have hsmall := (Finset.single_le_sum
    (f := fun q => |ternSumTwoAP n y y y q 1 3 0 - twoAPSingularSeries n q 1 3 0 * y ^ 2|)
    (fun _ _ => abs_nonneg _) hmem3).trans hest
  have hz : ternSumTwoAP n y y y 3 1 3 0 = 0 :=
    ternSumTwoAP_left_noncoprime (by norm_num) (by norm_num) (by norm_num; linarith)
  have hT : d ≤ twoAPSingularSeries n 3 1 3 0 := twoAPSingularSeries_three_lower hn
  have hT0 : 0 ≤ twoAPSingularSeries n 3 1 3 0 := htw.le.trans hT
  rw [hz, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hT0 (sq_nonneg _)),
    Real.rpow_neg hL.le, Real.rpow_one] at hsmall
  have hsmall' : d ≤ C / Real.log y := by
    have he : C * y ^ 2 * (Real.log y)⁻¹ = C / Real.log y * y ^ 2 := by rw [div_eq_mul_inv]; ring
    rw [he] at hsmall
    exact hT.trans ((mul_le_mul_iff_of_pos_right (sq_pos_of_pos hy)).mp hsmall)
  have hbig : |C| / d + 1 ≤ Real.log y := (le_max_right _ _).trans hlog
  have hlt : C / Real.log y < d := by
    apply (div_lt_iff₀ hL).2
    have hd := (div_lt_iff₀ (show 0 < d from htw)).1 (show |C| / d < Real.log y by linarith)
    exact (le_abs_self C).trans_lt (by simpa only [mul_comm] using hd)
  exact (not_lt_of_ge hsmall') hlt


end LeanLab.Halupczok2012
