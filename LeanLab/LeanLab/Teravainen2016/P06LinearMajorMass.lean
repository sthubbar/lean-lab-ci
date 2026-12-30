/-
Teräväinen, arXiv:1611.08585v2, Section 10.3, pages 39 to 40.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06LinearMajor
import LeanLab.Teravainen2016.P06LinearMajorTools
import LeanLab.Teravainen2016.TypeIISaving
import LeanLab.PNTPort.BV.Helpers
import LeanLab.Tolev2009.CoefficientMoment314

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.P06

/-- The absolute pointwise mass in the linear sieve prefix is bounded by divisor counts
for the prime term and a reciprocal coefficient sum for the model term. -/
theorem linear_point_mass_le (K b : ℤ) (hK : 0 < K) (hb : 0 ≤ b)
    (X n : ℕ) (hn : X ≤ n) (hlog : 10 ≤ Real.log X) (ρ : ℝ)
    (g : ℕ → ℂ) (hgb : ∀ ℓ : ℕ, ‖g ℓ‖ ≤ (ℓ.divisors.card : ℝ) ^ 5 * Real.log ℓ ^ 2) :
    let u := (K * (n : ℤ) + b).toNat
    let v := (K * (n : ℤ) + b - 1).toNat
    (∑ d ∈ linArcModuli K X ρ, ‖linArcPoint K b X g d n‖) ≤
      (u.divisors.card : ℝ) * (v.divisors.card : ℝ) ^ 6 * Real.log X ^ 2 +
      (K : ℝ) * (∑ ℓ ∈ Icc 1 X, ‖g ℓ‖ / ℓ) *
        ∑ d ∈ linArcModuli K X ρ, 1 / (d.totient : ℝ) := by
  let u := (K * (n : ℤ) + b).toNat
  let v := (K * (n : ℤ) + b - 1).toNat
  let S := linArcModuli K X ρ
  let G := ∑ ℓ ∈ Icc 1 X, ‖g ℓ‖ / (ℓ : ℝ)
  let T := (v.divisors.card : ℝ) ^ 5 * Real.log X ^ 2
  have hT : 0 ≤ T := by positivity
  have hXr : 1 < (X : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg _)).mp (by linarith)
  have hX : 2 ≤ X := Nat.succ_le_of_lt (by exact_mod_cast hXr)
  have hnr : (X : ℝ) ≤ n := by exact_mod_cast hn
  have hnrI : (X : ℤ) ≤ n := by exact_mod_cast hn
  have hK1 : (1 : ℤ) ≤ K := by omega
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hKr0 : (0 : ℝ) ≤ K := zero_le_one.trans hKr
  have hnuI : (n : ℤ) ≤ K * (n : ℤ) := by
    simpa using mul_le_mul_of_nonneg_right hK1 (Int.natCast_nonneg n)
  have hu0 : 0 < K * (n : ℤ) + b := by omega
  have hv0 : 0 < K * (n : ℤ) + b - 1 := by omega
  have hu : (u : ℤ) = K * (n : ℤ) + b := Int.toNat_of_nonneg hu0.le
  have hv : (v : ℤ) = K * (n : ℤ) + b - 1 := Int.toNat_of_nonneg hv0.le
  have huN : u ≠ 0 := by omega
  have hvN : v ≠ 0 := by omega
  have hscale (d ℓ : ℕ) (hℓ : ℓ ∈ linArcScales K b X d) :
      1 ≤ ℓ ∧ (ℓ : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) ∧ ℓ ≤ X := by
    have h := mem_Icc.mp (mem_filter.mp hℓ).1
    have hr : (ℓ : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) :=
      (by exact_mod_cast h.2 : (ℓ : ℝ) ≤ (⌊(X : ℝ) ^ (9 / 10 : ℝ)⌋₊ : ℕ)).trans
        (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hh : (X : ℝ) ^ (9 / 10 : ℝ) ≤ X := by
      convert Real.rpow_le_rpow_of_exponent_le hXr.le (by norm_num : (9 / 10 : ℝ) ≤ 1) using 1
      simp
    exact ⟨h.1, hr, by exact_mod_cast hr.trans hh⟩
  have hprime (d ℓ : ℕ) (hp : n ∈ linArcPrimeIndices K b X ℓ d) :
      d ∈ u.divisors ∧ ℓ ∈ v.divisors := by
    obtain ⟨_, ⟨p, _, he⟩, hd⟩ := mem_filter.mp hp
    have hdZ : (d : ℤ) ∣ (u : ℤ) := hu.symm ▸ hd
    have hlZ : (ℓ : ℤ) ∣ (v : ℤ) := ⟨p, by linarith only [he, hv]⟩
    exact ⟨Nat.mem_divisors.mpr ⟨by exact_mod_cast hdZ, huN⟩,
      Nat.mem_divisors.mpr ⟨by exact_mod_cast hlZ, hvN⟩⟩
  have ht (d ℓ : ℕ) (hℓ : ℓ ∈ linArcScales K b X d)
      (hlv : ℓ ∈ v.divisors) : ‖g ℓ‖ ≤ T := by
    obtain ⟨hℓ1, _, hℓX⟩ := hscale d ℓ hℓ
    have hc : (ℓ.divisors.card : ℝ) ≤ v.divisors.card := by
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hvN (Nat.dvd_of_mem_divisors hlv))
    have hl : Real.log ℓ ≤ Real.log X := Real.log_le_log
      (by exact_mod_cast hℓ1) (by exact_mod_cast hℓX)
    have hl0 : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast hℓ1)
    exact (hgb ℓ).trans
      (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 5)
        (pow_le_pow_left₀ hl0 hl 2) (sq_nonneg _) (by positivity))
  have hP (d : ℕ) :
      (∑ ℓ ∈ linArcScales K b X d, if n ∈ linArcPrimeIndices K b X ℓ d then ‖g ℓ‖ else 0)
        ≤ if d ∈ u.divisors then (v.divisors.card : ℝ) * T else 0 := by
    rw [← sum_filter]
    by_cases hd : d ∈ u.divisors
    · rw [ite_eq_left hd]
      refine (sum_le_sum fun ℓ hℓ =>
        ht d ℓ (mem_filter.mp hℓ).1 (hprime d ℓ (mem_filter.mp hℓ).2).2).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by
        exact_mod_cast card_le_card
          (fun ℓ hℓ => (hprime d ℓ (mem_filter.mp hℓ).2).2)) hT
    · rw [ite_eq_right hd]
      have he : (linArcScales K b X d).filter (fun ℓ => n ∈ linArcPrimeIndices K b X ℓ d) = ∅ :=
        eq_empty_of_forall_notMem fun ℓ hl => hd (hprime d ℓ (mem_filter.mp hl).2).1
      rw [he, sum_empty]
  have hModel (d ℓ : ℕ) (hℓ : ℓ ∈ linArcScales K b X d) :
      ‖linArcModelCoeff K b d / linArcDenominator K ℓ n‖ ≤
        ((K : ℝ) / (d.totient : ℝ)) / (ℓ : ℝ) := by
    obtain ⟨hℓ1, hℓcut, _⟩ := hscale d ℓ hℓ
    have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ1
    have hRatio : (X : ℝ) ^ (1 / 10 : ℝ) ≤ (K : ℝ) * n / ℓ := by
      apply (le_div_iff₀ hℓpos).mpr
      calc
        _ ≤ (X : ℝ) ^ (1 / 10 : ℝ) * (X : ℝ) ^ (9 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left hℓcut (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = (X : ℝ) := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < X),
            show (1 / 10 : ℝ) + 9 / 10 = 1 by norm_num, Real.rpow_one]
        _ ≤ (K : ℝ) * n := hnr.trans (by
          simpa only [one_mul] using (mul_le_mul_of_nonneg_right hKr (Nat.cast_nonneg n)))
    have hdenlog : 1 ≤ Real.log ((K : ℝ) * n / ℓ) := by
      have hh := Real.log_le_log (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < X) _) hRatio
      rw [Real.log_rpow (by positivity : (0 : ℝ) < X)] at hh
      linarith
    let F : ℕ := Nat.totient (K.natAbs / Int.gcd (b - 1) K)
    have hF : (K : ℝ) / (F : ℝ) ≤ (K : ℝ) := by
      rcases Nat.eq_zero_or_pos F with h | h
      · simp [h, hKr0]
      · exact div_le_self hKr0 (by exact_mod_cast h)
    have hcoef : 0 ≤ (1 / (d.totient : ℝ)) * ((K : ℝ) / (F : ℝ)) := by positivity
    have hden : (0 : ℝ) ≤ (ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ) :=
      mul_nonneg hℓpos.le (zero_le_one.trans hdenlog)
    unfold linArcModelCoeff linArcDenominator
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hcoef, abs_of_nonneg hden]
    have hdenle : (ℓ : ℝ) ≤ (ℓ : ℝ) * Real.log ((K : ℝ) * n / ℓ) := by
      simpa only [mul_one] using (mul_le_mul_of_nonneg_left hdenlog hℓpos.le)
    calc
      _ ≤ ((1 / (d.totient : ℝ)) * ((K : ℝ) / (F : ℝ))) / (ℓ : ℝ) :=
        div_le_div_of_nonneg_left hcoef hℓpos hdenle
      _ ≤ ((1 / (d.totient : ℝ)) * (K : ℝ)) / (ℓ : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by positivity)) hℓpos.le
      _ = _ := by ring
  have hPer (d : ℕ) :
      ‖linArcPoint K b X g d n‖ ≤
        (if d ∈ u.divisors then (v.divisors.card : ℝ) * T else 0) +
          (K : ℝ) / (d.totient : ℝ) * G := by
    unfold linArcPoint
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ ℓ ∈ linArcScales K b X d,
          ((if n ∈ linArcPrimeIndices K b X ℓ d then ‖g ℓ‖ else 0) +
            ((K : ℝ) / (d.totient : ℝ)) * (‖g ℓ‖ / (ℓ : ℝ))) := by
        refine sum_le_sum fun ℓ hℓ => ?_
        rw [norm_mul]
        have hh := add_le_add_right (hModel d ℓ hℓ)
          ‖(if n ∈ linArcPrimeIndices K b X ℓ d then (1 : ℂ) else 0)‖
        refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans hh) (norm_nonneg (g ℓ))).trans_eq ?_
        by_cases h : n ∈ linArcPrimeIndices K b X ℓ d
        · simp [h]; ring
        · simp [h]; ring
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        refine add_le_add (hP d) (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact sum_le_sum_of_subset_of_nonneg
          (fun ℓ hℓ => mem_Icc.mpr ⟨(hscale d ℓ hℓ).1, (hscale d ℓ hℓ).2.2⟩)
          (fun _ _ _ => by positivity)
  change (∑ d ∈ S, ‖linArcPoint K b X g d n‖) ≤ _
  calc
    _ ≤ _ := sum_le_sum fun d _ => hPer d
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter]
      have hA : (∑ _ ∈ S.filter (· ∈ u.divisors), (v.divisors.card : ℝ) * T) ≤
          (u.divisors.card : ℝ) * (v.divisors.card : ℝ) ^ 6 * Real.log X ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
        have hc : ((S.filter (· ∈ u.divisors)).card : ℝ) ≤ u.divisors.card := by
          exact_mod_cast card_le_card (fun _ hd => (mem_filter.mp hd).2)
        dsimp only [T]
        calc
          _ ≤ (u.divisors.card : ℝ) * ((v.divisors.card : ℝ) *
            ((v.divisors.card : ℝ) ^ 5 * Real.log X ^ 2)) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by ring
      have hB : (∑ d ∈ S, (K : ℝ) / (d.totient : ℝ) * G) =
          (K : ℝ) * G * ∑ d ∈ S, 1 / (d.totient : ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      exact add_le_add hA hB.le

set_option maxHeartbeats 800000 in
/-- The unweighted linear major-arc points have polynomial logarithmic quadratic mass.
The bound uses divisor moments and geometric size restrictions. -/
theorem linear_quadratic_mass (B : ℕ) :
    ∃ M : ℕ, ∃ E : ℝ, 0 ≤ E ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∀ K b : ℤ, 0 < K → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ ρ : ℝ, ρ ≤ 1 → ∀ g : ℕ → ℂ,
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ (ℓ.divisors.card : ℝ) ^ 5 * Real.log ℓ ^ 2) →
      ∑ j ∈ range X, (∑ d ∈ linArcModuli K X ρ, ‖linArcPoint K b X g d (X + j)‖) ^ 2 ≤
        E * X * Real.log X ^ M := by
  let r : ℕ := 2 ^ (14 : ℕ) - 1
  let M := max (B + r + 4) (2 * (B + 35))
  obtain ⟨C, hC, hφ⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  let E₁ : ℝ := 8 * (B + 3 : ℝ) ^ r
  let E₂ : ℝ := 2 * (2 ^ (33 : ℕ) * C) ^ 2
  refine ⟨M, E₁ + E₂, by positivity, ⌈Real.exp 10⌉₊, ?_⟩
  intro X hX K b hK hb hbK hKlog ρ hρ g hgb
  let L := Real.log X
  have hXexp : Real.exp 10 ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hX)
  have hL10 : 10 ≤ L := by
    rw [← Real.log_exp 10]
    exact Real.log_le_log (Real.exp_pos _) hXexp
  have hL : 1 ≤ L := by linarith
  have hLp : 0 < L := by linarith
  have hX1 : 1 < (X : ℝ) := (Real.log_pos_iff (Nat.cast_nonneg _)).mp hLp
  have hXn : 2 ≤ X := Nat.succ_le_of_lt (by exact_mod_cast hX1)
  have hXpos : (0 : ℝ) < X := by positivity
  have hKto : (K.toNat : ℤ) = K := Int.toNat_of_nonneg hK.le
  have hKtoR : (K.toNat : ℝ) = (K : ℝ) := by exact_mod_cast hKto
  have hK1 : (1 : ℤ) ≤ K := by omega
  let S := linArcModuli K X ρ
  let Y := 2 * K.toNat * X
  have hY : (Y : ℝ) = 2 * (K : ℝ) * X := by
    simp only [Y, Nat.cast_mul, Nat.cast_ofNat, hKtoR]
  have hYbound : (Y : ℝ) ≤ 2 * L ^ B * X := by
    rw [hY]
    gcongr
  have hlogY : Real.log Y ≤ (B + 2 : ℝ) * L := by
    rw [hY, Real.log_mul (by positivity) hXpos.ne',
      Real.log_mul (by norm_num) (by exact_mod_cast hK.ne')]
    have hlogK := Real.log_le_log (by exact_mod_cast hK) hKlog
    rw [Real.log_pow] at hlogK
    have hLL : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hLp).trans (by linarith)
    have hlogK' := hlogK.trans (mul_le_mul_of_nonneg_left hLL (Nat.cast_nonneg B))
    have hlog2 : Real.log 2 ≤ L := Real.log_le_log (by norm_num)
      (by exact_mod_cast hXn)
    dsimp [L] at hlogK' ⊢
    linarith only [hlogK', hlog2]
  have hHnY : LeanLab.HeathBrown1985.Hn Y ≤ (B + 3 : ℝ) * L :=
    (LeanLab.HeathBrown1985.Hn_le Y).trans (by linarith only [hlogY, hL])
  have hOrd (s Z : ℕ) :
      ∑ m ∈ Icc 1 Z, (m.divisors.card : ℝ) ^ s ≤
        Z * LeanLab.HeathBrown1985.Hn Z ^ (2 ^ s - 1) := by
    induction s generalizing Z with
    | zero => simp [Nat.card_Icc]
    | succ s ih =>
      have h₁ : 0 < (2 : ℕ) ^ s := by positivity
      have h₂ : (2 : ℕ) ^ s - 1 + 2 ^ s = 2 ^ (s + 1) - 1 := by
        rw [pow_succ]
        omega
      simpa only [h₂] using LeanLab.Tolev2009.DivisorMoment.moment_step
        Z s (2 ^ s - 1) (2 ^ s) (fun T _ => ih T)
        (LeanLab.Tolev2009.CoefficientMoment314.reciprocal_moment s Z)
  have hYmass : (∑ m ∈ Icc 1 Y, (m.divisors.card : ℝ) ^ 14) ≤
      (2 * (B + 3 : ℝ) ^ r) * X * L ^ (B + r) := by
    calc
      _ ≤ Y * LeanLab.HeathBrown1985.Hn Y ^ r := hOrd 14 Y
      _ ≤ (2 * L ^ B * X) * ((B + 3 : ℝ) * L) ^ r :=
        mul_le_mul hYbound (pow_le_pow_left₀ (LeanLab.HeathBrown1985.Hn_nonneg _) hHnY r)
          (pow_nonneg (LeanLab.HeathBrown1985.Hn_nonneg Y) r) (by positivity)
      _ = _ := by rw [mul_pow, pow_add]; ac_rfl
  have hS : S ⊆ Icc 1 X := by
    intro d hd
    have hdata := (mem_filter.mp hd)
    obtain ⟨_, ps, hps, _, hprime, _⟩ := hdata.2.1
    have hd1 : 1 ≤ d := hps ▸ List.prod_pos (fun p hp => (hprime p hp).1.pos)
    have hdfloor := Nat.lt_succ_iff.mp (mem_range.mp hdata.1)
    have hdR : (d : ℝ) ≤ (X : ℝ) ^ ρ :=
      (by exact_mod_cast hdfloor : (d : ℝ) ≤ (⌊(X : ℝ) ^ ρ⌋₊ : ℕ)).trans
        (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    have hrho : (X : ℝ) ^ ρ ≤ X := by
      simpa using Real.rpow_le_rpow_of_exponent_le hX1.le hρ
    exact mem_Icc.mpr ⟨hd1, by exact_mod_cast hdR.trans hrho⟩
  let G := ∑ ℓ ∈ Icc 1 X, ‖g ℓ‖ / (ℓ : ℝ)
  let R := ∑ d ∈ S, (1 : ℝ) / (d.totient : ℝ)
  have hGn : 0 ≤ G := sum_nonneg fun _ _ => by positivity
  have hRn : 0 ≤ R := sum_nonneg fun _ _ => by positivity
  have hG : G ≤ 2 ^ (32 : ℕ) * L ^ (34 : ℕ) := by
    calc
      _ ≤ ∑ ℓ ∈ Icc 1 X, L ^ 2 * ((ℓ.divisors.card : ℝ) ^ 5 / (ℓ : ℝ)) := by
        apply sum_le_sum
        intro ℓ hℓ
        have hlog : Real.log ℓ ≤ L := Real.log_le_log
          (by exact_mod_cast (mem_Icc.mp hℓ).1) (by exact_mod_cast (mem_Icc.mp hℓ).2)
        have hlog0 : 0 ≤ Real.log ℓ := Real.log_nonneg (by exact_mod_cast (mem_Icc.mp hℓ).1)
        rw [← mul_div_assoc, mul_comm (L ^ 2)]
        exact div_le_div_of_nonneg_right
          ((hgb ℓ).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlog0 hlog 2) (by positivity))) (Nat.cast_nonneg ℓ)
      _ ≤ L ^ 2 * ((2 : ℝ) ^ 32 * L ^ 32) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [show (2 : ℕ) ^ 5 = 32 by decide] using
          LeanLab.Tolev2009.CoefficientMoment314.reciprocal_moment_log 5 X hL
      _ = _ := by rw [show (34 : ℕ) = 2 + 32 by decide, pow_add]; ring
  have hR : R ≤ 2 * C * L :=
    ((sum_le_sum_of_subset_of_nonneg hS fun _ _ _ => by positivity).trans (hφ X)).trans
      (by nlinarith only [hL, mul_nonneg hC.le (sub_nonneg.mpr hL)])
  let D := (2 : ℝ) ^ 33 * C * L ^ (B + 35)
  have hmod : (K : ℝ) * G * R ≤ D := by
    calc
      _ ≤ (L ^ B * (2 ^ (32 : ℕ) * L ^ (34 : ℕ))) * (2 * C * L) :=
        mul_le_mul (mul_le_mul hKlog hG hGn (by positivity)) hR hRn (by positivity)
      _ = _ := by
        dsimp [D]
        rw [pow_add, show (35 : ℕ) = 34 + 1 by decide, pow_add, pow_one]
        ring
  let f (s : ℤ) (j : ℕ) := (K * (↑(X + j) : ℤ) + b - s).toNat
  have hf (s : ℤ) (_hs0 : 0 ≤ s) (hs1 : s ≤ 1) (j : ℕ) :
      (f s j : ℤ) = K * (↑(X + j) : ℤ) + b - s := by
    apply Int.toNat_of_nonneg
    have hj : (1 : ℤ) ≤ ↑(X + j) := by exact_mod_cast (show 1 ≤ X + j by omega)
    have hh := mul_le_mul_of_nonneg_left hj hK.le
    linarith only [hh, hb, hs1, hK1]
  have hfI (s : ℤ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      Set.InjOn (f s) ↑(range X) := by
    intro j _ j' _ he
    have he' : (f s j : ℤ) = f s j' := by exact_mod_cast he
    rw [hf s hs0 hs1, hf s hs0 hs1] at he'
    have hh : K * (↑(X + j) : ℤ) = K * (↑(X + j') : ℤ) := by linarith only [he']
    exact Nat.add_left_cancel (Int.ofNat.inj (mul_left_cancel₀ hK.ne' hh))
  have hfS (s : ℤ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      (range X).image (f s) ⊆ Icc 1 Y := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hm
    have hj' := mem_range.mp hj
    have hlow : (2 : ℤ) ≤ ↑(X + j) := by exact_mod_cast (show 2 ≤ X + j by omega)
    have hhigh : (↑(X + j) : ℤ) + 1 ≤ 2 * (X : ℤ) := by
      exact_mod_cast (show X + j + 1 ≤ 2 * X by omega)
    have hlow' := mul_le_mul_of_nonneg_left hlow hK.le
    have hhigh' := mul_le_mul_of_nonneg_left hhigh hK.le
    have hYz : (Y : ℤ) = K * (2 * (X : ℤ)) := by
      simp only [Y, Nat.cast_mul, Nat.cast_ofNat, hKto]
      ring
    refine mem_Icc.mpr ⟨?_, ?_⟩
    · suffices (1 : ℤ) ≤ f s j by exact_mod_cast this
      rw [hf s hs0 hs1]
      linarith only [hlow', hb, hs1, hK1]
    · suffices (f s j : ℤ) ≤ Y by exact_mod_cast this
      rw [hf s hs0 hs1, hYz]
      linarith only [hhigh', hbK, hs0]
  have hMoment (s : ℤ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      ∑ j ∈ range X, ((f s j).divisors.card : ℝ) ^ 14 ≤
        (2 * (B + 3 : ℝ) ^ r) * X * L ^ (B + r) := by
    rw [← sum_image (f := fun m : ℕ => (m.divisors.card : ℝ) ^ 14) (hfI s hs0 hs1)]
    exact (sum_le_sum_of_subset_of_nonneg (hfS s hs0 hs1)
      fun _ _ _ => by positivity).trans hYmass
  let A (j : ℕ) := (∑ d ∈ S, ‖linArcPoint K b X g d (X + j)‖)
  have hAj (j : ℕ) :
      A j ^ 2 ≤ 2 * (((f 0 j).divisors.card : ℝ) ^ 14 +
        ((f 1 j).divisors.card : ℝ) ^ 14) * L ^ 4 + 2 * D ^ 2 := by
    let a : ℝ := (f 0 j).divisors.card
    let b' : ℝ := (f 1 j).divisors.card
    have ha : 0 ≤ a := Nat.cast_nonneg _
    have hb' : 0 ≤ b' := Nat.cast_nonneg _
    have hA : A j ≤ a * b' ^ 6 * L ^ 2 + D := by
      have h := linear_point_mass_le K b hK hb X (X + j) (Nat.le_add_right X j) hL10 ρ g hgb
      dsimp only [a, b', f]
      simp only [sub_zero]
      exact h.trans (add_le_add_right hmod _)
    have hAn : 0 ≤ A j := sum_nonneg fun _ _ => norm_nonneg _
    have hAB : (a * b' ^ 6) ^ 2 ≤ a ^ 14 + b' ^ 14 := by
      rcases le_total a b' with h | h
      · have h' := mul_le_mul_of_nonneg_right h (pow_nonneg hb' 6)
        refine (pow_le_pow_left₀ (by positivity) h' 2).trans ?_
        rw [show (b' * b' ^ 6) ^ 2 = b' ^ 14 by ring]
        exact le_add_of_nonneg_left (pow_nonneg ha _)
      · have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb' h 6) ha
        refine (pow_le_pow_left₀ (by positivity) h' 2).trans ?_
        rw [show (a * a ^ 6) ^ 2 = a ^ 14 by ring]
        exact le_add_of_nonneg_right (pow_nonneg hb' _)
    calc
      _ ≤ (a * b' ^ 6 * L ^ 2 + D) ^ 2 := pow_le_pow_left₀ hAn hA 2
      _ ≤ 2 * (a * b' ^ 6) ^ 2 * L ^ 4 + 2 * D ^ 2 := by
        nlinarith only [sq_nonneg (a * b' ^ 6 * L ^ 2 - D)]
      _ ≤ _ := by gcongr
  change ∑ j ∈ range X, A j ^ 2 ≤ _
  calc
    _ ≤ ∑ j ∈ range X, (2 * (((f 0 j).divisors.card : ℝ) ^ 14 +
        ((f 1 j).divisors.card : ℝ) ^ 14) * L ^ 4 + 2 * D ^ 2) :=
      sum_le_sum fun j _ => hAj j
    _ = 2 * ((∑ j ∈ range X, ((f 0 j).divisors.card : ℝ) ^ 14) +
        ∑ j ∈ range X, ((f 1 j).divisors.card : ℝ) ^ 14) * L ^ 4 +
          (X : ℝ) * (2 * D ^ 2) := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_add_distrib,
        sum_const, card_range, nsmul_eq_mul]
    _ ≤ E₁ * X * L ^ (B + r + 4) + E₂ * X * L ^ (2 * (B + 35)) := by
      have h1 := hMoment 0 (by norm_num) (by norm_num)
      have h2 := hMoment 1 (by norm_num) (by norm_num)
      calc
        _ ≤ 2 * (((2 * (B + 3 : ℝ) ^ r) * X * L ^ (B + r)) +
            ((2 * (B + 3 : ℝ) ^ r) * X * L ^ (B + r))) * L ^ 4 +
            (X : ℝ) * (2 * D ^ 2) := by gcongr
        _ = _ := by
          have hDsquare : D ^ 2 = ((2 : ℝ) ^ 33 * C) ^ 2 * L ^ (2 * (B + 35)) := by
            dsimp only [D]
            rw [mul_pow, ← pow_mul, Nat.mul_comm (B + 35) 2]
          dsimp only [E₁, E₂]
          rw [hDsquare, pow_add L (B + r) 4, ← two_mul]
          have h8 : (2 : ℝ) * 2 * 2 = 8 := by norm_num
          rw [← h8]
          ac_rfl
    _ ≤ (E₁ + E₂) * X * L ^ M := by
      rw [add_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_left _ _))
        (by positivity)) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (le_max_right _ _))
        (by positivity))

/-- CONDITIONAL on the arithmetic average over the prefix endpoints from Section 10.3.
Quadratic mass and finite interpolation give the uniform estimate needed for partial summation. -/
theorem linear_major_prefix_of_endpoint_average
    (ρ σ : ℝ) (hρ : 0 ≤ ρ) (hρhalf : ρ < 1 / 2) (hσ : 3 < σ) (hσfour : σ < 4)
    (B H : ℕ)
    (hAvg : ∀ T : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∃ X₁ : ℕ, ∀ X : ℕ, X₁ ≤ X →
      ∀ K b : ℤ, Amenable K b → 0 ≤ b → b < K → (K : ℝ) ≤ Real.log X ^ B →
      ∀ g : ℕ → ℂ, ConvType X σ g →
      (∀ ℓ : ℕ, (ℓ : ℝ) < (X : ℝ) ^ (1 / σ) → g ℓ = 0) →
      (∀ ℓ : ℕ, ‖g ℓ‖ ≤ (ℓ.divisors.card : ℝ) ^ 5 * Real.log ℓ ^ 2) →
        (∑ k ∈ range (X + 1), ∑ d ∈ linArcModuli K X ρ,
          ‖∑ j ∈ range k, linArcPoint K b X g d (X + j)‖) ≤
          D * (X : ℝ) ^ 2 / Real.log X ^ T) :
    type_of% (leaf_P06_linear_major_prefix ρ σ hρ hρhalf hσ hσfour B H) := by
  obtain ⟨M, E, hE, X₀, hMass⟩ := linear_quadratic_mass B
  obtain ⟨D, hD, X₁, hA⟩ := hAvg (M + 3 * H)
  let X₂ := ⌈Real.exp 1⌉₊
  refine ⟨D + Real.sqrt E, add_nonneg hD (Real.sqrt_nonneg _), max (max X₀ X₁) X₂, ?_⟩
  intro X hX K b hAmen hb hbK hK g hg hgs hgb k hk
  have hX01 : max X₀ X₁ ≤ X := (le_max_left _ _).trans hX
  have hXexp : Real.exp 1 ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (max X₀ X₁) X₂).trans hX)
  have hXpos : (0 : ℝ) < X := (Real.exp_pos 1).trans_le hXexp
  have hL : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) hXexp
  have hKpos : 0 < K := zero_lt_one.trans_le hAmen.1
  exact prefix_norm_le_of_average (linArcModuli K X ρ)
    (fun d j => linArcPoint K b X g d (X + j))
    (Nat.cast_pos.mp hXpos) hL hE M H
    (hMass X ((le_max_left _ _).trans hX01) K b hKpos hb hbK hK ρ
      (hρhalf.le.trans (by norm_num)) g hgb)
    (hA X ((le_max_right _ _).trans hX01) K b hAmen hb hbK hK g hg hgs hgb) hk

/-- Both factors in display 10.10 exceed a fixed logarithmic cutoff at large scales,
including after the common divisor is removed from the convolution index. -/
theorem linear_major_product_factors_above_log (A B : ℕ) :
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ δ ℓ p : ℕ, 0 < δ → δ ∣ ℓ →
      (δ : ℝ) ≤ Real.log X ^ B →
      (X : ℝ) ^ (1 / 4 : ℝ) ≤ (ℓ : ℝ) →
      (ℓ : ℝ) ≤ (X : ℝ) ^ (9 / 10 : ℝ) → (X : ℝ) ≤ ((ℓ / δ : ℕ) : ℝ) * p →
      Real.log X ^ A < ((ℓ / δ : ℕ) : ℝ) ∧ Real.log X ^ A < (p : ℝ) := by
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (eventually_log_pow_le_rpow A (s := (1 / 20 : ℝ)) (by norm_num))
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.mp
    (eventually_log_pow_le_rpow B (s := (1 / 20 : ℝ)) (by norm_num))
  refine ⟨max 2 (max ⌈X₁⌉₊ ⌈X₂⌉₊), ?_⟩
  intro X hX δ ℓ p hδ hdiv hΔ hlo hhi hprod
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hX1 : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hXp : (0 : ℝ) < X := zero_lt_one.trans hX1
  have hceil : max ⌈X₁⌉₊ ⌈X₂⌉₊ ≤ X := (le_max_right _ _).trans hX
  have hceil₁ : X₁ ≤ (X : ℝ) :=
    (Nat.le_ceil X₁).trans (by exact_mod_cast (le_max_left ⌈X₁⌉₊ ⌈X₂⌉₊).trans hceil)
  have hceil₂ : X₂ ≤ (X : ℝ) :=
    (Nat.le_ceil X₂).trans (by exact_mod_cast (le_max_right ⌈X₁⌉₊ ⌈X₂⌉₊).trans hceil)
  have hlog := hX₁ (X : ℝ) hceil₁
  have hδX := hΔ.trans (hX₂ (X : ℝ) hceil₂)
  let m : ℝ := ((ℓ / δ : ℕ) : ℝ)
  have hm : m * (δ : ℝ) = ℓ := by
    dsimp only [m]
    exact_mod_cast Nat.div_mul_cancel hdiv
  have hmlow : (X : ℝ) ^ (1 / 5 : ℝ) ≤ m := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hδ)
    calc
      _ ≤ (X : ℝ) ^ (1 / 5 : ℝ) * (X : ℝ) ^ (1 / 20 : ℝ) :=
        mul_le_mul_of_nonneg_left hδX (Real.rpow_nonneg hXp.le _)
      _ = (X : ℝ) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hXp, show (1 / 5 : ℝ) + 1 / 20 = 1 / 4 by norm_num]
      _ ≤ m * δ := hm.symm ▸ hlo
  have hmhi : m ≤ (X : ℝ) ^ (9 / 10 : ℝ) := by
    dsimp only [m]
    exact (by exact_mod_cast Nat.div_le_self ℓ δ : ((ℓ / δ : ℕ) : ℝ) ≤ (ℓ : ℝ)).trans hhi
  have hp : (X : ℝ) ^ (1 / 10 : ℝ) ≤ (p : ℝ) := by
    by_contra! hc
    have hmpos := (Real.rpow_pos_of_pos hXp (1 / 5 : ℝ)).trans_le hmlow
    have he := (mul_lt_mul_of_pos_left hc hmpos).trans_le
      (mul_le_mul_of_nonneg_right hmhi (Real.rpow_nonneg hXp.le (1 / 10 : ℝ)))
    rw [← Real.rpow_add hXp, show (9 / 10 : ℝ) + 1 / 10 = 1 by norm_num,
      Real.rpow_one] at he
    exact hprod.not_gt he
  exact ⟨hlog.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hX1
    (by norm_num : (1 / 20 : ℝ) < 1 / 5)).trans_le hmlow),
    hlog.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hX1
      (by norm_num : (1 / 20 : ℝ) < 1 / 10)).trans_le hp)⟩

end LeanLab.Teravainen2016.P06
