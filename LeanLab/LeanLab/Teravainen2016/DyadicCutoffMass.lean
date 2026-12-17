/-
Teräväinen, Section 11, page 45, after display 11.2.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.GT42SmallSet1122d
import LeanLab.Teravainen2016.LevelSetSplit
import LeanLab.Teravainen2016.BohrFourier
import Mathlib.NumberTheory.DiophantineApproximation.Basic

open Finset

namespace LeanLab.Teravainen2016

/-- The nonzero frequencies of size at most half the approximating
denominator stay away from the integers. -/
theorem distInt_mul_of_rational_approx {ξ : ℝ} {a r : ℤ} {q : ℕ}
    (hq : 0 < q) (ha : IsCoprime a (q : ℤ)) (hr : r ≠ 0) (hrq : 2 * r.natAbs ≤ q)
    (hξ : |ξ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    1 / (2 * (q : ℝ)) ≤ distInt ((r : ℝ) * ξ) := by
  let z := round ((r : ℝ) * ξ)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnum : r * a - z * q ≠ 0 := by
    intro hz
    have hdiv : (q : ℤ) ∣ r * a := ⟨z, by linarith⟩
    have hd : (q : ℤ) ∣ r := ha.symm.dvd_of_dvd_mul_right hdiv
    have hdNat : q ∣ r.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    have hrNat : 0 < r.natAbs := Int.natAbs_pos.mpr hr
    have := Nat.le_of_dvd hrNat hdNat
    omega
  have hone : (1 : ℝ) ≤ |((r * a - z * q : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hnum
  have hlo : 1 / (q : ℝ) ≤ |(r : ℝ) * ((a : ℝ) / q) - z| := by
    rw [show (r : ℝ) * ((a : ℝ) / q) - z = ((r * a - z * q : ℤ) : ℝ) / q by
      push_cast
      field_simp, abs_div, abs_of_pos hqR]
    exact div_le_div_of_nonneg_right hone hqR.le
  have hrR : |(r : ℝ)| ≤ (q : ℝ) / 2 := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, le_div_iff₀ (by norm_num)]
    exact_mod_cast (show r.natAbs * 2 ≤ q by omega)
  have htail : |(r : ℝ) * ((a : ℝ) / q - ξ)| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul, abs_sub_comm ((a : ℝ) / q) ξ]
    calc
      _ ≤ ((q : ℝ) / 2) * (1 / (q : ℝ) ^ 2) :=
        mul_le_mul hrR hξ (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have htri : |(r : ℝ) * ((a : ℝ) / q) - z| ≤
      |(r : ℝ) * ξ - z| + |(r : ℝ) * ((a : ℝ) / q - ξ)| := by
    rw [show (r : ℝ) * ((a : ℝ) / q) - z =
      ((r : ℝ) * ξ - z) + (r : ℝ) * ((a : ℝ) / q - ξ) by ring]
    exact abs_add_le _ _
  have hlow := hlo.trans htri
  change 1 / (2 * (q : ℝ)) ≤ |(r : ℝ) * ξ - z|
  have hdbl : (1 : ℝ) / q = 2 * (1 / (2 * (q : ℝ))) := by ring
  linarith only [hlow, htail, hdbl]

/-- A Fourier mode in that band has sum of norm at most q on every
integer interval, uniformly in the shift. -/
theorem norm_additive_mode_sum_of_rational_approx {ξ : ℝ} {a r : ℤ} {q : ℕ}
    (hq : 0 < q) (ha : IsCoprime a (q : ℤ)) (hr : r ≠ 0) (hrq : 2 * r.natAbs ≤ q)
    (hξ : |ξ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (κ : ℝ) (L U : ℕ) :
    ‖∑ n ∈ Ico L U, eC ((r : ℝ) * (ξ * n + κ))‖ ≤ q := by
  let x := (r : ℝ) * ξ
  let M := U - L
  have hx : 1 / (2 * (q : ℝ)) ≤ distInt x := distInt_mul_of_rational_approx hq ha hr hrq hξ
  have hx₀ : 0 ≤ distInt x := abs_nonneg _
  have hd : 4 * distInt x ≤ ‖eC x - 1‖ := by
    rw [← eC_sub_int x (round x)]
    exact GT42SmallSet1122d.gt42d_four_le_norm_eC_sub_one (abs_sub_round x)
  rw [Finset.sum_Ico_eq_sum_range]
  change ‖∑ n ∈ range M, eC ((r : ℝ) * (ξ * ((L + n : ℕ) : ℝ) + κ))‖ ≤ q
  have heq : (∑ n ∈ range M, eC ((r : ℝ) * (ξ * ((L + n : ℕ) : ℝ) + κ))) =
      eC ((r : ℝ) * (ξ * L + κ)) * ∑ n ∈ range M, eC x ^ n := by
    rw [mul_sum]
    refine sum_congr rfl (fun n _ => ?_)
    rw [← lss_eC_nat_mul, ← lss_eC_add]
    congr 1
    dsimp [x]
    push_cast
    ring
  rw [heq, norm_mul, eC_norm, one_mul]
  by_cases hM : 1 ≤ M
  · apply (GT42SmallSet1122d.gt42d_geom_norm_le _ hM _ (eC_norm x) _ hx₀ hd).trans
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hb := mul_le_mul_of_nonneg_left hx (show 0 ≤ (2 : ℝ) * M by positivity)
    have he : (2 : ℝ) * M * (1 / (2 * (q : ℝ))) = M / q := by ring
    rw [he] at hb
    have hmax : (M : ℝ) / q ≤ max 1 (2 * (M : ℝ) * distInt x) := hb.trans (le_max_right _ _)
    exact (div_le_iff₀ (zero_lt_one.trans_le (le_max_left _ _))).mpr
      (by simpa only [mul_comm] using (div_le_iff₀ hqR).mp hmax)
  · have : M = 0 := by omega
    simp [this]

/-- The norm of the contribution of all frequencies above the cutoff
is bounded by the absolute Fourier tail times the total absolute weight. -/
theorem vinogradov_fourier_tail_le {ι : Type*} (s : Finset ι) (ω : ι → ℂ) (u : ι → ℝ)
    (c : ℤ → ℂ) (R T : ℝ) (hc : Summable (fun r => ‖c r‖))
    (hT : (∑' r : ℤ, if R < |(r : ℝ)| then ‖c r‖ else 0) ≤ T) :
    ‖∑ n ∈ s, ω n * ∑' r : ℤ, if R < |(r : ℝ)| then c r * eC ((r : ℝ) * u n) else 0‖ ≤
      (∑ n ∈ s, ‖ω n‖) * T := by
  classical
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum (fun n _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have he (r : ℤ) :
      ‖if R < |(r : ℝ)| then c r * eC ((r : ℝ) * u n) else 0‖ =
        if R < |(r : ℝ)| then ‖c r‖ else 0 := by
    split_ifs <;> simp [eC_norm]
  have hsum :
      Summable (fun r : ℤ => ‖if R < |(r : ℝ)| then c r * eC ((r : ℝ) * u n) else 0‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hc
    rw [he]
    split_ifs <;> simp
  exact (norm_tsum_le_tsum_norm hsum).trans (by simpa only [he] using hT)

/-- On an interval, the Vinogradov cutoff has its constant-mode mass
up to the small-mode discrepancy and the absolute Fourier tail. -/
theorem vinogradov_cutoff_interval_mass {ξ κ η : ℝ} {a : ℤ} {q R : ℕ}
    (hq : 0 < q) (ha : IsCoprime a (q : ℤ)) (hR : 2 * R ≤ q)
    (hξ : |ξ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (χ : ℝ → ℝ) (c : ℤ → ℂ) (A T : ℝ) (hc₀ : c 0 = 0)
    (hc : Summable (fun r => ‖c r‖)) (hA : ∀ r, ‖c r‖ ≤ A)
    (hexp : ∀ t, (χ t : ℂ) = (η / 2 : ℝ) + ∑' r : ℤ, c r * eC ((r : ℝ) * t))
    (hT : (∑' r : ℤ, if (R : ℝ) < |(r : ℝ)| then ‖c r‖ else 0) ≤ T)
    (L U : ℕ) :
    |(∑ n ∈ Ico L U, χ (ξ * n + κ)) - ((U - L : ℕ) : ℝ) * (η / 2)| ≤
      (2 * (R : ℝ)) * (A * q) + ((U - L : ℕ) : ℝ) * T := by
  classical
  let S := Ico L U
  let B : Finset ℤ := (Icc (-(R : ℤ)) (R : ℤ)).erase 0
  let f (n : ℕ) (r : ℤ) := c r * eC ((r : ℝ) * (ξ * n + κ))
  let tail (n : ℕ) (r : ℤ) := if (R : ℝ) < |(r : ℝ)| then f n r else 0
  have hB (r : ℤ) : r ∈ B ↔ r ≠ 0 ∧ r.natAbs ≤ R := by
    rw [Finset.mem_erase, Finset.mem_Icc]
    have hr : (-(R : ℤ) ≤ r ∧ r ≤ R) ↔ r.natAbs ≤ R := by
      rw [← abs_le, Int.abs_eq_natAbs, Int.ofNat_le]
    exact and_congr_right (fun _ => hr)
  have hcard : B.card = 2 * R := by
    dsimp only [B]
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), Int.card_Icc]
    omega
  have hnorm (n : ℕ) (r : ℤ) : ‖f n r‖ = ‖c r‖ := by simp [f, eC_norm]
  have hsplit (n : ℕ) : ∑' r, f n r = (∑ r ∈ B, f n r) + ∑' r, tail n r := by
    let g (r : ℤ) := if r ∈ B then f n r else 0
    have hg : Summable g := summable_of_ne_finset_zero (s := B) (fun r hr => by simp [g, hr])
    have ht : Summable (tail n) := by
      apply Summable.of_norm
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_) hc
      dsimp only [tail]
      split_ifs <;> simp [hnorm]
    have hdec (r : ℤ) : f n r = g r + tail n r := by
      by_cases hr : r = 0
      · subst r
        simp [g, B, tail, f, hc₀]
      by_cases hb : r.natAbs ≤ R
      · have hmem := (hB r).mpr ⟨hr, hb⟩
        have hsml : |(r : ℝ)| ≤ R := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          exact_mod_cast hb
        simp [g, hmem, tail, not_lt_of_ge hsml]
      · have hmem : r ∉ B := fun h => hb ((hB r).mp h).2
        have hbig : (R : ℝ) < |(r : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
          exact_mod_cast Nat.lt_of_not_ge hb
        simp [g, hmem, tail, hbig]
    have htsum : (∑' r : ℤ, f n r) = (∑' r : ℤ, (g r + tail n r)) := tsum_congr hdec
    have hfin : (∑' r : ℤ, g r) = ∑ r ∈ B, f n r := by
      calc
        _ = ∑ r ∈ B, g r := tsum_eq_sum (s := B) (fun r hr => by simp [g, hr])
        _ = _ := sum_congr rfl (fun r hr => by simp [g, hr])
    rw [htsum, hg.tsum_add ht, hfin]
  have hχ (n : ℕ) :
      (χ (ξ * n + κ) : ℂ) - (η / 2 : ℝ) = (∑ r ∈ B, f n r) + ∑' r, tail n r := by
    rw [hexp]
    change _ + ∑' r, f n r - _ = _
    rw [add_sub_cancel_left, hsplit n]
  have hband :
      ‖∑ n ∈ S, ∑ r ∈ B, f n r‖ ≤ (2 * (R : ℝ)) * (A * q) := by
    rw [sum_comm]
    have hform (r : ℤ) : ∑ n ∈ S, f n r = c r * ∑ n ∈ S, eC ((r : ℝ) * (ξ * n + κ)) := by
      rw [mul_sum]
    simp_rw [hform]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _r ∈ B, A * q := by
        refine sum_le_sum (fun r hr => ?_)
        rw [norm_mul]
        obtain ⟨hr₀, hrR⟩ := (hB r).mp hr
        exact mul_le_mul (hA r)
          (norm_additive_mode_sum_of_rational_approx hq ha hr₀ (by omega) hξ κ L U)
          (norm_nonneg _) ((norm_nonneg _).trans (hA r))
      _ = _ := by rw [sum_const, nsmul_eq_mul, hcard]; push_cast; ring
  have hrest :
      ‖∑ n ∈ S, ∑' r, tail n r‖ ≤ ((U - L : ℕ) : ℝ) * T := by
    have h := vinogradov_fourier_tail_le S (fun _ => 1) (fun n => ξ * n + κ) c R T hc hT
    simpa [S, tail, f, Nat.card_Ico] using h
  have hsplitSum :
      ((∑ n ∈ S, χ (ξ * n + κ) : ℝ) : ℂ) - ((U - L : ℕ) : ℂ) * (η / 2 : ℝ) =
        (∑ n ∈ S, ∑ r ∈ B, f n r) + ∑ n ∈ S, ∑' r, tail n r := by
    rw [Complex.ofReal_sum, ← show ∑ _n ∈ S, ((η / 2 : ℝ) : ℂ) =
      ((U - L : ℕ) : ℂ) * (η / 2 : ℝ) by
        rw [sum_const, nsmul_eq_mul, Nat.card_Ico]]
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun n _ => hχ n)
  have hnormSplit := norm_add_le (∑ n ∈ S, ∑ r ∈ B, f n r) (∑ n ∈ S, ∑' r, tail n r)
  rw [← hsplitSum] at hnormSplit
  have htotal := hnormSplit.trans (add_le_add hband hrest)
  exact_mod_cast htotal


open Filter in
/-- On the rational-approximation scale N equal to q squared, the
unweighted Vinogradov cutoff has mass at least one quarter of eta times N
on every interval of length N once q is sufficiently large. -/
theorem vinogradov_cutoff_dyadic_mass {θ C A : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hC : 0 < C) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q₀ ≤ q →
      let N := q ^ 2
      let η := (N : ℝ) ^ (-θ)
      let P := η⁻¹ * Real.log η⁻¹ ^ C
      ∀ (ξ κ : ℝ) (a : ℤ), IsCoprime a (q : ℤ) →
        |ξ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 →
        ∀ (χ : ℝ → ℝ) (c : ℤ → ℂ), c 0 = 0 →
          Summable (fun r => ‖c r‖) →
          (∀ r, ‖c r‖ ≤ A * η) →
          (∀ t, (χ t : ℂ) = (η / 2 : ℝ) + ∑' r : ℤ, c r * eC ((r : ℝ) * t)) →
          (∑' r : ℤ, if P < |(r : ℝ)| then ‖c r‖ else 0) ≤ A / P →
          ∀ L : ℕ, η * N / 4 ≤ ∑ n ∈ Ico L (L + N), χ (ξ * n + κ) := by
  let t (q : ℕ) : ℝ := (q : ℝ) ^ (2 * θ)
  let k := max 2 (16 * A)
  let s := (1 - 2 * θ) / (2 * θ)
  have hs : 0 < s := div_pos (by linarith) (by positivity)
  have hk : 0 < k := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ht : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (show 0 < 2 * θ by positivity)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun q => Real.log (t q) ^ C) atTop atTop :=
    (tendsto_rpow_atTop hC).comp (Real.tendsto_log_atTop.comp ht)
  have hgrowth := ht.eventually ((isLittleO_log_rpow_rpow_atTop C hs).bound (one_div_pos.mpr hk))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (2 : ℕ), ht.eventually_ge_atTop (2 : ℝ),
    hlog.eventually_ge_atTop (8 * A), hgrowth] with q hq htq hlarge hpow
  let N := q ^ 2
  let η := (N : ℝ) ^ (-θ)
  let P := η⁻¹ * Real.log η⁻¹ ^ C
  let R := ⌊P⌋₊
  dsimp only
  intro ξ κ a ha hξ χ c hc₀ hc hcoef hexp hT L
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hη : 0 < η := by dsimp [η, N]; positivity
  have ht₀ : 0 < t q := by linarith
  have hinv : η⁻¹ = t q := by
    dsimp [η, N, t]
    rw [← Real.rpow_neg (by positivity), neg_neg, Nat.cast_pow,
      ← Real.rpow_natCast, ← Real.rpow_mul hqR.le]
    norm_num
  have hl : 0 < Real.log (t q) := Real.log_pos (by linarith)
  have hP : 0 < P := by dsimp only [P]; rw [hinv]; positivity
  have hqscale : t q * (t q) ^ s = (q : ℝ) := by
    calc
      _ = (t q) ^ (1 + s) := by rw [Real.rpow_add ht₀, Real.rpow_one]
      _ = (q : ℝ) ^ (2 * θ * (1 + s)) := (Real.rpow_mul hqR.le _ _).symm
      _ = q := by
        rw [show 2 * θ * (1 + s) = 1 by dsimp [s]; field_simp; ring, Real.rpow_one]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht₀.le _)] at hpow
  have hlk : k * Real.log (t q) ^ C ≤ (t q) ^ s := by
    calc
      _ ≤ k * (1 / k * (t q) ^ s) := mul_le_mul_of_nonneg_left hpow hk.le
      _ = _ := by field_simp
  have hPq : k * P ≤ q := by
    calc
      _ = t q * (k * Real.log (t q) ^ C) := by dsimp only [P]; rw [hinv]; ring
      _ ≤ t q * (t q) ^ s := mul_le_mul_of_nonneg_left hlk ht₀.le
      _ = q := hqscale
  have hRq : k * (R : ℝ) ≤ q := (mul_le_mul_of_nonneg_left (Nat.floor_le hP.le) hk.le).trans hPq
  have hband : 2 * R ≤ q := by
    exact_mod_cast (mul_le_mul_of_nonneg_right (le_max_left (2 : ℝ) (16 * A))
      (Nat.cast_nonneg (α := ℝ) R)).trans hRq
  have hAq : (16 * A) * (R : ℝ) ≤ q :=
    (mul_le_mul_of_nonneg_right (le_max_right (2 : ℝ) (16 * A)) (Nat.cast_nonneg R)).trans hRq
  have hbandErr : (2 * (R : ℝ)) * (A * η * q) ≤ η * (N : ℝ) / 8 := by
    have h := mul_le_mul_of_nonneg_right hAq (show 0 ≤ η * (q : ℝ) by positivity)
    dsimp [N]
    push_cast
    nlinarith only [h]
  have hPη : η * P = Real.log (t q) ^ C := by
    dsimp only [P]
    rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul, hinv]
  have htailErr : A / P ≤ η / 8 := by
    apply (div_le_iff₀ hP).mpr
    nlinarith only [hPη, hlarge]
  have hcut (r : ℤ) : (R : ℝ) < |(r : ℝ)| ↔ P < |(r : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, Nat.cast_lt]
    exact Nat.floor_lt hP.le
  have hTail : (∑' r : ℤ, if (R : ℝ) < |(r : ℝ)| then ‖c r‖ else 0) ≤ A / P := by
    simp_rw [hcut]
    exact hT
  have hM := vinogradov_cutoff_interval_mass (q := q) (R := R) (κ := κ)
    (show 0 < q by omega) ha hband hξ χ c (A * η) (A / P) hc₀ hc hcoef hexp hTail L (L + N)
  rw [Nat.add_sub_cancel_left] at hM
  have hTailBound := mul_le_mul_of_nonneg_left htailErr (Nat.cast_nonneg (α := ℝ) N)
  have hError := (abs_le.mp hM).1
  linarith only [hError, hbandErr, hTailBound]


/-- Irrational frequencies admit the reduced rational approximations at
arbitrarily large denominators used in display 11.2. -/
theorem exists_large_rational_approximation {ξ : ℝ} (hξ : Irrational ξ) (Q : ℕ) :
    ∃ (a : ℤ) (q : ℕ), Q ≤ q ∧ 0 < q ∧ IsCoprime a (q : ℤ) ∧
      |ξ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
  classical
  let B : ℤ := ⌈(|ξ| + 1) * (Q : ℝ)⌉
  let F : Finset ℚ := (Icc (-B) B ×ˢ range Q).image
    (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)
  obtain ⟨r, hr, hrF⟩ := (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hξ)
    |>.exists_notMem_finset F
  change |ξ - (r : ℝ)| < 1 / (r.den : ℝ) ^ 2 at hr
  have hr1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hrP : (0 : ℝ) < r.den := zero_lt_one.trans_le hr1
  have hrQ : Q ≤ r.den := by
    by_contra! h
    apply hrF
    have hdist : |ξ - (r : ℝ)| ≤ 1 :=
      hr.le.trans ((div_le_one (by positivity)).mpr (by nlinarith [sq_nonneg ((r.den : ℝ) - 1)]))
    have hsize : |(r : ℝ)| ≤ |ξ| + 1 := by
      calc
        _ = |ξ - (ξ - (r : ℝ))| := by ring_nf
        _ ≤ |ξ| + |ξ - (r : ℝ)| := abs_sub _ _
        _ ≤ _ := by linarith
    have hnum : (r.num : ℝ) = (r : ℝ) * r.den := by
      rw [Rat.cast_def, div_mul_cancel₀ _ hrP.ne']
    have hnumB : |(r.num : ℝ)| ≤ B := by
      rw [hnum, abs_mul, abs_of_pos hrP]
      calc
        _ ≤ (|ξ| + 1) * (Q : ℝ) := mul_le_mul hsize (by exact_mod_cast h.le)
          hrP.le (by positivity)
        _ ≤ _ := Int.le_ceil _
    have hnumInt : |r.num| ≤ B := by
      exact_mod_cast (show ((|r.num| : ℤ) : ℝ) ≤ B by simpa only [Int.cast_abs] using hnumB)
    exact mem_image.mpr ⟨(r.num, r.den), mem_product.mpr
      ⟨mem_Icc.mpr (abs_le.mp hnumInt), mem_range.mpr h⟩, Rat.num_div_den r⟩
  refine ⟨r.num, r.den, hrQ, r.pos, Int.isCoprime_iff_gcd_eq_one.mpr ?_, ?_⟩
  · simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using r.reduced
  · rw [← Rat.cast_def]
    exact hr.le

#print axioms distInt_mul_of_rational_approx
#print axioms norm_additive_mode_sum_of_rational_approx
#print axioms vinogradov_fourier_tail_le
#print axioms vinogradov_cutoff_interval_mass
#print axioms vinogradov_cutoff_dyadic_mass
#print axioms exists_large_rational_approximation

end LeanLab.Teravainen2016
