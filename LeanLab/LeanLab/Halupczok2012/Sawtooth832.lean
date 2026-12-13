import LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic
import LeanLab.BakerHarmanPintz1997.PortedVanDerCorput
import LeanLab.Song2020.Repair591FourierMajorant
import LeanLab.BHP1997.Lemma5
import LeanLab.Halupczok2012.Feed1122VoronoiDivisorSumAsymptotic

/-!
The sawtooth second derivative estimate used in the divisor sum on
Halupczok journal page 337. https://doi.org/10.5802/jtnb.839
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic

open Finset

private theorem second_difference_bounds {f fp fpp : ℝ → ℝ} {a b lam x : ℝ}
    (hx : a ≤ x) (hx' : x + 2 ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (fp t) t ∧ HasDerivAt fp (fpp t) t ∧
      lam ≤ fpp t ∧ fpp t ≤ 8 * lam) :
    lam ≤ (f (x + 1 + 1) - f (x + 1)) - (f (x + 1) - f x) ∧
    (f (x + 1 + 1) - f (x + 1)) - (f (x + 1) - f x) ≤ 8 * lam := by
  let g (t : ℝ) := f (t + 1) - f t
  let gp (t : ℝ) := fp (t + 1) - fp t
  have hgd : ∀ t ∈ Set.Icc x (x + 1), HasDerivAt g (gp t) t := by
    intro t ht
    have h₁ := (hf t ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    have h₂ := (hf (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩).1
    have hcomp := h₂.comp t ((hasDerivAt_id t).add_const 1)
    have hc : HasDerivAt (fun u : ℝ => f (u + 1)) (fp (t + 1)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using hcomp
    exact hc.sub h₁
  obtain ⟨t, ht, htg⟩ := exists_hasDerivAt_eq_slope g gp (by linarith : x < x + 1)
    (fun t ht => (hgd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hgd t (Set.Ioo_subset_Icc_self ht))
  have hf' (u : ℝ) (hu : u ∈ Set.Icc t (t + 1)) : HasDerivAt fp (fpp u) u :=
    (hf u ⟨by linarith [hu.1, ht.1], by linarith [hu.2, ht.2]⟩).2.1
  obtain ⟨s, hs, hsf⟩ := exists_hasDerivAt_eq_slope fp fpp (by linarith : t < t + 1)
    (fun u hu => (hf' u hu).continuousAt.continuousWithinAt)
    (fun u hu => hf' u (Set.Ioo_subset_Icc_self hu))
  have hb := (hf s ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩).2.2
  rw [add_sub_cancel_left, div_one] at htg hsf
  change fpp s = gp t at hsf
  change lam ≤ g (x + 1) - g x ∧ g (x + 1) - g x ≤ 8 * lam
  rwa [← htg, ← hsf]

private theorem sum_nonzero_signed (H : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ (Icc (-(H : ℤ)) H).erase 0, f k.natAbs = 2 * ∑ n ∈ Icc 1 H, f n := by
  let P := (Icc 1 H).image (fun n : ℕ => (n : ℤ))
  let M := (Icc 1 H).image (fun n : ℕ => -(n : ℤ))
  have hS : (Icc (-(H : ℤ)) H).erase 0 = P ∪ M := by
    ext k
    simp only [P, M, mem_erase, mem_Icc, mem_union, mem_image]
    constructor
    · rintro ⟨hk, hlo, hhi⟩
      by_cases hkp : 0 ≤ k
      · left
        refine ⟨k.toNat, ⟨?_, ?_⟩, Int.toNat_of_nonneg hkp⟩ <;> omega
      · right
        refine ⟨(-k).toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
    · rintro (⟨n, ⟨hn, hn'⟩, rfl⟩ | ⟨n, ⟨hn, hn'⟩, rfl⟩) <;> omega
  have hdisj : Disjoint P M := by
    rw [disjoint_left]
    intro k hk hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    obtain ⟨m, hm, he⟩ := mem_image.mp hm
    have := (mem_Icc.mp hn).1
    have := (mem_Icc.mp hm).1
    omega
  have hpos : ∑ k ∈ P, f k.natAbs = ∑ n ∈ Icc 1 H, f n := by
    rw [sum_image (fun n _ m _ h => by exact_mod_cast h)]
    simp
  have hneg : ∑ k ∈ M, f k.natAbs = ∑ n ∈ Icc 1 H, f n := by
    rw [sum_image (fun n _ m _ h => by omega)]
    simp
  rw [hS, sum_union hdisj, hpos, hneg, two_mul]

private theorem vaaler_window_bound {ι : Type*} (S : Finset ι) (x saw : ι → ℝ)
    (e : ℝ → ℂ) (H : ℕ) (a b : ℤ → ℂ) (K : ℝ) (hH : 1 ≤ H) (hK : 0 ≤ K)
    (ha : ∀ h ∈ (Icc (-(H : ℤ)) H).erase 0, ‖a h‖ ≤ K / (h.natAbs : ℝ))
    (hb : ∀ h ∈ Icc (-(H : ℤ)) H, ‖b h‖ ≤ K / H)
    (hm : ∀ i ∈ S,
      ‖(saw i : ℂ) - ∑ h ∈ (Icc (-(H : ℤ)) H).erase 0, a h * e (x i * h)‖ ≤
        (∑ h ∈ Icc (-(H : ℤ)) H, b h * e (x i * h)).re)
    (E : ℕ → ℝ)
    (hE : ∀ h ∈ (Icc (-(H : ℤ)) H).erase 0, ‖∑ i ∈ S, e (x i * h)‖ ≤ E h.natAbs)
    (hS0 : ‖∑ i ∈ S, e (x i * (0 : ℤ))‖ = S.card) :
    |∑ i ∈ S, saw i| ≤ K / H * S.card + 4 * ∑ n ∈ Icc 1 H, K / (n : ℝ) * E n := by
  let W := Icc (-(H : ℤ)) H
  let U := W.erase 0
  let P (i : ι) := ∑ h ∈ U, a h * e (x i * h)
  let B (i : ι) := ∑ h ∈ W, b h * e (x i * h)
  let F (h : ℤ) := ∑ i ∈ S, e (x i * h)
  have hzero : (0 : ℤ) ∈ W := mem_Icc.mpr (by constructor <;> omega)
  have hP : ∑ i ∈ S, P i = ∑ h ∈ U, a h * F h := by
    unfold P F
    simp_rw [mul_sum]
    exact sum_comm
  have hB : ∑ i ∈ S, B i = ∑ h ∈ W, b h * F h := by
    unfold B F
    simp_rw [mul_sum]
    exact sum_comm
  have hPbound : ‖∑ i ∈ S, P i‖ ≤ ∑ h ∈ U, K / (h.natAbs : ℝ) * E h.natAbs := by
    rw [hP]
    refine (norm_sum_le _ _).trans (sum_le_sum fun h hh => ?_)
    rw [norm_mul]
    exact mul_le_mul (ha h hh) (hE h hh) (norm_nonneg _)
      (div_nonneg hK (Nat.cast_nonneg _))
  have hBbound : (∑ i ∈ S, B i).re ≤ K / H * S.card + ∑ h ∈ U, K / (h.natAbs : ℝ) * E h.natAbs := by
    rw [hB]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [← sum_erase_add _ _ hzero, add_comm]
    apply add_le_add
    · rw [norm_mul, show ‖F 0‖ = S.card from hS0]
      exact mul_le_mul_of_nonneg_right (hb 0 hzero) (Nat.cast_nonneg _)
    · apply sum_le_sum
      intro h hh
      have hhn := (mem_erase.mp hh).1
      have hmem := (mem_erase.mp hh).2
      have hhabs : h.natAbs ≤ H := by
        obtain ⟨hl, hr⟩ := mem_Icc.mp hmem
        omega
      have hhpos : (0 : ℝ) < h.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hhn)
      have hHpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
      have hb' : ‖b h‖ ≤ K / (h.natAbs : ℝ) := (hb h hmem).trans
        (div_le_div_of_nonneg_left hK hhpos (Nat.cast_le.mpr hhabs))
      rw [norm_mul]
      exact mul_le_mul hb' (hE h hh) (norm_nonneg _) (div_nonneg hK hhpos.le)
  have hmain : |∑ i ∈ S, saw i| ≤
      (∑ i ∈ S, B i).re + ‖∑ i ∈ S, P i‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sum]
    have he : (∑ i ∈ S, (saw i : ℂ)) = (∑ i ∈ S, ((saw i : ℂ) - P i)) + ∑ i ∈ S, P i := by
      rw [sum_sub_distrib, sub_add_cancel]
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [Complex.re_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum hm)
  apply hmain.trans
  have h := add_le_add hBbound hPbound
  have hn := sum_nonzero_signed H (fun n => K / (n : ℝ) * E n)
  change ∑ h ∈ U, K / (h.natAbs : ℝ) * E h.natAbs = _ at hn
  rw [hn] at h
  linarith


open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK vdC_second_derivative)
open LeanLab.Song2020.State1562 (eC)

private theorem eC_eq_eK (t : ℝ) : eC t = eK t := by
  unfold eC eK
  congr 1
  push_cast
  ring

private theorem frequency_bound {f fp fpp : ℝ → ℝ} {lam : ℝ} {a b k : ℕ}
    (hlam : 0 < lam) (hab : a < b) (hk : 0 < k) (hkl : (k : ℝ) * lam ≤ 1)
    (hf : ∀ t ∈ Set.Icc (a : ℝ) b, HasDerivAt f (fp t) t ∧ HasDerivAt fp (fpp t) t ∧
      lam ≤ fpp t ∧ fpp t ≤ 8 * lam) :
    ‖∑ n ∈ Finset.Ioc a b, eC (f n * k)‖ ≤
      64 * ((b : ℝ) - a) * Real.sqrt (k * lam) + 9 / Real.sqrt (k * lam) := by
  have hab' : a ≤ b - 1 := by omega
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpos : 0 < (k : ℝ) * lam := mul_pos hk0 hlam
  have hdiff (n : ℕ) (hn : a < n) (hn' : n < b - 1) :=
    second_difference_bounds (x := (n : ℝ)) (by exact_mod_cast hn.le)
      (by exact_mod_cast (show n + 2 ≤ b by omega)) hf
  have hV := vdC_second_derivative (f := fun n : ℕ => f n * k) hab' hpos (by norm_num : (1 : ℝ) ≤ 8)
    (fun n hn hn' => by
      have hb := mul_le_mul_of_nonneg_right (hdiff n hn hn').1 hk0.le
      push_cast
      linarith)
    (fun n hn hn' => by
      have hb := mul_le_mul_of_nonneg_right (hdiff n hn hn').2 hk0.le
      push_cast
      linarith)
  have hB : b - 1 + 1 = b := by omega
  have hsplit : ∑ n ∈ Finset.Ioc a b, eK (f n * k) =
      (∑ n ∈ Finset.Ioc a (b - 1), eK (f n * k)) + eK (f b * k) := by
    simpa only [hB] using
      (Finset.sum_Ioc_succ_top (f := fun n : ℕ => eK (f n * k)) hab')
  have hz := Real.sqrt_pos.mpr hpos
  have hsmall : Real.sqrt (k * lam) ≤ 1 := (Real.sqrt_le_one).2 hkl
  have hwidth : ((b - 1 : ℕ) : ℝ) - a ≤ (b : ℝ) - a := by
    exact sub_le_sub_right (Nat.cast_le.mpr (Nat.sub_le b 1)) _
  have h8 : 8 * (8 * (((b - 1 : ℕ) : ℝ) - a) * Real.sqrt (k * lam) +
      1 / Real.sqrt (k * lam)) + 1 ≤
        64 * ((b : ℝ) - a) * Real.sqrt (k * lam) + 9 / Real.sqrt (k * lam) := by
    have hl := mul_le_mul_of_nonneg_right hwidth hz.le
    have h_one : 1 ≤ 1 / Real.sqrt (k * lam) := by
      rw [le_div_iff₀ hz, one_mul]
      exact hsmall
    calc
      _ = 64 * ((((b - 1 : ℕ) : ℝ) - a) * Real.sqrt (k * lam)) +
          (8 * (1 / Real.sqrt (k * lam)) + 1) := by ring
      _ ≤ 64 * (((b : ℝ) - a) * Real.sqrt (k * lam)) +
          (8 * (1 / Real.sqrt (k * lam)) + (1 / Real.sqrt (k * lam))) :=
        add_le_add (mul_le_mul_of_nonneg_left hl (by norm_num)) (add_le_add_right h_one _)
      _ = _ := by ring
  simp_rw [eC_eq_eK]
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK_norm]
  exact (add_le_add hV le_rfl).trans h8

private theorem weighted_frequency_identity (K N lam : ℝ) (k : ℕ)
    (hL : 0 < lam) (hk : 0 < k) :
    K / (k : ℝ) * (64 * N * Real.sqrt (k * lam) + 9 / Real.sqrt (k * lam)) =
      (64 * K * N * Real.sqrt lam) * (1 / Real.sqrt k) +
        (9 * K / Real.sqrt lam) * (k : ℝ) ^ (-(3 / 2) : ℝ) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsK := Real.sqrt_pos.mpr hk0
  have hsL := Real.sqrt_pos.mpr hL
  have he : (k : ℝ) * Real.sqrt k = (k : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add hk0, Real.rpow_one]
  rw [Real.sqrt_mul hk0.le, Real.rpow_neg hk0.le, ← he]
  field_simp [hk0.ne', hsK.ne', hsL.ne']
  rw [Real.sq_sqrt hk0.le]
  ring

/-- Exact type of the sawtooth second derivative estimate used in the proof
of the divisor asymptotic cited by Halupczok page 337. The two analytic
inputs are the lab's proved van der Corput bound and the Vaaler majorant. -/
theorem sawtooth_second_derivative_proved : type_of% @psi_second_derivative_test := by
  obtain ⟨K, hK, aC, bC, hmajorant⟩ :=
    LeanLab.Song2020.Repair591FourierMajorant.song_lemma1_majorant591
  let Z : ℝ := ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2) : ℝ)
  have hZ : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  let C := 1 + 1025 * K + 36 * K * Z
  have hC : 1 ≤ C := by dsimp [C]; nlinarith
  refine ⟨C, by linarith, ?_⟩
  intro f fp fpp lam a b hlam hab hf
  let N := (b : ℝ) - a
  have hN : 0 ≤ N := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  change |∑ n ∈ Finset.Ioc a b, (Int.fract (f n) - 1 / 2)| ≤
    C * (N * lam ^ (1 / 3 : ℝ) + lam ^ (-(1 / 2) : ℝ))
  rcases lt_or_eq_of_le hab with hab' | rfl
  · by_cases hlarge : 1 / 8 ≤ lam
    · have hsaw : |∑ n ∈ Finset.Ioc a b, (Int.fract (f n) - 1 / 2)| ≤ N / 2 := by
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _n ∈ Finset.Ioc a b, (1 / 2 : ℝ) := sum_le_sum fun n _ =>
            LeanLab.Halupczok2012.Feed1122SawtoothSumBound.abs_sawtooth_le (f n)
          _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, Nat.cast_sub hab]; dsimp [N]; ring
      have hhalf : (1 / 2 : ℝ) ≤ lam ^ (1 / 3 : ℝ) := by
        have hp := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1 / 8) hlarge
          (by norm_num : (0 : ℝ) ≤ 1 / 3)
        norm_num at hp ⊢
        exact hp
      calc
        _ ≤ N / 2 := hsaw
        _ ≤ N * lam ^ (1 / 3 : ℝ) := by linarith [mul_le_mul_of_nonneg_left hhalf hN]
        _ ≤ N * lam ^ (1 / 3 : ℝ) + lam ^ (-(1 / 2) : ℝ) :=
          le_add_of_nonneg_right (Real.rpow_nonneg hlam.le _)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hC
    · have hsmall : lam ≤ 1 / 8 := (lt_of_not_ge hlarge).le
      have hLamOne : lam ≤ 1 := by linarith
      let t := lam ^ (-(1 / 3) : ℝ)
      have ht : 0 < t := Real.rpow_pos_of_pos hlam _
      have ht1 : 1 ≤ t := by
        have hp := Real.rpow_le_rpow_of_nonpos hlam hLamOne (by norm_num : -(1 / 3 : ℝ) ≤ 0)
        simpa only [Real.one_rpow] using hp
      let H := ⌈t⌉₊
      have hH : 1 ≤ H := Nat.ceil_pos.mpr ht
      have hHR : 0 < (H : ℝ) := Nat.cast_pos.mpr hH
      have hHt : t ≤ (H : ℝ) := Nat.le_ceil t
      have hH2 : (H : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one ht.le]
      have hcut : (H : ℝ) * lam ≤ 2 * lam ^ (2 / 3 : ℝ) := by
        calc
          _ ≤ (2 * t) * lam := mul_le_mul_of_nonneg_right hH2 hlam.le
          _ = 2 * (lam ^ (-(1 / 3) : ℝ) * lam ^ (1 : ℝ)) := by
            simp only [t, Real.rpow_one, mul_assoc]
          _ = _ := by
            rw [← Real.rpow_add hlam, show (-(1 / 3) + 1 : ℝ) = 2 / 3 by norm_num]
      have hcut1 : (H : ℝ) * lam ≤ 1 := by
        have hp := Real.rpow_le_rpow hlam.le hsmall (by norm_num : (0 : ℝ) ≤ 2 / 3)
        norm_num at hp
        linarith
      have hsqrt : Real.sqrt lam * Real.sqrt H ≤ 2 * lam ^ (1 / 3 : ℝ) := by
        rw [← Real.sqrt_mul hlam.le, mul_comm lam (H : ℝ)]
        refine (Real.sqrt_le_sqrt hcut).trans ?_
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.sqrt_eq_rpow (lam ^ (2 / 3 : ℝ)), ← Real.rpow_mul hlam.le]
        rw [show (2 / 3 * (1 / 2) : ℝ) = 1 / 3 by norm_num]
        have hs2 : Real.sqrt 2 ≤ (2 : ℝ) := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
        gcongr
      have hHinv : 1 / (H : ℝ) ≤ lam ^ (1 / 3 : ℝ) := by
        calc
          _ ≤ 1 / t := div_le_div_of_nonneg_left (by norm_num) ht hHt
          _ = _ := by
            dsimp [t]
            rw [Real.rpow_neg hlam.le, one_div, inv_inv]
      let E (k : ℕ) := 64 * N * Real.sqrt ((k : ℝ) * lam) + 9 / Real.sqrt ((k : ℝ) * lam)
      have hE (j : ℤ) (hj : j ∈ (Icc (-(H : ℤ)) H).erase 0) :
          ‖∑ n ∈ Ioc a b, eC (f n * j)‖ ≤ E j.natAbs := by
        obtain ⟨hj0, hjm⟩ := mem_erase.mp hj
        have hjH : j.natAbs ≤ H := by have := mem_Icc.mp hjm; omega
        have hjk : (j.natAbs : ℝ) ≤ H := Nat.cast_le.mpr hjH
        have hk := frequency_bound hlam hab' (Int.natAbs_pos.mpr hj0)
          ((mul_le_mul_of_nonneg_right hjk hlam.le).trans hcut1) hf
        rcases le_total 0 j with hjp | hjn
        · have hcast : (j.natAbs : ℝ) = (j : ℝ) := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg hjp]
          simpa only [E, N, hcast] using hk
        · have he : ∑ n ∈ Ioc a b, eC (f n * j) =
              (starRingEnd ℂ) (∑ n ∈ Ioc a b, eC (f n * (j.natAbs : ℝ))) := by
            rw [map_sum]
            apply sum_congr rfl
            intro n _
            have hj' : (j : ℝ) = -(j.natAbs : ℝ) := by
              exact_mod_cast (Int.eq_neg_natAbs_of_nonpos hjn)
            rw [hj', mul_neg, eC_eq_eK, LeanLab.BakerHarmanPintz1997.PortedVanDerCorput.eK_neg, ← eC_eq_eK]
          rw [he, Complex.norm_conj]
          exact hk
      obtain ⟨haC, hbC, hm⟩ := hmajorant H hH
      have ha (j : ℤ) (hj : j ∈ (Icc (-(H : ℤ)) H).erase 0) :
          ‖aC H j‖ ≤ K / (j.natAbs : ℝ) := by
        obtain ⟨hj0, hjm⟩ := mem_erase.mp hj
        rw [Nat.cast_natAbs, Int.cast_abs]
        exact haC j hj0 (abs_le.mpr (mem_Icc.mp hjm))
      have hb (j : ℤ) (hj : j ∈ Icc (-(H : ℤ)) H) : ‖bC H j‖ ≤ K / H :=
        hbC j (abs_le.mpr (mem_Icc.mp hj))
      have hf0 : ‖∑ n ∈ Ioc a b, eC (f n * (0 : ℤ))‖ = (Ioc a b).card := by
        simp [eC, sum_const, nsmul_eq_mul]
      have hMaj := vaaler_window_bound (Ioc a b) (fun n : ℕ => f n)
        (fun n : ℕ => Int.fract (f n) - 1 / 2) eC H (aC H) (bC H) K hH hK ha hb
        (fun n _ => by
          simpa only [Int.fract, LeanLab.Song2020.Decomp139.saw, Finset.filter_ne'] using (hm (f n)).2)
        E hE hf0
      rw [Nat.card_Ioc, Nat.cast_sub hab] at hMaj
      have hS : (∑ n ∈ Icc 1 H, K / (n : ℝ) * E n) ≤
          256 * K * N * lam ^ (1 / 3 : ℝ) + 9 * K / Real.sqrt lam * Z := by
        simp_rw [E]
        calc
          _ = (64 * K * N * Real.sqrt lam) * (∑ n ∈ Icc 1 H, 1 / Real.sqrt n) +
              (9 * K / Real.sqrt lam) * (∑ n ∈ Icc 1 H, (n : ℝ) ^ (-(3 / 2) : ℝ)) := by
            rw [mul_sum, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun n hn => weighted_frequency_identity K N lam n hlam (mem_Icc.mp hn).1
          _ ≤ (64 * K * N * Real.sqrt lam) * (2 * Real.sqrt H) + (9 * K / Real.sqrt lam) * Z := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (LeanLab.BHP1997.Lemma5.sum_inv_sqrt_le H) (by positivity)
            · apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact ((Real.summable_nat_rpow (p := (-(3 / 2) : ℝ))).mpr (by norm_num)).sum_le_tsum
                (Icc 1 H) (fun _ _ => by positivity)
          _ ≤ _ := by
            have he := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 128 * K * N by positivity)
            linarith
      have hzero : K / (H : ℝ) * N ≤ K * N * lam ^ (1 / 3 : ℝ) := by
        calc
          _ = (K * N) * (1 / (H : ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hHinv (mul_nonneg hK hN)
      have hdiv : 1 / Real.sqrt lam = lam ^ (-(1 / 2) : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hlam.le, one_div]
      have hsum := add_le_add hzero (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 4))
      have hzterm : 9 * K / Real.sqrt lam * Z = 9 * K * Z * lam ^ (-(1 / 2) : ℝ) := by
        rw [← hdiv]
        ring
      rw [hzterm] at hsum
      refine hMaj.trans (hsum.trans ?_)
      dsimp only [C]
      have hh' : 0 ≤ lam ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hlam.le _
      have ht' : 0 ≤ N * lam ^ (1 / 3 : ℝ) := by positivity
      nlinarith [mul_nonneg hZ hK, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 36)
        (mul_nonneg hK hZ)) ht', mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1025) hK) hh']
  · rw [Finset.Ioc_self, Finset.sum_empty, abs_zero]
    dsimp [N]
    positivity

/-- Halupczok page 337, the proof of the cited Voronoi divisor estimate.
On one dyadic block the phase x over t has second derivative between
x over four times the cube of the left endpoint and eight times that value. -/
theorem sawtooth_block_proved : type_of% @block_sawtooth_bound := by
  obtain ⟨C, hC, hT⟩ := sawtooth_second_derivative_proved
  refine ⟨3 * C, 1, by positivity, fun x hx a b ha hb hbN => ?_⟩
  rcases le_or_gt b a with hab | hab
  · rw [Finset.Ioc_eq_empty (by omega), sum_empty, abs_zero]
    positivity
  have ha1 : 1 ≤ a := by omega
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha1
  have hx0 : 0 < x := by linarith
  let d := x / (4 * (a : ℝ) ^ 3)
  have hd : 0 < d := by dsimp [d]; positivity
  have hderiv : ∀ t ∈ Set.Icc (a : ℝ) b,
      HasDerivAt (fun t => x / t) (-x * (t ^ 2)⁻¹) t ∧
      HasDerivAt (fun t => -x * (t ^ 2)⁻¹) (2 * x / t ^ 3) t ∧
      d ≤ 2 * x / t ^ 3 ∧ 2 * x / t ^ 3 ≤ 8 * d := by
    intro t ht
    have ht0 : 0 < t := ha0.trans_le ht.1
    have ht2 : t ≤ 2 * a := ht.2.trans (by exact_mod_cast hb)
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := (hasDerivAt_inv ht0.ne').const_mul x
      convert h using 1
      · ext s; simp [div_eq_mul_inv]
      · ring
    · have h := ((hasDerivAt_pow 2 t).inv (by positivity)).const_mul (-x)
      convert h using 1
      field_simp
      ring
    · dsimp [d]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have := pow_le_pow_left₀ ht0.le ht2 3
      nlinarith
    · dsimp [d]
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ ha0.le ht.1 3
      field_simp
      nlinarith
  have hupper : (b : ℝ) ≤ 2 * a := by exact_mod_cast hb
  have hroot : (a : ℝ) ≤ Real.sqrt x := by
    exact (Nat.cast_le.mpr (hab.le.trans hbN)).trans (Nat.floor_le (Real.sqrt_nonneg x))
  have hfirst : ((b : ℝ) - a) * d ^ (1 / 3 : ℝ) ≤ x ^ (1 / 3 : ℝ) := by
    calc
      _ ≤ (a : ℝ) * d ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hd.le _)
      _ = (x / 4) ^ (1 / 3 : ℝ) := by
        have he : (a : ℝ) = ((a : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
          norm_num
        conv_lhs => rw [he]
        rw [← Real.mul_rpow (by positivity) hd.le]
        congr 1
        dsimp [d]
        field_simp
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hsecond : d ^ (-(1 / 2) : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_neg hd.le, ← Real.inv_rpow hd.le, ← Real.sqrt_eq_rpow]
    have hsq : (a : ℝ) ^ 2 ≤ x := by
      simpa only [Real.sq_sqrt hx0.le] using pow_le_pow_left₀ ha0.le hroot 2
    have hinv : d⁻¹ ≤ 4 * Real.sqrt x := by
      dsimp [d]
      rw [inv_div, div_le_iff₀ hx0]
      have hcube := mul_le_mul hsq hroot ha0.le hx0.le
      nlinarith
    calc
      _ ≤ Real.sqrt (4 * Real.sqrt x) := Real.sqrt_le_sqrt hinv
      _ = 2 * x ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_eq_rpow x,
          Real.sqrt_eq_rpow (x ^ (1 / 2 : ℝ)), ← Real.rpow_mul hx0.le]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx (by norm_num)) (by norm_num)
  calc
    _ ≤ C * (((b : ℝ) - a) * d ^ (1 / 3 : ℝ) + d ^ (-(1 / 2) : ℝ)) :=
      hT _ _ _ _ _ _ hd hab.le hderiv
    _ ≤ C * (x ^ (1 / 3 : ℝ) + 2 * x ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC.le
    _ = _ := by ring

/-- Exact type of the tail bound for the sawtooth sum in the Voronoi
divisor estimate cited on Halupczok page 337. Sum the dyadic blocks
whose left endpoints begin at the floor of the cube root. -/
theorem tail_sawtooth_bound_proved : type_of% @Feed1122SawtoothSumBound.tail_sawtooth_bound := by
  obtain ⟨C, X0, hC, hT⟩ := sawtooth_block_proved
  refine ⟨3 * C, max X0 3, by positivity, fun x hx => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx1 : 1 ≤ x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx3)
  let a := ⌊x ^ (1 / 3 : ℝ)⌋₊
  let N := ⌊Real.sqrt x⌋₊
  have ha : 1 ≤ a := (Nat.one_le_floor_iff _).mpr (Real.one_le_rpow hx1 (by norm_num))
  have hfilter : (Icc 1 N).filter (fun m => a < m) = Ioc a N := by
    ext n
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  change |∑ m ∈ (Icc 1 N).filter (fun m => a < m), (Int.fract (x / m) - 1 / 2)| ≤ _
  rw [hfilter]
  let k := Nat.log 2 N + 1
  have hk : N ≤ 2 ^ k * a :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).le.trans
      (Nat.le_mul_of_pos_right _ ha)
  have hb := dyadic_sum_bound x (C * x ^ (1 / 3 : ℝ)) N
    (fun a b h1 h2 h3 => hT x ((le_max_left _ _).trans hx) a b h1 h2 h3)
    (by positivity) k a le_rfl ha hk
  have hNx : (N : ℝ) ≤ x := (Nat.floor_le (Real.sqrt_nonneg x)).trans (Real.sqrt_le_self_iff.mpr (Or.inr hx1))
  have hLogK := natLog_le_log x N hx1 hNx
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcasts : (k : ℝ) ≤ 3 * Real.log x := by
    dsimp [k]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ _)]
  calc
    _ ≤ (k : ℝ) * (C * x ^ (1 / 3 : ℝ)) := hb
    _ ≤ (3 * Real.log x) * (C * x ^ (1 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcasts (by positivity)
    _ = _ := by ring

/-- Halupczok page 337 below display 2.2. Combining the short head
and the dyadic tail gives the whole sawtooth sum. -/
theorem sawtooth_sum_proved : type_of% @Feed1122SawtoothSumBound.sawtooth_sum_bound_of_leaves := by
  obtain ⟨C, X0, hC, hT⟩ := tail_sawtooth_bound_proved
  refine ⟨C + 1, max X0 3, by positivity, fun x hx => ?_⟩
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 ≤ x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1)
      ((Real.exp_one_lt_d9.le.trans (by norm_num)).trans hx3)
  rw [← sum_filter_add_sum_filter_not (Icc 1 ⌊Real.sqrt x⌋₊)
    (fun m => ⌊x ^ (1 / 3 : ℝ)⌋₊ < m)]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ C * x ^ (1 / 3 : ℝ) * Real.log x + x ^ (1 / 3 : ℝ) / 2 :=
      add_le_add (hT x ((le_max_left _ _).trans hx)) (Feed1122SawtoothSumBound.head_sawtooth_bound x hx0)
    _ ≤ C * x ^ (1 / 3 : ℝ) * Real.log x + x ^ (1 / 3 : ℝ) * Real.log x := by
      have hpow := Real.rpow_nonneg hx0 (1 / 3 : ℝ)
      exact add_le_add le_rfl ((show x ^ (1 / 3 : ℝ) / 2 ≤ x ^ (1 / 3 : ℝ) by linarith).trans
        (le_mul_of_one_le_right hpow hlog))
    _ = _ := by ring

/-- The Voronoi divisor asymptotic quoted on Halupczok page 337
below display 2.2, from the harmonic reduction and the sawtooth bound. -/
theorem voronoi_divisor_asymptotic_proved :
    type_of% @Feed1122VoronoiDivisorSumAsymptotic.voronoi_divisor_sum_asymptotic_of_leaves := by
  obtain ⟨CA, XA, hCA, hA⟩ := Feed1122VoronoiDivisorSumAsymptotic.divisor_sum_sawtooth_form
  obtain ⟨CB, XB, hCB, hB⟩ := sawtooth_sum_proved
  refine ⟨CA + 2 * CB, max (max XA XB) 2, by positivity, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨a1, a2⟩ := abs_le.mp (hA x ((le_max_left _ _).trans ((le_max_left _ _).trans hx)))
  obtain ⟨b1, b2⟩ := abs_le.mp (hB x ((le_max_right _ _).trans ((le_max_left _ _).trans hx)))
  apply abs_le.mpr
  constructor <;> nlinarith

end LeanLab.Halupczok2012.Feed1122SawtoothSumBoundS136Dyadic
