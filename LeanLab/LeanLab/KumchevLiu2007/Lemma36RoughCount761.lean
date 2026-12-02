/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.Decomp556a
import LeanLab.BHP1997.RoughDensity517e

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Filter Task556a
open LeanLab.BHP1997.LowerShortC165
open LeanLab.ChenDoubleSieve.Wu04Functional (IsBuchstab ZeroBelowOne)
open scoped BigOperators Classical

set_option maxHeartbeats 2500000 in
/-- P0088 page 12 Lemma 3.6. Compare the rough integer count with the
discrete Buchstab model. Use the natural ceiling for the sieve cutoff
and the real cutoff for the logarithms. The endpoint and rounding
errors are absorbed by the same logarithmic saving. -/
private theorem lemma36_rough_count_with_constant (ω : ℝ → ℝ)
    (hω : IsBuchstab ω) (hzero : ZeroBelowOne ω)
    (c A : ℝ) (hc : 0 < c) (hA : 0 < A) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ x z : ℝ, X₀ ≤ x →
      2 ≤ z → z ≤ x → x ≤ z ^ c →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (roughWeight z n).re) -
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => z < (n : ℝ)),
          ω (Real.log n / Real.log z) / Real.log z| ≤
        C * x * Real.log x ^ (-A) := by
  let I := LeanLab.BHP1997.Task308.roughIndicator
  have hBound (u : ℝ) (hu : 1 ≤ u) : |ω u| ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := buchstab_bounds hω hu
    rw [abs_of_nonneg (by linarith : 0 ≤ ω u)]
    exact h₂
  have hLip (u v : ℝ) (hu : 1 ≤ u) (huv : u ≤ v) : |ω u - ω v| ≤ v - u :=
    LeanLab.BHP1997.Decomp514a.two_density_buchstab_lipschitz hω hzero hu huv
  have hFit (z : ℝ) (n : ℕ) : (roughWeight z n).re = I n ⌈z⌉₊ := by
    have hCond : (∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ)) ↔
        n = 1 ∨ ⌈z⌉₊ ≤ n.minFac := by
      simpa only [Nat.ceil_le] using (Nat.le_minFac (n := n) (m := ⌈z⌉₊)).symm
    by_cases hh : ∀ p : ℕ, p.Prime → p ∣ n → z ≤ (p : ℝ)
    · unfold roughWeight I LeanLab.BHP1997.Task308.roughIndicator
      rw [ite_eq_left hh, ite_eq_left (hCond.mp hh), Complex.one_re]
    · have hh' := fun h => hh (hCond.mpr h)
      unfold roughWeight I LeanLab.BHP1997.Task308.roughIndicator
      rw [ite_eq_right hh, ite_eq_right hh', Complex.zero_re]
  let p := 1 / c
  have hp : 0 < p := one_div_pos.mpr hc
  obtain ⟨C, hC, hDensity⟩ := rough_interval_density ω hω hzero hp A hA
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop (A + 1) hp).bound (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num))
  refine ⟨C + 15, max (max C T) (max U 3), by positivity, by
    exact (by norm_num : (2 : ℝ) ≤ 3).trans ((le_max_right U 3).trans (le_max_right _ _)), ?_⟩
  intro x z hx hz hzx hxz
  let b := ⌊x⌋₊
  let r := ⌈z⌉₊
  let L := Real.log x
  let Z := Real.log z
  let R := Real.log (r : ℝ)
  let S := Finset.Ioc 1 b
  let f (n : ℕ) := if z < (n : ℝ) then ω (Real.log n / Z) / Z else 0
  let g (n : ℕ) := ω (Real.log n / R) / R
  have hx3 : 3 ≤ x := (le_max_right U 3).trans ((le_max_right _ _).trans hx)
  have hx0 : 0 < x := by linarith
  have hz0 : 0 < z := by linarith
  have hzr : z ≤ (r : ℝ) := Nat.le_ceil z
  have hr0 : 0 < (r : ℝ) := hz0.trans_le hzr
  have hrz : (r : ℝ) < z + 1 := Nat.ceil_lt_add_one hz0.le
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hx0).mpr (Real.exp_one_lt_three.le.trans hx3)
  have hL0 : 0 < L := by linarith
  have hb : (b : ℝ) ≤ x := Nat.floor_le hx0.le
  have hb1 : 1 ≤ b := Nat.le_floor (by norm_num; linarith)
  have hxp : x ^ p ≤ z := calc
    _ ≤ (z ^ c) ^ p := Real.rpow_le_rpow hx0.le hxz hp.le
    _ = z := by
      rw [← Real.rpow_mul hz0.le, show c * p = 1 by dsimp [p]; field_simp, Real.rpow_one]
  have hSave : L / z ≤ L ^ (-A) := by
    have hT' := hT x ((le_max_right C T).trans ((le_max_left _ _).trans hx))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at hT'
    change L ^ (A + 1) ≤ x ^ p at hT'
    rw [Real.rpow_add hL0, Real.rpow_one] at hT'
    rw [Real.rpow_neg hL0.le, ← one_div]
    apply (div_le_div_iff₀ hz0 (Real.rpow_pos_of_pos hL0 _)).2
    simpa [mul_comm] using hT'.trans hxp
  have hOne : 1 ≤ x * L ^ (-A) := by
    have hU' := hU x ((le_max_left U 3).trans ((le_max_right _ _).trans hx))
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul, Real.rpow_one] at hU'
    rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hL0 _)).2 (by simpa [L] using hU')
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith
  have hZ : 1 / 2 ≤ Z := hlog2.trans (Real.log_le_log (by norm_num) hz)
  have hZ0 : 0 < Z := by linarith
  have hZR : Z ≤ R := Real.log_le_log hz0 hzr
  have hR : 1 / 2 ≤ R := hZ.trans hZR
  have hR0 : 0 < R := by linarith
  have hLogDiff : R - Z ≤ 1 / z := calc
    _ = Real.log ((r : ℝ) / z) := (Real.log_div hr0.ne' hz0.ne').symm
    _ ≤ (r : ℝ) / z - 1 := Real.log_le_sub_one_of_pos (by positivity)
    _ = ((r : ℝ) - z) / z := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hz0.le
  have hRecip : 0 ≤ 1 / Z - 1 / R ∧ 1 / Z - 1 / R ≤ 4 / z := by
    have hProd : 1 / 4 ≤ Z * R := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hZ) (sub_nonneg.mpr hR)]
    constructor
    · exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) hZ0 hZR)
    · calc
        _ = (R - Z) / (Z * R) := by field_simp
        _ ≤ (1 / z) / (1 / 4) :=
          (div_le_div_of_nonneg_right hLogDiff (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hProd)
        _ = _ := by ring
  have hPoint (n : ℕ) (hn : n ∈ S) :
      |g n - f n| ≤ 12 * L / z + (if n = r then (2 : ℝ) else 0) := by
    have hn1 := (Finset.mem_Ioc.mp hn).1
    have hn2 := (Finset.mem_Ioc.mp hn).2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
    have hnL : Real.log (n : ℝ) ≤ L := Real.log_le_log hn0 ((by exact_mod_cast hn2 : (n : ℝ) ≤ b).trans hb)
    have hPos : 0 ≤ 12 * L / z := by positivity
    by_cases hnz : z < (n : ℝ)
    · have hnr : r ≤ n := Nat.ceil_le.mpr hnz.le
      have hnr' : (r : ℝ) ≤ n := by exact_mod_cast hnr
      let u := Real.log (n : ℝ) / R
      let v := Real.log (n : ℝ) / Z
      have hu : 1 ≤ u := (le_div_iff₀ hR0).2
        (by simpa using Real.log_le_log hr0 hnr')
      have huv : u ≤ v := div_le_div_of_nonneg_left hnlog hZ0 hZR
      have hv : 1 ≤ v := hu.trans huv
      have huv' : v - u ≤ 4 * L / z := calc
        _ = Real.log (n : ℝ) * (1 / Z - 1 / R) := by dsimp [u, v]; ring
        _ ≤ L * (4 / z) := mul_le_mul hnL hRecip.2 hRecip.1 hL0.le
        _ = _ := by ring
      have hOmega : |ω u - ω v| ≤ 4 * L / z := (hLip u v hu huv).trans huv'
      have hg : g n - f n = (ω u - ω v) / R + ω v * (1 / R - 1 / Z) := by
        simp only [g, f, hnz, ite_true]
        change ω u / R - ω v / Z = _
        ring
      rw [hg]
      have h₁ : |(ω u - ω v) / R| ≤ 8 * L / z := calc
        _ = |ω u - ω v| / R := by rw [abs_div, abs_of_pos hR0]
        _ ≤ (4 * L / z) / (1 / 2) :=
          (div_le_div_of_nonneg_right hOmega hR0.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) hR)
        _ = _ := by ring
      have h₂ : |ω v * (1 / R - 1 / Z)| ≤ 4 / z := by
        rw [abs_mul, abs_of_nonpos (show 1 / R - 1 / Z ≤ 0 by linarith [hRecip.1])]
        rw [show -(1 / R - 1 / Z) = 1 / Z - 1 / R by ring]
        simpa using mul_le_mul (hBound v hv) hRecip.2 hRecip.1 (by norm_num : (0 : ℝ) ≤ 1)
      have h₃ : 4 / z ≤ 4 * L / z := div_le_div_of_nonneg_right (by linarith) hz0.le
      have h₄ : 0 ≤ if n = r then (2 : ℝ) else 0 := by split_ifs <;> norm_num
      calc
        _ ≤ |(ω u - ω v) / R| + |ω v * (1 / R - 1 / Z)| := abs_add_le _ _
        _ ≤ 8 * L / z + 4 * L / z := add_le_add h₁ (h₂.trans h₃)
        _ = 12 * L / z := by ring
        _ ≤ _ := le_add_of_nonneg_right h₄
    · have hf : f n = 0 := by simp [f, hnz]
      by_cases hnr : n < r
      · have hnR : Real.log (n : ℝ) < R :=
          Real.log_lt_log hn0 (by exact_mod_cast hnr)
        have hg : g n = 0 := by
          dsimp [g]
          rw [hzero _ ((div_lt_iff₀ hR0).2 (by simpa using hnR)), zero_div]
        simp [hg, hf, hnr.ne, hPos]
      · have hnEq : n = r := by
          have h₁ : r ≤ n := by omega
          have h₂ : n ≤ r := by exact_mod_cast ((le_of_not_gt hnz).trans hzr)
          omega
        rw [hf, sub_zero, hnEq, ite_eq_left rfl]
        have hMain : |g r| ≤ 2 := calc
          _ = |ω 1| / R := by
            dsimp only [g, R]
            rw [div_self hR0.ne', abs_div, abs_of_pos hR0]
          _ ≤ 1 / (1 / 2) :=
            (div_le_div_of_nonneg_right (hBound 1 le_rfl) hR0.le).trans
              (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR)
          _ = _ := by norm_num
        linarith
  have hSum : |(∑ n ∈ S, g n) - ∑ n ∈ S, f n| ≤ 12 * x * L ^ (-A) + 2 := by
    rw [← Finset.sum_sub_distrib]
    have hCard : (S.card : ℝ) ≤ x := by
      apply le_trans _ hb
      have hn : S.card ≤ b := by simp [S, Nat.card_Ioc]
      exact_mod_cast hn
    have hEnd : (∑ n ∈ S, if n = r then (2 : ℝ) else 0) ≤ 2 := by
      simp only [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    calc
      _ ≤ ∑ n ∈ S, |g n - f n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ S, (12 * L / z + if n = r then (2 : ℝ) else 0) :=
        Finset.sum_le_sum hPoint
      _ = (S.card : ℝ) * (12 * L / z) + ∑ n ∈ S, if n = r then (2 : ℝ) else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (S.card : ℝ) * (12 * L / z) + 2 := add_le_add le_rfl hEnd
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        rw [show (S.card : ℝ) * (12 * L / z) = 12 * (S.card : ℝ) * (L / z) by ring]
        gcongr
  have hNat := hDensity x ((le_max_left C T).trans ((le_max_left _ _).trans hx)) r
    (hxp.trans hzr) 1 b le_rfl hb
  rw [Finset.sum_sub_distrib] at hNat
  have hNat' : |(∑ n ∈ S, I n r) - ∑ n ∈ S, g n| ≤ C * x * L ^ (-A) :=
    hNat.trans (by gcongr)
  have hI : Finset.Icc 1 b = insert 1 S := by
    ext n
    simp only [S, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    omega
  have hnot : 1 ∉ S := by simp [S]
  simp only [Finset.sum_filter]
  change |(∑ n ∈ Finset.Icc 1 b, (roughWeight z n).re) - ∑ n ∈ Finset.Icc 1 b, f n| ≤ _
  rw [hI, Finset.sum_insert hnot, Finset.sum_insert hnot]
  have hF1 : f 1 = 0 := by simp [f, show ¬ z < (1 : ℝ) by linarith]
  have hR1 : (roughWeight z 1).re = 1 := by
    rw [hFit z 1]
    simp [I, LeanLab.BHP1997.Task308.roughIndicator]
  simp only [hF1, zero_add, hR1, hFit z _]
  have hAbs : |1 + (∑ n ∈ S, I n r) - ∑ n ∈ S, f n| ≤
      1 + |(∑ n ∈ S, I n r) - ∑ n ∈ S, g n| + |(∑ n ∈ S, g n) - ∑ n ∈ S, f n| := by
    rw [show 1 + (∑ n ∈ S, I n r) - ∑ n ∈ S, f n =
        (1 + ((∑ n ∈ S, I n r) - ∑ n ∈ S, g n)) + ((∑ n ∈ S, g n) - ∑ n ∈ S, f n) by ring]
    exact (abs_add_le _ _).trans (add_le_add (by simpa using abs_add_le (1 : ℝ) _) le_rfl)
  exact hAbs.trans (by nlinarith [hNat', hSum, hOne])

/-- P0088 page 12 Lemma 3.6 in its full bounded-power range.
The zero-extended Buchstab solution gives the discrete model on
the integers above the real cutoff. An extra logarithmic saving
gives an absolute error coefficient once x is sufficiently large. -/
theorem lemma36_rough_count (ω : ℝ → ℝ) (hω : IsBuchstab ω) (hzero : ZeroBelowOne ω)
    (c A : ℝ) (hc : 0 < c) (hA : 0 < A) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x z : ℝ, X₀ ≤ x →
      2 ≤ z → z ≤ x → x ≤ z ^ c →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (roughWeight z n).re) -
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ => z < (n : ℝ)),
          ω (Real.log n / Real.log z) / Real.log z| ≤
        x * Real.log x ^ (-A) := by
  obtain ⟨C, T, hC, hT, hBound⟩ := lemma36_rough_count_with_constant ω hω hzero c (A + 1) hc (by linarith)
  refine ⟨max T (Real.exp C), hT.trans (le_max_left _ _), ?_⟩
  intro x z hx hz hzx hxz
  have hx0 : 0 < x := by linarith [hT.trans ((le_max_left T _).trans hx)]
  have hlog : C ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).mpr ((le_max_right T _).trans hx)
  have hL0 : 0 < Real.log x := hC.trans_le hlog
  calc
    _ ≤ C * x * Real.log x ^ (-(A + 1)) :=
      hBound x z ((le_max_left T _).trans hx) hz hzx hxz
    _ ≤ Real.log x * x * Real.log x ^ (-(A + 1)) := by gcongr
    _ = _ := by
      rw [show -(A + 1) = -A + (-1) by ring, Real.rpow_add hL0, Real.rpow_neg_one]
      field_simp

#print axioms lemma36_rough_count_with_constant

end LeanLab.KumchevLiu2007.BlockSplit628
