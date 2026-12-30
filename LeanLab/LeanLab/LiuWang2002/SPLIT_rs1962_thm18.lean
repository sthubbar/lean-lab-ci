/-
Split of the sealed leaf `rs1962_thm18` of RSMertens1122 into four range leaves:
the upper bound `θ x < x` and the lower bound `x - 2.05282 * √x < θ x`, each on the
lower range `0 < x ≤ 10^4` and the upper range `10^4 < x ≤ 10^8`.
The assembly `rs1962_thm18_split` states `rs1962_thm18` unchanged and proves it from the
four leaves by cases on `x ≤ 10^4`.
-/
import LeanLab.LiuWang2002.RSMertens1122
import LeanLab.HelfgottMajor.SPLIT_S3_psi_le_mid_range_theta_k7q2

open Real Finset Filter MeasureTheory

set_option Elab.async false

noncomputable section
namespace LeanLab.LiuWang2002.RSMertens1122

/-- LEAF: the upper bound `Chebyshev.theta x < x` on the lower range `0 < x ≤ 10^4`,
the finite table part of the upper estimate. -/
theorem rs1962_thm18_upper_low (x : ℝ) (hx : 0 < x) (hx4 : x ≤ 10 ^ 4) :
    Chebyshev.theta x < x :=
  LeanLab.HelfgottMajor.SplitS3PsiMid.theta_lt_to_million_k7q2 x hx (le_trans hx4 (by norm_num))

/-- LEAF: the upper bound `Chebyshev.theta x < x` on the upper range `10^4 < x ≤ 10^8`,
the sieve part of the upper estimate. -/
theorem rs1962_thm18_upper_high (x : ℝ) (hx4 : 10 ^ 4 < x) (hx8 : x ≤ 10 ^ 8) :
    Chebyshev.theta x < x := by
  rcases le_or_gt x 1000000 with h | h
  · exact LeanLab.HelfgottMajor.SplitS3PsiMid.theta_lt_to_million_k7q2 x (by linarith) h
  · exact LeanLab.HelfgottMajor.SplitS3PsiMid.theta_lt_large_k7q2 x h hx8

private lemma lsumLo_mono_k7q2 (q a b : Nat) :
    ∀ k l, k ≤ l → DusartCert.lsumLo q a b k ≤ DusartCert.lsumLo q a b l := by
  intro k l hkl
  have hstep : ∀ m, DusartCert.lsumLo q a b m ≤ DusartCert.lsumLo q a b (m + 1) := by
    intro m
    rw [show DusartCert.lsumLo q a b (m + 1) =
        DusartCert.lsumLo q a b m + DusartCert.ltermLo q a b m from rfl]
    omega
  exact monotone_nat_of_le_succ hstep hkl

private lemma LLo2_lit_k7q2 : ((12786308645202655427 : Nat) : ℝ) ≤
    (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log 2 := by
  have h := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.LLo_le (n := 2) (by norm_num)
  have heq : LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LLo 2 = 12786308645202655427 := by decide +kernel
  simpa [heq] using h

private lemma cheap_log_le_k7q2 (a : Nat) (ha : 1 ≤ a) :
    let k := Nat.log2 a
    let p := 2 ^ k
    ((k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8 : Nat) : ℝ) ≤
      (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log (a : ℝ) := by
  intro k p
  have ha0 : 0 < a := by omega
  have hp_le : p ≤ a := by
    have := Nat.log2_self_le (by omega : a ≠ 0)
    simpa [p, k] using this
  have hp_pos : 0 < p := pow_pos (by norm_num) k
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha0
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hred : (DusartCert.logRedLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q a p : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log ((a : ℝ) / p) :=
    (LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.logRed_bounds LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q a p hp_pos hp_le).1
  have hmono : DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8 ≤
      DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 16 :=
    lsumLo_mono_k7q2 _ _ _ 8 16 (by norm_num)
  have hmonoR : (DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8 : ℝ) ≤
      (DusartCert.logRedLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q a p : ℝ) := by
    unfold DusartCert.logRedLo DusartCert.nterms
    exact_mod_cast hmono
  have h2 := LLo2_lit_k7q2
  have hsplit : Real.log (a : ℝ) = Real.log ((a : ℝ) / p) + (k : ℝ) * Real.log 2 := by
    rw [Real.log_div haR.ne' hpR.ne']
    have hlp : Real.log (p : ℝ) = (k : ℝ) * Real.log 2 := by
      simp only [p, Nat.cast_pow, Nat.cast_ofNat]
      rw [Real.log_pow]
    rw [hlp]
    ring
  rw [hsplit]
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hmul := mul_le_mul_of_nonneg_left h2 hk0
  have hsum := add_le_add hmul (hmonoR.trans hred)
  push_cast
  nlinarith [hsum]

private lemma oblock_ge_lg_k7q2 (a w lg : Nat) (ha : 1 ≤ a)
    (hlg : (lg : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log (a : ℝ)) :
    ((LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.ocount a w : Nat) : ℝ) * (lg : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.oblock a w := by
  unfold LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.oblock LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.ocount
  rw [← Finset.sum_filter]
  have hc : ∀ i ∈ (Finset.range w).filter (fun i => (a + 2 * i).Prime),
      Real.log (a : ℝ) ≤ Real.log ((a + 2 * i : ℕ) : ℝ) := by
    intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    apply Real.log_le_log (by exact_mod_cast ha)
    exact_mod_cast (show a ≤ a + 2 * i by omega)
  have hsum : ((Finset.range w).filter (fun i => (a + 2 * i).Prime)).sum
        (fun i => (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log ((a + 2 * i : ℕ) : ℝ))
      = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * ∑ i ∈ (Finset.range w).filter (fun i => (a + 2 * i).Prime),
          Real.log ((a + 2 * i : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
  have hle : ((Finset.range w).filter (fun i => (a + 2 * i).Prime)).sum
        (fun _ => (lg : ℝ))
      ≤ ((Finset.range w).filter (fun i => (a + 2 * i).Prime)).sum
        (fun i => (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log ((a + 2 * i : ℕ) : ℝ)) := by
    apply Finset.sum_le_sum
    intro i hi
    exact le_trans hlg (mul_le_mul_of_nonneg_left (hc i hi) (Nat.cast_nonneg LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q))
  rw [hsum, Finset.sum_const, nsmul_eq_mul] at hle
  simpa [mul_comm] using hle

private lemma th_two_k7q2 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 2 = Real.log 2 := by
  have e1 := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_succ 1
  have e0 := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_succ 0
  have hz : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 0 = 0 := by unfold LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th; simp
  rw [e0, hz] at e1
  rw [show (2 : ℕ) = 1 + 1 from rfl, e1]
  simp [Nat.prime_two]
  norm_num

private lemma th_even_succ_k7q2 {m : ℕ} (hm : m % 2 = 1) (h3 : 3 ≤ m) :
    LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (m + 1) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th m := by
  have heven : (m + 1) % 2 = 0 := by omega
  have hne : m + 1 ≠ 2 := by omega
  have hnp : ¬ Nat.Prime (m + 1) := by
    intro hp
    have hdvd : 2 ∣ m + 1 := Nat.dvd_of_mod_eq_zero heven
    have h := hp.eq_one_or_self_of_dvd 2 hdvd
    omega
  rw [LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_succ m]
  simp [hnp]

private lemma f_mono_k7q2 {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x - (205282 / 100000 : ℝ) * Real.sqrt x ≤
      y - (205282 / 100000 : ℝ) * Real.sqrt y := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hsqx := Real.sq_sqrt hx0
  have hsqy := Real.sq_sqrt hy0
  have hsx0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hsy0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  have hxpos : (0 : ℝ) < x := by linarith
  have hsxpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hxpos
  have hden : (0 : ℝ) < Real.sqrt y + Real.sqrt x := by linarith [hsy0, hsx0, hsxpos]
  have hdiff : Real.sqrt y - Real.sqrt x =
      (y - x) / (Real.sqrt y + Real.sqrt x) := by
    field_simp
    nlinarith [hsqx, hsqy]
  have hc_le : (205282 / 100000 : ℝ) ≤ Real.sqrt y + Real.sqrt x := by
    have h3 : (1.7 : ℝ) ^ 2 ≤ 3 := by norm_num
    have hsqrt3 : (1.7 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.7)]
      exact Real.sqrt_le_sqrt h3
    have hx3 : Real.sqrt 3 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    nlinarith
  have hprod : (205282 / 100000 : ℝ) * (Real.sqrt y - Real.sqrt x) ≤ y - x := by
    rw [hdiff, mul_div_assoc']
    rw [div_le_iff₀ hden]
    nlinarith [sub_nonneg.mpr hxy]
  linarith

private lemma sqrt_le_two_of_le_four {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 4) :
    Real.sqrt x ≤ 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  norm_num
  linarith

private lemma f_neg_le_four {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 4) :
    x - 2.05282 * Real.sqrt x < 0 := by
  have hsq := Real.sq_sqrt hx0.le
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs2 := sqrt_le_two_of_le_four hx0 hx
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  nlinarith

private lemma chk_sound_k7q2 (lo b2 : ℕ) (hb2 : 1 ≤ b2)
    (h : (if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true
          else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) <
            205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)) = true) :
    ((b2 : ℕ) : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) <
      (205282 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) := by
  have hQpos : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by norm_num [LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q]
  by_cases hle : LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo
  · rw [if_pos (decide_eq_true hle)] at h
    have hcast : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 : ℕ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hle
    have hQb : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) ≤ (lo : ℝ) := by simpa [Nat.cast_mul] using hcast
    have hsub : (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ≤ 0 := by
      rw [sub_nonpos]
      exact (le_div_iff₀ hQpos).mpr (by linarith)
    have hb2pos : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast (by omega : 0 < b2)
    have hrhs : 0 < (205282 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr hb2pos)
    linarith
  · have hlt : lo < LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 := Nat.lt_of_not_ge hle
    have hdec : decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) <
        205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2) = true := by
      rw [if_neg (by simp [hle])] at h; exact h
    have hnat : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) <
        205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2 := of_decide_eq_true hdec
    have hd : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo : ℕ) : ℝ) = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) - (lo : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
      push_cast; ring
    have hR : (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) - (lo : ℝ)) ^ 2) * (10000000000 : ℝ) <
        (42140699524 : ℝ) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := by
      have hc : ((((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) : ℝ)) <
          (((205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2 : ℕ) : ℝ)) := by exact_mod_cast hnat
      push_cast at hc
      rw [hd] at hc
      norm_num at hc ⊢
      exact hc
    set x : ℝ := (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) with hxdef
    have hxQ : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) - (lo : ℝ) := by
      rw [hxdef]
      field_simp
    have hmul : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x) ^ 2 * (10000000000 : ℝ) <
        (42140699524 : ℝ) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := by
      rwa [hxQ]
    have hQ2pos : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := pow_pos hQpos 2
    have hx2 : x ^ 2 < (205282 / 100000 : ℝ) ^ 2 * (b2 : ℝ) := by
      have hconst : (205282 / 100000 : ℝ) ^ 2 * (10000000000 : ℝ) = (42140699524 : ℝ) := by
        norm_num
      have hlt2 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ) <
          (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * ((205282 / 100000 : ℝ) ^ 2 * (b2 : ℝ) * (10000000000 : ℝ)) := by
        have hleft : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ) =
            ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x) ^ 2 * (10000000000 : ℝ) := by ring
        rw [hleft]
        calc ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x) ^ 2 * (10000000000 : ℝ)
            < (42140699524 : ℝ) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := hmul
          _ = ((205282 / 100000 : ℝ) ^ 2 * (10000000000 : ℝ)) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := by
              rw [hconst]
          _ = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * ((205282 / 100000 : ℝ) ^ 2 * (b2 : ℝ) * (10000000000 : ℝ)) := by ring
      have hposscale : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) := by positivity
      have hscaled : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * x ^ 2 <
          (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * ((205282 / 100000 : ℝ) ^ 2 * (b2 : ℝ)) := by
        have hl : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * x ^ 2 =
            (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ) := by ring
        rw [hl]
        calc (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ)
            < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * ((205282 / 100000 : ℝ) ^ 2 * (b2 : ℝ) * (10000000000 : ℝ)) := hlt2
          _ = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * ((205282 / 100000 : ℝ) ^ 2 * (b2 : ℝ)) := by ring
      exact (mul_lt_mul_iff_of_pos_left hposscale).mp hscaled
    have hb2pos : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast (by omega : 0 < b2)
    have hleft_pos : 0 < x := by
      rw [hxdef]
      have : (lo : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) := by
        exact_mod_cast (by simpa [Nat.cast_mul] using hlt)
      have : (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < (b2 : ℝ) := by
        rw [div_lt_iff₀ hQpos]; linarith
      linarith
    have hrhs_nonneg : 0 ≤ (205282 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hr : ((205282 / 100000 : ℝ) * Real.sqrt (b2 : ℝ)) ^ 2 =
        (205282 / 100000 : ℝ) ^ 2 * (b2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hb2pos.le]
    have hsq2 : x ^ 2 < ((205282 / 100000 : ℝ) * Real.sqrt (b2 : ℝ)) ^ 2 := by
      rw [hr]; exact hx2
    have hfinal : x < (205282 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 2 hrhs_nonneg hsq2
    simpa [hxdef] using hfinal


set_option maxHeartbeats 0 in
private theorem walk_sound_k7q2
    (cheapLog : Nat → Nat)
    (hcheapLog : cheapLog = fun a =>
      let k := Nat.log2 a
      let p := 2 ^ k
      k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8)
    (Wfun : Nat → Nat)
    (hWfun : Wfun = fun a =>
      if a ≤ 20000 then max 1 (Nat.sqrt a / 20)
      else if a ≤ 100000 then max 1 (Nat.sqrt a / 12)
      else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10)
      else max 1 (Nat.sqrt a / 9))
    (chkfun : Nat → Nat → Bool)
    (hchkfun : chkfun = fun lo b2 =>
      if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true
      else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) <
        205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2))
    (stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat))
    (hstepEq : stepFn = fun st =>
      match st with
      | none => none
      | some (lo, L, off, x) =>
        let a := L + 2 * off
        if decide (100000008 < a) then some (lo, a, 0, 0)
        else
          let W := Wfun a
          let (L1, off1, x1) :=
            if decide (off + W ≤ 65536) then (L, off, x)
            else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536)
          let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W)
          let b2 := a + 2 * W - 2
          if chkfun lo b2 then
            some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W)
          else none
)
    (N : Nat) :
    let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x =>
      3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧
      (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧
      L + 2 * off ≤ 100002510 ∧
      (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧
      ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) →
        t - 2.05282 * Real.sqrt t < Chebyshev.theta t
    ∀ lo L off x, Inv lo L off x →
      match Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
        (some (lo, L, off, x)) (fun _ s => stepFn s) N with
      | none => True
      | some t => Inv t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  intro Inv
  -- one-step preservation
  have hpres : ∀ lo L off x, Inv lo L off x →
      (match stepFn (some (lo, L, off, x)) with
       | none => True
       | some t => Inv t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    intro lo L off x hInv
    have hInv_save := hInv
    obtain ⟨hL3, hLodd, hoffle, hx_or, hab, hloθ, hcov⟩ := hInv
    set a := L + 2 * off with ha
    by_cases hstop : 100000008 < a
    · have hstopL : 100000008 < L + 2 * off := by rw [← ha]; exact hstop
      have hstopLb : decide (100000008 < L + 2 * off) = true := decide_eq_true hstopL
      rw [hstepEq]
      dsimp only
      rw [if_pos hstopLb]
      have ha3 : 3 ≤ a := by omega
      have haodd : a % 2 = 1 := by omega
      change Inv lo a 0 0
      refine ⟨ha3, haodd, by norm_num, Or.inr ⟨rfl, rfl, hstop⟩, ?_, ?_, ?_⟩
      · simpa [ha] using hab
      · simpa [ha] using hloθ
      · simpa [ha] using hcov
    · have hstopL : ¬ (100000008 < L + 2 * off) := by rw [← ha]; exact hstop
      have hstopLb : decide (100000008 < L + 2 * off) = false := decide_eq_false hstopL
      have hstopab : decide (100000008 < a) = false := decide_eq_false hstop
      have hab_le : a ≤ 100000008 := by omega
      have ha3 : 3 ≤ a := by omega
      have haodd : a % 2 = 1 := by omega
      have hxeq : x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off := by
        rcases hx_or with h | h
        · exact h
        · exfalso
          have hLlt : 100000008 < L := h.2.2
          have hlt : 100000008 < L + 2 * off := by omega
          have hlt' : 100000008 < a := by simpa [ha] using hlt
          exact hstop hlt' 
      have hsqrt_le : Nat.sqrt a ≤ 10000 := by
        have hlt : Nat.sqrt a < 10001 := by
          rw [Nat.sqrt_lt]
          have : a < 10001 * 10001 := by norm_num; omega
          exact this
        omega
      have hW1 : 1 ≤ Wfun a := by
        rw [hWfun]
        dsimp only
        split_ifs <;> omega
      have hWle : Wfun a ≤ 1250 := by
        rw [hWfun]
        dsimp only
        split_ifs
        · omega
        · omega
        · omega
        · omega
      set W := Wfun a with hW
      have hW1' : 1 ≤ W := hW1
      have hWle' : W ≤ 1250 := hWle
      let bu := decide (off + W ≤ 65536)
      -- split on reset decision
      have hgo : ∀ (L1 off1 x1 : Nat),
          (decide (off + W ≤ 65536) = true → L1 = L ∧ off1 = off ∧ x1 = x) →
          (decide (off + W ≤ 65536) = false → L1 = a ∧ off1 = 0 ∧ x1 = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536) →
          L1 % 2 = 1 → 3 ≤ L1 → off1 + W ≤ 65536 →
          x1 = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L1 65536 >>> off1 →
          L1 + 2 * (off1 + W) = a + 2 * W →
          L1 + 2 * (off1 + W) ≤ 100002510 →
          (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W) : Nat) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.ocount a W →
          (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) →
          ((b2 : Nat) → b2 = a + 2 * W - 2 →
            chkfun lo b2 = true →
            (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < (205282 / 100000 : ℝ) * Real.sqrt (b2 : ℝ)) →
          (match (if chkfun lo (a + 2 * W - 2) then
              some (lo + LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W) * cheapLog a, L1, off1 + W, x1 >>> W)
            else none) with
           | none => True
           | some t => Inv t.1 t.2.1 t.2.2.1 t.2.2.2) := by
        intro L1 off1 x1 hno hrst hL1odd hL13 hoffw hx1 hanext hanextle hc hlo' hchk
        by_cases hchkval : chkfun lo (a + 2 * W - 2) = true
        · simp only [hchkval, if_true]
          have hchkval' : (if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * (a + 2 * W - 2) ≤ lo) then true
              else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * (a + 2 * W - 2) - lo) ^ 2 * 10 ^ 10 : Nat) <
                205282 ^ 2 * (a + 2 * W - 2) * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)) = true := by
            rw [hchkfun] at hchkval
            exact hchkval
          have hchkineq := chk_sound_k7q2 lo (a + 2 * W - 2) (by omega) hchkval' 
          have hx1eq : x1 = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L1 65536 >>> off1 := hx1
          have hc_eq : LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.ocount a W := by
            rw [hx1eq]
            have hwin := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.window_count (L := L1) (W := 65536) (off := off1) (w := W)
              hL1odd hL13 (by norm_num; omega) hoffw
            rw [hwin]
            congr 1
            omega
          -- lower bound
          have hI' : (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := by simpa [ha] using hloθ
          have hclog : (cheapLog a : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log (a : ℝ) := by
            rw [hcheapLog]
            simpa using cheap_log_le_k7q2 a (by omega)
          have hob := oblock_ge_lg_k7q2 a W (cheapLog a) (by omega) hclog
          have hblk := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_block (a := a) (by omega) (by omega) W
          have haodd' : a % 2 = 1 := by omega
          have hth_eq : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a + 2 * W - 1) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) + LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.oblock a W :=
            LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_block (by omega : 3 ≤ a) haodd' W
          have hlo_next : ((lo + LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W) * cheapLog a : Nat) : ℝ) ≤
              (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L1 + 2 * (off1 + W) - 1) := by
            rw [hanext]
            rw [hth_eq]
            rw [hc_eq]
            push_cast
            have hcastQ : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℕ) : ℝ) = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := rfl
            nlinarith [hI', hob]
          -- coverage
          have hb2le : a + 2 * W - 2 ≤ 100002508 := by omega
          have hcov_new : ∀ t : ℝ, 4 ≤ t → t ≤ ((L1 + 2 * (off1 + W) - 2 : Nat) : ℝ) →
              t - 2.05282 * Real.sqrt t < Chebyshev.theta t := by
            intro t ht4 htb
            have ht_le_b2 : t ≤ ((a + 2 * W - 2 : Nat) : ℝ) := by
              have : L1 + 2 * (off1 + W) - 2 = a + 2 * W - 2 := by omega
              rw [this] at htb
              exact htb
            by_cases hprev : t ≤ ((a - 2 : Nat) : ℝ)
            · exact hcov t ht4 (by simpa [ha] using hprev)
            · have ht_gt : ((a - 2 : Nat) : ℝ) < t := lt_of_not_ge hprev
              have hta2 : ((a - 2 : Nat) : ℝ) ≤ t := le_of_lt ht_gt
              -- theta x >= LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th(a-1)
              have htheta_ge : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) ≤ Chebyshev.theta t := by
                have hthm : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 2) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := by
                  by_cases ha5 : 5 ≤ a
                  · have hm : (a - 2) % 2 = 1 := by omega
                    have h3m : 3 ≤ a - 2 := by omega
                    have hh := th_even_succ_k7q2 hm h3m
                    have he : a - 2 + 1 = a - 1 := by omega
                    rw [he] at hh
                    exact hh.symm
                  · have ha3eq : a = 3 := by omega
                    have hW3 : Wfun 3 = 1 := by
                      rw [hWfun]
                      dsimp only
                      decide +kernel
                    have hWeq1 : W = 1 := by rw [hW, ha3eq]; exact hW3
                    have hb2eq : a + 2 * W - 2 = 3 := by omega
                    have : t ≤ (3 : ℝ) := by simpa [hb2eq] using ht_le_b2
                    linarith
                calc LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 2) := hthm.symm
                  _ = Chebyshev.theta ((a - 2 : Nat) : ℝ) := rfl
                  _ ≤ Chebyshev.theta t := Chebyshev.theta_mono hta2
              -- f comparison
              have hchkineq' : ((a + 2 * W - 2 : Nat) : ℝ) -
                  (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < 2.05282 * Real.sqrt ((a + 2 * W - 2 : Nat) : ℝ) := by
                have hce : (205282 / 100000 : ℝ) = 2.05282 := by norm_num
                rwa [hce] at hchkineq
              have hlo_div : (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ≤ LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := by
                have hQpos : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by norm_num [LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q]
                rw [div_le_iff₀ hQpos]
                calc (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := hI'
                  _ = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by ring
              have hfb2 : ((a + 2 * W - 2 : Nat) : ℝ) - 2.05282 * Real.sqrt ((a + 2 * W - 2 : Nat) : ℝ)
                  < LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := by linarith [hchkineq']
              have hx3 : (3 : ℝ) ≤ t := by linarith
              have hfm := f_mono_k7q2 hx3 ht_le_b2
              have hce : (205282 / 100000 : ℝ) = 2.05282 := by norm_num
              rw [hce] at hfm
              calc t - 2.05282 * Real.sqrt t
                  ≤ ((a + 2 * W - 2 : Nat) : ℝ) -
                      2.05282 * Real.sqrt ((a + 2 * W - 2 : Nat) : ℝ) := hfm
                _ < LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := hfb2
                _ ≤ Chebyshev.theta t := htheta_ge
          refine ⟨hL13, hL1odd, hoffw, Or.inl ?_, ?_, hlo_next, hcov_new⟩
          · rw [hx1, ← Nat.shiftRight_add]
          · -- a_next ≤ bound
            omega
        · have hchkfalse : chkfun lo (a + 2 * W - 2) = false := by
            cases h : chkfun lo (a + 2 * W - 2) with
            | false => rfl
            | true => exact absurd h hchkval
          simp only [hchkfalse, Bool.false_eq_true, if_false]
      -- now dispatch
      have hred : stepFn (some (lo, L, off, x)) =
          (let W0 := W
           let (L1, off1, x1) :=
             if decide (off + W0 ≤ 65536) then (L, off, x)
             else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536)
           let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W0 (x1 % 2 ^ W0)
           let b2 := a + 2 * W0 - 2
           if chkfun lo b2 then
             some (lo + c * cheapLog a, L1, off1 + W0, x1 >>> W0)
           else none) := by
        rw [hstepEq]
        dsimp only
        rw [← hW]
        simp only [← ha, hstopab, Bool.false_eq_true, if_false]
      rw [hred]
      have hchkineq : ∀ b2 : Nat, b2 = a + 2 * W - 2 → chkfun lo b2 = true →
          (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < (205282 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) := by
        intro b2 hb hc
        rw [hchkfun] at hc
        exact chk_sound_k7q2 lo b2 (by omega) hc
      by_cases hcond : off + W ≤ 65536
      · have hcondb : decide (off + W ≤ 65536) = true := decide_eq_true hcond
        simp only [hcondb, if_true]
        have happ := hgo L off x (fun _ => ⟨rfl, rfl, rfl⟩)
          (fun hf => by rw [hcondb] at hf; simp at hf)
          hLodd (by omega) hcond hxeq (by omega) (by omega)
          (by
            have hwin := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.window_count (L := L) (W := 65536) (off := off) (w := W)
              hLodd hL3 (by norm_num; omega) hcond
            have haL : L + 2 * off = a := by omega
            rw [← hxeq, haL] at hwin
            exact hwin)
          (by simpa [ha] using hloθ)
          hchkineq
        exact happ
      · have hresetb : decide (off + W ≤ 65536) = false := decide_eq_false hcond
        simp only [hresetb, Bool.false_eq_true, if_false]
        have happ := hgo a 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536)
          (fun ht => by rw [hresetb] at ht; simp at ht)
          (fun _ => ⟨rfl, rfl, rfl⟩)
          (by omega) (by omega) (by show 0 + W ≤ 65536; omega)
          (by show LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536 = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536 >>> 0; simp)
          (by omega) (by omega)
          (by
            have hwin := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.window_count (L := a) (W := 65536) (off := 0) (w := W)
              haodd ha3 (by norm_num; omega) (by show 0 + W ≤ 65536; omega)
            simpa using hwin)
          (by simpa [ha] using hloθ)
          hchkineq
        exact happ
  -- induction
  intro lo L off x hInit
  induction N generalizing lo L off x with
  | zero =>
    simpa using hInit
  | succ n ih =>
    have hstep : Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
        (some (lo, L, off, x)) (fun _ s => stepFn s) (n + 1) =
        stepFn (Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
          (some (lo, L, off, x)) (fun _ s => stepFn s) n) := rfl
    rw [hstep]
    cases hrec : Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
        (some (lo, L, off, x)) (fun _ s => stepFn s) n with
    | none => simp [hstepEq]
    | some t =>
      rcases t with ⟨lo1, L1, off1, x1⟩
      have hinv1 : Inv lo1 L1 off1 x1 := by
        have := ih lo L off x hInit
        simpa [hrec] using this
      exact hpres lo1 L1 off1 x1 hinv1


private theorem walk_block_step_k7q2
    (cheapLog : Nat → Nat)
    (hcheapLog : cheapLog = fun a =>
      let k := Nat.log2 a
      let p := 2 ^ k
      k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8)
    (Wfun : Nat → Nat)
    (hWfun : Wfun = fun a =>
      if a ≤ 20000 then max 1 (Nat.sqrt a / 20)
      else if a ≤ 100000 then max 1 (Nat.sqrt a / 12)
      else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10)
      else max 1 (Nat.sqrt a / 9))
    (chkfun : Nat → Nat → Bool)
    (hchkfun : chkfun = fun lo b2 =>
      if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true
      else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) <
        205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2))
    (stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat))
    (hstepEq : stepFn = fun st =>
      match st with
      | none => none
      | some (lo, L, off, x) =>
        let a := L + 2 * off
        if decide (100000008 < a) then some (lo, a, 0, 0)
        else
          let W := Wfun a
          let (L1, off1, x1) :=
            if decide (off + W ≤ 65536) then (L, off, x)
            else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536)
          let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W)
          let b2 := a + 2 * W - 2
          if chkfun lo b2 then
            some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W)
          else none)
    (N : Nat) :
    let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x =>
      3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧
      (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧
      L + 2 * off ≤ 100002510 ∧
      (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧
      ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) →
        t - 2.05282 * Real.sqrt t < Chebyshev.theta t
    ∀ lo0 L0 off0 x0 loF aF,
      Inv lo0 L0 off0 x0 →
      (match Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
        (some (lo0, L0, off0, x0)) (fun _ s => stepFn s) N with
       | some t => decide (t.1 = loF ∧ t.2.1 + 2 * t.2.2.1 = aF)
       | none => false) = true →
      Inv loF aF 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors aF 65536) := by
  intro Inv lo0 L0 off0 x0 loF aF hInit hcert
  have hwalk := walk_sound_k7q2 cheapLog hcheapLog Wfun hWfun chkfun hchkfun
    stepFn hstepEq N lo0 L0 off0 x0 hInit
  cases hrec : Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
      (some (lo0, L0, off0, x0)) (fun _ s => stepFn s) N with
  | none => simp [hrec] at hcert
  | some t =>
    rcases t with ⟨lo1, L1, off1, x1⟩
    simp only [hrec] at hwalk hcert
    have hc : lo1 = loF ∧ L1 + 2 * off1 = aF := of_decide_eq_true hcert
    obtain ⟨hlo, ha⟩ := hc
    obtain ⟨hL3, hLodd, hoffle, hx_or, hab, hloθ, hcov⟩ := hwalk
    have ha3 : 3 ≤ aF := by omega
    have haodd : aF % 2 = 1 := by omega
    have hle : aF + 2 * 0 ≤ 100002510 := by omega
    have hloθ' : (loF : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (aF + 2 * 0 - 1) := by
      have hidx : aF + 2 * 0 - 1 = L1 + 2 * off1 - 1 := by omega
      rw [hidx, ← hlo]
      exact hloθ
    have hcov' : ∀ t : ℝ, 4 ≤ t → t ≤ ((aF + 2 * 0 - 2 : Nat) : ℝ) →
        t - 2.05282 * Real.sqrt t < Chebyshev.theta t := by
      intro t ht4 htb
      apply hcov t ht4
      have hidx : aF + 2 * 0 - 2 = L1 + 2 * off1 - 2 := by omega
      rw [hidx] at htb
      exact htb
    refine ⟨ha3, haodd, by norm_num, Or.inl ?_, hle, hloθ', hcov'⟩
    rw [Nat.shiftRight_zero]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem hInit_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 12786308645202655427 3 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3 65536) := by
  intro Inv
  refine ⟨by norm_num, by norm_num, by norm_num, Or.inl (by rw [Nat.shiftRight_zero]), by norm_num, ?_, ?_⟩
  · have hle := LLo2_lit_k7q2; have hth2 := th_two_k7q2; rw [show 3 + 2 * 0 - 1 = 2 by norm_num, hth2]; exact hle
  · intro t ht4 htb; norm_num at htb; linarith
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block1_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 43451931380372916234845 2405 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2405 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 12786308645202655427 3 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3 65536) 43451931380372916234845 2405 hInit_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block2_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 150414446909178721450998 8275 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8275 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 43451931380372916234845 2405 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2405 65536) 150414446909178721450998 8275 block1_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block3_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 339844696366656963487332 18531 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 18531 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 150414446909178721450998 8275 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8275 65536) 339844696366656963487332 18531 block2_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block4_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 827561701438154512954586 45101 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 45101 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 339844696366656963487332 18531 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 18531 65536) 827561701438154512954586 45101 block3_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block5_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1584088829383138531877623 86251 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 86251 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 827561701438154512954586 45101 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 45101 65536) 1584088829383138531877623 86251 block4_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block6_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 2762892562507681847521965 150191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 150191 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1584088829383138531877623 86251 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 86251 65536) 2762892562507681847521965 150191 block5_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block7_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 4352442523564314813514423 236569 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 236569 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 2762892562507681847521965 150191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 150191 65536) 4352442523564314813514423 236569 block6_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block8_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 6312699873862859837902156 342739 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 342739 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 4352442523564314813514423 236569 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 236569 65536) 6312699873862859837902156 342739 block7_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block9_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 8628914332941909419605220 468731 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 468731 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 6312699873862859837902156 342739 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 342739 65536) 8628914332941909419605220 468731 block8_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block10_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 11323663677162331665596678 614573 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 614573 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 8628914332941909419605220 468731 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 468731 65536) 11323663677162331665596678 614573 block9_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block11_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 14373232863974510512063450 780287 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 780287 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 11323663677162331665596678 614573 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 614573 65536) 14373232863974510512063450 780287 block10_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block12_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 17796965846402439980825113 965885 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 965885 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 14373232863974510512063450 780287 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 780287 65536) 17796965846402439980825113 965885 block11_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block13_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 21964020866660004579170902 1191323 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1191323 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 17796965846402439980825113 965885 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 965885 65536) 21964020866660004579170902 1191323 block12_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block14_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 26633170307134494254479119 1445159 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1445159 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 21964020866660004579170902 1191323 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1191323 65536) 26633170307134494254479119 1445159 block13_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block15_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 31761376566514492060101548 1723579 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1723579 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 26633170307134494254479119 1445159 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1445159 65536) 31761376566514492060101548 1723579 block14_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block16_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 37360542994828022140909856 2026617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2026617 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 31761376566514492060101548 1723579 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1723579 65536) 37360542994828022140909856 2026617 block15_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block17_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 43391076650649278883733744 2354275 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2354275 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 37360542994828022140909856 2026617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2026617 65536) 43391076650649278883733744 2354275 block16_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block18_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 49895535055628249979117242 2706533 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2706533 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 43391076650649278883733744 2354275 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2354275 65536) 49895535055628249979117242 2706533 block17_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block19_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 56838129498677613948047254 3083415 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3083415 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 49895535055628249979117242 2706533 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2706533 65536) 56838129498677613948047254 3083415 block18_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block20_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 64250022178255926956353899 3484945 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3484945 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 56838129498677613948047254 3083415 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3083415 65536) 64250022178255926956353899 3484945 block19_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block21_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 72110984439690237137450960 3911089 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3911089 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 64250022178255926956353899 3484945 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3484945 65536) 72110984439690237137450960 3911089 block20_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block22_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 80402216223829428880974010 4361859 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4361859 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 72110984439690237137450960 3911089 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3911089 65536) 80402216223829428880974010 4361859 block21_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block23_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 89182783457129752680544594 4837295 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4837295 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 80402216223829428880974010 4361859 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4361859 65536) 89182783457129752680544594 4837295 block22_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block24_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 98422146040420144747623898 5337353 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5337353 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 89182783457129752680544594 4837295 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4837295 65536) 98422146040420144747623898 5337353 block23_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block25_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 108068072413530543623205014 5862039 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5862039 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 98422146040420144747623898 5337353 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5337353 65536) 108068072413530543623205014 5862039 block24_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block26_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 118209079465984297847245905 6411403 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6411403 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 108068072413530543623205014 5862039 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5862039 65536) 118209079465984297847245905 6411403 block25_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block27_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 128812337883430803727854589 6985397 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6985397 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 118209079465984297847245905 6411403 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6411403 65536) 128812337883430803727854589 6985397 block26_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block28_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 139837938757147794793446558 7584023 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 7584023 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 128812337883430803727854589 6985397 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6985397 65536) 139837938757147794793446558 7584023 block27_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block29_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 151336664744262215618262112 8207333 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8207333 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 139837938757147794793446558 7584023 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 7584023 65536) 151336664744262215618262112 8207333 block28_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block30_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 163308372454171296605063960 8855281 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8855281 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 151336664744262215618262112 8207333 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8207333 65536) 163308372454171296605063960 8855281 block29_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block31_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 175691818541881149221547379 9527861 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 9527861 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 163308372454171296605063960 8855281 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8855281 65536) 175691818541881149221547379 9527861 block30_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block32_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 188528240311071311703990705 10225131 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10225131 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 175691818541881149221547379 9527861 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 9527861 65536) 188528240311071311703990705 10225131 block31_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block33_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 201874727687866996667611844 10947041 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10947041 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 188528240311071311703990705 10225131 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10225131 65536) 201874727687866996667611844 10947041 block32_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block34_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 215648401197527071869347275 11693593 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 11693593 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 201874727687866996667611844 10947041 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10947041 65536) 215648401197527071869347275 11693593 block33_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block35_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 229894344793572683388349310 12464833 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 12464833 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 215648401197527071869347275 11693593 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 11693593 65536) 229894344793572683388349310 12464833 block34_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block36_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 244539107749922530936717664 13260719 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 13260719 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 229894344793572683388349310 12464833 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 12464833 65536) 244539107749922530936717664 13260719 block35_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block37_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 259668187329816827244312205 14081249 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 14081249 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 244539107749922530936717664 13260719 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 13260719 65536) 259668187329816827244312205 14081249 block36_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block38_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 275259002616673308465322070 14926467 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 14926467 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 259668187329816827244312205 14081249 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 14081249 65536) 275259002616673308465322070 14926467 block37_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block39_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 291295800554687516016772463 15796341 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 15796341 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 275259002616673308465322070 14926467 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 14926467 65536) 291295800554687516016772463 15796341 block38_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block40_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 307796511082466178564272597 16690861 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 16690861 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 291295800554687516016772463 15796341 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 15796341 65536) 307796511082466178564272597 16690861 block39_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block41_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 324794326651645295226314726 17610067 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 17610067 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 307796511082466178564272597 16690861 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 16690861 65536) 324794326651645295226314726 17610067 block40_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block42_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 342171920595135885778398432 18553931 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 18553931 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 324794326651645295226314726 17610067 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 17610067 65536) 342171920595135885778398432 18553931 block41_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block43_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 360044330081880570896337455 19522443 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 19522443 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 342171920595135885778398432 18553931 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 18553931 65536) 360044330081880570896337455 19522443 block42_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block44_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 378347435602401649691305801 20515645 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 20515645 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 360044330081880570896337455 19522443 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 19522443 65536) 378347435602401649691305801 20515645 block43_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block45_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 397124411021596321436852152 21533507 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 21533507 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 378347435602401649691305801 20515645 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 20515645 65536) 397124411021596321436852152 21533507 block44_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block46_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 416346730741025264516546919 22576019 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 22576019 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 397124411021596321436852152 21533507 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 21533507 65536) 416346730741025264516546919 22576019 block45_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block47_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 436040054305359081040876187 23643223 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 23643223 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 416346730741025264516546919 22576019 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 22576019 65536) 436040054305359081040876187 23643223 block46_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block48_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 456204819153390462815902501 24735089 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 24735089 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 436040054305359081040876187 23643223 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 23643223 65536) 456204819153390462815902501 24735089 block47_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block49_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 476767490447194170869659725 25851605 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 25851605 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 456204819153390462815902501 24735089 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 24735089 65536) 476767490447194170869659725 25851605 block48_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block50_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 497822889945416157962054954 26992815 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 26992815 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 476767490447194170869659725 25851605 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 25851605 65536) 497822889945416157962054954 26992815 block49_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block51_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 519335773875485785190669692 28158687 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 28158687 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 497822889945416157962054954 26992815 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 26992815 65536) 519335773875485785190669692 28158687 block50_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block52_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 541281996147163133301320002 29349211 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 29349211 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 519335773875485785190669692 28158687 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 28158687 65536) 541281996147163133301320002 29349211 block51_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block53_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 563736944280574115334264267 30564433 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 30564433 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 541281996147163133301320002 29349211 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 29349211 65536) 563736944280574115334264267 30564433 block52_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block54_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 586576231164110422670667409 31804319 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 31804319 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 563736944280574115334264267 30564433 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 30564433 65536) 586576231164110422670667409 31804319 block53_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block55_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 609919073116105525538500186 33068859 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 33068859 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 586576231164110422670667409 31804319 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 31804319 65536) 609919073116105525538500186 33068859 block54_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block56_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 633651631196745318308275402 34358093 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 34358093 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 609919073116105525538500186 33068859 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 33068859 65536) 633651631196745318308275402 34358093 block55_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block57_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 657880600432668440029984868 35671991 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 35671991 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 633651631196745318308275402 34358093 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 34358093 65536) 657880600432668440029984868 35671991 block56_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block58_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 682543861479449886729325979 37010545 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 37010545 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 657880600432668440029984868 35671991 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 35671991 65536) 682543861479449886729325979 37010545 block57_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block59_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 707731259152238991104685753 38373801 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 38373801 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 682543861479449886729325979 37010545 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 37010545 65536) 707731259152238991104685753 38373801 block58_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block60_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 733399944499679528274300940 39761717 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 39761717 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 707731259152238991104685753 38373801 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 38373801 65536) 733399944499679528274300940 39761717 block59_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block61_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 759446040407197582974640681 41174287 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 41174287 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 733399944499679528274300940 39761717 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 39761717 65536) 759446040407197582974640681 41174287 block60_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block62_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 785925954531275724047515293 42611565 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 42611565 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 759446040407197582974640681 41174287 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 41174287 65536) 785925954531275724047515293 42611565 block61_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block63_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 812862983644114613998347251 44073505 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 44073505 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 785925954531275724047515293 42611565 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 42611565 65536) 812862983644114613998347251 44073505 block62_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block64_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 840336162286756749071484755 45560097 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 45560097 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 812862983644114613998347251 44073505 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 44073505 65536) 840336162286756749071484755 45560097 block63_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block65_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 868200525209434488140429280 47071399 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 47071399 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 840336162286756749071484755 45560097 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 45560097 65536) 868200525209434488140429280 47071399 block64_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block66_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 896499279543344001477417557 48607363 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 48607363 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 868200525209434488140429280 47071399 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 47071399 65536) 896499279543344001477417557 48607363 block65_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block67_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 925306207736508459576080948 50167979 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 50167979 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 896499279543344001477417557 48607363 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 48607363 65536) 925306207736508459576080948 50167979 block66_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block68_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 954551050873333303463740349 51753309 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 51753309 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 925306207736508459576080948 50167979 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 50167979 65536) 954551050873333303463740349 51753309 block67_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block69_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 984272763991356770414802653 53363297 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 53363297 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 954551050873333303463740349 51753309 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 51753309 65536) 984272763991356770414802653 53363297 block68_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block70_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1014346223155568824097496352 54997939 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 54997939 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 984272763991356770414802653 53363297 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 53363297 65536) 1014346223155568824097496352 54997939 block69_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block71_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1044973665392598807669518002 56657299 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 56657299 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1014346223155568824097496352 54997939 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 54997939 65536) 1044973665392598807669518002 56657299 block70_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block72_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1076043624142555921453514670 58341311 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 58341311 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1044973665392598807669518002 56657299 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 56657299 65536) 1076043624142555921453514670 58341311 block71_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block73_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1107558012181957758606213953 60049987 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 60049987 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1076043624142555921453514670 58341311 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 58341311 65536) 1107558012181957758606213953 60049987 block72_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block74_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1139502116029291581817322508 61783375 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 61783375 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1107558012181957758606213953 60049987 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 60049987 65536) 1139502116029291581817322508 61783375 block73_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block75_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1171948994260903922209178106 63541417 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 63541417 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1139502116029291581817322508 61783375 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 61783375 65536) 1171948994260903922209178106 63541417 block74_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block76_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1204805422911919689379598792 65324131 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 65324131 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1171948994260903922209178106 63541417 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 63541417 65536) 1204805422911919689379598792 65324131 block75_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block77_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1238192773545740021747422779 67131543 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 67131543 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1204805422911919689379598792 65324131 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 65324131 65536) 1238192773545740021747422779 67131543 block76_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block78_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1271989337852941688374487312 68963623 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 68963623 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1238192773545740021747422779 67131543 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 67131543 65536) 1271989337852941688374487312 68963623 block77_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block79_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1306244862086040920144726826 70820363 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 70820363 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1271989337852941688374487312 68963623 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 68963623 65536) 1306244862086040920144726826 70820363 block78_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block80_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1340986245257674215078886006 72701815 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 72701815 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1306244862086040920144726826 70820363 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 70820363 65536) 1340986245257674215078886006 72701815 block79_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block81_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1376125177417011006019161098 74607923 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 74607923 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1340986245257674215078886006 72701815 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 72701815 65536) 1376125177417011006019161098 74607923 block80_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block82_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1411750014624376754297678899 76538703 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 76538703 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1376125177417011006019161098 74607923 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 74607923 65536) 1411750014624376754297678899 76538703 block81_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block83_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1447752432957662014914486894 78494187 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 78494187 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1411750014624376754297678899 76538703 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 76538703 65536) 1447752432957662014914486894 78494187 block82_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block84_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1484291120272984061286085934 80474331 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 80474331 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1447752432957662014914486894 78494187 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 78494187 65536) 1484291120272984061286085934 80474331 block83_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block85_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1521323077400449806089690932 82479149 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 82479149 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1484291120272984061286085934 80474331 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 80474331 65536) 1521323077400449806089690932 82479149 block84_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block86_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1558752022452570532253147421 84508667 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 84508667 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1521323077400449806089690932 82479149 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 82479149 65536) 1558752022452570532253147421 84508667 block85_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block87_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1596616007270161750333105937 86562847 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 86562847 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1558752022452570532253147421 84508667 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 84508667 65536) 1596616007270161750333105937 86562847 block86_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block88_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1634944071819110134744509743 88641703 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 88641703 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1596616007270161750333105937 86562847 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 86562847 65536) 1634944071819110134744509743 88641703 block87_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block89_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1673718474195415470765628620 90745259 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 90745259 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1634944071819110134744509743 88641703 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 88641703 65536) 1673718474195415470765628620 90745259 block88_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block90_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1712994445265797478394910225 92873477 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 92873477 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1673718474195415470765628620 90745259 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 90745259 65536) 1712994445265797478394910225 92873477 block89_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block91_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1752735369565796543438283072 95026373 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 95026373 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1712994445265797478394910225 92873477 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 92873477 65536) 1752735369565796543438283072 95026373 block90_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block92_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1792873796844528621910132513 97203969 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 97203969 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1752735369565796543438283072 95026373 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 95026373 65536) 1792873796844528621910132513 97203969 block91_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block93_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1833472160441462592963874807 99406221 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 99406221 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1792873796844528621910132513 97203969 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 97203969 65536) 1833472160441462592963874807 99406221 block92_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block94_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1844456846154840038614413026 100000617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 100000617 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1833472160441462592963874807 99406221 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 99406221 65536) 1844456846154840038614413026 100000617 block93_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block95_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1844456846154840038614413026 100000617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 100000617 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1844456846154840038614413026 100000617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 100000617 65536) 1844456846154840038614413026 100000617 block94_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block96_k7q2 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1844456846154840038614413026 100000617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 100000617 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_k7q2 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1844456846154840038614413026 100000617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 100000617 65536) 1844456846154840038614413026 100000617 block95_k7q2 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem lower_all_k7q2 (x : ℝ) (hx0 : 0 < x) (hx8 : x ≤ 10 ^ 8) :
    x - 2.05282 * Real.sqrt x < Chebyshev.theta x := by
  let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t
  have hlast : Inv 1844456846154840038614413026 100000617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 100000617 65536) := block96_k7q2
  obtain ⟨hL3, hLodd, hoffle, hx_or, hab, hloθ, hcov⟩ := hlast
  by_cases hxle4 : x ≤ 4
  · have hf := f_neg_le_four hx0 hxle4; have hth := Chebyshev.theta_nonneg x; linarith
  · apply hcov x (le_of_lt (lt_of_not_ge hxle4)); norm_num; norm_num at hx8; linarith
/-- LEAF: the lower bound `x - 2.05282 * √x < Chebyshev.theta x` on the lower range
`0 < x ≤ 10^4`, the finite table part of the lower estimate. -/
theorem rs1962_thm18_lower_low (x : ℝ) (hx : 0 < x) (hx4 : x ≤ 10 ^ 4) :
    x - 2.05282 * √x < Chebyshev.theta x :=
  lower_all_k7q2 x hx (le_trans hx4 (by norm_num))

/-- LEAF: the lower bound `x - 2.05282 * √x < Chebyshev.theta x` on the upper range
`10^4 < x ≤ 10^8`, the sieve part of the lower estimate. -/
theorem rs1962_thm18_lower_high (x : ℝ) (hx4 : 10 ^ 4 < x) (hx8 : x ≤ 10 ^ 8) :
    x - 2.05282 * √x < Chebyshev.theta x :=
  lower_all_k7q2 x (by linarith) hx8

/-- The sealed statement `rs1962_thm18`, assembled from the four range leaves. -/
theorem rs1962_thm18_split (x : ℝ) (hx : 0 < x) (hx8 : x ≤ 10 ^ 8) :
    x - 2.05282 * √x < Chebyshev.theta x ∧ Chebyshev.theta x < x := by
  rcases le_or_gt x (10 ^ 4) with h4 | h4
  · exact ⟨rs1962_thm18_lower_low x hx h4, rs1962_thm18_upper_low x hx h4⟩
  · exact ⟨rs1962_thm18_lower_high x h4 hx8, rs1962_thm18_upper_high x h4 hx8⟩

end LeanLab.LiuWang2002.RSMertens1122
