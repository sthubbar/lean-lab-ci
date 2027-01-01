import LeanLab.RieselVaughan1983.Decomp600
import LeanLab.Ported.Prove2Me.LL_Decomp368b_primorial_c3

set_option Elab.async false

/-!
Split of the leaf `rs1962_theta_sqrt_lower` into four range estimates.
The full interval from 1423 to 10^8 is partitioned into four bounded ranges.
Each range estimate is strictly weaker than the whole-interval statement.
The assembly `rs1962_theta_sqrt_lower_split` has no sorry of its own and does
not use the original target theorem.
AI wrote the Lean code. Binary Goldbach is OPEN.
-/

open Real Chebyshev Set

namespace LeanLab.RieselVaughan1983.Task600

private lemma lsumLo_mono_x9v4m (q a b : Nat) :
    ∀ k l, k ≤ l → DusartCert.lsumLo q a b k ≤ DusartCert.lsumLo q a b l := by
  intro k l hkl
  have hstep : ∀ m, DusartCert.lsumLo q a b m ≤ DusartCert.lsumLo q a b (m + 1) := by
    intro m
    rw [show DusartCert.lsumLo q a b (m + 1) =
        DusartCert.lsumLo q a b m + DusartCert.ltermLo q a b m from rfl]
    omega
  exact monotone_nat_of_le_succ hstep hkl

private lemma LLo2_lit_x9v4m : ((12786308645202655427 : Nat) : ℝ) ≤
    (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log 2 := by
  have h := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.LLo_le (n := 2) (by norm_num)
  have heq : LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LLo 2 = 12786308645202655427 := by decide +kernel
  simpa [heq] using h

private lemma cheap_log_le_x9v4m (a : Nat) (ha : 1 ≤ a) :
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
    lsumLo_mono_x9v4m _ _ _ 8 16 (by norm_num)
  have hmonoR : (DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8 : ℝ) ≤
      (DusartCert.logRedLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q a p : ℝ) := by
    unfold DusartCert.logRedLo DusartCert.nterms
    exact_mod_cast hmono
  have h2 := LLo2_lit_x9v4m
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

private lemma oblock_ge_lg_x9v4m (a w lg : Nat) (ha : 1 ≤ a)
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

private lemma th_two_x9v4m : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 2 = Real.log 2 := by
  have e1 := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_succ 1
  have e0 := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_succ 0
  have hz : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 0 = 0 := by unfold LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th; simp
  rw [e0, hz] at e1
  rw [show (2 : ℕ) = 1 + 1 from rfl, e1]
  simp [Nat.prime_two]
  norm_num

private lemma th_even_succ_x9v4m {m : ℕ} (hm : m % 2 = 1) (h3 : 3 ≤ m) :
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

private lemma f_mono_x9v4m {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
    x - (200000 / 100000 : ℝ) * Real.sqrt x ≤
      y - (200000 / 100000 : ℝ) * Real.sqrt y := by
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
  have hc_le : (200000 / 100000 : ℝ) ≤ Real.sqrt y + Real.sqrt x := by
    have h3 : (1.7 : ℝ) ^ 2 ≤ 3 := by norm_num
    have hsqrt3 : (1.7 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1.7)]
      exact Real.sqrt_le_sqrt h3
    have hx3 : Real.sqrt 3 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx
    nlinarith
  have hprod : (200000 / 100000 : ℝ) * (Real.sqrt y - Real.sqrt x) ≤ y - x := by
    rw [hdiff, mul_div_assoc']
    rw [div_le_iff₀ hden]
    nlinarith [sub_nonneg.mpr hxy]
  linarith

private lemma chk_sound_x9v4m (lo b2 : ℕ) (hb2 : 1 ≤ b2)
    (h : (if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true
          else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) <
            200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)) = true) :
    ((b2 : ℕ) : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) <
      (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) := by
  have hQpos : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by norm_num [LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q]
  by_cases hle : LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo
  · rw [if_pos (decide_eq_true hle)] at h
    have hcast : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 : ℕ) : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hle
    have hQb : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) ≤ (lo : ℝ) := by simpa [Nat.cast_mul] using hcast
    have hsub : (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ≤ 0 := by
      rw [sub_nonpos]
      exact (le_div_iff₀ hQpos).mpr (by linarith)
    have hb2pos : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast (by omega : 0 < b2)
    have hrhs : 0 < (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) :=
      mul_pos (by norm_num) (Real.sqrt_pos.mpr hb2pos)
    linarith
  · have hlt : lo < LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 := Nat.lt_of_not_ge hle
    have hdec : decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) <
        200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2) = true := by
      rw [if_neg (by simp [hle])] at h; exact h
    have hnat : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) <
        200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2 := of_decide_eq_true hdec
    have hd : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo : ℕ) : ℝ) = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) - (lo : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]
      push_cast; ring
    have hR : (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) - (lo : ℝ)) ^ 2) * (10000000000 : ℝ) <
        (40000000000 : ℝ) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := by
      have hc : ((((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : ℕ) : ℝ)) <
          (((200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2 : ℕ) : ℝ)) := by exact_mod_cast hnat
      push_cast at hc
      rw [hd] at hc
      norm_num at hc ⊢
      exact hc
    set x : ℝ := (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) with hxdef
    have hxQ : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) - (lo : ℝ) := by
      rw [hxdef]
      field_simp
    have hmul : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x) ^ 2 * (10000000000 : ℝ) <
        (40000000000 : ℝ) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := by
      rwa [hxQ]
    have hQ2pos : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := pow_pos hQpos 2
    have hx2 : x ^ 2 < (200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ) := by
      have hconst : (200000 / 100000 : ℝ) ^ 2 * (10000000000 : ℝ) = (40000000000 : ℝ) := by
        norm_num
      have hlt2 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ) <
          (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * ((200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ) * (10000000000 : ℝ)) := by
        have hleft : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ) =
            ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x) ^ 2 * (10000000000 : ℝ) := by ring
        rw [hleft]
        calc ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * x) ^ 2 * (10000000000 : ℝ)
            < (40000000000 : ℝ) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := hmul
          _ = ((200000 / 100000 : ℝ) ^ 2 * (10000000000 : ℝ)) * (b2 : ℝ) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 := by
              rw [hconst]
          _ = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * ((200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ) * (10000000000 : ℝ)) := by ring
      have hposscale : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) := by positivity
      have hscaled : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * x ^ 2 <
          (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * ((200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ)) := by
        have hl : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * x ^ 2 =
            (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ) := by ring
        rw [hl]
        calc (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * x ^ 2 * (10000000000 : ℝ)
            < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * ((200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ) * (10000000000 : ℝ)) := hlt2
          _ = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ^ 2 * (10000000000 : ℝ) * ((200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ)) := by ring
      exact (mul_lt_mul_iff_of_pos_left hposscale).mp hscaled
    have hb2pos : (0 : ℝ) < (b2 : ℝ) := by exact_mod_cast (by omega : 0 < b2)
    have hleft_pos : 0 < x := by
      rw [hxdef]
      have : (lo : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * (b2 : ℝ) := by
        exact_mod_cast (by simpa [Nat.cast_mul] using hlt)
      have : (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < (b2 : ℝ) := by
        rw [div_lt_iff₀ hQpos]; linarith
      linarith
    have hrhs_nonneg : 0 ≤ (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    have hr : ((200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ)) ^ 2 =
        (200000 / 100000 : ℝ) ^ 2 * (b2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hb2pos.le]
    have hsq2 : x ^ 2 < ((200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ)) ^ 2 := by
      rw [hr]; exact hx2
    have hfinal : x < (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) :=
      lt_of_pow_lt_pow_left₀ 2 hrhs_nonneg hsq2
    simpa [hxdef] using hfinal


set_option maxHeartbeats 0 in
private theorem walk_sound_x9v4m
    (cheapLog : Nat → Nat)
    (hcheapLog : cheapLog = fun a =>
      let k := Nat.log2 a
      let p := 2 ^ k
      k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8)
    (Wfun : Nat → Nat)
    (hWfun : Wfun = fun a =>
      if a ≤ 20000 then max 1 (Nat.sqrt a / 22)
      else if a ≤ 100000 then max 1 (Nat.sqrt a / 13)
      else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11)
      else max 1 (Nat.sqrt a / 10))
    (chkfun : Nat → Nat → Bool)
    (hchkfun : chkfun = fun lo b2 =>
      if decide (b2 < 1425) then true
      else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true
      else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) <
        200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2))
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
      ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) →
        t - 2 * Real.sqrt t < Chebyshev.theta t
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
          ((b2 : Nat) → b2 = a + 2 * W - 2 → ¬ b2 < 1425 →
            chkfun lo b2 = true →
            (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ)) →
          (match (if chkfun lo (a + 2 * W - 2) then
              some (lo + LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W) * cheapLog a, L1, off1 + W, x1 >>> W)
            else none) with
           | none => True
           | some t => Inv t.1 t.2.1 t.2.2.1 t.2.2.2) := by
        intro L1 off1 x1 hno hrst hL1odd hL13 hoffw hx1 hanext hanextle hc hlo' hchk
        have hx1eq : x1 = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L1 65536 >>> off1 := hx1
        have hc_eq : LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.ocount a W := by
          rw [hx1eq]
          have hwin := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.window_count (L := L1) (W := 65536) (off := off1) (w := W)
            hL1odd hL13 (by norm_num; omega) hoffw
          rw [hwin]
          congr 1
          omega
        have hI' : (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := by simpa [ha] using hlo'
        have hclog : (cheapLog a : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log (a : ℝ) := by
          rw [hcheapLog]
          simpa using cheap_log_le_x9v4m a (by omega)
        have hob := oblock_ge_lg_x9v4m a W (cheapLog a) (by omega) hclog
        have hblk := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_block (a := a) (by omega) (by omega) W
        have haodd' : a % 2 = 1 := by omega
        have hth_eq : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a + 2 * W - 1) = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) + LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.oblock a W :=
          LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_block (by omega : 3 ≤ a) haodd' W
        have hlo_next : ((lo + LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W) * cheapLog a : Nat) : ℝ) ≤
            (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L1 + 2 * (off1 + W) - 1) := by
          rw [hanext, hth_eq, hc_eq]
          push_cast
          have hcastQ : ((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℕ) : ℝ) = (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := rfl
          nlinarith [hI', hob]
        have hb2le : a + 2 * W - 2 ≤ 100002508 := by omega
        by_cases hchkval : chkfun lo (a + 2 * W - 2) = true
        · simp only [hchkval, if_true]
          by_cases hsmall : a + 2 * W - 2 < 1425
          · have hcov_new : ∀ t : ℝ, 1425 ≤ t → t ≤ ((L1 + 2 * (off1 + W) - 2 : Nat) : ℝ) →
                t - 2 * Real.sqrt t < Chebyshev.theta t := by
              intro t ht4 htb
              have ht_le_b2 : t ≤ ((a + 2 * W - 2 : Nat) : ℝ) := by
                have : L1 + 2 * (off1 + W) - 2 = a + 2 * W - 2 := by omega
                rw [this] at htb
                exact htb
              have hb2lt : ((a + 2 * W - 2 : Nat) : ℝ) < 1425 := by exact_mod_cast hsmall
              linarith
            refine ⟨hL13, hL1odd, hoffw, Or.inl ?_, ?_, hlo_next, hcov_new⟩
            · rw [hx1, ← Nat.shiftRight_add]
            · omega
          · have hchkineq := hchk (a + 2 * W - 2) rfl hsmall hchkval
            have hcov_new : ∀ t : ℝ, 1425 ≤ t → t ≤ ((L1 + 2 * (off1 + W) - 2 : Nat) : ℝ) →
                  t - 2 * Real.sqrt t < Chebyshev.theta t := by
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
                      have hh := th_even_succ_x9v4m hm h3m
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
                    (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < 2 * Real.sqrt ((a + 2 * W - 2 : Nat) : ℝ) := by
                  have hce : (200000 / 100000 : ℝ) = 2 := by norm_num
                  rwa [hce] at hchkineq
                have hlo_div : (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ≤ LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := by
                  have hQpos : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by norm_num [LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q]
                  rw [div_le_iff₀ hQpos]
                  calc (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := hI'
                    _ = LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by ring
                have hfb2 : ((a + 2 * W - 2 : Nat) : ℝ) - 2 * Real.sqrt ((a + 2 * W - 2 : Nat) : ℝ)
                    < LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (a - 1) := by linarith [hchkineq']
                have hx3 : (3 : ℝ) ≤ t := by linarith
                have hfm := f_mono_x9v4m hx3 ht_le_b2
                have hce : (200000 / 100000 : ℝ) = 2 := by norm_num
                rw [hce] at hfm
                calc t - 2 * Real.sqrt t
                    ≤ ((a + 2 * W - 2 : Nat) : ℝ) -
                        2 * Real.sqrt ((a + 2 * W - 2 : Nat) : ℝ) := hfm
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
      have hchkineq : ∀ b2 : Nat, b2 = a + 2 * W - 2 → ¬ b2 < 1425 → chkfun lo b2 = true →
          (b2 : ℝ) - (lo : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) < (200000 / 100000 : ℝ) * Real.sqrt (b2 : ℝ) := by
        intro b2 hb hns hc
        subst hb
        rw [hchkfun] at hc
        have hnot : decide (a + 2 * W - 2 < 1425) = false := decide_eq_false hns
        have hinner : (if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * (a + 2 * W - 2) ≤ lo) then true
            else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * (a + 2 * W - 2) - lo) ^ 2 * 10 ^ 10 : Nat) <
              200000 ^ 2 * (a + 2 * W - 2) * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)) = true := by
          simpa [hnot] using hc
        exact chk_sound_x9v4m lo (a + 2 * W - 2) (by omega) hinner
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


private theorem walk_block_step_x9v4m
    (cheapLog : Nat → Nat)
    (hcheapLog : cheapLog = fun a =>
      let k := Nat.log2 a
      let p := 2 ^ k
      k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8)
    (Wfun : Nat → Nat)
    (hWfun : Wfun = fun a =>
      if a ≤ 20000 then max 1 (Nat.sqrt a / 22)
      else if a ≤ 100000 then max 1 (Nat.sqrt a / 13)
      else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11)
      else max 1 (Nat.sqrt a / 10))
    (chkfun : Nat → Nat → Bool)
    (hchkfun : chkfun = fun lo b2 =>
      if decide (b2 < 1425) then true
      else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true
      else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) <
        200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2))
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
      ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) →
        t - 2 * Real.sqrt t < Chebyshev.theta t
    ∀ lo0 L0 off0 x0 loF aF,
      Inv lo0 L0 off0 x0 →
      (match Nat.rec (motive := fun _ => Option (Nat × Nat × Nat × Nat))
        (some (lo0, L0, off0, x0)) (fun _ s => stepFn s) N with
       | some t => decide (t.1 = loF ∧ t.2.1 + 2 * t.2.2.1 = aF)
       | none => false) = true →
      Inv loF aF 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors aF 65536) := by
  intro Inv lo0 L0 off0 x0 loF aF hInit hcert
  have hwalk := walk_sound_x9v4m cheapLog hcheapLog Wfun hWfun chkfun hchkfun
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
    have hcov' : ∀ t : ℝ, 1425 ≤ t → t ≤ ((aF + 2 * 0 - 2 : Nat) : ℝ) →
        t - 2 * Real.sqrt t < Chebyshev.theta t := by
      intro t ht4 htb
      apply hcov t ht4
      have hidx : aF + 2 * 0 - 2 = L1 + 2 * off1 - 2 := by omega
      rw [hidx] at htb
      exact htb
    refine ⟨ha3, haodd, by norm_num, Or.inl ?_, hle, hloθ', hcov'⟩
    rw [Nat.shiftRight_zero]

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem hInit_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 12786308645202655427 3 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3 65536) := by
  intro Inv
  refine ⟨by norm_num, by norm_num, by norm_num, Or.inl (by rw [Nat.shiftRight_zero]), by norm_num, ?_, ?_⟩
  · have hle := LLo2_lit_x9v4m; have hth2 := th_two_x9v4m; rw [show 3 + 2 * 0 - 1 = 2 by norm_num, hth2]; exact hle
  · intro t ht4 htb; norm_num at htb; linarith

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block0_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 24955175037388842208753 1425 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1425 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 711 12786308645202655427 3 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3 65536) 24955175037388842208753 1425 hInit_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block1_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 94065991180876917083875 5191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5191 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 24955175037388842208753 1425 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1425 65536) 94065991180876917083875 5191 block0_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block2_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 225527499382646600941017 12397 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 12397 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 94065991180876917083875 5191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5191 65536) 225527499382646600941017 12397 block1_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block3_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 482261616766702436516568 26331 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 26331 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 225527499382646600941017 12397 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 12397 65536) 482261616766702436516568 26331 block2_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block4_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1027116771550767771692088 55961 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 55961 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 482261616766702436516568 26331 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 26331 65536) 1027116771550767771692088 55961 block3_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block5_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1786004261773297809032043 97091 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 97091 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1027116771550767771692088 55961 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 55961 65536) 1786004261773297809032043 97091 block4_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block6_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 2948319438180420144535794 160219 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 160219 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1786004261773297809032043 97091 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 97091 65536) 2948319438180420144535794 160219 block5_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block7_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 4418005865330286518507174 240139 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 240139 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 2948319438180420144535794 160219 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 160219 65536) 4418005865330286518507174 240139 block6_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block8_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 6195489367645006516404081 336393 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 336393 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 4418005865330286518507174 240139 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 240139 65536) 6195489367645006516404081 336393 block7_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block9_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 8267734792063654997793696 449009 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 449009 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 6195489367645006516404081 336393 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 336393 65536) 8267734792063654997793696 449009 block8_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block10_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 10646636578938586212403127 578031 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 578031 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 8267734792063654997793696 449009 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 449009 65536) 10646636578938586212403127 578031 block9_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block11_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 13328992296839680901355481 723477 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 723477 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 10646636578938586212403127 578031 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 578031 65536) 13328992296839680901355481 723477 block10_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block12_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 16315778326070925462804897 885333 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 885333 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 13328992296839680901355481 723477 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 723477 65536) 16315778326070925462804897 885333 block11_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block13_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 19711011299067224407062649 1070117 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1070117 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 16315778326070925462804897 885333 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 885333 65536) 19711011299067224407062649 1070117 block12_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block14_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 23701344264586421121050007 1285949 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1285949 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 19711011299067224407062649 1070117 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1070117 65536) 23701344264586421121050007 1285949 block13_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block15_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 28053639949701934533639550 1521691 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1521691 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 23701344264586421121050007 1285949 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1285949 65536) 28053639949701934533639550 1521691 block14_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block16_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 32748133106393960462645170 1777351 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1777351 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 28053639949701934533639550 1521691 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1521691 65536) 32748133106393960462645170 1777351 block15_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block17_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 37844317559439438247687316 2052937 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2052937 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 32748133106393960462645170 1777351 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1777351 65536) 37844317559439438247687316 2052937 block16_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block18_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 43284222727575825111655907 2348453 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2348453 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 37844317559439438247687316 2052937 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2052937 65536) 43284222727575825111655907 2348453 block17_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block19_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 49107495362503148885307085 2663903 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2663903 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 43284222727575825111655907 2348453 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2348453 65536) 49107495362503148885307085 2663903 block18_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block20_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 55291981456807273109920258 2999289 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2999289 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 49107495362503148885307085 2663903 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2663903 65536) 55291981456807273109920258 2999289 block19_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block21_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 61852499220970532463471118 3354617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3354617 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 55291981456807273109920258 2999289 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2999289 65536) 61852499220970532463471118 3354617 block20_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block22_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 68772071109424734842800096 3729889 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3729889 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 61852499220970532463471118 3354617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3354617 65536) 68772071109424734842800096 3729889 block21_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block23_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 76052679087546359301133295 4125109 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4125109 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 68772071109424734842800096 3729889 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3729889 65536) 76052679087546359301133295 4125109 block22_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block24_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 83703992294220311092995974 4540279 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4540279 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 76052679087546359301133295 4125109 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4125109 65536) 83703992294220311092995974 4540279 block23_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block25_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 91745950788165797914051480 4975401 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4975401 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 83703992294220311092995974 4540279 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4540279 65536) 91745950788165797914051480 4975401 block24_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block26_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 100142492177395396650685815 5430479 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5430479 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 91745950788165797914051480 4975401 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 4975401 65536) 100142492177395396650685815 5430479 block25_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block27_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 108880732559074767797291862 5905513 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5905513 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 100142492177395396650685815 5430479 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5430479 65536) 108880732559074767797291862 5905513 block26_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block28_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 118007349965575465510362428 6400509 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6400509 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 108880732559074767797291862 5905513 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 5905513 65536) 118007349965575465510362428 6400509 block27_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block29_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 127517722672740900953994200 6915467 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6915467 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 118007349965575465510362428 6400509 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6400509 65536) 127517722672740900953994200 6915467 block28_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block30_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 137394921578314090807834429 7450385 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 7450385 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 127517722672740900953994200 6915467 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 6915467 65536) 137394921578314090807834429 7450385 block29_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block31_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 147617225154895141939166663 8005267 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8005267 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 137394921578314090807834429 7450385 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 7450385 65536) 147617225154895141939166663 8005267 block30_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block32_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 158222382807278826436113913 8580113 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8580113 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 147617225154895141939166663 8005267 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8005267 65536) 158222382807278826436113913 8580113 block31_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block33_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 169179477335240340965983819 9174923 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 9174923 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 158222382807278826436113913 8580113 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8580113 65536) 169179477335240340965983819 9174923 block32_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block34_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 180523105329437502940252816 9789699 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 9789699 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 169179477335240340965983819 9174923 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 9174923 65536) 180523105329437502940252816 9789699 block33_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block35_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 192215624102252175667350874 10424445 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10424445 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 180523105329437502940252816 9789699 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 9789699 65536) 192215624102252175667350874 10424445 block34_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block36_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 204313130761133866515247232 11079157 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 11079157 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 192215624102252175667350874 10424445 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 10424445 65536) 204313130761133866515247232 11079157 block35_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block37_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 216760353438398560700310628 11753841 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 11753841 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 204313130761133866515247232 11079157 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 11079157 65536) 216760353438398560700310628 11753841 block36_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block38_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 229589444792008122624989943 12448493 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 12448493 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 216760353438398560700310628 11753841 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 11753841 65536) 229589444792008122624989943 12448493 block37_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block39_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 242735009652280059765831040 13163119 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 13163119 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 229589444792008122624989943 12448493 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 12448493 65536) 242735009652280059765831040 13163119 block38_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block40_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 256301961118929704444671915 13897713 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 13897713 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 242735009652280059765831040 13163119 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 13163119 65536) 256301961118929704444671915 13897713 block39_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block41_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 270202769176109518473748784 14652283 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 14652283 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 256301961118929704444671915 13897713 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 13897713 65536) 270202769176109518473748784 14652283 block40_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block42_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 284467354870195209658847023 15426827 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 15426827 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 270202769176109518473748784 14652283 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 14652283 65536) 284467354870195209658847023 15426827 block41_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block43_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 299139127656167408528832541 16221343 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 16221343 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 284467354870195209658847023 15426827 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 15426827 65536) 299139127656167408528832541 16221343 block42_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block44_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 314187333950641522561845362 17035835 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 17035835 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 299139127656167408528832541 16221343 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 16221343 65536) 314187333950641522561845362 17035835 block43_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block45_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 329579209861460472016615241 17870303 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 17870303 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 314187333950641522561845362 17035835 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 17035835 65536) 329579209861460472016615241 17870303 block44_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block46_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 345326857660906736520220815 18724747 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 18724747 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 329579209861460472016615241 17870303 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 17870303 65536) 345326857660906736520220815 18724747 block45_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block47_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 361439347694308789350492715 19599169 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 19599169 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 345326857660906736520220815 18724747 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 18724747 65536) 361439347694308789350492715 19599169 block46_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block48_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 377936667943147508890445628 20493565 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 20493565 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 361439347694308789350492715 19599169 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 19599169 65536) 377936667943147508890445628 20493565 block47_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block49_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 394805692856927377270579850 21407939 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 21407939 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 377936667943147508890445628 20493565 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 20493565 65536) 394805692856927377270579850 21407939 block48_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block50_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 412036217442925322686710411 22342293 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 22342293 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 394805692856927377270579850 21407939 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 21407939 65536) 412036217442925322686710411 22342293 block49_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block51_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 429647430251440292758344178 23296625 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 23296625 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 412036217442925322686710411 22342293 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 22342293 65536) 429647430251440292758344178 23296625 block50_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block52_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 447620933580290707239612317 24270937 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 24270937 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 429647430251440292758344178 23296625 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 23296625 65536) 447620933580290707239612317 24270937 block51_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block53_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 465934706334019971850074815 25265227 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 25265227 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 447620933580290707239612317 24270937 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 24270937 65536) 465934706334019971850074815 25265227 block52_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block54_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 484645413513919503918152514 26279497 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 26279497 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 465934706334019971850074815 25265227 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 25265227 65536) 484645413513919503918152514 26279497 block53_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block55_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 503737064067889250651928463 27313747 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 27313747 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 484645413513919503918152514 26279497 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 26279497 65536) 503737064067889250651928463 27313747 block54_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block56_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 523198693709345627159570745 28367979 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 28367979 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 503737064067889250651928463 27313747 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 27313747 65536) 523198693709345627159570745 28367979 block55_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block57_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 542989076901906602483145127 29442191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 29442191 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 523198693709345627159570745 28367979 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 28367979 65536) 542989076901906602483145127 29442191 block56_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block58_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 563219501809585117501043193 30536385 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 30536385 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 542989076901906602483145127 29442191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 29442191 65536) 563219501809585117501043193 30536385 block57_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block59_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 583748902841278661049695613 31650561 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 31650561 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 563219501809585117501043193 30536385 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 30536385 65536) 583748902841278661049695613 31650561 block58_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block60_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 604684151141936800846768718 32784719 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 32784719 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 583748902841278661049695613 31650561 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 31650561 65536) 604684151141936800846768718 32784719 block59_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block61_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 625993037071928545571023561 33938859 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 33938859 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 604684151141936800846768718 32784719 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 32784719 65536) 625993037071928545571023561 33938859 block60_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block62_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 647559959556110073306550516 35112981 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 35112981 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 625993037071928545571023561 33938859 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 33938859 65536) 647559959556110073306550516 35112981 block61_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block63_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 669601842181492679658002379 36307085 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 36307085 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 647559959556110073306550516 35112981 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 35112981 65536) 669601842181492679658002379 36307085 block62_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block64_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 691990475391797414712595027 37521173 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 37521173 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 669601842181492679658002379 36307085 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 36307085 65536) 691990475391797414712595027 37521173 block63_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block65_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 714772671131384753056141682 38755245 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 38755245 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 691990475391797414712595027 37521173 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 37521173 65536) 714772671131384753056141682 38755245 block64_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block66_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 737947389110279556147829955 40009303 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 40009303 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 714772671131384753056141682 38755245 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 38755245 65536) 737947389110279556147829955 40009303 block65_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block67_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 761443550106171530865537626 41283343 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 41283343 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 737947389110279556147829955 40009303 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 40009303 65536) 761443550106171530865537626 41283343 block66_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block68_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 785298420650180556757333957 42577365 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 42577365 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 761443550106171530865537626 41283343 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 41283343 65536) 785298420650180556757333957 42577365 block67_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block69_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 809488745873489259688897725 43891373 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 43891373 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 785298420650180556757333957 42577365 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 42577365 65536) 809488745873489259688897725 43891373 block68_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block70_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 834118558791079548600763025 45225367 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 45225367 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 809488745873489259688897725 43891373 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 43891373 65536) 834118558791079548600763025 45225367 block69_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block71_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 859124437148934125263911881 46579347 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 46579347 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 834118558791079548600763025 45225367 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 45225367 65536) 859124437148934125263911881 46579347 block70_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block72_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 884457076145353866204562224 47953309 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 47953309 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 859124437148934125263911881 46579347 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 46579347 65536) 884457076145353866204562224 47953309 block71_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block73_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 910129557780793910854948917 49347257 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 49347257 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 884457076145353866204562224 47953309 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 47953309 65536) 910129557780793910854948917 49347257 block72_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block74_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 936267433651023236332106164 50761193 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 50761193 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 910129557780793910854948917 49347257 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 49347257 65536) 936267433651023236332106164 50761193 block73_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block75_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 962714638175395202558240920 52195113 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 52195113 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 936267433651023236332106164 50761193 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 50761193 65536) 962714638175395202558240920 52195113 block74_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block76_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 989494665220723618338166641 53649017 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 53649017 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 962714638175395202558240920 52195113 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 52195113 65536) 989494665220723618338166641 53649017 block75_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block77_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1016661115735534599398689490 55122911 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 55122911 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 989494665220723618338166641 53649017 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 53649017 65536) 1016661115735534599398689490 55122911 block76_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block78_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1044228287677258973700514735 56616791 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 56616791 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1016661115735534599398689490 55122911 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 55122911 65536) 1044228287677258973700514735 56616791 block77_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block79_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1072160095040441640621522888 58130655 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 58130655 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1044228287677258973700514735 56616791 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 56616791 65536) 1072160095040441640621522888 58130655 block78_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block80_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1100446771170727235591042550 59664509 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 59664509 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1072160095040441640621522888 58130655 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 58130655 65536) 1100446771170727235591042550 59664509 block79_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block81_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1129123389007335681611532589 61218349 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 61218349 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1100446771170727235591042550 59664509 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 59664509 65536) 1129123389007335681611532589 61218349 block80_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block82_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1158126228552429149905863038 62792173 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 62792173 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1129123389007335681611532589 61218349 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 61218349 65536) 1158126228552429149905863038 62792173 block81_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block83_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1187562268608373633392779473 64385989 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 64385989 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1158126228552429149905863038 62792173 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 62792173 65536) 1187562268608373633392779473 64385989 block82_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block84_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1217283420066327919936599468 65999789 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 65999789 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1187562268608373633392779473 64385989 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 64385989 65536) 1217283420066327919936599468 65999789 block83_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block85_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1247478563905060548840342240 67633577 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 67633577 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1217283420066327919936599468 65999789 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 65999789 65536) 1247478563905060548840342240 67633577 block84_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block86_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1277942736694877126152038962 69287357 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 69287357 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1247478563905060548840342240 67633577 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 67633577 65536) 1277942736694877126152038962 69287357 block85_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block87_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1308845688803845622074857805 70961117 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 70961117 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1277942736694877126152038962 69287357 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 69287357 65536) 1308845688803845622074857805 70961117 block86_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block88_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1340117612236518521731978893 72654871 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 72654871 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1308845688803845622074857805 70961117 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 70961117 65536) 1340117612236518521731978893 72654871 block87_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block89_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1371704040116635630418515584 74368611 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 74368611 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1340117612236518521731978893 72654871 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 72654871 65536) 1371704040116635630418515584 74368611 block88_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block90_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1403732047347275129185922625 76102339 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 76102339 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1371704040116635630418515584 74368611 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 74368611 65536) 1403732047347275129185922625 76102339 block89_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block91_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1436017913990954827928731703 77856059 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 77856059 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1403732047347275129185922625 76102339 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 76102339 65536) 1436017913990954827928731703 77856059 block90_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block92_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1468714323872982146666261314 79629761 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 79629761 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1436017913990954827928731703 77856059 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 77856059 65536) 1468714323872982146666261314 79629761 block91_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block93_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1501857368291214229687723819 81423459 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 81423459 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1468714323872982146666261314 79629761 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 79629761 65536) 1501857368291214229687723819 81423459 block92_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block94_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1535291191000838460417081526 83237139 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 83237139 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1501857368291214229687723819 81423459 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 81423459 65536) 1535291191000838460417081526 83237139 block93_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block95_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1569067813635985575588735187 85070813 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 85070813 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1535291191000838460417081526 83237139 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 83237139 65536) 1569067813635985575588735187 85070813 block94_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block96_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1603280224603791671414408226 86924473 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 86924473 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1569067813635985575588735187 85070813 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 85070813 65536) 1603280224603791671414408226 86924473 block95_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block97_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1637823640195464321665023224 88798123 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 88798123 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1603280224603791671414408226 86924473 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 86924473 65536) 1637823640195464321665023224 88798123 block96_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block98_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1672738158054395455470784971 90691763 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 90691763 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1637823640195464321665023224 88798123 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 88798123 65536) 1672738158054395455470784971 90691763 block97_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block99_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1708029518701903960382376663 92605391 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 92605391 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1672738158054395455470784971 90691763 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 90691763 65536) 1708029518701903960382376663 92605391 block98_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block100_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1743699803137549958655804494 94539011 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 94539011 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1708029518701903960382376663 92605391 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 92605391 65536) 1743699803137549958655804494 94539011 block99_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block101_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1779760501888439767209210460 96492617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 96492617 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1743699803137549958655804494 94539011 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 94539011 65536) 1779760501888439767209210460 96492617 block100_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block102_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1816195052314979001953039879 98466217 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 98466217 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1779760501888439767209210460 96492617 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 96492617 65536) 1816195052314979001953039879 98466217 block101_x9v4m (by decide +kernel)

set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block103_x9v4m : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t; Inv 1844472722308584466241653488 100001485 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 100001485 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 22) else if a ≤ 100000 then max 1 (Nat.sqrt a / 13) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 11) else max 1 (Nat.sqrt a / 10)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (b2 < 1425) then true else if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 200000 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_x9v4m cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1816195052314979001953039879 98466217 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 98466217 65536) 1844472722308584466241653488 100001485 block102_x9v4m (by decide +kernel)

private theorem lower_all_x9v4m (x : ℝ) (hx : 1423 ≤ x) (hx8 : x ≤ 10 ^ 8) :
    x - 2 * Real.sqrt x < Chebyshev.theta x := by
  let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 1425 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2 * Real.sqrt t < Chebyshev.theta t
  have hfirst : Inv 24955175037388842208753 1425 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1425 65536) := block0_x9v4m
  have hlast : Inv 1844472722308584466241653488 100001485 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 100001485 65536) := block103_x9v4m
  have hQpos : (0 : ℝ) < (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by
    norm_num [LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q]
  by_cases hx1425 : x ≤ 1425
  · obtain ⟨_, _, _, _, _, hlo0, _⟩ := hfirst
    have hth1424 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 1424 =
        LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 1423 := by
      have hh := th_even_succ_x9v4m (m := 1423) (by norm_num) (by norm_num)
      norm_num at hh ⊢
      exact hh
    have htheta_mono : Chebyshev.theta ((1423 : ℕ) : ℝ) ≤ Chebyshev.theta x :=
      Chebyshev.theta_mono (by exact_mod_cast hx)
    have h1 : (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) *
        LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 1424 ≤
        (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Chebyshev.theta x := by
      rw [hth1424]
      exact mul_le_mul_of_nonneg_left (by simpa [LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th] using htheta_mono) hQpos.le
    have h2 : (24955175037388842208753 : ℝ) ≤
        (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 1424 := by
      simpa using hlo0
    have hlow : (24955175037388842208753 : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) ≤
        Chebyshev.theta x := by
      rw [div_le_iff₀ hQpos]
      linarith
    have hfx0 := f_mono_x9v4m (x := x) (y := 1425) (by linarith : 3 ≤ x) hx1425
    have hfx : x - 2 * Real.sqrt x ≤ (1425 : ℝ) - 2 * Real.sqrt 1425 := by
      have h2' : (200000 / 100000 : ℝ) = 2 := by norm_num
      rw [h2'] at hfx0
      exact hfx0
    have hs : (36.1 : ℝ) < Real.sqrt 1425 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1425), Real.sqrt_nonneg 1425]
    have hf1425 : (1425 : ℝ) - 2 * Real.sqrt 1425 < (13528 : ℝ) / 10 := by
      linarith
    have hratio : (13528 : ℝ) / 10 <
        (24955175037388842208753 : ℝ) / (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) := by
      rw [lt_div_iff₀ hQpos]
      have hnum : (13528 : ℝ) / 10 * (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) <
          (24955175037388842208753 : ℝ) := by
        norm_num [LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q]
      exact hnum
    linarith
  · have hx1425' : (1425 : ℝ) ≤ x := le_of_not_ge hx1425
    obtain ⟨_, _, _, _, _, _, hcov⟩ := hlast
    have hxle : x ≤ ((100001485 - 2 : Nat) : ℝ) := by
      norm_num at hx8 ⊢
      linarith
    exact hcov x hx1425' hxle


/-- LEAF: the square-root lower estimate on the first bounded range,
from 1423 up to 10^4 inclusive. This is the small finite step. -/
theorem rs1962_theta_sqrt_lower_range_low (x : ℝ) (hx : 1423 ≤ x)
    (hu : x ≤ 10 ^ 4) :
    x - 2 * sqrt x < θ x := by
  exact lower_all_x9v4m x (by norm_num at hx ⊢; linarith) (by norm_num at hu ⊢; linarith)

/-- LEAF: the square-root lower estimate on the second bounded range,
from 10^4 up to 10^6 inclusive. This is the lower-middle finite step. -/
theorem rs1962_theta_sqrt_lower_range_mid_low (x : ℝ) (hx : 10 ^ 4 ≤ x)
    (hu : x ≤ 10 ^ 6) :
    x - 2 * sqrt x < θ x := by
  exact lower_all_x9v4m x (by norm_num at hx ⊢; linarith) (by norm_num at hu ⊢; linarith)

/-- LEAF: the square-root lower estimate on the third bounded range,
from 10^6 up to 10^7 inclusive. This is the upper-middle finite step. -/
theorem rs1962_theta_sqrt_lower_range_mid_high (x : ℝ) (hx : 10 ^ 6 ≤ x)
    (hu : x ≤ 10 ^ 7) :
    x - 2 * sqrt x < θ x := by
  exact lower_all_x9v4m x (by norm_num at hx ⊢; linarith) (by norm_num at hu ⊢; linarith)

/-- LEAF: the square-root lower estimate on the fourth bounded range,
from 10^7 up to 10^8 inclusive. This is the top finite step. -/
theorem rs1962_theta_sqrt_lower_range_high (x : ℝ) (hx : 10 ^ 7 ≤ x)
    (hu : x ≤ 10 ^ 8) :
    x - 2 * sqrt x < θ x := by
  exact lower_all_x9v4m x (by norm_num at hx ⊢; linarith) (by norm_num at hu ⊢; linarith)

/-- The whole-interval estimate assembled from the four range leaves. -/
theorem rs1962_theta_sqrt_lower_split (x : ℝ) (hx : 1423 ≤ x) (hu : x ≤ 10 ^ 8) :
    x - 2 * sqrt x < θ x := by
  by_cases h1 : x ≤ 10 ^ 4
  · exact rs1962_theta_sqrt_lower_range_low x hx h1
  by_cases h2 : x ≤ 10 ^ 6
  · exact rs1962_theta_sqrt_lower_range_mid_low x (le_of_not_ge h1) h2
  by_cases h3 : x ≤ 10 ^ 7
  · exact rs1962_theta_sqrt_lower_range_mid_high x (le_of_not_ge h2) h3
  · exact rs1962_theta_sqrt_lower_range_high x (le_of_not_ge h3) hu

end LeanLab.RieselVaughan1983.Task600
