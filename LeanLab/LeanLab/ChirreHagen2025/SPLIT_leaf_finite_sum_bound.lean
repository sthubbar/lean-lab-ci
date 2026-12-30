import LeanLab.ChirreHagen2025.DecompJ867
import LeanLab.LiuWang2002.Supply368

/-!
Split of a finite prime sum into five fixed ranges.
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.DecompJ867

open Real MeasureTheory
open LeanLab.Ported.Prove2Me.Task664.PrimC3Cert LeanLab.Ported.Prove2Me.Task664.ThetaSieve LeanLab.Ported.Prove2Me.Task664.PrimorialCert

private theorem term_le_upper_k7q2 (p : ℕ) (q s U : ℝ)
    (hp2 : 2 ≤ p) (hq0 : 0 ≤ q) (hlog : (p : ℝ) ≤ Real.exp q)
    (hs0 : 0 < s) (hsq : s ^ 2 ≤ (p : ℝ))
    (hU : q / (s * ((p : ℝ) - 1)) ≤ U) :
    Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤ U := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp2)
  have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hlog_le : Real.log (p : ℝ) ≤ q := (Real.log_le_iff_le_exp hp0).mpr hlog
  have hsqrt : s ≤ Real.sqrt (p : ℝ) := (Real.le_sqrt hs0.le (by linarith)).mpr hsq
  have hpm1 : 0 < (p : ℝ) - 1 := by linarith
  have hden_le : s * ((p : ℝ) - 1) ≤ Real.sqrt (p : ℝ) * ((p : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hsqrt hpm1.le
  have hden_pos : 0 < Real.sqrt (p : ℝ) * ((p : ℝ) - 1) :=
    mul_pos (Real.sqrt_pos.mpr hp0) hpm1
  calc Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
      ≤ q / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) := div_le_div_of_nonneg_right hlog_le hden_pos.le
    _ ≤ q / (s * ((p : ℝ) - 1)) := div_le_div_of_nonneg_left hq0 (mul_pos hs0 hpm1) hden_le
    _ ≤ U := hU


private theorem accSeg_partial_lower_k7q2 {L W : ℕ} (hL : L % 2 = 1) (h3 : 3 ≤ L)
    (hB : L + 2 * W ≤ 60001 * 60001) :
    ∀ (k off lo hi rem : ℕ), off + rem = W → 64 * k ≤ rem →
      (((lo : ℕ) : ℝ) ≤ (Q : ℝ) * th ((L + 2 * off) - 1)) →
      (((accSeg lo hi (L + 2 * off) (survivors L W >>> off) rem k).1 : ℕ) : ℝ)
        ≤ (Q : ℝ) * th (L + 2 * (off + 64 * k) - 1) := by
  intro k
  induction k with
  | zero =>
    intro off lo hi rem hsum hk hI
    simp only [accSeg, Nat.mul_zero, Nat.add_zero]
    exact hI
  | succ k ih =>
    intro off lo hi rem hsum hk hI
    have hrempos : 0 < rem := by omega
    rw [accSeg]
    split_ifs with hrem0
    · omega
    · dsimp only
      set w := min 64 rem with hw
      have hw64 : w = 64 := by rw [hw]; omega
      set a := L + 2 * off with ha_def
      have hw1 : off + w ≤ W := by omega
      have hP := chunk_prod hL h3 hB (w := w) hw1
      have hP' : prodSmall w a ((survivors L W >>> off) % 2 ^ w) =
          ∏ i ∈ Finset.range w, if (a + 2 * i).Prime then a + 2 * i else 1 := by
        simpa [a] using hP
      rw [hP']
      have hPpos : 1 ≤ (∏ i ∈ Finset.range w, if (a + 2 * i).Prime then a + 2 * i else 1) := by
        apply Finset.one_le_prod''; intro i; split_ifs <;> omega
      have hlo := LLo_le hPpos
      have hblk := th_block (a := a) (by omega) (by omega) w
      have hInv : (((lo + LLo (∏ i ∈ Finset.range w, if (a + 2 * i).Prime then a + 2 * i else 1) : ℕ) : ℝ)
          ≤ (Q : ℝ) * th ((L + 2 * (off + w)) - 1)) := by
        have hlog := log_chunk a w (by omega)
        rw [hlog] at hlo
        rw [show L + 2 * (off + w) - 1 = a + 2 * w - 1 by omega, hblk]
        push_cast
        nlinarith [hI, hlo]
      have hstep := ih (off + w) (lo + LLo (∏ i ∈ Finset.range w, if (a + 2 * i).Prime then a + 2 * i else 1))
        (hi + LHi (∏ i ∈ Finset.range w, if (a + 2 * i).Prime then a + 2 * i else 1)) (rem - w)
        (by omega) (by omega) hInv
      have heq := hstep
      rw [show L + 2 * (off + w) = a + 2 * w by omega, Nat.shiftRight_add] at heq
      rw [show off + w + 64 * k = off + 64 * (k + 1) by omega] at heq
      rw [hw64] at heq ⊢
      exact heq

private theorem accSeg_same_k7q2 (lo hi L x : ℕ) :
    ∀ (k r : ℕ), accSeg lo hi L x (64 * k) (k + r) = accSeg lo hi L x (64 * k) k := by
  intro k
  induction k generalizing lo hi L x with
  | zero =>
    intro r
    cases r with
    | zero => rfl
    | succ r => simp [accSeg]
  | succ k ih =>
    intro r
    have hpos : 64 * (k + 1) ≠ 0 := by omega
    have hL1 : accSeg lo hi L x (64 * (k + 1)) (k + r + 1) =
        accSeg (lo + LLo (prodSmall 64 L (x % 2 ^ 64)))
          (hi + LHi (prodSmall 64 L (x % 2 ^ 64))) (L + 2 * 64) (x >>> 64) (64 * k) (k + r) := by
      rw [accSeg]
      simp only [if_neg hpos, show min 64 (64 * (k + 1)) = 64 by omega,
        show 64 * (k + 1) - 64 = 64 * k by omega]
    have hR1 : accSeg lo hi L x (64 * (k + 1)) (k + 1) =
        accSeg (lo + LLo (prodSmall 64 L (x % 2 ^ 64)))
          (hi + LHi (prodSmall 64 L (x % 2 ^ 64))) (L + 2 * 64) (x >>> 64) (64 * k) k := by
      rw [accSeg]
      simp only [if_neg hpos, show min 64 (64 * (k + 1)) = 64 by omega,
        show 64 * (k + 1) - 64 = 64 * k by omega]
    rw [show k + 1 + r = k + r + 1 by omega]
    rw [hL1, hR1]
    exact ih (lo + LLo (prodSmall 64 L (x % 2 ^ 64)))
      (hi + LHi (prodSmall 64 L (x % 2 ^ 64))) (L + 2 * 64) (x >>> 64) r

private theorem loInv_three_k7q2 :
    (((LLo 2 : ℕ) : ℝ) ≤ (Q : ℝ) * th (3 - 1)) := by
  have h2 : th 2 = Real.log 2 := by
    have e1 := th_succ 1
    have e0 := th_succ 0
    have hz : th 0 = 0 := by unfold th; simp
    rw [e0, hz] at e1
    rw [show (2 : ℕ) = 1 + 1 from rfl, e1]
    simp [Nat.prime_two]; norm_num
  rw [show 3 - 1 = 2 from rfl, h2]
  simpa using LLo_le (n := 2) (by norm_num)

private theorem bseg_lo_sound_k7q2 (s : Seg) (hW : Seg.W s = 65536)
    (h : (Seg.bok s) = true) (hI : ((Seg.lo s : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L s) - 1)) :
    ((Seg.lo' s : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L s + 2 * Seg.W s) - 1) := by
  unfold Seg.bok baseSeg at h
  split_ifs at h with hr
  · simp only [segRange, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
    obtain ⟨⟨hL, h3⟩, hB⟩ := hr
    have h' : accSeg (Seg.lo s) (Seg.hi s) (Seg.L s) (survivors (Seg.L s) (Seg.W s)) (Seg.W s)
        ((Seg.W s) / 64 + 1) = ((Seg.lo' s), (Seg.hi' s)) := by simpa using h
    have hsame : accSeg (Seg.lo s) (Seg.hi s) (Seg.L s) (survivors (Seg.L s) (Seg.W s)) (Seg.W s)
        ((Seg.W s) / 64 + 1) =
        accSeg (Seg.lo s) (Seg.hi s) (Seg.L s) (survivors (Seg.L s) (Seg.W s)) (Seg.W s)
        (Seg.W s / 64) := by
      rw [hW]
      exact accSeg_same_k7q2 (Seg.lo s) (Seg.hi s) (Seg.L s) (survivors (Seg.L s) 65536) 1024 1
    rw [hsame] at h'
    have hres := accSeg_partial_lower_k7q2 (L := Seg.L s) (W := Seg.W s) hL h3 hB
      (Seg.W s / 64) 0 (Seg.lo s) (Seg.hi s) (Seg.W s) (by omega) (by omega) (by simpa using hI)
    simp only [Nat.mul_zero, Nat.add_zero, Nat.shiftRight_zero] at hres
    have hval : (accSeg (Seg.lo s) (Seg.hi s) (Seg.L s) (survivors (Seg.L s) (Seg.W s)) (Seg.W s)
        (Seg.W s / 64)).1 = Seg.lo' s := by
      have := congrArg Prod.fst h'
      simpa using this
    rw [hval] at hres
    have harg : Seg.L s + 2 * (64 * (Seg.W s / 64)) - 1 = Seg.L s + 2 * Seg.W s - 1 := by
      rw [hW]
    simpa [harg] using hres
  · simp at h

private theorem chain_two_sided_task_k7q2 :
    ∀ (s : Seg) (l : List Seg),
      chainOK (s :: l) = true →
      (∀ x ∈ s :: l, Seg.bok x = true) →
      (∀ x ∈ s :: l, Seg.W x = 65536) →
      ((((Seg.lo s : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L s) - 1) ∧
        (Q : ℝ) * th ((Seg.L s) - 1) ≤ ((Seg.hi s : ℕ) : ℝ))) →
      ∀ x ∈ s :: l,
        ((((Seg.lo x : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L x) - 1) ∧
          (Q : ℝ) * th ((Seg.L x) - 1) ≤ ((Seg.hi x : ℕ) : ℝ)) ∧
         (((Seg.lo' x : ℕ) : ℝ) ≤ (Q : ℝ) * th (Seg.L x + 2 * Seg.W x - 1) ∧
          (Q : ℝ) * th (Seg.L x + 2 * Seg.W x - 1) ≤ ((Seg.hi' x : ℕ) : ℝ))) := by
  intro s l
  induction l generalizing s with
  | nil =>
    intro hc hbok hW hI x hx
    rw [List.mem_singleton] at hx
    subst x
    exact ⟨hI, ⟨bseg_lo_sound_k7q2 s (hW s List.mem_cons_self)
      (hbok s List.mem_cons_self) hI.1,
      bseg_hi_sound s (hbok s List.mem_cons_self) hI.2⟩⟩
  | cons t r ih =>
    intro hc hbok hW hI x hx
    have hs_lo := bseg_lo_sound_k7q2 s (hW s List.mem_cons_self)
      (hbok s List.mem_cons_self) hI.1
    have hs_hi := bseg_hi_sound s (hbok s List.mem_cons_self) hI.2
    have hc' := hc
    simp only [chainOK, Bool.and_eq_true, beq_iff_eq] at hc'
    rcases hc' with ⟨⟨⟨hL, hlo⟩, hhi⟩, hrest⟩
    have hIt : ((((Seg.lo t : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L t) - 1) ∧
        (Q : ℝ) * th ((Seg.L t) - 1) ≤ ((Seg.hi t : ℕ) : ℝ))) := by
      rw [← hL, ← hlo, ← hhi]
      exact ⟨hs_lo, hs_hi⟩
    rcases List.mem_cons.mp hx with rfl | hxr
    · exact ⟨hI, ⟨hs_lo, hs_hi⟩⟩
    · exact ih t hrest (fun y hy => hbok y (List.mem_cons_of_mem s hy))
        (fun y hy => hW y (List.mem_cons_of_mem s hy)) hIt x hxr

private theorem log_ratio_le_k7q2 : Real.log (68 / 25) ≤ (1000632 : ℝ) / 1000000 := by
  have hq0 : (0 : ℝ) ≤ (1000632 : ℝ) / 1000000 := by norm_num
  have hexp : (68 / 25 : ℝ) ≤ Real.exp ((1000632 : ℝ) / 1000000) := by
    have hpart : (68 / 25 : ℝ) ≤
        ∑ i ∈ Finset.range 20, (((1000632 : ℝ) / 1000000) ^ i) / ((i.factorial : ℕ) : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hpart.trans (Real.sum_le_exp_of_nonneg hq0 20)
  have hpos : (0 : ℝ) < 68 / 25 := by norm_num
  exact (Real.log_le_iff_le_exp hpos).mpr hexp

private theorem theta_primorial_bound_k7q2 (n : ℕ) (hn : 1000000 < n) (hn' : n ≤ 100000000) :
    Chebyshev.theta (n : ℝ) ≤ ((1000632 : ℝ) / 1000000) * (n : ℝ) := by
  have hcert := LeanLab.LiuWang2002.Task368.primorial_block_c n hn hn'
  have h25pos : (0 : ℝ) < (25 : ℝ) ^ n := by positivity
  have hcast : (primorial n : ℝ) * (25 : ℝ) ^ n < (68 : ℝ) ^ n := by exact_mod_cast hcert
  have hPpos : (0 : ℝ) < (primorial n : ℝ) := by exact_mod_cast primorial_pos n
  have hdiv : (primorial n : ℝ) < (68 : ℝ) ^ n / (25 : ℝ) ^ n := by
    rw [lt_div_iff₀ h25pos]
    exact hcast
  have hpow : (68 : ℝ) ^ n / (25 : ℝ) ^ n = (68 / 25 : ℝ) ^ n := by
    rw [div_pow]
  have hlog : Real.log (primorial n : ℝ) < Real.log ((68 / 25 : ℝ) ^ n) := by
    apply Real.log_lt_log hPpos
    rw [← hpow]
    exact hdiv
  rw [Real.log_pow] at hlog
  have htheta_eq : Chebyshev.theta (n : ℝ) = Real.log (primorial n : ℝ) := by
    rw [Chebyshev.theta_eq_log_primorial]
    simp
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans (by norm_num : 0 < 1000000) hn)
  have hl : Real.log (68 / 25) ≤ (1000632 : ℝ) / 1000000 := log_ratio_le_k7q2
  have hmul : (n : ℝ) * Real.log (68 / 25) ≤ (n : ℝ) * ((1000632 : ℝ) / 1000000) :=
    mul_le_mul_of_nonneg_left hl hnpos.le
  calc Chebyshev.theta (n : ℝ) = Real.log (primorial n : ℝ) := htheta_eq
    _ ≤ (n : ℝ) * Real.log (68 / 25) := le_of_lt hlog
    _ ≤ (n : ℝ) * ((1000632 : ℝ) / 1000000) := hmul
    _ = ((1000632 : ℝ) / 1000000) * (n : ℝ) := by ring

private theorem chain_ok_all_k7q2 :
    chainOK (PrimData0.s0 :: (PrimData0.segs.tail ++ PrimData1.segs ++ PrimData2.segs ++ PrimData3.segs ++ PrimData4.segs ++ PrimData5.segs ++ PrimData6.segs ++ PrimData7.segs ++ PrimData8.segs)) = true := by
  decide +kernel

private theorem w_all_k7q2 :
    ∀ x ∈ PrimData0.s0 :: (PrimData0.segs.tail ++ PrimData1.segs ++ PrimData2.segs ++ PrimData3.segs ++ PrimData4.segs ++ PrimData5.segs ++ PrimData6.segs ++ PrimData7.segs ++ PrimData8.segs), Seg.W x = 65536 := by
  decide +kernel

private theorem bok_all_k7q2 :
    ∀ x ∈ (PrimData0.segs ++ PrimData1.segs ++ PrimData2.segs ++ PrimData3.segs ++ PrimData4.segs ++ PrimData5.segs ++ PrimData6.segs ++ PrimData7.segs ++ PrimData8.segs), Seg.bok x = true := by
  simp only [List.forall_mem_append]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨(block_0).1, (block_1).1⟩,
    (block_2).1⟩, (block_3).1⟩, (block_4).1⟩,
    (block_5).1⟩, (block_6).1⟩, (block_7).1⟩,
    (block_8).1⟩

private theorem all_bounds_k7q2 :
    ∀ x ∈ PrimData0.s0 :: (PrimData0.segs.tail ++ PrimData1.segs ++ PrimData2.segs ++ PrimData3.segs ++ PrimData4.segs ++ PrimData5.segs ++ PrimData6.segs ++ PrimData7.segs ++ PrimData8.segs),
      ((((Seg.lo x : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L x) - 1) ∧
        (Q : ℝ) * th ((Seg.L x) - 1) ≤ ((Seg.hi x : ℕ) : ℝ)) ∧
       (((Seg.lo' x : ℕ) : ℝ) ≤ (Q : ℝ) * th (Seg.L x + 2 * Seg.W x - 1) ∧
        (Q : ℝ) * th (Seg.L x + 2 * Seg.W x - 1) ≤ ((Seg.hi' x : ℕ) : ℝ))) := by
  have hI0 : ((((Seg.lo PrimData0.s0 : ℕ) : ℝ) ≤ (Q : ℝ) * th ((Seg.L PrimData0.s0) - 1) ∧
      (Q : ℝ) * th ((Seg.L PrimData0.s0) - 1) ≤ ((Seg.hi PrimData0.s0 : ℕ) : ℝ))) := by
    constructor
    · have hlo2 : (LLo 2 : ℕ) = 12786308645202655427 := by decide +kernel
      have h1 := loInv_three_k7q2
      rw [hlo2] at h1
      simpa [PrimData0.s0, Seg.lo, Seg.L] using h1
    · have hhi2 : (LHi 2 : ℕ) = 12786308645202655670 := by decide +kernel
      have h2 := HiInv_three
      rw [hhi2] at h2
      simpa [PrimData0.s0, Seg.hi, Seg.L] using h2
  have hbok : ∀ x ∈ PrimData0.s0 :: (PrimData0.segs.tail ++ PrimData1.segs ++ PrimData2.segs ++ PrimData3.segs ++ PrimData4.segs ++ PrimData5.segs ++ PrimData6.segs ++ PrimData7.segs ++ PrimData8.segs), Seg.bok x = true := by
    intro x hx
    apply bok_all_k7q2 x
    simpa [PrimData0.segs] using hx
  exact chain_two_sided_task_k7q2 PrimData0.s0 (PrimData0.segs.tail ++ PrimData1.segs ++ PrimData2.segs ++ PrimData3.segs ++ PrimData4.segs ++ PrimData5.segs ++ PrimData6.segs ++ PrimData7.segs ++ PrimData8.segs) chain_ok_all_k7q2 hbok w_all_k7q2 hI0

private theorem partial_lower_block1_supply_k7q2 :
    (18417507785453107145258439 : ℝ) ≤ (Q : ℝ) * th 999938 := by
  have hmem : PrimData1.s0 ∈ PrimData0.s0 :: (PrimData0.segs.tail ++ PrimData1.segs ++ PrimData2.segs ++ PrimData3.segs ++ PrimData4.segs ++ PrimData5.segs ++ PrimData6.segs ++ PrimData7.segs ++ PrimData8.segs) := by
    simp [PrimData1.segs]
  have hx := all_bounds_k7q2 PrimData1.s0 hmem
  have hinit : (((16906844048882945717223248 : ℕ) : ℝ) ≤ (Q : ℝ) * th ((917507 : ℕ) - 1)) := by
    simpa [PrimData1.s0, Seg.lo, Seg.L] using hx.1.1
  have hL : 917507 % 2 = 1 := by decide
  have h3 : 3 ≤ 917507 := by decide
  have hB : 917507 + 2 * 65536 ≤ 60001 * 60001 := by decide
  have h := accSeg_partial_lower_k7q2 (L := 917507) (W := 65536) hL h3 hB
    644 0 16906844048882945717223248 16906844048882946037829117 65536 (by decide) (by decide) (by simpa using hinit)
  have heq : (accSeg 16906844048882945717223248 16906844048882946037829117 917507
        (survivors 917507 65536) 65536 644).1 = 18417507785453107145258439 := by
    decide +kernel
  simp only [Nat.mul_zero, Nat.add_zero, Nat.shiftRight_zero] at h
  rw [heq] at h
  have hgoal : 917507 + 2 * (0 + 64 * 644) - 1 = 999938 := by decide
  rw [hgoal] at h
  exact h

private theorem theta_lower_block8_supply_k7q2 :
    (152264165381893857302247230 : ℝ) / (Q : ℝ) ≤ Chebyshev.theta (((10000000 - 1 : ℕ) : ℝ)) := by
  have hmem : PrimData8.s6 ∈ PrimData0.s0 :: (PrimData0.segs.tail ++ PrimData1.segs ++ PrimData2.segs ++ PrimData3.segs ++ PrimData4.segs ++ PrimData5.segs ++ PrimData6.segs ++ PrimData7.segs ++ PrimData8.segs) := by
    simp [PrimData8.segs]
  have hx := all_bounds_k7q2 PrimData8.s6 hmem
  have hlow := hx.2.1
  have hvalN : (Seg.lo' PrimData8.s6 : ℕ) = 152264165381893857302247230 := by
    decide +kernel
  have hval : ((Seg.lo' PrimData8.s6 : ℕ) : ℝ) = (152264165381893857302247230 : ℝ) := by
    exact_mod_cast hvalN
  rw [hval] at hlow
  have harg : (Seg.L PrimData8.s6 + 2 * Seg.W PrimData8.s6 - 1) = 8257538 := by
    decide +kernel
  rw [harg] at hlow
  have hQpos : (0 : ℝ) < Q := Q_pos
  have hdiv : (152264165381893857302247230 : ℝ) / (Q : ℝ) ≤ th (8257538 : ℕ) := by
    rw [div_le_iff₀ hQpos]
    simpa [mul_comm] using hlow
  have hmono : Chebyshev.theta (8257538 : ℝ) ≤ Chebyshev.theta (9999999 : ℝ) := by
    apply Chebyshev.theta_mono
    norm_num
  have hth : th (8257538 : ℕ) = Chebyshev.theta (8257538 : ℝ) := rfl
  rw [hth] at hdiv
  have htarget : (((10000000 - 1 : ℕ) : ℝ)) = (9999999 : ℝ) := by norm_num
  rw [htarget]
  exact hdiv.trans hmono


private theorem theta_sum_indicator_k7q2 (t : ℝ) :
    Chebyshev.theta t =
      ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if Nat.Prime k then Real.log (k : ℝ) else 0) := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]

private theorem hasDerivAt_weight_k7q2 (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => (Real.sqrt x * (x - 1))⁻¹)
      (-(3 * t - 1) / (2 * Real.sqrt t ^ 3 * (t - 1) ^ 2)) t := by
  have ht0 : t ≠ 0 := by linarith
  have h1 : t - 1 ≠ 0 := by linarith
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
  have hsp : Real.sqrt t ≠ 0 := ne_of_gt hsqrt
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt (by linarith)
  have hm : HasDerivAt (fun x : ℝ => Real.sqrt x * (x - 1))
      ((1 / (2 * Real.sqrt t)) * (t - 1) + Real.sqrt t * 1) t :=
    (Real.hasDerivAt_sqrt ht0).mul (by simpa using (hasDerivAt_id t).sub_const 1)
  have hden_ne : Real.sqrt t * (t - 1) ≠ 0 := by positivity
  have hinv := hm.inv hden_ne
  have heq : -(1 / (2 * Real.sqrt t) * (t - 1) + Real.sqrt t * 1) /
        (Real.sqrt t * (t - 1)) ^ 2
      = -(3 * t - 1) / (2 * Real.sqrt t ^ 3 * (t - 1) ^ 2) := by
    field_simp
    rw [hsq]
    ring
  rw [heq] at hinv
  exact hinv

private theorem abel_bound_k7q2 (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (C L : ℝ)
    (hC : 0 ≤ C) (hL : L ≤ Chebyshev.theta (a : ℝ))
    (htheta : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), Chebyshev.theta t ≤ C * t) :
    (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)))
      ≤ C * (∫ t in (a : ℝ)..(b : ℝ), 1 / (Real.sqrt t * (t - 1)))
        + (C * (a : ℝ) - L) * (1 / (Real.sqrt (a : ℝ) * ((a : ℝ) - 1))) := by
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  set h : ℝ → ℝ := fun t => 1 / (Real.sqrt t * (t - 1)) with h_def
  set c : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) else 0 with c_def
  have hderiv : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      HasDerivAt h (-(3 * t - 1) / (2 * Real.sqrt t ^ 3 * (t - 1) ^ 2)) t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have hh := hasDerivAt_weight_k7q2 t ht1
    simpa [h_def, one_div] using hh
  have hderiv_eq : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      deriv h t = -(3 * t - 1) / (2 * Real.sqrt t ^ 3 * (t - 1) ^ 2) :=
    fun t ht => (hderiv t ht).deriv
  have hcont_expr : ContinuousOn
      (fun t : ℝ => -(3 * t - 1) / (2 * Real.sqrt t ^ 3 * (t - 1) ^ 2))
      (Set.Icc (a : ℝ) (b : ℝ)) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
      positivity
  have hcont_d : ContinuousOn (deriv h) (Set.Icc (a : ℝ) (b : ℝ)) := by
    apply ContinuousOn.congr hcont_expr
    intro t ht
    exact hderiv_eq t ht
  have hderiv_le : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), deriv h t ≤ 0 := by
    intro t ht
    rw [hderiv_eq t ht]
    have ht1 : 1 < t := by linarith [ht.1]
    have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
    have hpos : 0 < 2 * Real.sqrt t ^ 3 * (t - 1) ^ 2 := by positivity
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le
  have hcont_h : ContinuousOn h (Set.Icc (a : ℝ) (b : ℝ)) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
      positivity
  -- integrabilities
  have h_deriv_int : IntervalIntegrable (deriv h) volume (a : ℝ) (b : ℝ) :=
    hcont_d.intervalIntegrable_of_Icc habR
  have h_theta_int : IntervalIntegrable Chebyshev.theta volume (a : ℝ) (b : ℝ) :=
    Chebyshev.theta_mono.intervalIntegrable
  have h_prod_int : IntervalIntegrable (fun t => deriv h t * Chebyshev.theta t) volume (a : ℝ) (b : ℝ) :=
    h_theta_int.continuousOn_mul ((Set.uIcc_of_le habR).symm ▸ hcont_d)
  have h_prodC_int : IntervalIntegrable (fun t => deriv h t * (C * t)) volume (a : ℝ) (b : ℝ) := by
    have hc : ContinuousOn (fun t : ℝ => deriv h t * (C * t)) (Set.uIcc (a : ℝ) (b : ℝ)) := by
      rw [Set.uIcc_of_le habR]
      exact hcont_d.mul (by fun_prop)
    exact hc.intervalIntegrable
  -- Abel summation
  have hdiff : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ), DifferentiableAt ℝ h t :=
    fun t ht => (hderiv t ht).differentiableAt
  have hint : IntegrableOn (deriv h) (Set.Icc (a : ℝ) (b : ℝ)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le habR]
    exact h_deriv_int
  have habel := sum_mul_eq_sub_sub_integral_mul' (c := c) (f := h) hab hdiff hint
  have hsum_eq : (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
        Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)))
      = ∑ k ∈ Finset.Ioc a b, h k * c k := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [h_def, c_def]
    split_ifs with hp
    · field_simp
    · simp
  -- rewrite Abel in theta terms
  have htheta_int_eq :
      (∫ t in Set.Ioc (a : ℝ) (b : ℝ), deriv h t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k)
        = ∫ t in (a : ℝ)..(b : ℝ), deriv h t * Chebyshev.theta t := by
    rw [intervalIntegral.integral_of_le habR]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    have ht0 : 0 ≤ t := by
      have := ht.1
      have ha0 : (0 : ℝ) ≤ a := by exact_mod_cast (Nat.zero_le a)
      linarith
    dsimp only
    have hcongr : (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = Chebyshev.theta t := by
      rw [theta_sum_indicator_k7q2 t]
    rw [hcongr]
  have htheta_b : (∑ k ∈ Finset.Icc 0 b, c k) = Chebyshev.theta (b : ℝ) := by
    have := theta_sum_indicator_k7q2 (b : ℝ)
    simpa [Nat.floor_natCast] using this.symm
  have htheta_a : (∑ k ∈ Finset.Icc 0 a, c k) = Chebyshev.theta (a : ℝ) := by
    have := theta_sum_indicator_k7q2 (a : ℝ)
    simpa [Nat.floor_natCast] using this.symm
  have habel' : (∑ k ∈ Finset.Ioc a b, h k * c k)
      = h b * Chebyshev.theta (b : ℝ) - h a * Chebyshev.theta (a : ℝ)
        - ∫ t in (a : ℝ)..(b : ℝ), deriv h t * Chebyshev.theta t := by
    rw [habel, htheta_b, htheta_a, htheta_int_eq]
  -- integral lower bound for deriv h * theta
  have hint_ineq :
      (∫ t in (a : ℝ)..(b : ℝ), deriv h t * (C * t))
        ≤ ∫ t in (a : ℝ)..(b : ℝ), deriv h t * Chebyshev.theta t := by
    apply intervalIntegral.integral_mono_on habR h_prodC_int h_prod_int
    intro t ht
    have hd : deriv h t ≤ 0 := hderiv_le t ht
    have hth : Chebyshev.theta t ≤ C * t := htheta t ht
    exact mul_le_mul_of_nonpos_left hth hd
  -- integration by parts identity for t * h
  have hphi_has : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      HasDerivAt (fun x : ℝ => x * h x) (h t + (t : ℝ) * deriv h t) t := by
    intro t ht
    have hmul := (hasDerivAt_id t).mul (hderiv t ht)
    have hmul' : HasDerivAt (id * h) (h t + (t : ℝ) * deriv h t) t := by
      apply hmul.congr_deriv
      rw [hderiv_eq t ht]
      simp only [id_eq]
      ring
    have hfun : (id * h : ℝ → ℝ) = (fun x : ℝ => x * h x) := by
      funext x; simp
    rwa [hfun] at hmul'
  have hphi_deriv_eq : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      deriv (fun x : ℝ => x * h x) t = h t + (t : ℝ) * deriv h t :=
    fun t ht => (hphi_has t ht).deriv
  have hcont_phi : ContinuousOn (fun t : ℝ => h t + (t : ℝ) * deriv h t)
      (Set.Icc (a : ℝ) (b : ℝ)) := by
    apply ContinuousOn.add hcont_h
    exact (continuousOn_id).mul hcont_d
  have hphi_int : IntervalIntegrable (deriv (fun x : ℝ => x * h x)) volume (a : ℝ) (b : ℝ) := by
    have hc : ContinuousOn (deriv (fun x : ℝ => x * h x)) (Set.uIcc (a : ℝ) (b : ℝ)) := by
      rw [Set.uIcc_of_le habR]
      exact hcont_phi.congr (fun t ht => (hphi_deriv_eq t ht))
    exact hc.intervalIntegrable
  have hparts : (∫ t in (a : ℝ)..(b : ℝ), (h t + (t : ℝ) * deriv h t))
      = (b : ℝ) * h b - (a : ℝ) * h a := by
    rw [← intervalIntegral.integral_deriv_eq_sub
      (f := fun x : ℝ => x * h x)
      (fun t ht => (hphi_has t ((Set.uIcc_of_le habR).symm ▸ ht)).differentiableAt)
      hphi_int]
    apply intervalIntegral.integral_congr
    intro t ht
    exact (hphi_deriv_eq t ((Set.uIcc_of_le habR).symm ▸ ht)).symm
  have h_int_h : IntervalIntegrable h volume (a : ℝ) (b : ℝ) :=
    hcont_h.intervalIntegrable_of_Icc habR
  have h_int_th : IntervalIntegrable (fun t : ℝ => (t : ℝ) * deriv h t) volume (a : ℝ) (b : ℝ) := by
    have hc : ContinuousOn (fun t : ℝ => (t : ℝ) * deriv h t) (Set.uIcc (a : ℝ) (b : ℝ)) := by
      rw [Set.uIcc_of_le habR]
      exact continuousOn_id.mul hcont_d
    exact hc.intervalIntegrable
  have hparts2 : (∫ t in (a : ℝ)..(b : ℝ), (t : ℝ) * deriv h t)
      = (b : ℝ) * h b - (a : ℝ) * h a - ∫ t in (a : ℝ)..(b : ℝ), h t := by
    rw [← hparts, intervalIntegral.integral_add h_int_h h_int_th]
    ring
  -- compute integral of deriv h * (C*t)
  have hint_C : (∫ t in (a : ℝ)..(b : ℝ), deriv h t * (C * t))
      = C * ((b : ℝ) * h b - (a : ℝ) * h a - ∫ t in (a : ℝ)..(b : ℝ), h t) := by
    have h1 : (fun t : ℝ => deriv h t * (C * t)) = fun t => C * ((t : ℝ) * deriv h t) := by
      ext t; ring
    rw [h1, intervalIntegral.integral_const_mul, hparts2]
  -- boundary terms
  have hb_nonneg : 0 ≤ h b := by
    simp only [h_def]
    have hb0 : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < b))
    have hb1 : (0 : ℝ) < (b : ℝ) - 1 := by
      have h1b : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (show 1 ≤ b by omega)
      linarith
    positivity
  have ha_nonneg : 0 ≤ h a := by
    simp only [h_def]
    have ha0 : (0 : ℝ) < Real.sqrt a := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < a))
    have ha1 : (0 : ℝ) < (a : ℝ) - 1 := by
      have h1a : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
      linarith
    positivity
  have htheta_b_le : Chebyshev.theta (b : ℝ) ≤ C * b := by
    apply htheta
    exact ⟨by exact_mod_cast hab, le_rfl⟩
  have hb_term : h b * Chebyshev.theta (b : ℝ) ≤ C * ((b : ℝ) * h b) := by
    calc h b * Chebyshev.theta (b : ℝ) ≤ h b * (C * b) :=
          mul_le_mul_of_nonneg_left htheta_b_le hb_nonneg
      _ = C * ((b : ℝ) * h b) := by ring
  have ha_term : - h a * Chebyshev.theta (a : ℝ) ≤ - h a * L := by
    have hm := mul_le_mul_of_nonneg_left hL ha_nonneg
    linarith [hm]
  have htheta_a_le : Chebyshev.theta (a : ℝ) ≤ C * a := htheta (a : ℝ) ⟨le_rfl, habR⟩
  -- assemble
  have hstep : (∫ t in (a : ℝ)..(b : ℝ), deriv h t * (C * t))
      ≤ ∫ t in (a : ℝ)..(b : ℝ), deriv h t * Chebyshev.theta t := hint_ineq
  have hmain : h b * Chebyshev.theta (b : ℝ) - h a * Chebyshev.theta (a : ℝ)
      - ∫ t in (a : ℝ)..(b : ℝ), deriv h t * Chebyshev.theta t
      ≤ C * (∫ t in (a : ℝ)..(b : ℝ), h t) + (C * (a : ℝ) - L) * h a := by
    have h1 := hb_term
    have h2 := ha_term
    have h3 : -(∫ t in (a : ℝ)..(b : ℝ), deriv h t * Chebyshev.theta t)
        ≤ -(∫ t in (a : ℝ)..(b : ℝ), deriv h t * (C * t)) := by linarith
    have h4 : -(∫ t in (a : ℝ)..(b : ℝ), deriv h t * (C * t))
        = -(C * ((b : ℝ) * h b - (a : ℝ) * h a - ∫ t in (a : ℝ)..(b : ℝ), h t)) := by
      rw [hint_C]
    linarith
  rw [hsum_eq, habel']
  have hHeq : (∫ t in (a : ℝ)..(b : ℝ), h t)
      = ∫ t in (a : ℝ)..(b : ℝ), 1 / (Real.sqrt t * (t - 1)) := by rfl
  calc (h b * Chebyshev.theta (b : ℝ) - h a * Chebyshev.theta (a : ℝ)
        - ∫ t in (a : ℝ)..(b : ℝ), deriv h t * Chebyshev.theta t)
      ≤ C * (∫ t in (a : ℝ)..(b : ℝ), h t) + (C * (a : ℝ) - L) * h a := hmain
    _ = C * (∫ t in (a : ℝ)..(b : ℝ), 1 / (Real.sqrt t * (t - 1)))
        + (C * (a : ℝ) - L) * (1 / (Real.sqrt (a : ℝ) * ((a : ℝ) - 1))) := by
        rw [hHeq]


private theorem weight_le_majorant_k7q2 (t : ℝ) (ht : 1 < t) :
    1 / (Real.sqrt t * (t - 1)) ≤ 1 / (Real.sqrt (t - 1) * (t - 1)) := by
  have h1 : 0 < t - 1 := by linarith
  have hs : Real.sqrt (t - 1) ≤ Real.sqrt t := Real.sqrt_le_sqrt (by linarith)
  have hpos1 : 0 < Real.sqrt (t - 1) := Real.sqrt_pos.mpr h1
  have hpos2 : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
  have hden : 0 < Real.sqrt (t - 1) * (t - 1) := mul_pos hpos1 h1
  have hle : Real.sqrt (t - 1) * (t - 1) ≤ Real.sqrt t * (t - 1) :=
    mul_le_mul_of_nonneg_right hs h1.le
  exact one_div_le_one_div_of_le hden hle

private theorem hasDerivAt_antideriv_k7q2 (t : ℝ) (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => -2 / Real.sqrt (x - 1))
      (1 / (Real.sqrt (t - 1) * (t - 1))) t := by
  have h1 : 0 < t - 1 := by linarith
  have hsqrt_pos : 0 < Real.sqrt (t - 1) := Real.sqrt_pos.mpr h1
  have hsq : Real.sqrt (t - 1) ^ 2 = t - 1 := Real.sq_sqrt h1.le
  have hm : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
    simpa using (hasDerivAt_id t).sub_const 1
  have hsqrt : HasDerivAt (fun x : ℝ => Real.sqrt (x - 1)) (1 / (2 * Real.sqrt (t - 1))) t := by
    have h0 := (Real.hasDerivAt_sqrt (x := t - 1) (ne_of_gt h1)).comp t hm
    simpa [Function.comp_def, mul_one] using h0
  have hinv := hsqrt.inv (ne_of_gt hsqrt_pos)
  have hfin := hinv.const_mul (-2)
  have hval : (-2 : ℝ) * (-(1 / (2 * Real.sqrt (t - 1))) / Real.sqrt (t - 1) ^ 2)
      = 1 / (Real.sqrt (t - 1) * (t - 1)) := by
    field_simp
    rw [hsq]
  rw [hval] at hfin
  simpa [div_eq_mul_inv] using hfin

private theorem integral_weight_bound_k7q2 (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in (a : ℝ)..(b : ℝ), 1 / (Real.sqrt t * (t - 1)))
      ≤ 2 / Real.sqrt ((a : ℝ) - 1) - 2 / Real.sqrt ((b : ℝ) - 1) := by
  have habR : (a : ℝ) ≤ b := by exact_mod_cast hab
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hle : ∀ t ∈ Set.Icc (a : ℝ) (b : ℝ),
      1 / (Real.sqrt t * (t - 1)) ≤ 1 / (Real.sqrt (t - 1) * (t - 1)) := by
    intro t ht
    exact weight_le_majorant_k7q2 t (by linarith [ht.1])
  have hcont1 : ContinuousOn (fun t : ℝ => 1 / (Real.sqrt t * (t - 1)))
      (Set.uIcc (a : ℝ) (b : ℝ)) := by
    rw [Set.uIcc_of_le habR]
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr (by linarith)
      positivity
  have hcont2 : ContinuousOn (fun t : ℝ => 1 / (Real.sqrt (t - 1) * (t - 1)))
      (Set.uIcc (a : ℝ) (b : ℝ)) := by
    rw [Set.uIcc_of_le habR]
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hs : 0 < Real.sqrt (t - 1) := Real.sqrt_pos.mpr (by linarith)
      positivity
  have hmono : (∫ t in (a : ℝ)..(b : ℝ), 1 / (Real.sqrt t * (t - 1)))
      ≤ ∫ t in (a : ℝ)..(b : ℝ), 1 / (Real.sqrt (t - 1) * (t - 1)) :=
    intervalIntegral.integral_mono_on habR hcont1.intervalIntegrable hcont2.intervalIntegrable
      (fun t ht => hle t ht)
  have hderiv : ∀ t ∈ Set.uIcc (a : ℝ) (b : ℝ),
      HasDerivAt (fun x : ℝ => -2 / Real.sqrt (x - 1))
        (1 / (Real.sqrt (t - 1) * (t - 1))) t := by
    intro t ht
    have ht1 : 1 < t := by
      rw [Set.uIcc_of_le habR] at ht
      linarith [ht.1]
    exact hasDerivAt_antideriv_k7q2 t ht1
  have hcont_anti : ContinuousOn (fun t : ℝ => -2 / Real.sqrt (t - 1))
      (Set.uIcc (a : ℝ) (b : ℝ)) := by
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      rw [Set.uIcc_of_le habR] at ht
      have ht1 : 1 < t := by linarith [ht.1]
      have hs : 0 < Real.sqrt (t - 1) := Real.sqrt_pos.mpr (by linarith)
      positivity
  have hderiv_val : ∀ t ∈ Set.uIcc (a : ℝ) (b : ℝ),
      deriv (fun x : ℝ => -2 / Real.sqrt (x - 1)) t
        = 1 / (Real.sqrt (t - 1) * (t - 1)) := by
    intro t ht
    exact (hderiv t ht).deriv
  have hint : IntervalIntegrable (deriv (fun x : ℝ => -2 / Real.sqrt (x - 1))) volume (a : ℝ) (b : ℝ) := by
    have hc : ContinuousOn (deriv (fun x : ℝ => -2 / Real.sqrt (x - 1)))
        (Set.uIcc (a : ℝ) (b : ℝ)) := by
      apply ContinuousOn.congr hcont2
      intro t ht
      exact hderiv_val t ht
    exact hc.intervalIntegrable
  have hftc : (∫ t in (a : ℝ)..(b : ℝ), 1 / (Real.sqrt (t - 1) * (t - 1)))
      = -2 / Real.sqrt ((b : ℝ) - 1) - (-2 / Real.sqrt ((a : ℝ) - 1)) := by
    rw [← intervalIntegral.integral_deriv_eq_sub
      (f := fun x : ℝ => -2 / Real.sqrt (x - 1))
      (fun t ht => (hderiv t ht).differentiableAt) hint]
    apply intervalIntegral.integral_congr
    intro t ht
    exact (hderiv_val t ht).symm
  calc (∫ t in (a : ℝ)..(b : ℝ), 1 / (Real.sqrt t * (t - 1)))
      ≤ ∫ t in (a : ℝ)..(b : ℝ), 1 / (Real.sqrt (t - 1) * (t - 1)) := hmono
    _ = 2 / Real.sqrt ((a : ℝ) - 1) - 2 / Real.sqrt ((b : ℝ) - 1) := by
        rw [hftc]; ring


private theorem abel_numeric_k7q2 (A B : ℕ) (hA : 3 ≤ A) (hAB : A ≤ B)
    (C L s1 u2 sa R : ℝ)
    (hC : 0 ≤ C)
    (hL : L ≤ Chebyshev.theta (((A - 1 : ℕ) : ℝ)))
    (htheta : ∀ t ∈ Set.Icc (((A - 1 : ℕ) : ℝ)) (((B - 1 : ℕ) : ℝ)),
      Chebyshev.theta t ≤ C * t)
    (hs1 : 0 < s1) (hs1q : s1 ^ 2 ≤ (((A - 1 : ℕ) : ℝ) - 1))
    (hu2 : 0 < u2) (hu2q : (((B - 1 : ℕ) : ℝ) - 1) ≤ u2 ^ 2)
    (hsa : 0 < sa) (hsaq : sa ^ 2 ≤ (((A - 1 : ℕ) : ℝ)))
    (hCL : 0 ≤ C * (((A - 1 : ℕ) : ℝ)) - L)
    (hnum : C * (2 / s1 - 2 / u2) + (C * (((A - 1 : ℕ) : ℝ)) - L) * (1 / (sa * (((A - 1 : ℕ) : ℝ) - 1))) ≤ R) :
    (∑ p ∈ (Finset.Ico A B).filter Nat.Prime,
        Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ R := by
  have ha2 : 2 ≤ A - 1 := by omega
  have hab : A - 1 ≤ B - 1 := by omega
  have hset : (Finset.Ico A B).filter Nat.Prime =
      (Finset.Ioc (A - 1) (B - 1)).filter Nat.Prime := by
    congr 1
    ext x
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [hset]
  have h1 := abel_bound_k7q2 (A - 1) (B - 1) ha2 hab C L hC hL htheta
  have hI := integral_weight_bound_k7q2 (A - 1) (B - 1) ha2 hab
  have haR : (2 : ℝ) ≤ ((A - 1 : ℕ) : ℝ) := by exact_mod_cast ha2
  have hbR : ((A - 1 : ℕ) : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by exact_mod_cast hab
  have ha_nonneg : (0 : ℝ) ≤ ((A - 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.zero_le _)
  have hCint : C * (∫ t in (((A - 1 : ℕ) : ℝ))..(((B - 1 : ℕ) : ℝ)),
        1 / (Real.sqrt t * (t - 1)))
      ≤ C * (2 / Real.sqrt (((A - 1 : ℕ) : ℝ) - 1) - 2 / Real.sqrt (((B - 1 : ℕ) : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hI hC
  have hsa_sqrt : sa ≤ Real.sqrt (((A - 1 : ℕ) : ℝ)) :=
    (Real.le_sqrt hsa.le ha_nonneg).mpr hsaq
  have hs1_sqrt : s1 ≤ Real.sqrt (((A - 1 : ℕ) : ℝ) - 1) :=
    (Real.le_sqrt hs1.le (by linarith)).mpr hs1q
  have hu2_sqrt : Real.sqrt (((B - 1 : ℕ) : ℝ) - 1) ≤ u2 :=
    (Real.sqrt_le_left hu2.le).mpr hu2q
  have hA1 : 2 / Real.sqrt (((A - 1 : ℕ) : ℝ) - 1) ≤ 2 / s1 :=
    div_le_div_of_nonneg_left (by norm_num) hs1 hs1_sqrt
  have hbpos : (0 : ℝ) < ((B - 1 : ℕ) : ℝ) - 1 := by
    have hb2 : (2 : ℝ) ≤ ((B - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ B - 1)
    linarith
  have hB1 : 2 / u2 ≤ 2 / Real.sqrt (((B - 1 : ℕ) : ℝ) - 1) :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hbpos) hu2_sqrt
  have hdiff : 2 / Real.sqrt (((A - 1 : ℕ) : ℝ) - 1) - 2 / Real.sqrt (((B - 1 : ℕ) : ℝ) - 1)
      ≤ 2 / s1 - 2 / u2 := by linarith
  have hden_le : sa * (((A - 1 : ℕ) : ℝ) - 1) ≤
      Real.sqrt (((A - 1 : ℕ) : ℝ)) * (((A - 1 : ℕ) : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hsa_sqrt (by linarith)
  have hden_pos : 0 < sa * (((A - 1 : ℕ) : ℝ) - 1) := mul_pos hsa (by linarith)
  have hha : 1 / (Real.sqrt (((A - 1 : ℕ) : ℝ)) * (((A - 1 : ℕ) : ℝ) - 1))
      ≤ 1 / (sa * (((A - 1 : ℕ) : ℝ) - 1)) :=
    one_div_le_one_div_of_le hden_pos hden_le
  have hha_mul := mul_le_mul_of_nonneg_left hha hCL
  have hterm1 : C * (2 / Real.sqrt (((A - 1 : ℕ) : ℝ) - 1) - 2 / Real.sqrt (((B - 1 : ℕ) : ℝ) - 1))
      ≤ C * (2 / s1 - 2 / u2) := mul_le_mul_of_nonneg_left hdiff hC
  have hstep : C * (∫ t in (((A - 1 : ℕ) : ℝ))..(((B - 1 : ℕ) : ℝ)),
        1 / (Real.sqrt t * (t - 1))) +
      (C * (((A - 1 : ℕ) : ℝ)) - L) *
        (1 / (Real.sqrt (((A - 1 : ℕ) : ℝ)) * (((A - 1 : ℕ) : ℝ) - 1)))
      ≤ C * (2 / s1 - 2 / u2) +
        (C * (((A - 1 : ℕ) : ℝ)) - L) *
          (1 / (sa * (((A - 1 : ℕ) : ℝ) - 1))) := by
    linarith [hCint, hterm1, hha_mul]
  exact h1.trans (hstep.trans hnum)



/-- LEAF: estimate the prime sum on the initial range from 2 inclusive to 100 exclusive. -/
theorem leaf_finite_sum_bound_range_2_100 :
    (∑ p ∈ (Finset.Ico 2 100).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1.5242 : ℝ) := by
  have hset : (Finset.Ico 2 100).filter Nat.Prime =
      ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
    decide
  rw [hset]
  have h2 : Real.log (2 : ℝ) / (Real.sqrt (2 : ℝ) * ((2 : ℝ) - 1)) ≤ (49012909 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (69314720 : ℝ) / 100000000 := by norm_num
    have hpart : (2 : ℝ) ≤ Real.exp ((69314720 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 2 ((69314720 : ℝ) / 100000000) ((141421356 : ℝ) / 100000000) ((49012909 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h3 : Real.log (3 : ℝ) / (Real.sqrt (3 : ℝ) * ((3 : ℝ) - 1)) ≤ (31714206 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (109861230 : ℝ) / 100000000 := by norm_num
    have hpart : (3 : ℝ) ≤ Real.exp ((109861230 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 3 ((109861230 : ℝ) / 100000000) ((173205080 : ℝ) / 100000000) ((31714206 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h5 : Real.log (5 : ℝ) / (Real.sqrt (5 : ℝ) * ((5 : ℝ) - 1)) ≤ (17994064 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (160943793 : ℝ) / 100000000 := by norm_num
    have hpart : (5 : ℝ) ≤ Real.exp ((160943793 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 5 ((160943793 : ℝ) / 100000000) ((223606797 : ℝ) / 100000000) ((17994064 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h7 : Real.log (7 : ℝ) / (Real.sqrt (7 : ℝ) * ((7 : ℝ) - 1)) ≤ (12258082 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (194591016 : ℝ) / 100000000 := by norm_num
    have hpart : (7 : ℝ) ≤ Real.exp ((194591016 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 7 ((194591016 : ℝ) / 100000000) ((264575131 : ℝ) / 100000000) ((12258082 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h11 : Real.log (11 : ℝ) / (Real.sqrt (11 : ℝ) * ((11 : ℝ) - 1)) ≤ (7229927 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (239789529 : ℝ) / 100000000 := by norm_num
    have hpart : (11 : ℝ) ≤ Real.exp ((239789529 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 11 ((239789529 : ℝ) / 100000000) ((331662479 : ℝ) / 100000000) ((7229927 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h13 : Real.log (13 : ℝ) / (Real.sqrt (13 : ℝ) * ((13 : ℝ) - 1)) ≤ (5928242 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (256494937 : ℝ) / 100000000 := by norm_num
    have hpart : (13 : ℝ) ≤ Real.exp ((256494937 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 13 ((256494937 : ℝ) / 100000000) ((360555127 : ℝ) / 100000000) ((5928242 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h17 : Real.log (17 : ℝ) / (Real.sqrt (17 : ℝ) * ((17 : ℝ) - 1)) ≤ (4294720 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (283321336 : ℝ) / 100000000 := by norm_num
    have hpart : (17 : ℝ) ≤ Real.exp ((283321336 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 17 ((283321336 : ℝ) / 100000000) ((412310562 : ℝ) / 100000000) ((4294720 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h19 : Real.log (19 : ℝ) / (Real.sqrt (19 : ℝ) * ((19 : ℝ) - 1)) ≤ (3752782 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (294443899 : ℝ) / 100000000 := by norm_num
    have hpart : (19 : ℝ) ≤ Real.exp ((294443899 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 19 ((294443899 : ℝ) / 100000000) ((435889894 : ℝ) / 100000000) ((3752782 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h23 : Real.log (23 : ℝ) / (Real.sqrt (23 : ℝ) * ((23 : ℝ) - 1)) ≤ (2971799 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (313549423 : ℝ) / 100000000 := by norm_num
    have hpart : (23 : ℝ) ≤ Real.exp ((313549423 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 23 ((313549423 : ℝ) / 100000000) ((479583152 : ℝ) / 100000000) ((2971799 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h29 : Real.log (29 : ℝ) / (Real.sqrt (29 : ℝ) * ((29 : ℝ) - 1)) ≤ (2233183 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (336729584 : ℝ) / 100000000 := by norm_num
    have hpart : (29 : ℝ) ≤ Real.exp ((336729584 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 29 ((336729584 : ℝ) / 100000000) ((538516480 : ℝ) / 100000000) ((2233183 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h31 : Real.log (31 : ℝ) / (Real.sqrt (31 : ℝ) * ((31 : ℝ) - 1)) ≤ (2055875 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (343398722 : ℝ) / 100000000 := by norm_num
    have hpart : (31 : ℝ) ≤ Real.exp ((343398722 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 31 ((343398722 : ℝ) / 100000000) ((556776436 : ℝ) / 100000000) ((2055875 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h37 : Real.log (37 : ℝ) / (Real.sqrt (37 : ℝ) * ((37 : ℝ) - 1)) ≤ (1648976 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (361091793 : ℝ) / 100000000 := by norm_num
    have hpart : (37 : ℝ) ≤ Real.exp ((361091793 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 37 ((361091793 : ℝ) / 100000000) ((608276253 : ℝ) / 100000000) ((1648976 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h41 : Real.log (41 : ℝ) / (Real.sqrt (41 : ℝ) * ((41 : ℝ) - 1)) ≤ (1449907 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (371357208 : ℝ) / 100000000 := by norm_num
    have hpart : (41 : ℝ) ≤ Real.exp ((371357208 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 41 ((371357208 : ℝ) / 100000000) ((640312423 : ℝ) / 100000000) ((1449907 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h43 : Real.log (43 : ℝ) / (Real.sqrt (43 : ℝ) * ((43 : ℝ) - 1)) ≤ (1365662 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (376120013 : ℝ) / 100000000 := by norm_num
    have hpart : (43 : ℝ) ≤ Real.exp ((376120013 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 43 ((376120013 : ℝ) / 100000000) ((655743852 : ℝ) / 100000000) ((1365662 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h47 : Real.log (47 : ℝ) / (Real.sqrt (47 : ℝ) * ((47 : ℝ) - 1)) ≤ (1220874 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (385014762 : ℝ) / 100000000 := by norm_num
    have hpart : (47 : ℝ) ≤ Real.exp ((385014762 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 47 ((385014762 : ℝ) / 100000000) ((685565460 : ℝ) / 100000000) ((1220874 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h53 : Real.log (53 : ℝ) / (Real.sqrt (53 : ℝ) * ((53 : ℝ) - 1)) ≤ (1048773 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (397029193 : ℝ) / 100000000 := by norm_num
    have hpart : (53 : ℝ) ≤ Real.exp ((397029193 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 53 ((397029193 : ℝ) / 100000000) ((728010988 : ℝ) / 100000000) ((1048773 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h59 : Real.log (59 : ℝ) / (Real.sqrt (59 : ℝ) * ((59 : ℝ) - 1)) ≤ (915259 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (407753746 : ℝ) / 100000000 := by norm_num
    have hpart : (59 : ℝ) ≤ Real.exp ((407753746 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 59 ((407753746 : ℝ) / 100000000) ((768114574 : ℝ) / 100000000) ((915259 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h61 : Real.log (61 : ℝ) / (Real.sqrt (61 : ℝ) * ((61 : ℝ) - 1)) ≤ (877240 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (411087388 : ℝ) / 100000000 := by norm_num
    have hpart : (61 : ℝ) ≤ Real.exp ((411087388 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 61 ((411087388 : ℝ) / 100000000) ((781024967 : ℝ) / 100000000) ((877240 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h67 : Real.log (67 : ℝ) / (Real.sqrt (67 : ℝ) * ((67 : ℝ) - 1)) ≤ (778311 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (420469263 : ℝ) / 100000000 := by norm_num
    have hpart : (67 : ℝ) ≤ Real.exp ((420469263 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 67 ((420469263 : ℝ) / 100000000) ((818535277 : ℝ) / 100000000) ((778311 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h71 : Real.log (71 : ℝ) / (Real.sqrt (71 : ℝ) * ((71 : ℝ) - 1)) ≤ (722696 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (426267989 : ℝ) / 100000000 := by norm_num
    have hpart : (71 : ℝ) ≤ Real.exp ((426267989 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 71 ((426267989 : ℝ) / 100000000) ((842614977 : ℝ) / 100000000) ((722696 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h73 : Real.log (73 : ℝ) / (Real.sqrt (73 : ℝ) * ((73 : ℝ) - 1)) ≤ (697445 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (429045946 : ℝ) / 100000000 := by norm_num
    have hpart : (73 : ℝ) ≤ Real.exp ((429045946 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 73 ((429045946 : ℝ) / 100000000) ((854400374 : ℝ) / 100000000) ((697445 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h79 : Real.log (79 : ℝ) / (Real.sqrt (79 : ℝ) * ((79 : ℝ) - 1)) ≤ (630259 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (436944787 : ℝ) / 100000000 := by norm_num
    have hpart : (79 : ℝ) ≤ Real.exp ((436944787 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 79 ((436944787 : ℝ) / 100000000) ((888819441 : ℝ) / 100000000) ((630259 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h83 : Real.log (83 : ℝ) / (Real.sqrt (83 : ℝ) * ((83 : ℝ) - 1)) ≤ (591501 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (441884062 : ℝ) / 100000000 := by norm_num
    have hpart : (83 : ℝ) ≤ Real.exp ((441884062 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 83 ((441884062 : ℝ) / 100000000) ((911043357 : ℝ) / 100000000) ((591501 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h89 : Real.log (89 : ℝ) / (Real.sqrt (89 : ℝ) * ((89 : ℝ) - 1)) ≤ (540676 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (448863638 : ℝ) / 100000000 := by norm_num
    have hpart : (89 : ℝ) ≤ Real.exp ((448863638 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 89 ((448863638 : ℝ) / 100000000) ((943398113 : ℝ) / 100000000) ((540676 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  have h97 : Real.log (97 : ℝ) / (Real.sqrt (97 : ℝ) * ((97 : ℝ) - 1)) ≤ (483846 : ℝ) / 100000000 := by
    have hq0 : (0 : ℝ) ≤ (457471099 : ℝ) / 100000000 := by norm_num
    have hpart : (97 : ℝ) ≤ Real.exp ((457471099 : ℝ) / 100000000) := by
      refine le_trans ?_ (Real.sum_le_exp_of_nonneg hq0 25)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact term_le_upper_k7q2 97 ((457471099 : ℝ) / 100000000) ((984885780 : ℝ) / 100000000) ((483846 : ℝ) / 100000000)
      (by norm_num) hq0 hpart (by norm_num) (by norm_num) (by norm_num)
  simp [Finset.sum_insert, Finset.sum_singleton]
  linarith [h2, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31, h37, h41, h43, h47, h53, h59, h61, h67, h71, h73, h79, h83, h89, h97]

/-- LEAF: estimate the prime sum on the range from 100 inclusive to 10000 exclusive. -/
theorem leaf_finite_sum_bound_range_100_10000 :
    (∑ p ∈ (Finset.Ico 100 10000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.1774 : ℝ) := by
  sorry

/-- LEAF: estimate the prime sum on the range from 10000 inclusive to 1000000 exclusive. -/
theorem leaf_finite_sum_bound_range_10000_1000000 :
    (∑ p ∈ (Finset.Ico 10000 1000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.0180 : ℝ) := by
  sorry

private theorem leaf4_hA_k7q2 : 3 ≤ 1000000 := by norm_num
private theorem leaf4_hAB_k7q2 : 1000000 ≤ 10000000 := by norm_num
private theorem leaf4_hC_k7q2 : (0 : ℝ) ≤ (1001093 : ℝ) / 1000000 := by norm_num
private theorem leaf4_hs1_k7q2 : (0 : ℝ) < (999998999 : ℝ) / 1000000 := by norm_num
private theorem leaf4_hs1q_k7q2 :
    ((999998999 : ℝ) / 1000000) ^ 2 ≤ (((1000000 - 1 : ℕ) : ℝ) - 1) := by norm_num
private theorem leaf4_hu2_k7q2 : (0 : ℝ) < (3162277344 : ℝ) / 1000000 := by norm_num
private theorem leaf4_hu2q_k7q2 :
    (((10000000 - 1 : ℕ) : ℝ) - 1) ≤ ((3162277344 : ℝ) / 1000000) ^ 2 := by norm_num
private theorem leaf4_hsa_k7q2 : (0 : ℝ) < (999999499 : ℝ) / 1000000 := by norm_num
private theorem leaf4_hsaq_k7q2 :
    ((999999499 : ℝ) / 1000000) ^ 2 ≤ (((1000000 - 1 : ℕ) : ℝ)) := by norm_num
private theorem leaf4_hCL_k7q2 :
    (0 : ℝ) ≤ ((1001093 : ℝ) / 1000000) * (((1000000 - 1 : ℕ) : ℝ)) - 998415 := by norm_num
private theorem leaf4_hnum_k7q2 :
    ((1001093 : ℝ) / 1000000) *
        (2 / ((999998999 : ℝ) / 1000000) - 2 / ((3162277344 : ℝ) / 1000000)) +
      (((1001093 : ℝ) / 1000000) * (((1000000 - 1 : ℕ) : ℝ)) - 998415) *
        (1 / (((999999499 : ℝ) / 1000000) * ((((1000000 - 1 : ℕ) : ℝ)) - 1)))
      ≤ (0.0014 : ℝ) := by norm_num
private theorem leaf5_hA_k7q2 : 3 ≤ 10000000 := by norm_num
private theorem leaf5_hAB_k7q2 : 10000000 ≤ 26355868 := by norm_num
private theorem leaf5_hC_k7q2 : (0 : ℝ) ≤ (1000632 : ℝ) / 1000000 := by norm_num
private theorem leaf5_hs1_k7q2 : (0 : ℝ) < (3162277343 : ℝ) / 1000000 := by norm_num
private theorem leaf5_hs1q_k7q2 :
    ((3162277343 : ℝ) / 1000000) ^ 2 ≤ (((10000000 - 1 : ℕ) : ℝ) - 1) := by norm_num
private theorem leaf5_hu2_k7q2 : (0 : ℝ) < (5133796451 : ℝ) / 1000000 := by norm_num
private theorem leaf5_hu2q_k7q2 :
    (((26355868 - 1 : ℕ) : ℝ) - 1) ≤ ((5133796451 : ℝ) / 1000000) ^ 2 := by norm_num
private theorem leaf5_hsa_k7q2 : (0 : ℝ) < (3162277502 : ℝ) / 1000000 := by norm_num
private theorem leaf5_hsaq_k7q2 :
    ((3162277502 : ℝ) / 1000000) ^ 2 ≤ (((10000000 - 1 : ℕ) : ℝ)) := by norm_num
private theorem leaf5_hCL_k7q2 :
    (0 : ℝ) ≤ ((1000632 : ℝ) / 1000000) * (((10000000 - 1 : ℕ) : ℝ)) - 8254256 := by norm_num
private theorem leaf5_hnum_k7q2 :
    ((1000632 : ℝ) / 1000000) *
        (2 / ((3162277343 : ℝ) / 1000000) - 2 / ((5133796451 : ℝ) / 1000000)) +
      (((1000632 : ℝ) / 1000000) * (((10000000 - 1 : ℕ) : ℝ)) - 8254256) *
        (1 / (((3162277502 : ℝ) / 1000000) * ((((10000000 - 1 : ℕ) : ℝ)) - 1)))
      ≤ (0.0003 : ℝ) := by norm_num

/-- LEAF: estimate the prime sum on the range from 1000000 inclusive to 10000000 exclusive. -/
theorem leaf_finite_sum_bound_range_1000000_10000000 :
    (∑ p ∈ (Finset.Ico 1000000 10000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.0014 : ℝ) := by
  have hL : (998415 : ℝ) ≤ Chebyshev.theta (((1000000 - 1 : ℕ) : ℝ)) := by
    have hnum : (998415 : ℝ) ≤ (18417507785453107145258439 : ℝ) / (Q : ℝ) := by
      rw [le_div_iff₀ Q_pos]
      unfold Q
      norm_num
    have hdiv : (18417507785453107145258439 : ℝ) / (Q : ℝ) ≤ th 999938 := by
      rw [div_le_iff₀ Q_pos]
      simpa [mul_comm] using partial_lower_block1_supply_k7q2
    have h1 : th 999938 ≤ th 999999 := by
      unfold th
      exact Chebyshev.theta_mono (by norm_num)
    have h2 : th 999999 = Chebyshev.theta (((1000000 - 1 : ℕ) : ℝ)) := rfl
    exact hnum.trans (hdiv.trans (h1.trans_eq h2))
  have htheta : ∀ t ∈ Set.Icc (((1000000 - 1 : ℕ) : ℝ)) (((10000000 - 1 : ℕ) : ℝ)),
      Chebyshev.theta t ≤ ((1001093 : ℝ) / 1000000) * t := by
    intro t ht
    have htlo : (999999 : ℝ) ≤ t := by simpa using ht.1
    have hthi : t ≤ (9999999 : ℝ) := by simpa using ht.2
    have htpos : (0 : ℝ) < t := by linarith
    have ht8 : t ≤ (10 : ℝ) ^ 8 := by
      have h10 : (9999999 : ℝ) ≤ (10 : ℝ) ^ 8 := by norm_num
      linarith
    have hup := LeanLab.LiuWang2002.Task368.theta_small t htpos ht8
    have hC : (1.001093 : ℝ) = (1001093 : ℝ) / 1000000 := by norm_num
    rw [hC] at hup
    exact le_of_lt hup
  exact abel_numeric_k7q2 1000000 10000000 leaf4_hA_k7q2 leaf4_hAB_k7q2
    ((1001093 : ℝ) / 1000000) (998415 : ℝ) (999998999 / 1000000 : ℝ)
    (3162277344 / 1000000 : ℝ) (999999499 / 1000000 : ℝ) (0.0014 : ℝ)
    leaf4_hC_k7q2 hL htheta leaf4_hs1_k7q2 leaf4_hs1q_k7q2
    leaf4_hu2_k7q2 leaf4_hu2q_k7q2 leaf4_hsa_k7q2 leaf4_hsaq_k7q2
    leaf4_hCL_k7q2 leaf4_hnum_k7q2

/-- LEAF: estimate the prime sum on the final range from 10000000 inclusive to 26355868 exclusive. -/
theorem leaf_finite_sum_bound_range_10000000_26355868 :
    (∑ p ∈ (Finset.Ico 10000000 26355868).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.0003 : ℝ) := by
  have hL : (8254256 : ℝ) ≤ Chebyshev.theta (((10000000 - 1 : ℕ) : ℝ)) := by
    have hnum : (8254256 : ℝ) ≤ (152264165381893857302247230 : ℝ) / (Q : ℝ) := by
      rw [le_div_iff₀ Q_pos]
      unfold Q
      norm_num
    exact hnum.trans theta_lower_block8_supply_k7q2
  have htheta : ∀ t ∈ Set.Icc (((10000000 - 1 : ℕ) : ℝ)) (((26355868 - 1 : ℕ) : ℝ)),
      Chebyshev.theta t ≤ ((1000632 : ℝ) / 1000000) * t := by
    intro t ht
    have htlo : (9999999 : ℝ) ≤ t := by simpa using ht.1
    have hthi : t ≤ (26355867 : ℝ) := by simpa using ht.2
    have htpos : (0 : ℝ) < t := by linarith
    have hnlo : 9999999 ≤ Nat.floor t := Nat.le_floor htlo
    have hnhi : Nat.floor t ≤ 26355867 := Nat.floor_le_of_le hthi
    have hup := theta_primorial_bound_k7q2 (Nat.floor t) (by omega) (by omega)
    rw [Chebyshev.theta_eq_theta_coe_floor t]
    exact hup.trans (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith)) (by norm_num))
  exact abel_numeric_k7q2 10000000 26355868 leaf5_hA_k7q2 leaf5_hAB_k7q2
    ((1000632 : ℝ) / 1000000) (8254256 : ℝ) (3162277343 / 1000000 : ℝ)
    (5133796451 / 1000000 : ℝ) (3162277502 / 1000000 : ℝ) (0.0003 : ℝ)
    leaf5_hC_k7q2 hL htheta leaf5_hs1_k7q2 leaf5_hs1q_k7q2
    leaf5_hu2_k7q2 leaf5_hu2q_k7q2 leaf5_hsa_k7q2 leaf5_hsaq_k7q2
    leaf5_hCL_k7q2 leaf5_hnum_k7q2

private theorem sum_Ico_split_finite (g : ℕ → ℝ) :
    (∑ p ∈ Finset.Ico 2 26355868, g p) =
      (∑ p ∈ Finset.Ico 2 100, g p) + (∑ p ∈ Finset.Ico 100 10000, g p) +
      (∑ p ∈ Finset.Ico 10000 1000000, g p) + (∑ p ∈ Finset.Ico 1000000 10000000, g p) +
      (∑ p ∈ Finset.Ico 10000000 26355868, g p) := by
  have h1 := (Finset.sum_Ico_consecutive g (m := 2) (n := 100) (k := 26355868)
    (by norm_num) (by norm_num)).symm
  have h2 := (Finset.sum_Ico_consecutive g (m := 100) (n := 10000) (k := 26355868)
    (by norm_num) (by norm_num)).symm
  have h3 := (Finset.sum_Ico_consecutive g (m := 10000) (n := 1000000) (k := 26355868)
    (by norm_num) (by norm_num)).symm
  have h4 := (Finset.sum_Ico_consecutive g (m := 1000000) (n := 10000000) (k := 26355868)
    (by norm_num) (by norm_num)).symm
  rw [h1, h2, h3, h4]
  ac_rfl

theorem leaf_finite_sum_bound_split (n0 : ℕ) (hn0 : n0 = 26355867) :
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 n0),
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) < 1.721381 := by
  subst n0
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
  let g : ℕ → ℝ := fun p => if Nat.Prime p then f p else 0
  have hf_nonneg : ∀ p ∈ (Finset.Ico 2 26355868).filter Nat.Prime, 0 ≤ f p := by
    intro p hp
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have hp2le : 2 ≤ p := hprime.two_le
    have hp2r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2le
    have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hden : 0 < Real.sqrt (p : ℝ) * ((p : ℝ) - 1) :=
      mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)
    exact div_nonneg hlog hden.le
  have hsub : Finset.filter Nat.Prime (Finset.Icc 1 26355867) ⊆
      (Finset.Ico 2 26355868).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    obtain ⟨hIcc, hprime⟩ := hp
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hIcc
    refine ⟨Finset.mem_Ico.mpr ⟨hprime.two_le, ?_⟩, hprime⟩
    omega
  have hle_head :
      (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 26355867), f p)
        ≤ ∑ p ∈ (Finset.Ico 2 26355868).filter Nat.Prime, f p := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro p hp _
    exact hf_nonneg p hp
  have e0 : (∑ p ∈ (Finset.Ico 2 100).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 2 100, g p := by
    simp only [g, Finset.sum_filter]
  have e1 : (∑ p ∈ (Finset.Ico 100 10000).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 100 10000, g p := by
    simp only [g, Finset.sum_filter]
  have e2 : (∑ p ∈ (Finset.Ico 10000 1000000).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 10000 1000000, g p := by
    simp only [g, Finset.sum_filter]
  have e3 : (∑ p ∈ (Finset.Ico 1000000 10000000).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 1000000 10000000, g p := by
    simp only [g, Finset.sum_filter]
  have e4 : (∑ p ∈ (Finset.Ico 10000000 26355868).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 10000000 26355868, g p := by
    simp only [g, Finset.sum_filter]
  have b0 : (∑ p ∈ Finset.Ico 2 100, g p) ≤ (1.5242 : ℝ) := by
    rw [← e0]
    exact leaf_finite_sum_bound_range_2_100
  have b1 : (∑ p ∈ Finset.Ico 100 10000, g p) ≤ (0.1774 : ℝ) := by
    rw [← e1]
    exact leaf_finite_sum_bound_range_100_10000
  have b2 : (∑ p ∈ Finset.Ico 10000 1000000, g p) ≤ (0.0180 : ℝ) := by
    rw [← e2]
    exact leaf_finite_sum_bound_range_10000_1000000
  have b3 : (∑ p ∈ Finset.Ico 1000000 10000000, g p) ≤ (0.0014 : ℝ) := by
    rw [← e3]
    exact leaf_finite_sum_bound_range_1000000_10000000
  have b4 : (∑ p ∈ Finset.Ico 10000000 26355868, g p) ≤ (0.0003 : ℝ) := by
    rw [← e4]
    exact leaf_finite_sum_bound_range_10000000_26355868
  have hsum :
      (∑ p ∈ Finset.Ico 2 26355868, g p) ≤
        (1.5242 : ℝ) + 0.1774 + 0.0180 + 0.0014 + 0.0003 := by
    rw [sum_Ico_split_finite g]
    linarith [b0, b1, b2, b3, b4]
  have hfilter : (∑ p ∈ (Finset.Ico 2 26355868).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 2 26355868, g p := by
    simp only [g, Finset.sum_filter]
  have hnum :
      (1.5242 : ℝ) + 0.1774 + 0.0180 + 0.0014 + 0.0003 < 1.721381 := by
    norm_num
  calc
    (∑ p ∈ Finset.filter Nat.Prime (Finset.Icc 1 26355867), f p)
        ≤ ∑ p ∈ (Finset.Ico 2 26355868).filter Nat.Prime, f p := hle_head
    _ = ∑ p ∈ Finset.Ico 2 26355868, g p := hfilter
    _ ≤ (1.5242 : ℝ) + 0.1774 + 0.0180 + 0.0014 + 0.0003 := hsum
    _ < 1.721381 := hnum

end LeanLab.ChirreHagen2025.DecompJ867
