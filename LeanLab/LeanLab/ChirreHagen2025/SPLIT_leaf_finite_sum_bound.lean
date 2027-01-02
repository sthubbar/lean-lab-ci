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

private lemma hasSum_log_atanh_k7q2 {y : ℝ} (hy : 1 ≤ y) :
    HasSum (fun j : ℕ => 2 * (1 / (2 * (j : ℝ) + 1)) * ((y - 1) / (y + 1)) ^ (2 * j + 1)) (Real.log y) := by
  have hz0 : 0 ≤ (y - 1) / (y + 1) := div_nonneg (by linarith) (by linarith)
  have hz1 : (y - 1) / (y + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := (y - 1) / (y + 1))
    (by rw [abs_of_nonneg hz0]; exact hz1)
  convert h using 1
  rw [← Real.log_div (by positivity) (by linarith)]
  congr 1
  field_simp; ring
private lemma atanh_upper_k7q2 {y : ℝ} (hy : 1 ≤ y) (K : ℕ) :
    Real.log y ≤ ∑ j ∈ Finset.range K,
        2 * (1 / (2 * (j : ℝ) + 1)) * ((y - 1) / (y + 1)) ^ (2 * j + 1) +
      2 * ((y - 1) / (y + 1)) ^ (2 * K + 1) /
        ((2 * K + 1) * (1 - ((y - 1) / (y + 1)) ^ 2)) := by
  set z := (y - 1) / (y + 1) with hz
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := by rw [hz, div_lt_one (by linarith)]; linarith
  have hS := hasSum_log_atanh_k7q2 hy
  rw [← hz] at hS
  have hsplit := hS.summable.sum_add_tsum_nat_add K
  rw [hS.tsum_eq] at hsplit
  rw [← hsplit]
  gcongr
  have hz2 : z ^ 2 < 1 := by nlinarith
  have hgeo : Summable fun j : ℕ => 2 * z ^ (2 * K + 1) / (2 * K + 1) * (z ^ 2) ^ j :=
    (summable_geometric_of_lt_one (by positivity) hz2).mul_left _
  have hle : ∀ j : ℕ, 2 * (1 / (2 * ((j + K : ℕ) : ℝ) + 1)) * z ^ (2 * (j + K) + 1) ≤
      2 * z ^ (2 * K + 1) / (2 * K + 1) * (z ^ 2) ^ j := by
    intro j
    rw [← pow_mul, show 2 * (j + K) + 1 = (2 * K + 1) + 2 * j by ring, pow_add]
    have h1 : 1 / (2 * ((j + K : ℕ) : ℝ) + 1) ≤ 1 / (2 * (K : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity); push_cast;
      linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
    have h2 : 0 ≤ z ^ (2 * K + 1) * z ^ (2 * j) := by positivity
    calc 2 * (1 / (2 * ((j + K : ℕ) : ℝ) + 1)) * (z ^ (2 * K + 1) * z ^ (2 * j))
        ≤ 2 * (1 / (2 * (K : ℝ) + 1)) * (z ^ (2 * K + 1) * z ^ (2 * j)) := by gcongr
      _ = 2 * z ^ (2 * K + 1) / (2 * K + 1) * z ^ (2 * j) := by ring
  calc ∑' j : ℕ, 2 * (1 / (2 * ((j + K : ℕ) : ℝ) + 1)) * z ^ (2 * (j + K) + 1)
      ≤ ∑' j : ℕ, 2 * z ^ (2 * K + 1) / (2 * K + 1) * (z ^ 2) ^ j :=
        Summable.tsum_le_tsum hle (hgeo.of_nonneg_of_le (fun j => by positivity) hle) hgeo
    _ = 2 * z ^ (2 * K + 1) / ((2 * K + 1) * (1 - z ^ 2)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hz2]
        have : (1 - z ^ 2) ≠ 0 := by linarith
        field_simp
private lemma log_le_atanh_decomp_k7q2 (p k K : ℕ)
    (hp : 1 ≤ p) (hpow : 2 ^ k ≤ p) :
    Real.log (p : ℝ) ≤ (k : ℝ) * Real.log 2 +
      (∑ j ∈ Finset.range K, 2 * (1 / (2 * (j : ℝ) + 1)) *
        (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ (2 * j + 1)) +
      2 * (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ (2 * K + 1) /
        ((2 * K + 1) * (1 - (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ 2)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp)
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hpowR : (2 : ℝ) ^ k ≤ (p : ℝ) := by exact_mod_cast hpow
  set y : ℝ := (p : ℝ) / (2 : ℝ) ^ k with hydef
  have hy1 : 1 ≤ y := by rw [hydef, one_le_div h2k]; exact hpowR
  have h := atanh_upper_k7q2 hy1 K
  have hyplus : y + 1 ≠ 0 := by rw [hydef]; positivity
  have hden : (p : ℝ) + (2 : ℝ) ^ k ≠ 0 := by positivity
  have hz : (y - 1) / (y + 1) = ((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k) := by
    rw [hydef]; field_simp [h2k.ne', hyplus, hden]
  rw [hz] at h
  have hypos : 0 < y := by rw [hydef]; positivity
  have h1 : Real.log ((2 : ℝ) ^ k * y) = Real.log ((2 : ℝ) ^ k) + Real.log y :=
    Real.log_mul h2k.ne' hypos.ne'
  have h2 : (2 : ℝ) ^ k * y = (p : ℝ) := by
    rw [hydef]; field_simp [h2k.ne']
  rw [h2, Real.log_pow] at h1
  have hlog : Real.log (p : ℝ) = (k : ℝ) * Real.log 2 + Real.log y := by
    rw [← h1]
  rw [hlog]
  linarith [h]
private lemma log_le_grid_of_atanh_k7q2 (p k K : ℕ) (q L2 : ℝ)
    (hp : 1 ≤ p) (hpow : 2 ^ k ≤ p)
    (hL2 : Real.log 2 ≤ L2) (hk : (0 : ℝ) ≤ k)
    (hq : (k : ℝ) * L2 +
      (∑ j ∈ Finset.range K, 2 * (1 / (2 * (j : ℝ) + 1)) *
        (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ (2 * j + 1)) +
      2 * (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ (2 * K + 1) /
        ((2 * K + 1) * (1 - (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ 2)) ≤ q) :
    Real.log (p : ℝ) ≤ q := by
  have h := log_le_atanh_decomp_k7q2 p k K hp hpow
  have h1 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * L2 := mul_le_mul_of_nonneg_left hL2 hk
  linarith [h, h1, hq]
private lemma term_le_upper_log_k7q2
    (p : ℕ) (q s U : ℝ) (hp2 : 2 ≤ p) (hq0 : 0 ≤ q)
    (hlog : Real.log (p : ℝ) ≤ q)
    (hs0 : 0 < s) (hsq : s ^ 2 ≤ (p : ℝ))
    (hU : q / (s * ((p : ℝ) - 1)) ≤ U) :
    Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤ U := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num) hp2)
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hsqrt : s ≤ Real.sqrt (p : ℝ) :=
    (Real.le_sqrt hs0.le (by linarith)).mpr hsq
  have hpm1 : 0 ≤ (p : ℝ) - 1 := by linarith
  have hsd : s * ((p : ℝ) - 1) ≤ Real.sqrt (p : ℝ) * ((p : ℝ) - 1) :=
    mul_le_mul_of_nonneg_right hsqrt hpm1
  have hden_pos : 0 < s * ((p : ℝ) - 1) := by apply mul_pos hs0; linarith
  have hden2_pos : 0 < Real.sqrt (p : ℝ) * ((p : ℝ) - 1) :=
    mul_pos (Real.sqrt_pos.mpr hp0) (by linarith)
  calc
    Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
      ≤ q / (s * ((p : ℝ) - 1)) := by
        rw [div_le_div_iff₀ hden2_pos hden_pos]
        have h1 : Real.log (p : ℝ) * (s * ((p : ℝ) - 1)) ≤ q * (s * ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right hlog hden_pos.le
        have h2 : q * (s * ((p : ℝ) - 1)) ≤ q * (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hsd hq0
        linarith
    _ ≤ U := hU
private lemma log_two_le_63_k7q2 : Real.log (2 : ℝ) ≤ (6931471808 / 10000000000 : ℝ) := by
  have h := Real.log_two_lt_d9
  norm_num at h ⊢; linarith
private lemma rat_cast_atanh_expr_k7q2 (p k K : ℕ) (L2 : ℚ) : ((((k : ℚ) * L2 + (∑ j ∈ Finset.range K, 2 * (1 / (2 * (j : ℚ) + 1)) * ((((p : ℚ) - (2 : ℚ) ^ k) / ((p : ℚ) + (2 : ℚ) ^ k)) ^ (2 * j + 1))) + 2 * (((p : ℚ) - (2 : ℚ) ^ k) / ((p : ℚ) + (2 : ℚ) ^ k)) ^ (2 * K + 1) / ((2 * K + 1) * (1 - (((p : ℚ) - (2 : ℚ) ^ k) / ((p : ℚ) + (2 : ℚ) ^ k)) ^ 2)) : ℚ) : ℝ)) = (k : ℝ) * (L2 : ℝ) + (∑ j ∈ Finset.range K, 2 * (1 / (2 * (j : ℝ) + 1)) * ((((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ (2 * j + 1))) + 2 * (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ (2 * K + 1) / ((2 * K + 1) * (1 - (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ 2)) := by
  push_cast
  rfl
private lemma log_le_grid_of_atanh_Q_k7q2 (p k K : ℕ) (q : ℚ)
    (hp : 1 ≤ p) (hpow : 2 ^ k ≤ p)
    (hqQ : (((k : ℚ) * (6931471808 / 10000000000 : ℚ) +
      (∑ j ∈ Finset.range K, 2 * (1 / (2 * (j : ℚ) + 1)) *
        ((((p : ℚ) - (2 : ℚ) ^ k) / ((p : ℚ) + (2 : ℚ) ^ k)) ^ (2 * j + 1))) +
      2 * (((p : ℚ) - (2 : ℚ) ^ k) / ((p : ℚ) + (2 : ℚ) ^ k)) ^ (2 * K + 1) /
        ((2 * K + 1) * (1 - (((p : ℚ) - (2 : ℚ) ^ k) / ((p : ℚ) + (2 : ℚ) ^ k)) ^ 2)) : ℚ) ≤ q)) :
    Real.log (p : ℝ) ≤ (q : ℝ) := by
  have hL2R : Real.log 2 ≤ (((6931471808 / 10000000000 : ℚ)) : ℝ) := by
    have h := Real.log_two_lt_d9
    norm_num at h ⊢; linarith
  have hcast := rat_cast_atanh_expr_k7q2 p k K (6931471808 / 10000000000 : ℚ)
  have hqR : (k : ℝ) * (((6931471808 / 10000000000 : ℚ)) : ℝ) +
      (∑ j ∈ Finset.range K, 2 * (1 / (2 * (j : ℝ) + 1)) *
        ((((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ (2 * j + 1))) +
      2 * (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ (2 * K + 1) /
        ((2 * K + 1) * (1 - (((p : ℝ) - (2 : ℝ) ^ k) / ((p : ℝ) + (2 : ℝ) ^ k)) ^ 2)) ≤ (q : ℝ) := by
    rw [← hcast]
    exact_mod_cast hqQ
  exact log_le_grid_of_atanh_k7q2 p k K (q := (q : ℝ)) (L2 := (((6931471808 / 10000000000 : ℚ)) : ℝ)) hp hpow hL2R (by positivity) hqR
private lemma term_bound_cert_k7q2 (p k K qN sN uN : ℕ)
    (h : (2 ≤ p) ∧ (2 ^ k ≤ p) ∧
      (0 : ℚ) < (qN : ℚ) / 10000000000 ∧
      (((k : ℚ) * (6931471808 / 10000000000 : ℚ) +
      (∑ j ∈ Finset.range K, 2 * (1 / (2 * (j : ℚ) + 1)) *
        ((((p : ℚ) - (2 : ℚ) ^ k) / ((p : ℚ) + (2 : ℚ) ^ k)) ^ (2 * j + 1))) +
      2 * (((p : ℚ) - (2 : ℚ) ^ k) / ((p : ℚ) + (2 : ℚ) ^ k)) ^ (2 * K + 1) /
        ((2 * K + 1) * (1 - (((p : ℚ) - (2 : ℚ) ^ k) / ((p : ℚ) + (2 : ℚ) ^ k)) ^ 2)) : ℚ) ≤ (qN : ℚ) / 10000000000) ∧
      (0 : ℚ) < (sN : ℚ) / 100000000 ∧
      ((sN : ℚ) / 100000000) ^ 2 ≤ (p : ℚ) ∧
      ((qN : ℚ) / 10000000000) / (((sN : ℚ) / 100000000) * ((p : ℚ) - 1)) ≤ ((uN : ℚ) / 1000000000000)) :
    Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)) ≤ (uN : ℝ) / 1000000000000 := by
  rcases h with ⟨hp2, hpow, hq0Q, hqQ, hs0Q, hsqQ, hUQ⟩
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp2
  have hlog := log_le_grid_of_atanh_Q_k7q2 p k K ((qN : ℚ) / 10000000000) hp1 hpow hqQ
  have hlogR : Real.log (p : ℝ) ≤ (qN : ℝ) / 10000000000 := by simpa using hlog
  have hq0R : (0 : ℝ) ≤ (qN : ℝ) / 10000000000 := by
    have h' := Rat.cast_le (K := ℝ).mpr (le_of_lt hq0Q)
    simpa using h'
  have hs0R : (0 : ℝ) < (sN : ℝ) / 100000000 := by
    have h' := Rat.cast_lt (K := ℝ).mpr hs0Q
    simpa using h'
  have hsqR : ((sN : ℝ) / 100000000) ^ 2 ≤ (p : ℝ) := by
    have h' := Rat.cast_le (K := ℝ).mpr hsqQ
    simpa using h'
  have hUR : ((qN : ℝ) / 10000000000) / (((sN : ℝ) / 100000000) * ((p : ℝ) - 1)) ≤
      (uN : ℝ) / 1000000000000 := by
    have h' := Rat.cast_le (K := ℝ).mpr hUQ
    simpa using h'
  exact term_le_upper_log_k7q2 p ((qN : ℝ) / 10000000000) ((sN : ℝ) / 100000000)
    ((uN : ℝ) / 1000000000000) hp2 hq0R hlogR hs0R hsqR hUR
private theorem block_100_200_k7q2 : (∑ p ∈ (Finset.Ico 100 200).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (61592891527 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 100 200).filter Nat.Prime, f p) ≤ (61592891527 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 100 200).filter Nat.Prime = ({101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h101 : f 101 ≤ (4592216653 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 101 6 3 46151206174 1004987562 4592216653 (by decide +kernel)) ; have h103 : f 103 ≤ (4477190504 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 103 6 3 46347291335 1014889156 4477190504 (by decide +kernel)) ; have h107 : f 107 ≤ (4261692848 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 107 6 3 46728291199 1034408043 4261692848 (by decide +kernel)) ; have h109 : f 109 ≤ (4160645085 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 109 6 3 46913482717 1044030650 4160645085 (by decide +kernel)) ; have h113 : f 113 ≤ (3970672345 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 113 6 3 47273885107 1063014581 3970672345 (by decide +kernel)) ; have h127 : f 127 ≤ (3411527055 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 127 6 3 48441906269 1126942766 3411527055 (by decide +kernel)) ; have h131 : f 131 ≤ (3276522832 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 131 7 3 48751973249 1144552314 3276522832 (by decide +kernel)) ; have h137 : f 137 ≤ (3090752487 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 137 7 3 49199809276 1170469991 3090752487 (by decide +kernel)) ; have h139 : f 139 ≤ (3032874034 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 139 7 3 49344739349 1178982612 3032874034 (by decide +kernel)) ; have h149 : f 149 ≤ (2769859829 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 149 7 3 50039463077 1220655561 2769859829 (by decide +kernel)) ; have h151 : f 151 ≤ (2722002954 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 151 7 3 50172798386 1228820572 2722002954 (by decide +kernel)) ; have h157 : f 157 ≤ (2586745812 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 157 7 3 50562458072 1252996408 2586745812 (by decide +kernel)) ; have h163 : f 163 ≤ (2462798197 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 163 7 3 50937502029 1276714533 2462798197 (by decide +kernel)) ; have h167 : f 167 ≤ (2385796699 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 167 7 3 51179938150 1292284798 2385796699 (by decide +kernel)) ; have h173 : f 173 ≤ (2277892473 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 173 7 3 51532915987 1315294643 2277892473 (by decide +kernel)) ; have h179 : f 179 ≤ (2178221460 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 179 7 3 51873858140 1337908816 2178221460 (by decide +kernel)) ; have h181 : f 181 ≤ (2146673568 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 181 7 3 51984970416 1345362404 2146673568 (by decide +kernel)) ; have h191 : f 191 ≤ (2000216683 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 191 7 3 52522734607 1382027496 2000216683 (by decide +kernel)) ; have h193 : f 193 ≤ (1973003814 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 193 7 3 52626902295 1389244398 1973003814 (by decide +kernel)) ; have h197 : f 197 ≤ (1920472882 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 197 7 3 52832037905 1403566884 1920472882 (by decide +kernel)) ; have h199 : f 199 ≤ (1895113313 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 199 7 3 52933049001 1410673597 1895113313 (by decide +kernel))
  rw [show (∑ p ∈ ({101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199} : Finset ℕ), f p) = f 101 + (f 103 + (f 107 + (f 109 + (f 113 + (f 127 + (f 131 + (f 137 + (f 139 + (f 149 + (f 151 + (f 157 + (f 163 + (f 167 + (f 173 + (f 179 + (f 181 + (f 191 + (f 193 + (f 197 + (f 199)))))))))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (4592216653 / 1000000000000 : ℝ) + ((4477190504 / 1000000000000 : ℝ) + ((4261692848 / 1000000000000 : ℝ) + ((4160645085 / 1000000000000 : ℝ) + ((3970672345 / 1000000000000 : ℝ) + ((3411527055 / 1000000000000 : ℝ) + ((3276522832 / 1000000000000 : ℝ) + ((3090752487 / 1000000000000 : ℝ) + ((3032874034 / 1000000000000 : ℝ) + ((2769859829 / 1000000000000 : ℝ) + ((2722002954 / 1000000000000 : ℝ) + ((2586745812 / 1000000000000 : ℝ) + ((2462798197 / 1000000000000 : ℝ) + ((2385796699 / 1000000000000 : ℝ) + ((2277892473 / 1000000000000 : ℝ) + ((2178221460 / 1000000000000 : ℝ) + ((2146673568 / 1000000000000 : ℝ) + ((2000216683 / 1000000000000 : ℝ) + ((1973003814 / 1000000000000 : ℝ) + ((1920472882 / 1000000000000 : ℝ) + ((1895113313 / 1000000000000 : ℝ))))))))))))))))))))) ≤ (61592891527 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h101 (add_le_add h103 (add_le_add h107 (add_le_add h109 (add_le_add h113 (add_le_add h127 (add_le_add h131 (add_le_add h137 (add_le_add h139 (add_le_add h149 (add_le_add h151 (add_le_add h157 (add_le_add h163 (add_le_add h167 (add_le_add h173 (add_le_add h179 (add_le_add h181 (add_le_add h191 (add_le_add h193 (add_le_add h197 h199)))))))))))))))))))) hUle
private theorem block_200_300_k7q2 : (∑ p ∈ (Finset.Ico 200 300).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (22397246564 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 200 300).filter Nat.Prime, f p) ≤ (22397246564 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 200 300).filter Nat.Prime = ({211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h211 : f 211 ≤ (1754462495 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 211 7 3 53518583572 1452583904 1754462495 (by decide +kernel)) ; have h223 : f 223 ≤ (1631040727 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 223 7 3 54071723334 1493318452 1631040727 (by decide +kernel)) ; have h227 : f 227 ≤ (1593215170 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 227 7 3 54249507583 1506651917 1593215170 (by decide +kernel)) ; have h229 : f 229 ≤ (1574870671 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 229 7 3 54337228499 1513274595 1574870671 (by decide +kernel)) ; have h233 : f 233 ≤ (1539264976 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 233 7 3 54510395477 1526433752 1539264976 (by decide +kernel)) ; have h239 : f 239 ≤ (1488416306 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 239 7 3 54764651258 1545962483 1488416306 (by decide +kernel)) ; have h241 : f 241 ≤ (1472112263 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 241 7 3 54847987006 1552417469 1472112263 (by decide +kernel)) ; have h251 : f 251 ≤ (1395054757 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 251 7 3 55254559802 1584297951 1395054757 (by decide +kernel)) ; have h257 : f 257 ≤ (1352116626 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 257 8 3 55490760869 1603121954 1352116626 (by decide +kernel)) ; have h263 : f 263 ≤ (1311426478 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 263 8 3 55721540341 1621727474 1311426478 (by decide +kernel)) ; have h269 : f 269 ≤ (1272819304 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 269 8 3 55947113816 1640121946 1272819304 (by decide +kernel)) ; have h271 : f 271 ≤ (1260386976 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 271 8 3 56021188229 1646207763 1260386976 (by decide +kernel)) ; have h277 : f 277 ≤ (1224327763 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 277 8 3 56240175082 1664331697 1224327763 (by decide +kernel)) ; have h281 : f 281 ≤ (1201271573 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 281 8 3 56383546713 1676305461 1201271573 (by decide +kernel)) ; have h283 : f 283 ≤ (1190024769 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 283 8 3 56454468996 1682260384 1190024769 (by decide +kernel)) ; have h293 : f 293 ≤ (1136435710 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 293 8 3 56801726110 1711724276 1136435710 (by decide +kernel))
  rw [show (∑ p ∈ ({211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293} : Finset ℕ), f p) = f 211 + (f 223 + (f 227 + (f 229 + (f 233 + (f 239 + (f 241 + (f 251 + (f 257 + (f 263 + (f 269 + (f 271 + (f 277 + (f 281 + (f 283 + (f 293))))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (1754462495 / 1000000000000 : ℝ) + ((1631040727 / 1000000000000 : ℝ) + ((1593215170 / 1000000000000 : ℝ) + ((1574870671 / 1000000000000 : ℝ) + ((1539264976 / 1000000000000 : ℝ) + ((1488416306 / 1000000000000 : ℝ) + ((1472112263 / 1000000000000 : ℝ) + ((1395054757 / 1000000000000 : ℝ) + ((1352116626 / 1000000000000 : ℝ) + ((1311426478 / 1000000000000 : ℝ) + ((1272819304 / 1000000000000 : ℝ) + ((1260386976 / 1000000000000 : ℝ) + ((1224327763 / 1000000000000 : ℝ) + ((1201271573 / 1000000000000 : ℝ) + ((1190024769 / 1000000000000 : ℝ) + ((1136435710 / 1000000000000 : ℝ)))))))))))))))) ≤ (22397246564 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h211 (add_le_add h223 (add_le_add h227 (add_le_add h229 (add_le_add h233 (add_le_add h239 (add_le_add h241 (add_le_add h251 (add_le_add h257 (add_le_add h263 (add_le_add h269 (add_le_add h271 (add_le_add h277 (add_le_add h281 (add_le_add h283 h293))))))))))))))) hUle
private theorem block_300_400_k7q2 : (∑ p ∈ (Finset.Ico 300 400).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (14461783084 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 300 400).filter Nat.Prime, f p) ≤ (14461783084 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 300 400).filter Nat.Prime = ({307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h307 : f 307 ≤ (1068132239 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 307 8 3 57268477496 1752141546 1068132239 (by decide +kernel)) ; have h311 : f 311 ≤ (1049915472 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 311 8 3 57397929142 1763519208 1049915472 (by decide +kernel)) ; have h313 : f 313 ≤ (1041008359 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 313 8 3 57462031926 1769180601 1041008359 (by decide +kernel)) ; have h317 : f 317 ≤ (1023582749 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 317 8 3 57589017760 1780449381 1023582749 (by decide +kernel)) ; have h331 : f 331 ≤ (966403844 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 331 8 3 58021183779 1819340539 966403844 (by decide +kernel)) ; have h337 : f 337 ≤ (943571784 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 337 8 3 58200829334 1835755975 943571784 (by decide +kernel)) ; have h347 : f 347 ≤ (907538171 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 347 8 3 58493247846 1862793601 907538171 (by decide +kernel)) ; have h349 : f 349 ≤ (900617284 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 349 8 3 58550719273 1868154169 900617284 (by decide +kernel)) ; have h353 : f 353 ≤ (887047130 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 353 8 3 58664680633 1878829422 887047130 (by decide +kernel)) ; have h359 : f 359 ≤ (867346034 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 359 8 3 58833223974 1894729532 867346034 (by decide +kernel)) ; have h367 : f 367 ≤ (842233279 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 367 8 3 59053618621 1915724406 842233279 (by decide +kernel)) ; have h373 : f 373 ≤ (824214273 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 373 8 3 59215784395 1931320791 824214273 (by decide +kernel)) ; have h379 : f 379 ≤ (806853837 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 379 8 3 59375362330 1946792233 806853837 (by decide +kernel)) ; have h383 : f 383 ≤ (795629299 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 383 8 3 59480350240 1957038579 795629299 (by decide +kernel)) ; have h389 : f 389 ≤ (779292469 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 389 8 3 59635793915 1972308292 779292469 (by decide +kernel)) ; have h397 : f 397 ≤ (758396861 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 397 8 3 59839363527 1992485884 758396861 (by decide +kernel))
  rw [show (∑ p ∈ ({307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397} : Finset ℕ), f p) = f 307 + (f 311 + (f 313 + (f 317 + (f 331 + (f 337 + (f 347 + (f 349 + (f 353 + (f 359 + (f 367 + (f 373 + (f 379 + (f 383 + (f 389 + (f 397))))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (1068132239 / 1000000000000 : ℝ) + ((1049915472 / 1000000000000 : ℝ) + ((1041008359 / 1000000000000 : ℝ) + ((1023582749 / 1000000000000 : ℝ) + ((966403844 / 1000000000000 : ℝ) + ((943571784 / 1000000000000 : ℝ) + ((907538171 / 1000000000000 : ℝ) + ((900617284 / 1000000000000 : ℝ) + ((887047130 / 1000000000000 : ℝ) + ((867346034 / 1000000000000 : ℝ) + ((842233279 / 1000000000000 : ℝ) + ((824214273 / 1000000000000 : ℝ) + ((806853837 / 1000000000000 : ℝ) + ((795629299 / 1000000000000 : ℝ) + ((779292469 / 1000000000000 : ℝ) + ((758396861 / 1000000000000 : ℝ)))))))))))))))) ≤ (14461783084 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h307 (add_le_add h311 (add_le_add h313 (add_le_add h317 (add_le_add h331 (add_le_add h337 (add_le_add h347 (add_le_add h349 (add_le_add h353 (add_le_add h359 (add_le_add h367 (add_le_add h373 (add_le_add h379 (add_le_add h383 (add_le_add h389 h397))))))))))))))) hUle
private theorem block_400_500_k7q2 : (∑ p ∈ (Finset.Ico 400 500).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (10973314028 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 400 500).filter Nat.Prime, f p) ≤ (10973314028 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 400 500).filter Nat.Prime = ({401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h401 : f 401 ≤ (748310386 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 401 8 3 59939615149 2002498439 748310386 (by decide +kernel)) ; have h409 : f 409 ≤ (728821283 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 409 8 3 60137152834 2022374841 728821283 (by decide +kernel)) ; have h419 : f 419 ≤ (705668198 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 419 8 3 60378711174 2046948949 705668198 (by decide +kernel)) ; have h421 : f 421 ≤ (701190274 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 421 8 3 60426330485 2051828452 701190274 (by decide +kernel)) ; have h431 : f 431 ≤ (679521304 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 431 8 3 60661084119 2076053949 679521304 (by decide +kernel)) ; have h433 : f 433 ≤ (675326514 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 433 8 3 60707380758 2080865204 675326514 (by decide +kernel)) ; have h439 : f 439 ≤ (663007612 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 439 8 3 60844998494 2095232683 663007612 (by decide +kernel)) ; have h443 : f 443 ≤ (655009641 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 443 8 3 60935702750 2104756517 655009641 (by decide +kernel)) ; have h449 : f 449 ≤ (643322007 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 449 8 3 61070235123 2118962010 643322007 (by decide +kernel)) ; have h457 : f 457 ≤ (628290885 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 457 8 3 61246842100 2137755832 628290885 (by decide +kernel)) ; have h461 : f 461 ≤ (621001891 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 461 8 3 61333989765 2147091055 621001891 (by decide +kernel)) ; have h463 : f 463 ≤ (617412149 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 463 8 3 61377280494 2151743479 617412149 (by decide +kernel)) ; have h467 : f 467 ≤ (610339595 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 467 8 3 61463303868 2161018278 610339595 (by decide +kernel)) ; have h479 : f 479 ≤ (589941992 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 479 8 3 61717022181 2188606862 589941992 (by decide +kernel)) ; have h487 : f 487 ≤ (576989932 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 487 8 3 61882661584 2206807649 576989932 (by decide +kernel)) ; have h491 : f 491 ≤ (570697371 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 491 8 3 61964464003 2215851980 570697371 (by decide +kernel)) ; have h499 : f 499 ≤ (558462994 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 499 8 3 62126089093 2233830790 558462994 (by decide +kernel))
  rw [show (∑ p ∈ ({401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499} : Finset ℕ), f p) = f 401 + (f 409 + (f 419 + (f 421 + (f 431 + (f 433 + (f 439 + (f 443 + (f 449 + (f 457 + (f 461 + (f 463 + (f 467 + (f 479 + (f 487 + (f 491 + (f 499)))))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (748310386 / 1000000000000 : ℝ) + ((728821283 / 1000000000000 : ℝ) + ((705668198 / 1000000000000 : ℝ) + ((701190274 / 1000000000000 : ℝ) + ((679521304 / 1000000000000 : ℝ) + ((675326514 / 1000000000000 : ℝ) + ((663007612 / 1000000000000 : ℝ) + ((655009641 / 1000000000000 : ℝ) + ((643322007 / 1000000000000 : ℝ) + ((628290885 / 1000000000000 : ℝ) + ((621001891 / 1000000000000 : ℝ) + ((617412149 / 1000000000000 : ℝ) + ((610339595 / 1000000000000 : ℝ) + ((589941992 / 1000000000000 : ℝ) + ((576989932 / 1000000000000 : ℝ) + ((570697371 / 1000000000000 : ℝ) + ((558462994 / 1000000000000 : ℝ))))))))))))))))) ≤ (10973314028 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h401 (add_le_add h409 (add_le_add h419 (add_le_add h421 (add_le_add h431 (add_le_add h433 (add_le_add h439 (add_le_add h443 (add_le_add h449 (add_le_add h457 (add_le_add h461 (add_le_add h463 (add_le_add h467 (add_le_add h479 (add_le_add h487 (add_le_add h491 h499)))))))))))))))) hUle
private theorem block_500_600_k7q2 : (∑ p ∈ (Finset.Ico 500 600).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (6821903978 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 500 600).filter Nat.Prime, f p) ≤ (6821903978 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 500 600).filter Nat.Prime = ({503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h503 : f 503 ≤ (552515032 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 503 8 3 62205932905 2242766149 552515032 (by decide +kernel)) ; have h509 : f 509 ≤ (543796383 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 509 8 3 62324516468 2256102834 543796383 (by decide +kernel)) ; have h521 : f 521 ≤ (527056511 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 521 9 3 62557500440 2282542442 527056511 (by decide +kernel)) ; have h523 : f 523 ≤ (524353232 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 523 9 3 62595814663 2286919325 524353232 (by decide +kernel)) ; have h541 : f 541 ≤ (501065239 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 541 9 3 62934192811 2325940669 501065239 (by decide +kernel)) ; have h547 : f 547 ≤ (493697374 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 547 9 3 63044488046 2338803112 493697374 (by decide +kernel)) ; have h557 : f 557 ≤ (481826776 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 557 9 3 63225652421 2360084744 481826776 (by decide +kernel)) ; have h563 : f 563 ≤ (474939347 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 563 9 3 63332796304 2372762103 474939347 (by decide +kernel)) ; have h569 : f 569 ≤ (468220604 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 569 9 3 63438804363 2385372088 468220604 (by decide +kernel)) ; have h571 : f 571 ≤ (466017494 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 571 9 3 63473892119 2389560629 466017494 (by decide +kernel)) ; have h577 : f 577 ≤ (459514648 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 577 9 3 63578422687 2402082429 459514648 (by decide +kernel)) ; have h587 : f 587 ≤ (449019513 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 587 9 3 63750248220 2422808287 449019513 (by decide +kernel)) ; have h593 : f 593 ≤ (442919776 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 593 9 3 63851944012 2435159132 442919776 (by decide +kernel)) ; have h599 : f 599 ≤ (436962049 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 599 9 3 63952616003 2447447650 436962049 (by decide +kernel))
  rw [show (∑ p ∈ ({503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599} : Finset ℕ), f p) = f 503 + (f 509 + (f 521 + (f 523 + (f 541 + (f 547 + (f 557 + (f 563 + (f 569 + (f 571 + (f 577 + (f 587 + (f 593 + (f 599))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (552515032 / 1000000000000 : ℝ) + ((543796383 / 1000000000000 : ℝ) + ((527056511 / 1000000000000 : ℝ) + ((524353232 / 1000000000000 : ℝ) + ((501065239 / 1000000000000 : ℝ) + ((493697374 / 1000000000000 : ℝ) + ((481826776 / 1000000000000 : ℝ) + ((474939347 / 1000000000000 : ℝ) + ((468220604 / 1000000000000 : ℝ) + ((466017494 / 1000000000000 : ℝ) + ((459514648 / 1000000000000 : ℝ) + ((449019513 / 1000000000000 : ℝ) + ((442919776 / 1000000000000 : ℝ) + ((436962049 / 1000000000000 : ℝ)))))))))))))) ≤ (6821903978 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h503 (add_le_add h509 (add_le_add h521 (add_le_add h523 (add_le_add h541 (add_le_add h547 (add_le_add h557 (add_le_add h563 (add_le_add h569 (add_le_add h571 (add_le_add h577 (add_le_add h587 (add_le_add h593 h599))))))))))))) hUle
private theorem block_600_700_k7q2 : (∑ p ∈ (Finset.Ico 600 700).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (6349843128 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 600 700).filter Nat.Prime, f p) ≤ (6349843128 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 600 700).filter Nat.Prime = ({601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h601 : f 601 ≤ (435006886 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 601 9 3 63985949368 2451530134 435006886 (by decide +kernel)) ; have h607 : f 607 ≤ (429231287 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 607 9 3 64085287933 2463736998 429231287 (by decide +kernel)) ; have h613 : f 613 ≤ (423587122 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 613 9 3 64183649382 2475883680 423587122 (by decide +kernel)) ; have h617 : f 617 ≤ (419895273 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 617 9 3 64248690261 2483948469 419895273 (by decide +kernel)) ; have h619 : f 619 ≤ (418070171 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 619 9 3 64281052749 2487971060 418070171 (by decide +kernel)) ; have h631 : f 631 ≤ (407401896 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 631 9 3 64473058648 2511971337 407401896 (by decide +kernel)) ; have h641 : f 641 ≤ (398866119 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 641 9 3 64630294593 2531797780 398866119 (by decide +kernel)) ; have h643 : f 643 ≤ (397196037 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 643 9 3 64661447266 2535744466 397196037 (by decide +kernel)) ; have h647 : f 647 ≤ (393891934 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 647 9 3 64723462970 2543619468 393891934 (by decide +kernel)) ; have h653 : f 653 ≤ (389024101 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 653 9 3 64815771318 2555386467 389024101 (by decide +kernel)) ; have h659 : f 659 ≤ (384259410 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 659 9 3 64907235372 2567099530 384259410 (by decide +kernel)) ; have h661 : f 661 ≤ (382693563 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 661 9 3 64937538426 2570992026 382693563 (by decide +kernel)) ; have h673 : f 673 ≤ (373525799 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 673 9 3 65117453329 2594224354 373525799 (by decide +kernel)) ; have h677 : f 677 ≤ (370553930 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 677 9 3 65176712764 2601922366 370553930 (by decide +kernel)) ; have h683 : f 683 ≤ (366172120 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 683 9 3 65264948634 2613426869 366172120 (by decide +kernel)) ; have h691 : f 691 ≤ (360467480 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 691 9 3 65381398283 2628687885 360467480 (by decide +kernel))
  rw [show (∑ p ∈ ({601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691} : Finset ℕ), f p) = f 601 + (f 607 + (f 613 + (f 617 + (f 619 + (f 631 + (f 641 + (f 643 + (f 647 + (f 653 + (f 659 + (f 661 + (f 673 + (f 677 + (f 683 + (f 691))))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (435006886 / 1000000000000 : ℝ) + ((429231287 / 1000000000000 : ℝ) + ((423587122 / 1000000000000 : ℝ) + ((419895273 / 1000000000000 : ℝ) + ((418070171 / 1000000000000 : ℝ) + ((407401896 / 1000000000000 : ℝ) + ((398866119 / 1000000000000 : ℝ) + ((397196037 / 1000000000000 : ℝ) + ((393891934 / 1000000000000 : ℝ) + ((389024101 / 1000000000000 : ℝ) + ((384259410 / 1000000000000 : ℝ) + ((382693563 / 1000000000000 : ℝ) + ((373525799 / 1000000000000 : ℝ) + ((370553930 / 1000000000000 : ℝ) + ((366172120 / 1000000000000 : ℝ) + ((360467480 / 1000000000000 : ℝ)))))))))))))))) ≤ (6349843128 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h601 (add_le_add h607 (add_le_add h613 (add_le_add h617 (add_le_add h619 (add_le_add h631 (add_le_add h641 (add_le_add h643 (add_le_add h647 (add_le_add h653 (add_le_add h659 (add_le_add h661 (add_le_add h673 (add_le_add h677 (add_le_add h683 h691))))))))))))))) hUle
private theorem block_700_800_k7q2 : (∑ p ∈ (Finset.Ico 700 800).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (4547851915 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 700 800).filter Nat.Prime, f p) ≤ (4547851915 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 700 800).filter Nat.Prime = ({701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h701 : f 701 ≤ (353549726 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 701 9 3 65525078928 2647640458 353549726 (by decide +kernel)) ; have h709 : f 709 ≤ (348179053 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 709 9 3 65638555337 2662705391 348179053 (by decide +kernel)) ; have h719 : f 719 ≤ (341661330 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 719 9 3 65778613671 2681417535 341661330 (by decide +kernel)) ; have h727 : f 727 ≤ (336597462 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 727 9 3 65889264893 2696293752 336597462 (by decide +kernel)) ; have h733 : f 733 ≤ (332884067 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 733 9 3 65971457158 2707397274 332884067 (by decide +kernel)) ; have h739 : f 739 ≤ (329240939 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 739 9 3 66052979375 2718455443 329240939 (by decide +kernel)) ; have h743 : f 743 ≤ (326850293 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 743 9 3 66106960632 2725802634 326850293 (by decide +kernel)) ; have h751 : f 751 ≤ (322158033 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 751 9 3 66214056749 2740437921 322158033 (by decide +kernel)) ; have h757 : f 757 ≤ (318714692 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 757 9 3 66293632808 2751363298 318714692 (by decide +kernel)) ; have h761 : f 761 ≤ (316454306 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 761 9 3 66346333884 2758622844 316454306 (by decide +kernel)) ; have h769 : f 769 ≤ (312015769 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 769 9 3 66450910075 2773084924 312015769 (by decide +kernel)) ; have h773 : f 773 ≤ (309836676 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 773 9 3 66502790908 2780287754 309836676 (by decide +kernel)) ; have h787 : f 787 ≤ (302413065 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 787 9 3 66682283091 2805352027 302413065 (by decide +kernel)) ; have h797 : f 797 ≤ (297296504 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 797 9 3 66808547566 2823118842 297296504 (by decide +kernel))
  rw [show (∑ p ∈ ({701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797} : Finset ℕ), f p) = f 701 + (f 709 + (f 719 + (f 727 + (f 733 + (f 739 + (f 743 + (f 751 + (f 757 + (f 761 + (f 769 + (f 773 + (f 787 + (f 797))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (353549726 / 1000000000000 : ℝ) + ((348179053 / 1000000000000 : ℝ) + ((341661330 / 1000000000000 : ℝ) + ((336597462 / 1000000000000 : ℝ) + ((332884067 / 1000000000000 : ℝ) + ((329240939 / 1000000000000 : ℝ) + ((326850293 / 1000000000000 : ℝ) + ((322158033 / 1000000000000 : ℝ) + ((318714692 / 1000000000000 : ℝ) + ((316454306 / 1000000000000 : ℝ) + ((312015769 / 1000000000000 : ℝ) + ((309836676 / 1000000000000 : ℝ) + ((302413065 / 1000000000000 : ℝ) + ((297296504 / 1000000000000 : ℝ)))))))))))))) ≤ (4547851915 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h701 (add_le_add h709 (add_le_add h719 (add_le_add h727 (add_le_add h733 (add_le_add h739 (add_le_add h743 (add_le_add h751 (add_le_add h757 (add_le_add h761 (add_le_add h769 (add_le_add h773 (add_le_add h787 h797))))))))))))) hUle
private theorem block_800_900_k7q2 : (∑ p ∈ (Finset.Ico 800 900).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (4107282617 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 800 900).filter Nat.Prime, f p) ≤ (4107282617 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 800 900).filter Nat.Prime = ({809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h809 : f 809 ≤ (291351185 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 809 9 3 66957990207 2844292530 291351185 (by decide +kernel)) ; have h811 : f 811 ≤ (290380257 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 811 9 3 66982681627 2847806173 290380257 (by decide +kernel)) ; have h821 : f 821 ≤ (285608386 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 821 9 3 67105232459 2865309756 285608386 (by decide +kernel)) ; have h823 : f 823 ≤ (284670254 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 823 9 3 67129563434 2868797657 284670254 (by decide +kernel)) ; have h827 : f 827 ≤ (282809883 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 827 9 3 67178048510 2875760768 282809883 (by decide +kernel)) ; have h829 : f 829 ≤ (281887560 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 829 9 3 67202203181 2879236009 281887560 (by decide +kernel)) ; have h839 : f 839 ≤ (277352902 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 839 9 3 67322109084 2896549671 277352902 (by decide +kernel)) ; have h853 : f 853 ≤ (271212600 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 853 9 3 67487598170 2920616373 271212600 (by decide +kernel)) ; have h857 : f 857 ≤ (269501233 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 857 9 3 67534382105 2927456233 269501233 (by decide +kernel)) ; have h859 : f 859 ≤ (268652531 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 859 9 3 67557692257 2930870177 268652531 (by decide +kernel)) ; have h863 : f 863 ≤ (266968914 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 863 9 3 67604150195 2937686164 266968914 (by decide +kernel)) ; have h877 : f 877 ≤ (261217348 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 877 9 3 67765074209 2961418578 261217348 (by decide +kernel)) ; have h881 : f 881 ≤ (259613241 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 881 9 3 67810580873 2968164415 259613241 (by decide +kernel)) ; have h883 : f 883 ≤ (258817557 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 883 9 3 67833256791 2971531591 258817557 (by decide +kernel)) ; have h887 : f 887 ≤ (257238766 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 887 9 3 67878454967 2978254522 257238766 (by decide +kernel))
  rw [show (∑ p ∈ ({809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887} : Finset ℕ), f p) = f 809 + (f 811 + (f 821 + (f 823 + (f 827 + (f 829 + (f 839 + (f 853 + (f 857 + (f 859 + (f 863 + (f 877 + (f 881 + (f 883 + (f 887)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (291351185 / 1000000000000 : ℝ) + ((290380257 / 1000000000000 : ℝ) + ((285608386 / 1000000000000 : ℝ) + ((284670254 / 1000000000000 : ℝ) + ((282809883 / 1000000000000 : ℝ) + ((281887560 / 1000000000000 : ℝ) + ((277352902 / 1000000000000 : ℝ) + ((271212600 / 1000000000000 : ℝ) + ((269501233 / 1000000000000 : ℝ) + ((268652531 / 1000000000000 : ℝ) + ((266968914 / 1000000000000 : ℝ) + ((261217348 / 1000000000000 : ℝ) + ((259613241 / 1000000000000 : ℝ) + ((258817557 / 1000000000000 : ℝ) + ((257238766 / 1000000000000 : ℝ))))))))))))))) ≤ (4107282617 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h809 (add_le_add h811 (add_le_add h821 (add_le_add h823 (add_le_add h827 (add_le_add h829 (add_le_add h839 (add_le_add h853 (add_le_add h857 (add_le_add h859 (add_le_add h863 (add_le_add h877 (add_le_add h881 (add_le_add h883 h887)))))))))))))) hUle
private theorem block_900_1000_k7q2 : (∑ p ∈ (Finset.Ico 900 1000).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (3276385084 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 900 1000).filter Nat.Prime, f p) ≤ (3276385084 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 900 1000).filter Nat.Prime = ({907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h907 : f 907 ≤ (249588403 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 907 9 3 68101431790 3011644069 249588403 (by decide +kernel)) ; have h911 : f 911 ≤ (248105390 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 911 9 3 68145436768 3018277654 248105390 (by decide +kernel)) ; have h919 : f 919 ≤ (245184608 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 919 9 3 68232870117 3031501278 245184608 (by decide +kernel)) ; have h929 : f 929 ≤ (241616238 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 929 9 3 68341097830 3047950130 241616238 (by decide +kernel)) ; have h937 : f 937 ≤ (238825596 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 937 9 3 68426844654 3061045573 238825596 (by decide +kernel)) ; have h941 : f 941 ≤ (237451073 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 941 9 3 68469443977 3067572330 237451073 (by decide +kernel)) ; have h947 : f 947 ≤ (235414738 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 947 9 3 68533004710 3077336510 235414738 (by decide +kernel)) ; have h953 : f 953 ≤ (233408374 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 953 9 3 68596164101 3087069808 233408374 (by decide +kernel)) ; have h967 : f 967 ≤ (228839939 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 967 9 3 68742003402 3109662361 228839939 (by decide +kernel)) ; have h971 : f 971 ≤ (227562953 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 971 9 3 68783284202 3116087290 227562953 (by decide +kernel)) ; have h977 : f 977 ≤ (225670399 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 977 9 3 68844887741 3125699921 225670399 (by decide +kernel)) ; have h983 : f 983 ≤ (223804861 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 983 9 3 68906114240 3135283081 223804861 (by decide +kernel)) ; have h991 : f 991 ≤ (221358557 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 991 9 3 68987171000 3148015247 221358557 (by decide +kernel)) ; have h997 : f 997 ≤ (219553955 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 997 9 3 69047535472 3157530680 219553955 (by decide +kernel))
  rw [show (∑ p ∈ ({907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997} : Finset ℕ), f p) = f 907 + (f 911 + (f 919 + (f 929 + (f 937 + (f 941 + (f 947 + (f 953 + (f 967 + (f 971 + (f 977 + (f 983 + (f 991 + (f 997))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (249588403 / 1000000000000 : ℝ) + ((248105390 / 1000000000000 : ℝ) + ((245184608 / 1000000000000 : ℝ) + ((241616238 / 1000000000000 : ℝ) + ((238825596 / 1000000000000 : ℝ) + ((237451073 / 1000000000000 : ℝ) + ((235414738 / 1000000000000 : ℝ) + ((233408374 / 1000000000000 : ℝ) + ((228839939 / 1000000000000 : ℝ) + ((227562953 / 1000000000000 : ℝ) + ((225670399 / 1000000000000 : ℝ) + ((223804861 / 1000000000000 : ℝ) + ((221358557 / 1000000000000 : ℝ) + ((219553955 / 1000000000000 : ℝ)))))))))))))) ≤ (3276385084 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h907 (add_le_add h911 (add_le_add h919 (add_le_add h929 (add_le_add h937 (add_le_add h941 (add_le_add h947 (add_le_add h953 (add_le_add h967 (add_le_add h971 (add_le_add h977 (add_le_add h983 (add_le_add h991 h997))))))))))))) hUle
private theorem block_1000_1100_k7q2 : (∑ p ∈ (Finset.Ico 1000 1100).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (3271527540 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 1000 1100).filter Nat.Prime, f p) ≤ (3271527540 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 1000 1100).filter Nat.Prime = ({1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h1009 : f 1009 ≤ (216020005 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1009 9 3 69167182627 3176476034 216020005 (by decide +kernel)) ; have h1013 : f 1013 ≤ (214863782 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1013 9 3 69206749148 3182766092 214863782 (by decide +kernel)) ; have h1019 : f 1019 ≤ (213149359 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1019 9 3 69265807090 3192177939 213149359 (by decide +kernel)) ; have h1021 : f 1021 ≤ (212583125 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1021 9 3 69285415860 3195309061 212583125 (by decide +kernel)) ; have h1031 : f 1031 ≤ (209790369 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1031 10 3 69382844865 3210918871 209790369 (by decide +kernel)) ; have h1033 : f 1033 ≤ (209239433 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1033 10 3 69402224716 3214031735 209239433 (by decide +kernel)) ; have h1039 : f 1039 ≤ (207601519 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1039 10 3 69460139935 3223352292 207601519 (by decide +kernel)) ; have h1049 : f 1049 ≤ (204920361 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1049 10 3 69555926108 3238826948 204920361 (by decide +kernel)) ; have h1051 : f 1051 ≤ (204391295 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1051 10 3 69574973733 3241913015 204391295 (by decide +kernel)) ; have h1061 : f 1061 ≤ (201780970 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1061 10 3 69669671411 3257299494 201780970 (by decide +kernel)) ; have h1063 : f 1063 ≤ (201265804 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1063 10 3 69688503808 3260368077 201265804 (by decide +kernel)) ; have h1069 : f 1069 ≤ (199733845 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1069 10 3 69744789135 3269556544 199733845 (by decide +kernel)) ; have h1087 : f 1087 ≤ (195256587 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1087 10 3 69911768896 3296968304 195256587 (by decide +kernel)) ; have h1091 : f 1091 ≤ (194285117 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1091 10 3 69948499883 3303028912 194285117 (by decide +kernel)) ; have h1093 : f 1093 ≤ (193802505 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1093 10 3 69966814906 3306055050 193802505 (by decide +kernel)) ; have h1097 : f 1097 ≤ (192843464 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1097 10 3 70003344627 3312099032 192843464 (by decide +kernel))
  rw [show (∑ p ∈ ({1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097} : Finset ℕ), f p) = f 1009 + (f 1013 + (f 1019 + (f 1021 + (f 1031 + (f 1033 + (f 1039 + (f 1049 + (f 1051 + (f 1061 + (f 1063 + (f 1069 + (f 1087 + (f 1091 + (f 1093 + (f 1097))))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (216020005 / 1000000000000 : ℝ) + ((214863782 / 1000000000000 : ℝ) + ((213149359 / 1000000000000 : ℝ) + ((212583125 / 1000000000000 : ℝ) + ((209790369 / 1000000000000 : ℝ) + ((209239433 / 1000000000000 : ℝ) + ((207601519 / 1000000000000 : ℝ) + ((204920361 / 1000000000000 : ℝ) + ((204391295 / 1000000000000 : ℝ) + ((201780970 / 1000000000000 : ℝ) + ((201265804 / 1000000000000 : ℝ) + ((199733845 / 1000000000000 : ℝ) + ((195256587 / 1000000000000 : ℝ) + ((194285117 / 1000000000000 : ℝ) + ((193802505 / 1000000000000 : ℝ) + ((192843464 / 1000000000000 : ℝ)))))))))))))))) ≤ (3271527540 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h1009 (add_le_add h1013 (add_le_add h1019 (add_le_add h1021 (add_le_add h1031 (add_le_add h1033 (add_le_add h1039 (add_le_add h1049 (add_le_add h1051 (add_le_add h1061 (add_le_add h1063 (add_le_add h1069 (add_le_add h1087 (add_le_add h1091 (add_le_add h1093 h1097))))))))))))))) hUle
private theorem block_1100_1200_k7q2 : (∑ p ∈ (Finset.Ico 1100 1200).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (2177120790 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 1100 1200).filter Nat.Prime, f p) ≤ (2177120790 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 1100 1200).filter Nat.Prime = ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h1103 : f 1103 ≤ (191420173 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1103 10 3 70057890217 3321144381 191420173 (by decide +kernel)) ; have h1109 : f 1109 ≤ (190014914 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1109 10 3 70112139898 3330165161 190014914 (by decide +kernel)) ; have h1117 : f 1117 ≤ (188168727 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1117 10 3 70184018015 3342154993 188168727 (by decide +kernel)) ; have h1123 : f 1123 ≤ (186804298 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1123 10 3 70237589572 3351119216 186804298 (by decide +kernel)) ; have h1129 : f 1129 ≤ (185456852 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1129 10 3 70290875666 3360059523 185456852 (by decide +kernel)) ; have h1151 : f 1151 ≤ (180656755 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1151 10 3 70483864112 3392639090 180656755 (by decide +kernel)) ; have h1153 : f 1153 ≤ (180231017 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1153 10 3 70501225227 3395585369 180231017 (by decide +kernel)) ; have h1163 : f 1163 ≤ (178128052 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1163 10 3 70587581550 3410278580 178128052 (by decide +kernel)) ; have h1171 : f 1171 ≤ (176475963 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1171 10 3 70656133660 3421987726 176475963 (by decide +kernel)) ; have h1181 : f 1181 ≤ (174447710 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1181 10 3 70741168187 3436568055 174447710 (by decide +kernel)) ; have h1187 : f 1187 ≤ (173249974 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1187 10 3 70791843971 3445286635 173249974 (by decide +kernel)) ; have h1193 : f 1193 ≤ (172066355 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1193 10 3 70842264246 3453983207 172066355 (by decide +kernel))
  rw [show (∑ p ∈ ({1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193} : Finset ℕ), f p) = f 1103 + (f 1109 + (f 1117 + (f 1123 + (f 1129 + (f 1151 + (f 1153 + (f 1163 + (f 1171 + (f 1181 + (f 1187 + (f 1193))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (191420173 / 1000000000000 : ℝ) + ((190014914 / 1000000000000 : ℝ) + ((188168727 / 1000000000000 : ℝ) + ((186804298 / 1000000000000 : ℝ) + ((185456852 / 1000000000000 : ℝ) + ((180656755 / 1000000000000 : ℝ) + ((180231017 / 1000000000000 : ℝ) + ((178128052 / 1000000000000 : ℝ) + ((176475963 / 1000000000000 : ℝ) + ((174447710 / 1000000000000 : ℝ) + ((173249974 / 1000000000000 : ℝ) + ((172066355 / 1000000000000 : ℝ)))))))))))) ≤ (2177120790 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h1103 (add_le_add h1109 (add_le_add h1117 (add_le_add h1123 (add_le_add h1129 (add_le_add h1151 (add_le_add h1153 (add_le_add h1163 (add_le_add h1171 (add_le_add h1181 (add_le_add h1187 h1193))))))))))) hUle
private theorem block_1200_1300_k7q2 : (∑ p ∈ (Finset.Ico 1200 1300).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (2420270560 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 1200 1300).filter Nat.Prime, f p) ≤ (2420270560 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 1200 1300).filter Nat.Prime = ({1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h1201 : f 1201 ≤ (170509749 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1201 10 3 70909098245 3465544690 170509749 (by decide +kernel)) ; have h1213 : f 1213 ≤ (168219926 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1213 10 3 71008519114 3482814953 168219926 (by decide +kernel)) ; have h1217 : f 1217 ≤ (167468411 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1217 10 3 71041440955 3488552708 167468411 (by decide +kernel)) ; have h1223 : f 1223 ≤ (166351943 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1223 10 3 71090621382 3497141690 166351943 (by decide +kernel)) ; have h1229 : f 1229 ≤ (165248252 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1229 10 3 71139561120 3505709628 165248252 (by decide +kernel)) ; have h1231 : f 1231 ≤ (164883159 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1231 10 3 71155821287 3508560958 164883159 (by decide +kernel)) ; have h1237 : f 1237 ≤ (163796184 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1237 10 3 71204443749 3517101079 163796184 (by decide +kernel)) ; have h1249 : f 1249 ≤ (161658940 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1249 10 3 71300985126 3534119409 161658940 (by decide +kernel)) ; have h1259 : f 1259 ≤ (159914367 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1259 10 3 71380730366 3548238999 159914367 (by decide +kernel)) ; have h1277 : f 1277 ≤ (156854763 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1277 10 3 71522688586 3573513677 156854763 (by decide +kernel)) ; have h1279 : f 1279 ≤ (156521039 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1279 10 3 71538338042 3576310948 156521039 (by decide +kernel)) ; have h1283 : f 1283 ≤ (155857253 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1283 10 3 71569563672 3581898937 155857253 (by decide +kernel)) ; have h1289 : f 1289 ≤ (154870633 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1289 10 3 71616220056 3590264614 154870633 (by decide +kernel)) ; have h1291 : f 1291 ≤ (154544151 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1291 10 3 71631723935 3593048844 154544151 (by decide +kernel)) ; have h1297 : f 1297 ≤ (153571790 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1297 10 3 71678091870 3601388621 153571790 (by decide +kernel))
  rw [show (∑ p ∈ ({1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297} : Finset ℕ), f p) = f 1201 + (f 1213 + (f 1217 + (f 1223 + (f 1229 + (f 1231 + (f 1237 + (f 1249 + (f 1259 + (f 1277 + (f 1279 + (f 1283 + (f 1289 + (f 1291 + (f 1297)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (170509749 / 1000000000000 : ℝ) + ((168219926 / 1000000000000 : ℝ) + ((167468411 / 1000000000000 : ℝ) + ((166351943 / 1000000000000 : ℝ) + ((165248252 / 1000000000000 : ℝ) + ((164883159 / 1000000000000 : ℝ) + ((163796184 / 1000000000000 : ℝ) + ((161658940 / 1000000000000 : ℝ) + ((159914367 / 1000000000000 : ℝ) + ((156854763 / 1000000000000 : ℝ) + ((156521039 / 1000000000000 : ℝ) + ((155857253 / 1000000000000 : ℝ) + ((154870633 / 1000000000000 : ℝ) + ((154544151 / 1000000000000 : ℝ) + ((153571790 / 1000000000000 : ℝ))))))))))))))) ≤ (2420270560 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h1201 (add_le_add h1213 (add_le_add h1217 (add_le_add h1223 (add_le_add h1229 (add_le_add h1231 (add_le_add h1237 (add_le_add h1249 (add_le_add h1259 (add_le_add h1277 (add_le_add h1279 (add_le_add h1283 (add_le_add h1289 (add_le_add h1291 h1297)))))))))))))) hUle
private theorem block_1300_1400_k7q2 : (∑ p ∈ (Finset.Ico 1300 1400).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1614677082 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 1300 1400).filter Nat.Prime, f p) ≤ (1614677082 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 1300 1400).filter Nat.Prime = ({1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h1301 : f 1301 ≤ (152929395 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1301 10 3 71708884813 3606937759 152929395 (by decide +kernel)) ; have h1303 : f 1303 ≤ (152609932 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1303 10 3 71724245799 3609709129 152609932 (by decide +kernel)) ; have h1307 : f 1307 ≤ (151974449 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1307 10 3 71754897164 3615245496 151974449 (by decide +kernel)) ; have h1319 : f 1319 ≤ (150095112 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1319 10 3 71846291557 3631803959 150095112 (by decide +kernel)) ; have h1321 : f 1321 ≤ (149785784 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1321 10 3 71861443075 3634556369 149785784 (by decide +kernel)) ; have h1327 : f 1327 ≤ (148864361 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1327 10 3 71906760374 3642801120 148864361 (by decide +kernel)) ; have h1361 : f 1361 ≤ (143822572 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1361 10 3 72159750066 3689173349 143822572 (by decide +kernel)) ; have h1367 : f 1367 ≤ (142963354 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1367 10 3 72203738409 3697296309 142963354 (by decide +kernel)) ; have h1373 : f 1373 ≤ (142112949 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1373 10 3 72247534102 3705401462 142112949 (by decide +kernel)) ; have h1381 : f 1381 ≤ (140992561 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1381 10 3 72305631582 3716180835 140992561 (by decide +kernel)) ; have h1399 : f 1399 ≤ (138526613 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1399 10 3 72435129805 3740320841 138526613 (by decide +kernel))
  rw [show (∑ p ∈ ({1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399} : Finset ℕ), f p) = f 1301 + (f 1303 + (f 1307 + (f 1319 + (f 1321 + (f 1327 + (f 1361 + (f 1367 + (f 1373 + (f 1381 + (f 1399)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (152929395 / 1000000000000 : ℝ) + ((152609932 / 1000000000000 : ℝ) + ((151974449 / 1000000000000 : ℝ) + ((150095112 / 1000000000000 : ℝ) + ((149785784 / 1000000000000 : ℝ) + ((148864361 / 1000000000000 : ℝ) + ((143822572 / 1000000000000 : ℝ) + ((142963354 / 1000000000000 : ℝ) + ((142112949 / 1000000000000 : ℝ) + ((140992561 / 1000000000000 : ℝ) + ((138526613 / 1000000000000 : ℝ))))))))))) ≤ (1614677082 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h1301 (add_le_add h1303 (add_le_add h1307 (add_le_add h1319 (add_le_add h1321 (add_le_add h1327 (add_le_add h1361 (add_le_add h1367 (add_le_add h1373 (add_le_add h1381 h1399)))))))))) hUle
private theorem block_1400_1500_k7q2 : (∑ p ∈ (Finset.Ico 1400 1500).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (2228865639 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 1400 1500).filter Nat.Prime, f p) ≤ (2228865639 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 1400 1500).filter Nat.Prime = ({1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h1409 : f 1409 ≤ (137188569 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1409 10 3 72506355185 3753664875 137188569 (by decide +kernel)) ; have h1423 : f 1423 ≤ (135352361 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1423 10 3 72605226059 3772267222 135352361 (by decide +kernel)) ; have h1427 : f 1427 ≤ (134835498 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1427 10 3 72633296258 3777565353 134835498 (by decide +kernel)) ; have h1429 : f 1429 ≤ (134578341 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1429 10 3 72647301864 3780211634 134578341 (by decide +kernel)) ; have h1433 : f 1433 ≤ (134066555 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1433 10 3 72675254368 3785498646 134066555 (by decide +kernel)) ; have h1439 : f 1439 ≤ (133305140 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1439 10 3 72717037166 3793415347 133305140 (by decide +kernel)) ; have h1447 : f 1447 ≤ (132301450 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1447 10 3 72772477375 3803945320 132301450 (by decide +kernel)) ; have h1451 : f 1451 ≤ (131804478 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1451 10 3 72800082644 3809199390 131804478 (by decide +kernel)) ; have h1453 : f 1453 ≤ (131557197 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1453 10 3 72813856754 3811823710 131557197 (by decide +kernel)) ; have h1459 : f 1459 ≤ (130820133 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1459 10 3 72855065614 3819685850 130820133 (by decide +kernel)) ; have h1471 : f 1471 ≤ (129367174 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1471 10 3 72936977358 3835361782 129367174 (by decide +kernel)) ; have h1481 : f 1481 ≤ (128177485 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1481 10 3 73004728317 3848376280 128177485 (by decide +kernel)) ; have h1483 : f 1483 ≤ (127941809 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1483 10 3 73018223601 3850973902 127941809 (by decide +kernel)) ; have h1487 : f 1487 ≤ (127472690 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1487 10 3 73045159655 3856163896 127472690 (by decide +kernel)) ; have h1489 : f 1489 ≤ (127239241 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1489 10 3 73058600522 3858756276 127239241 (by decide +kernel)) ; have h1493 : f 1493 ≤ (126774548 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1493 10 3 73085428182 3863935817 126774548 (by decide +kernel)) ; have h1499 : f 1499 ≤ (126082970 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1499 10 3 73125535206 3871692136 126082970 (by decide +kernel))
  rw [show (∑ p ∈ ({1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499} : Finset ℕ), f p) = f 1409 + (f 1423 + (f 1427 + (f 1429 + (f 1433 + (f 1439 + (f 1447 + (f 1451 + (f 1453 + (f 1459 + (f 1471 + (f 1481 + (f 1483 + (f 1487 + (f 1489 + (f 1493 + (f 1499)))))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (137188569 / 1000000000000 : ℝ) + ((135352361 / 1000000000000 : ℝ) + ((134835498 / 1000000000000 : ℝ) + ((134578341 / 1000000000000 : ℝ) + ((134066555 / 1000000000000 : ℝ) + ((133305140 / 1000000000000 : ℝ) + ((132301450 / 1000000000000 : ℝ) + ((131804478 / 1000000000000 : ℝ) + ((131557197 / 1000000000000 : ℝ) + ((130820133 / 1000000000000 : ℝ) + ((129367174 / 1000000000000 : ℝ) + ((128177485 / 1000000000000 : ℝ) + ((127941809 / 1000000000000 : ℝ) + ((127472690 / 1000000000000 : ℝ) + ((127239241 / 1000000000000 : ℝ) + ((126774548 / 1000000000000 : ℝ) + ((126082970 / 1000000000000 : ℝ))))))))))))))))) ≤ (2228865639 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h1409 (add_le_add h1423 (add_le_add h1427 (add_le_add h1429 (add_le_add h1433 (add_le_add h1439 (add_le_add h1447 (add_le_add h1451 (add_le_add h1453 (add_le_add h1459 (add_le_add h1471 (add_le_add h1481 (add_le_add h1483 (add_le_add h1487 (add_le_add h1489 (add_le_add h1493 h1499)))))))))))))))) hUle
private theorem block_1500_1600_k7q2 : (∑ p ∈ (Finset.Ico 1500 1600).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1439100517 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 1500 1600).filter Nat.Prime, f p) ≤ (1439100517 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 1500 1600).filter Nat.Prime = ({1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h1511 : f 1511 ≤ (124719157 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1511 10 3 73205269888 3887158345 124719157 (by decide +kernel)) ; have h1523 : f 1523 ≤ (123380572 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1523 10 3 73284373841 3902563260 123380572 (by decide +kernel)) ; have h1531 : f 1531 ≤ (122501871 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1531 10 3 73336764305 3912799509 122501871 (by decide +kernel)) ; have h1543 : f 1543 ≤ (121203878 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1543 10 3 73414838932 3928103868 121203878 (by decide +kernel)) ; have h1549 : f 1549 ≤ (120563740 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1549 10 3 73453648846 3935733730 120563740 (by decide +kernel)) ; have h1553 : f 1553 ≤ (120140210 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1553 10 3 73479438697 3940812099 120140210 (by decide +kernel)) ; have h1559 : f 1559 ≤ (119509704 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1559 10 3 73517999194 3948417404 119509704 (by decide +kernel)) ; have h1567 : f 1567 ≤ (118677852 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1567 10 3 73569182981 3958535082 118677852 (by decide +kernel)) ; have h1571 : f 1571 ≤ (118265660 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1571 10 3 73594676969 3963584236 118265660 (by decide +kernel)) ; have h1579 : f 1579 ≤ (117448637 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1579 10 3 73645470791 3973663297 117448637 (by decide +kernel)) ; have h1583 : f 1583 ≤ (117043765 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1583 10 3 73670771280 3978693252 117043765 (by decide +kernel)) ; have h1597 : f 1597 ≤ (115645471 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1597 10 3 73758822291 3996248240 115645471 (by decide +kernel))
  rw [show (∑ p ∈ ({1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597} : Finset ℕ), f p) = f 1511 + (f 1523 + (f 1531 + (f 1543 + (f 1549 + (f 1553 + (f 1559 + (f 1567 + (f 1571 + (f 1579 + (f 1583 + (f 1597))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (124719157 / 1000000000000 : ℝ) + ((123380572 / 1000000000000 : ℝ) + ((122501871 / 1000000000000 : ℝ) + ((121203878 / 1000000000000 : ℝ) + ((120563740 / 1000000000000 : ℝ) + ((120140210 / 1000000000000 : ℝ) + ((119509704 / 1000000000000 : ℝ) + ((118677852 / 1000000000000 : ℝ) + ((118265660 / 1000000000000 : ℝ) + ((117448637 / 1000000000000 : ℝ) + ((117043765 / 1000000000000 : ℝ) + ((115645471 / 1000000000000 : ℝ)))))))))))) ≤ (1439100517 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h1511 (add_le_add h1523 (add_le_add h1531 (add_le_add h1543 (add_le_add h1549 (add_le_add h1553 (add_le_add h1559 (add_le_add h1567 (add_le_add h1571 (add_le_add h1579 (add_le_add h1583 h1597))))))))))) hUle
private theorem block_1600_1700_k7q2 : (∑ p ∈ (Finset.Ico 1600 1700).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1666675934 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 1600 1700).filter Nat.Prime, f p) ≤ (1666675934 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 1600 1700).filter Nat.Prime = ({1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h1601 : f 1601 ≤ (115251237 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1601 10 3 73783837979 4001249804 115251237 (by decide +kernel)) ; have h1607 : f 1607 ≤ (114664211 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1607 10 3 73821244570 4008740450 114664211 (by decide +kernel)) ; have h1609 : f 1609 ≤ (114469679 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1609 10 3 73833682404 4011234224 114469679 (by decide +kernel)) ; have h1613 : f 1613 ≤ (114082317 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1613 10 3 73858511761 4016217125 114082317 (by decide +kernel)) ; have h1619 : f 1619 ≤ (113505493 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1619 10 3 73895640588 4023679907 113505493 (by decide +kernel)) ; have h1621 : f 1621 ≤ (113314334 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1621 10 3 73907986293 4026164427 113314334 (by decide +kernel)) ; have h1627 : f 1627 ≤ (112744171 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1627 10 3 73944932225 4033608806 112744171 (by decide +kernel)) ; have h1637 : f 1637 ≤ (111804816 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1637 10 3 74006207066 4045985664 111804816 (by decide +kernel)) ; have h1657 : f 1657 ≤ (109966043 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1657 10 3 74127641789 4070626487 109966043 (by decide +kernel)) ; have h1663 : f 1663 ≤ (109424546 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1663 10 3 74163786515 4077989700 109424546 (by decide +kernel)) ; have h1667 : f 1667 ≤ (109066094 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1667 10 3 74187810626 4082891132 109066094 (by decide +kernel)) ; have h1669 : f 1669 ≤ (108887626 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1669 10 3 74199801075 4085339643 108887626 (by decide +kernel)) ; have h1693 : f 1693 ≤ (106784636 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1693 10 3 74342576185 4114608122 106784636 (by decide +kernel)) ; have h1697 : f 1697 ≤ (106440934 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1697 10 3 74366175115 4119465984 106440934 (by decide +kernel)) ; have h1699 : f 1699 ≤ (106269797 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1699 10 3 74377953730 4121892769 106269797 (by decide +kernel))
  rw [show (∑ p ∈ ({1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699} : Finset ℕ), f p) = f 1601 + (f 1607 + (f 1609 + (f 1613 + (f 1619 + (f 1621 + (f 1627 + (f 1637 + (f 1657 + (f 1663 + (f 1667 + (f 1669 + (f 1693 + (f 1697 + (f 1699)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (115251237 / 1000000000000 : ℝ) + ((114664211 / 1000000000000 : ℝ) + ((114469679 / 1000000000000 : ℝ) + ((114082317 / 1000000000000 : ℝ) + ((113505493 / 1000000000000 : ℝ) + ((113314334 / 1000000000000 : ℝ) + ((112744171 / 1000000000000 : ℝ) + ((111804816 / 1000000000000 : ℝ) + ((109966043 / 1000000000000 : ℝ) + ((109424546 / 1000000000000 : ℝ) + ((109066094 / 1000000000000 : ℝ) + ((108887626 / 1000000000000 : ℝ) + ((106784636 / 1000000000000 : ℝ) + ((106440934 / 1000000000000 : ℝ) + ((106269797 / 1000000000000 : ℝ))))))))))))))) ≤ (1666675934 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h1601 (add_le_add h1607 (add_le_add h1609 (add_le_add h1613 (add_le_add h1619 (add_le_add h1621 (add_le_add h1627 (add_le_add h1637 (add_le_add h1657 (add_le_add h1663 (add_le_add h1667 (add_le_add h1669 (add_le_add h1693 (add_le_add h1697 h1699)))))))))))))) hUle
private theorem block_1700_1800_k7q2 : (∑ p ∈ (Finset.Ico 1700 1800).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1223426365 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 1700 1800).filter Nat.Prime, f p) ≤ (1223426365 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 1700 1800).filter Nat.Prime = ({1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h1709 : f 1709 ≤ (105421178 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1709 10 3 74436639611 4134005321 105421178 (by decide +kernel)) ; have h1721 : f 1721 ≤ (104418135 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1721 10 3 74506611092 4148493702 104418135 (by decide +kernel)) ; have h1723 : f 1723 ≤ (104252558 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1723 10 3 74518225557 4150903516 104252558 (by decide +kernel)) ; have h1733 : f 1733 ≤ (103431418 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1733 10 3 74576096414 4162931659 103431418 (by decide +kernel)) ; have h1741 : f 1741 ≤ (102782492 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1741 10 3 74622153193 4172529209 102782492 (by decide +kernel)) ; have h1747 : f 1747 ≤ (102300385 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1747 10 3 74656557118 4179712908 102300385 (by decide +kernel)) ; have h1753 : f 1753 ≤ (101822160 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1753 10 3 74690843097 4186884283 101822160 (by decide +kernel)) ; have h1759 : f 1759 ≤ (101347772 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1759 10 3 74725011938 4194043395 101347772 (by decide +kernel)) ; have h1777 : f 1777 ≤ (99947201 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1777 10 3 74826823568 4215447781 99947201 (by decide +kernel)) ; have h1783 : f 1783 ≤ (99487734 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1783 10 3 74860531755 4222558466 99487734 (by decide +kernel)) ; have h1787 : f 1787 ≤ (99183439 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1787 10 3 74882940929 4227292277 99183439 (by decide +kernel)) ; have h1789 : f 1789 ≤ (99031893 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1789 10 3 74894126715 4229657196 99031893 (by decide +kernel))
  rw [show (∑ p ∈ ({1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789} : Finset ℕ), f p) = f 1709 + (f 1721 + (f 1723 + (f 1733 + (f 1741 + (f 1747 + (f 1753 + (f 1759 + (f 1777 + (f 1783 + (f 1787 + (f 1789))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (105421178 / 1000000000000 : ℝ) + ((104418135 / 1000000000000 : ℝ) + ((104252558 / 1000000000000 : ℝ) + ((103431418 / 1000000000000 : ℝ) + ((102782492 / 1000000000000 : ℝ) + ((102300385 / 1000000000000 : ℝ) + ((101822160 / 1000000000000 : ℝ) + ((101347772 / 1000000000000 : ℝ) + ((99947201 / 1000000000000 : ℝ) + ((99487734 / 1000000000000 : ℝ) + ((99183439 / 1000000000000 : ℝ) + ((99031893 / 1000000000000 : ℝ)))))))))))) ≤ (1223426365 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h1709 (add_le_add h1721 (add_le_add h1723 (add_le_add h1733 (add_le_add h1741 (add_le_add h1747 (add_le_add h1753 (add_le_add h1759 (add_le_add h1777 (add_le_add h1783 (add_le_add h1787 h1789))))))))))) hUle
private theorem block_1800_1900_k7q2 : (∑ p ∈ (Finset.Ico 1800 1900).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1133458295 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 1800 1900).filter Nat.Prime, f p) ≤ (1133458295 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 1800 1900).filter Nat.Prime = ({1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h1801 : f 1801 ≤ (98130926 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1801 10 3 74960979978 4243819034 98130926 (by decide +kernel)) ; have h1811 : f 1811 ≤ (97390847 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1811 10 3 75016351687 4255584566 97390847 (by decide +kernel)) ; have h1823 : f 1823 ≤ (96515356 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1823 10 3 75082395610 4269660408 96515356 (by decide +kernel)) ; have h1831 : f 1831 ≤ (95939195 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1831 10 3 75126183848 4279018579 95939195 (by decide +kernel)) ; have h1847 : f 1847 ≤ (94804481 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1847 10 3 75213189370 4297673789 94804481 (by decide +kernel)) ; have h1861 : f 1861 ≤ (93830426 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1861 10 3 75288703261 4313930922 93830426 (by decide +kernel)) ; have h1867 : f 1867 ≤ (93418236 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1867 10 3 75320892644 4320879540 93418236 (by decide +kernel)) ; have h1871 : f 1871 ≤ (93145171 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1871 10 3 75342294826 4325505750 93145171 (by decide +kernel)) ; have h1873 : f 1873 ≤ (93009154 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1873 10 3 75352978768 4327817001 93009154 (by decide +kernel)) ; have h1877 : f 1877 ≤ (92738143 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1877 10 3 75374312477 4332435804 92738143 (by decide +kernel)) ; have h1879 : f 1879 ≤ (92603147 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1879 10 3 75384962293 4334743360 92603147 (by decide +kernel)) ; have h1889 : f 1889 ≤ (91933213 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1889 10 3 75438041946 4346262762 91933213 (by decide +kernel))
  rw [show (∑ p ∈ ({1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889} : Finset ℕ), f p) = f 1801 + (f 1811 + (f 1823 + (f 1831 + (f 1847 + (f 1861 + (f 1867 + (f 1871 + (f 1873 + (f 1877 + (f 1879 + (f 1889))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (98130926 / 1000000000000 : ℝ) + ((97390847 / 1000000000000 : ℝ) + ((96515356 / 1000000000000 : ℝ) + ((95939195 / 1000000000000 : ℝ) + ((94804481 / 1000000000000 : ℝ) + ((93830426 / 1000000000000 : ℝ) + ((93418236 / 1000000000000 : ℝ) + ((93145171 / 1000000000000 : ℝ) + ((93009154 / 1000000000000 : ℝ) + ((92738143 / 1000000000000 : ℝ) + ((92603147 / 1000000000000 : ℝ) + ((91933213 / 1000000000000 : ℝ)))))))))))) ≤ (1133458295 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h1801 (add_le_add h1811 (add_le_add h1823 (add_le_add h1831 (add_le_add h1847 (add_le_add h1861 (add_le_add h1867 (add_le_add h1871 (add_le_add h1873 (add_le_add h1877 (add_le_add h1879 h1889))))))))))) hUle
private theorem block_1900_2000_k7q2 : (∑ p ∈ (Finset.Ico 1900 2000).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1140958383 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 1900 2000).filter Nat.Prime, f p) ≤ (1140958383 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 1900 2000).filter Nat.Prime = ({1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h1901 : f 1901 ≤ (91140239 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1901 10 3 75501367944 4360045871 91140239 (by decide +kernel)) ; have h1907 : f 1907 ≤ (90748156 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1907 10 3 75532881234 4366921112 90748156 (by decide +kernel)) ; have h1913 : f 1913 ≤ (90358969 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1913 10 3 75564295556 4373785545 90358969 (by decide +kernel)) ; have h1931 : f 1931 ≤ (89208478 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1931 10 3 75657950885 4394314508 89208478 (by decide +kernel)) ; have h1933 : f 1933 ≤ (89082203 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1933 10 3 75668303112 4396589587 89082203 (by decide +kernel)) ; have h1949 : f 1949 ≤ (88082979 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1949 10 3 75750737495 4414748010 88082979 (by decide +kernel)) ; have h1951 : f 1951 ≤ (87959433 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1951 10 3 75760994193 4417012565 87959433 (by decide +kernel)) ; have h1973 : f 1973 ≤ (86619874 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1973 10 3 75873129219 4441846462 86619874 (by decide +kernel)) ; have h1979 : f 1979 ≤ (86260623 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1979 10 3 75903494607 4448595283 86260623 (by decide +kernel)) ; have h1987 : f 1987 ≤ (85785596 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1987 10 3 75943838950 4457577817 85785596 (by decide +kernel)) ; have h1993 : f 1993 ≤ (85432273 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1993 10 3 75973990795 4464302857 85432273 (by decide +kernel)) ; have h1997 : f 1997 ≤ (85198113 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1997 10 3 75994041659 4468780594 85198113 (by decide +kernel)) ; have h1999 : f 1999 ≤ (85081447 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 1999 10 3 76004052041 4471017781 85081447 (by decide +kernel))
  rw [show (∑ p ∈ ({1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999} : Finset ℕ), f p) = f 1901 + (f 1907 + (f 1913 + (f 1931 + (f 1933 + (f 1949 + (f 1951 + (f 1973 + (f 1979 + (f 1987 + (f 1993 + (f 1997 + (f 1999)))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (91140239 / 1000000000000 : ℝ) + ((90748156 / 1000000000000 : ℝ) + ((90358969 / 1000000000000 : ℝ) + ((89208478 / 1000000000000 : ℝ) + ((89082203 / 1000000000000 : ℝ) + ((88082979 / 1000000000000 : ℝ) + ((87959433 / 1000000000000 : ℝ) + ((86619874 / 1000000000000 : ℝ) + ((86260623 / 1000000000000 : ℝ) + ((85785596 / 1000000000000 : ℝ) + ((85432273 / 1000000000000 : ℝ) + ((85198113 / 1000000000000 : ℝ) + ((85081447 / 1000000000000 : ℝ))))))))))))) ≤ (1140958383 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h1901 (add_le_add h1907 (add_le_add h1913 (add_le_add h1931 (add_le_add h1933 (add_le_add h1949 (add_le_add h1951 (add_le_add h1973 (add_le_add h1979 (add_le_add h1987 (add_le_add h1993 (add_le_add h1997 h1999)))))))))))) hUle
private theorem block_2000_2100_k7q2 : (∑ p ∈ (Finset.Ico 2000 2100).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1148444096 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 2000 2100).filter Nat.Prime, f p) ≤ (1148444096 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 2000 2100).filter Nat.Prime = ({2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h2003 : f 2003 ≤ (84848939 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2003 10 3 76024042808 4475488800 84848939 (by decide +kernel)) ; have h2011 : f 2011 ≤ (84387190 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2011 10 3 76063904907 4484417464 84387190 (by decide +kernel)) ; have h2017 : f 2017 ≤ (84043710 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2017 10 3 76093697600 4491102314 84043710 (by decide +kernel)) ; have h2027 : f 2027 ≤ (83476563 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2027 10 3 76143155787 4502221673 83476563 (by decide +kernel)) ; have h2029 : f 2029 ≤ (83363924 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2029 10 3 76153018154 4504442251 83363924 (by decide +kernel)) ; have h2039 : f 2039 ≤ (82804632 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2039 10 3 76202184694 4515528761 82804632 (by decide +kernel)) ; have h2053 : f 2053 ≤ (82032357 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2053 11 3 76270574197 4531004303 82032357 (by decide +kernel)) ; have h2063 : f 2063 ≤ (81488315 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2063 11 3 76319165158 4542025979 81488315 (by decide +kernel)) ; have h2069 : f 2069 ≤ (81164864 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2069 11 3 76348206804 4548626166 81164864 (by decide +kernel)) ; have h2081 : f 2081 ≤ (80524551 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2081 11 3 76406038291 4561797891 80524551 (by decide +kernel)) ; have h2083 : f 2083 ≤ (80418677 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2083 11 3 76415644440 4563989482 80418677 (by decide +kernel)) ; have h2087 : f 2087 ≤ (80207646 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2087 11 3 76434829098 4568369512 80207646 (by decide +kernel)) ; have h2089 : f 2089 ≤ (80102488 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2089 11 3 76444407642 4570557952 80102488 (by decide +kernel)) ; have h2099 : f 2099 ≤ (79580240 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2099 11 3 76492163225 4581484475 79580240 (by decide +kernel))
  rw [show (∑ p ∈ ({2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099} : Finset ℕ), f p) = f 2003 + (f 2011 + (f 2017 + (f 2027 + (f 2029 + (f 2039 + (f 2053 + (f 2063 + (f 2069 + (f 2081 + (f 2083 + (f 2087 + (f 2089 + (f 2099))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (84848939 / 1000000000000 : ℝ) + ((84387190 / 1000000000000 : ℝ) + ((84043710 / 1000000000000 : ℝ) + ((83476563 / 1000000000000 : ℝ) + ((83363924 / 1000000000000 : ℝ) + ((82804632 / 1000000000000 : ℝ) + ((82032357 / 1000000000000 : ℝ) + ((81488315 / 1000000000000 : ℝ) + ((81164864 / 1000000000000 : ℝ) + ((80524551 / 1000000000000 : ℝ) + ((80418677 / 1000000000000 : ℝ) + ((80207646 / 1000000000000 : ℝ) + ((80102488 / 1000000000000 : ℝ) + ((79580240 / 1000000000000 : ℝ)))))))))))))) ≤ (1148444096 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h2003 (add_le_add h2011 (add_le_add h2017 (add_le_add h2027 (add_le_add h2029 (add_le_add h2039 (add_le_add h2053 (add_le_add h2063 (add_le_add h2069 (add_le_add h2081 (add_le_add h2083 (add_le_add h2087 (add_le_add h2089 h2099))))))))))))) hUle
private theorem block_2100_2200_k7q2 : (∑ p ∈ (Finset.Ico 2100 2200).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (775196324 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 2100 2200).filter Nat.Prime, f p) ≤ (775196324 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 2100 2200).filter Nat.Prime = ({2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h2111 : f 2111 ≤ (78961233 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2111 11 3 76549170505 4594562003 78961233 (by decide +kernel)) ; have h2113 : f 2113 ≤ (78858870 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2113 11 3 76558640203 4596737973 78858870 (by decide +kernel)) ; have h2129 : f 2129 ≤ (78048126 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2129 11 3 76634076676 4614108798 78048126 (by decide +kernel)) ; have h2131 : f 2131 ≤ (77947791 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2131 11 3 76643466348 4616275555 77947791 (by decide +kernel)) ; have h2137 : f 2137 ≤ (77648116 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2137 11 3 76671582580 4622769732 77648116 (by decide +kernel)) ; have h2141 : f 2141 ≤ (77449432 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2141 11 3 76690282913 4627094120 77449432 (by decide +kernel)) ; have h2143 : f 2143 ≤ (77350418 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2143 11 3 76699619982 4629254799 77350418 (by decide +kernel)) ; have h2153 : f 2153 ≤ (76858598 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2153 11 3 76746175001 4640043103 76858598 (by decide +kernel)) ; have h2161 : f 2161 ≤ (76469004 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2161 11 3 76783263592 4648655719 76469004 (by decide +kernel)) ; have h2179 : f 2179 ≤ (75604736 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2179 11 3 76866213376 4667976006 75604736 (by decide +kernel))
  rw [show (∑ p ∈ ({2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179} : Finset ℕ), f p) = f 2111 + (f 2113 + (f 2129 + (f 2131 + (f 2137 + (f 2141 + (f 2143 + (f 2153 + (f 2161 + (f 2179))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (78961233 / 1000000000000 : ℝ) + ((78858870 / 1000000000000 : ℝ) + ((78048126 / 1000000000000 : ℝ) + ((77947791 / 1000000000000 : ℝ) + ((77648116 / 1000000000000 : ℝ) + ((77449432 / 1000000000000 : ℝ) + ((77350418 / 1000000000000 : ℝ) + ((76858598 / 1000000000000 : ℝ) + ((76469004 / 1000000000000 : ℝ) + ((75604736 / 1000000000000 : ℝ)))))))))) ≤ (775196324 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h2111 (add_le_add h2113 (add_le_add h2129 (add_le_add h2131 (add_le_add h2137 (add_le_add h2141 (add_le_add h2143 (add_le_add h2153 (add_le_add h2161 h2179))))))))) hUle
private theorem block_2200_2300_k7q2 : (∑ p ∈ (Finset.Ico 2200 2300).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1084271025 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 2200 2300).filter Nat.Prime, f p) ≤ (1084271025 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 2200 2300).filter Nat.Prime = ({2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h2203 : f 2203 ≤ (74478237 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2203 11 3 76975753495 4693612681 74478237 (by decide +kernel)) ; have h2207 : f 2207 ≤ (74293294 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2207 11 3 76993894089 4697871858 74293294 (by decide +kernel)) ; have h2213 : f 2213 ≤ (74017357 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2213 11 3 77021043427 4704253394 74017357 (by decide +kernel)) ; have h2221 : f 2221 ≤ (73652174 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2221 11 3 77057128266 4712748667 73652174 (by decide +kernel)) ; have h2237 : f 2237 ≤ (72931039 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2237 11 3 77128909642 4729693436 72931039 (by decide +kernel)) ; have h2239 : f 2239 ≤ (72841752 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2239 11 3 77137846193 4731807265 72841752 (by decide +kernel)) ; have h2243 : f 2243 ≤ (72663740 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2243 11 3 77155695372 4736032094 72663740 (by decide +kernel)) ; have h2251 : f 2251 ≤ (72309954 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2251 11 3 77191298436 4744470465 72309954 (by decide +kernel)) ; have h2267 : f 2267 ≤ (71611207 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2267 11 3 77262126532 4761302342 71611207 (by decide +kernel)) ; have h2269 : f 2269 ≤ (71524681 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2269 11 3 77270944875 4763402145 71524681 (by decide +kernel)) ; have h2273 : f 2273 ≤ (71352166 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2273 11 3 77288558265 4767598976 71352166 (by decide +kernel)) ; have h2281 : f 2281 ≤ (71009278 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2281 11 3 77323692250 4775981574 71009278 (by decide +kernel)) ; have h2287 : f 2287 ≤ (70753968 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2287 11 3 77349961967 4782258880 70753968 (by decide +kernel)) ; have h2293 : f 2293 ≤ (70500233 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2293 11 3 77376162855 4788527957 70500233 (by decide +kernel)) ; have h2297 : f 2297 ≤ (70331945 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2297 11 3 77393592054 4792702786 70331945 (by decide +kernel))
  rw [show (∑ p ∈ ({2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297} : Finset ℕ), f p) = f 2203 + (f 2207 + (f 2213 + (f 2221 + (f 2237 + (f 2239 + (f 2243 + (f 2251 + (f 2267 + (f 2269 + (f 2273 + (f 2281 + (f 2287 + (f 2293 + (f 2297)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (74478237 / 1000000000000 : ℝ) + ((74293294 / 1000000000000 : ℝ) + ((74017357 / 1000000000000 : ℝ) + ((73652174 / 1000000000000 : ℝ) + ((72931039 / 1000000000000 : ℝ) + ((72841752 / 1000000000000 : ℝ) + ((72663740 / 1000000000000 : ℝ) + ((72309954 / 1000000000000 : ℝ) + ((71611207 / 1000000000000 : ℝ) + ((71524681 / 1000000000000 : ℝ) + ((71352166 / 1000000000000 : ℝ) + ((71009278 / 1000000000000 : ℝ) + ((70753968 / 1000000000000 : ℝ) + ((70500233 / 1000000000000 : ℝ) + ((70331945 / 1000000000000 : ℝ))))))))))))))) ≤ (1084271025 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h2203 (add_le_add h2207 (add_le_add h2213 (add_le_add h2221 (add_le_add h2237 (add_le_add h2239 (add_le_add h2243 (add_le_add h2251 (add_le_add h2267 (add_le_add h2269 (add_le_add h2273 (add_le_add h2281 (add_le_add h2287 (add_le_add h2293 h2297)))))))))))))) hUle
private theorem block_2300_2400_k7q2 : (∑ p ∈ (Finset.Ico 2300 2400).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (1017526988 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 2300 2400).filter Nat.Prime, f p) ≤ (1017526988 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 2300 2400).filter Nat.Prime = ({2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h2309 : f 2309 ≤ (69831204 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2309 11 3 77445698120 4805205510 69831204 (by decide +kernel)) ; have h2311 : f 2311 ≤ (69748344 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2311 11 3 77454356130 4807286136 69748344 (by decide +kernel)) ; have h2333 : f 2333 ≤ (68847926 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2333 11 3 77549102747 4830113870 68847926 (by decide +kernel)) ; have h2339 : f 2339 ≤ (68605823 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2339 11 3 77574787693 4836320915 68605823 (by decide +kernel)) ; have h2341 : f 2341 ≤ (68525448 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2341 11 3 77583334702 4838388161 68525448 (by decide +kernel)) ; have h2347 : f 2347 ≤ (68285290 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2347 11 3 77608931985 4844584605 68285290 (by decide +kernel)) ; have h2351 : f 2351 ≤ (68125988 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2351 11 3 77625960512 4848711168 68125988 (by decide +kernel)) ; have h2357 : f 2357 ≤ (67888231 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2357 11 3 77651449056 4854894437 67888231 (by decide +kernel)) ; have h2371 : f 2371 ≤ (67338981 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2371 11 3 77710670888 4869291529 67338981 (by decide +kernel)) ; have h2377 : f 2377 ≤ (67105923 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2377 11 3 77735944701 4875448697 67105923 (by decide +kernel)) ; have h2381 : f 2381 ≤ (66951322 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2381 11 3 77752758492 4879549159 66951322 (by decide +kernel)) ; have h2383 : f 2383 ≤ (66874250 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2383 11 3 77761154798 4881598098 66874250 (by decide +kernel)) ; have h2389 : f 2389 ≤ (66643950 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2389 11 3 77786301500 4887739763 66643950 (by decide +kernel)) ; have h2393 : f 2393 ≤ (66491173 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2393 11 3 77803030906 4891829923 66491173 (by decide +kernel)) ; have h2399 : f 2399 ≤ (66263135 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2399 11 3 77828072655 4897958758 66263135 (by decide +kernel))
  rw [show (∑ p ∈ ({2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399} : Finset ℕ), f p) = f 2309 + (f 2311 + (f 2333 + (f 2339 + (f 2341 + (f 2347 + (f 2351 + (f 2357 + (f 2371 + (f 2377 + (f 2381 + (f 2383 + (f 2389 + (f 2393 + (f 2399)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (69831204 / 1000000000000 : ℝ) + ((69748344 / 1000000000000 : ℝ) + ((68847926 / 1000000000000 : ℝ) + ((68605823 / 1000000000000 : ℝ) + ((68525448 / 1000000000000 : ℝ) + ((68285290 / 1000000000000 : ℝ) + ((68125988 / 1000000000000 : ℝ) + ((67888231 / 1000000000000 : ℝ) + ((67338981 / 1000000000000 : ℝ) + ((67105923 / 1000000000000 : ℝ) + ((66951322 / 1000000000000 : ℝ) + ((66874250 / 1000000000000 : ℝ) + ((66643950 / 1000000000000 : ℝ) + ((66491173 / 1000000000000 : ℝ) + ((66263135 / 1000000000000 : ℝ))))))))))))))) ≤ (1017526988 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h2309 (add_le_add h2311 (add_le_add h2333 (add_le_add h2339 (add_le_add h2341 (add_le_add h2347 (add_le_add h2351 (add_le_add h2357 (add_le_add h2371 (add_le_add h2377 (add_le_add h2381 (add_le_add h2383 (add_le_add h2389 (add_le_add h2393 h2399)))))))))))))) hUle
private theorem block_2400_2500_k7q2 : (∑ p ∈ (Finset.Ico 2400 2500).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (645601120 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 2400 2500).filter Nat.Prime, f p) ≤ (645601120 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 2400 2500).filter Nat.Prime = ({2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h2411 : f 2411 ≤ (65811073 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2411 11 3 77877968809 4910193478 65811073 (by decide +kernel)) ; have h2417 : f 2417 ≤ (65587028 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2417 11 3 77902823834 4916299421 65587028 (by decide +kernel)) ; have h2423 : f 2423 ≤ (65364291 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2423 11 3 77927617235 4922397789 65364291 (by decide +kernel)) ; have h2437 : f 2437 ≤ (64849602 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2437 11 3 77985230563 4936598018 64849602 (by decide +kernel)) ; have h2441 : f 2441 ≤ (64703827 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2441 11 3 78001630731 4940647730 64703827 (by decide +kernel)) ; have h2447 : f 2447 ≤ (64486219 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2447 11 3 78026180662 4946716082 64486219 (by decide +kernel)) ; have h2459 : f 2459 ≤ (64054761 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2459 11 3 78075100449 4958830507 64054761 (by decide +kernel)) ; have h2467 : f 2467 ≤ (63769872 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2467 11 3 78107581193 4966890375 63769872 (by decide +kernel)) ; have h2473 : f 2473 ≤ (63557633 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2473 11 3 78131872702 4972926703 63557633 (by decide +kernel)) ; have h2477 : f 2477 ≤ (63416814 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2477 11 3 78148034322 4976946855 63416814 (by decide +kernel))
  rw [show (∑ p ∈ ({2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477} : Finset ℕ), f p) = f 2411 + (f 2417 + (f 2423 + (f 2437 + (f 2441 + (f 2447 + (f 2459 + (f 2467 + (f 2473 + (f 2477))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (65811073 / 1000000000000 : ℝ) + ((65587028 / 1000000000000 : ℝ) + ((65364291 / 1000000000000 : ℝ) + ((64849602 / 1000000000000 : ℝ) + ((64703827 / 1000000000000 : ℝ) + ((64486219 / 1000000000000 : ℝ) + ((64054761 / 1000000000000 : ℝ) + ((63769872 / 1000000000000 : ℝ) + ((63557633 / 1000000000000 : ℝ) + ((63416814 / 1000000000000 : ℝ)))))))))) ≤ (645601120 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h2411 (add_le_add h2417 (add_le_add h2423 (add_le_add h2437 (add_le_add h2441 (add_le_add h2447 (add_le_add h2459 (add_le_add h2467 (add_le_add h2473 h2477))))))))) hUle
private theorem block_2500_2600_k7q2 : (∑ p ∈ (Finset.Ico 2500 2600).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (670211380 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 2500 2600).filter Nat.Prime, f p) ≤ (670211380 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 2500 2600).filter Nat.Prime = ({2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h2503 : f 2503 ≤ (62514424 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2503 11 3 78252452942 5002999100 62514424 (by decide +kernel)) ; have h2521 : f 2521 ≤ (61902545 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2521 11 3 78324109300 5020956084 61902545 (by decide +kernel)) ; have h2531 : f 2531 ≤ (61567048 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2531 11 3 78363697633 5030904491 61567048 (by decide +kernel)) ; have h2539 : f 2539 ≤ (61300895 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2539 11 3 78395255845 5038849074 61300895 (by decide +kernel)) ; have h2543 : f 2543 ≤ (61168560 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2543 11 3 78410997682 5042816673 61168560 (by decide +kernel)) ; have h2549 : f 2549 ≤ (60970976 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2549 11 3 78434564072 5048762224 60970976 (by decide +kernel)) ; have h2551 : f 2551 ≤ (60905359 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2551 11 3 78442407210 5050742519 60905359 (by decide +kernel)) ; have h2557 : f 2557 ≤ (60709233 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2557 11 3 78465899781 5056678751 60709233 (by decide +kernel)) ; have h2579 : f 2579 ≤ (59999315 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2579 11 3 78551570088 5078385570 59999315 (by decide +kernel)) ; have h2591 : f 2591 ≤ (59618080 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2591 11 3 78597991835 5090186637 59618080 (by decide +kernel)) ; have h2593 : f 2593 ≤ (59554945 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2593 11 3 78605707885 5092150822 59554945 (by decide +kernel))
  rw [show (∑ p ∈ ({2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593} : Finset ℕ), f p) = f 2503 + (f 2521 + (f 2531 + (f 2539 + (f 2543 + (f 2549 + (f 2551 + (f 2557 + (f 2579 + (f 2591 + (f 2593)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (62514424 / 1000000000000 : ℝ) + ((61902545 / 1000000000000 : ℝ) + ((61567048 / 1000000000000 : ℝ) + ((61300895 / 1000000000000 : ℝ) + ((61168560 / 1000000000000 : ℝ) + ((60970976 / 1000000000000 : ℝ) + ((60905359 / 1000000000000 : ℝ) + ((60709233 / 1000000000000 : ℝ) + ((59999315 / 1000000000000 : ℝ) + ((59618080 / 1000000000000 : ℝ) + ((59554945 / 1000000000000 : ℝ))))))))))) ≤ (670211380 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h2503 (add_le_add h2521 (add_le_add h2531 (add_le_add h2539 (add_le_add h2543 (add_le_add h2549 (add_le_add h2551 (add_le_add h2557 (add_le_add h2579 (add_le_add h2591 h2593)))))))))) hUle
private theorem block_2600_2700_k7q2 : (∑ p ∈ (Finset.Ico 2600 2700).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (862578669 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 2600 2700).filter Nat.Prime, f p) ≤ (862578669 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 2600 2700).filter Nat.Prime = ({2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h2609 : f 2609 ≤ (59053983 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2609 11 3 78667222882 5107837115 59053983 (by decide +kernel)) ; have h2617 : f 2617 ≤ (58806213 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2617 11 3 78697839056 5115662224 58806213 (by decide +kernel)) ; have h2621 : f 2621 ≤ (58682997 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2621 11 3 78713112064 5119570294 58682997 (by decide +kernel)) ; have h2633 : f 2633 ≤ (58316001 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2633 11 3 78758791627 5131276644 58316001 (by decide +kernel)) ; have h2647 : f 2647 ≤ (57892801 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2647 11 3 78811822055 5144900387 57892801 (by decide +kernel)) ; have h2657 : f 2657 ≤ (57593737 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2657 11 3 78849529491 5154609587 57593737 (by decide +kernel)) ; have h2659 : f 2659 ≤ (57534243 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2659 11 3 78857053946 5156549233 57534243 (by decide +kernel)) ; have h2663 : f 2663 ≤ (57415572 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2663 11 3 78872085892 5160426338 57415572 (by decide +kernel)) ; have h2671 : f 2671 ≤ (57179488 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2671 11 3 78902082166 5168171823 57179488 (by decide +kernel)) ; have h2677 : f 2677 ≤ (57003518 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2677 11 3 78924520471 5173973328 57003518 (by decide +kernel)) ; have h2683 : f 2683 ≤ (56828478 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2683 11 3 78946908540 5179768334 56828478 (by decide +kernel)) ; have h2687 : f 2687 ≤ (56712297 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2687 11 3 78961806123 5183628073 56712297 (by decide +kernel)) ; have h2689 : f 2689 ≤ (56654359 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2689 11 3 78969246600 5185556864 56654359 (by decide +kernel)) ; have h2693 : f 2693 ≤ (56538789 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2693 11 3 78984110965 5189412298 56538789 (by decide +kernel)) ; have h2699 : f 2699 ≤ (56366193 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2699 11 3 79006366168 5195190083 56366193 (by decide +kernel))
  rw [show (∑ p ∈ ({2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699} : Finset ℕ), f p) = f 2609 + (f 2617 + (f 2621 + (f 2633 + (f 2647 + (f 2657 + (f 2659 + (f 2663 + (f 2671 + (f 2677 + (f 2683 + (f 2687 + (f 2689 + (f 2693 + (f 2699)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (59053983 / 1000000000000 : ℝ) + ((58806213 / 1000000000000 : ℝ) + ((58682997 / 1000000000000 : ℝ) + ((58316001 / 1000000000000 : ℝ) + ((57892801 / 1000000000000 : ℝ) + ((57593737 / 1000000000000 : ℝ) + ((57534243 / 1000000000000 : ℝ) + ((57415572 / 1000000000000 : ℝ) + ((57179488 / 1000000000000 : ℝ) + ((57003518 / 1000000000000 : ℝ) + ((56828478 / 1000000000000 : ℝ) + ((56712297 / 1000000000000 : ℝ) + ((56654359 / 1000000000000 : ℝ) + ((56538789 / 1000000000000 : ℝ) + ((56366193 / 1000000000000 : ℝ))))))))))))))) ≤ (862578669 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h2609 (add_le_add h2617 (add_le_add h2621 (add_le_add h2633 (add_le_add h2647 (add_le_add h2657 (add_le_add h2659 (add_le_add h2663 (add_le_add h2671 (add_le_add h2677 (add_le_add h2683 (add_le_add h2687 (add_le_add h2689 (add_le_add h2693 h2699)))))))))))))) hUle
private theorem block_2700_2800_k7q2 : (∑ p ∈ (Finset.Ico 2700 2800).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (769956584 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 2700 2800).filter Nat.Prime, f p) ≤ (769956584 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 2700 2800).filter Nat.Prime = ({2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h2707 : f 2707 ≤ (56137470 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2707 11 3 79035962935 5202883815 56137470 (by decide +kernel)) ; have h2711 : f 2711 ≤ (56023706 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2711 11 3 79050728535 5206726418 56023706 (by decide +kernel)) ; have h2713 : f 2713 ≤ (55966972 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2713 11 3 79058103167 5208646657 55966972 (by decide +kernel)) ; have h2719 : f 2719 ≤ (55797363 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2719 11 3 79080194487 5214403129 55797363 (by decide +kernel)) ; have h2729 : f 2729 ≤ (55516638 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2729 11 3 79116905250 5223983154 55516638 (by decide +kernel)) ; have h2731 : f 2731 ≤ (55460785 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2731 11 3 79124231258 5225897052 55460785 (by decide +kernel)) ; have h2741 : f 2741 ≤ (55182960 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2741 11 3 79160781008 5235456045 55182960 (by decide +kernel)) ; have h2749 : f 2749 ≤ (54962419 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2749 11 3 79189924929 5243090691 54962419 (by decide +kernel)) ; have h2753 : f 2753 ≤ (54852716 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2753 11 3 79204465099 5246903848 54852716 (by decide +kernel)) ; have h2767 : f 2767 ≤ (54471704 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2767 11 3 79255189849 5260228131 54471704 (by decide +kernel)) ; have h2777 : f 2777 ≤ (54202329 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2777 11 3 79291264927 5269724850 54202329 (by decide +kernel)) ; have h2789 : f 2789 ≤ (53882090 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2789 11 3 79334383934 5281098370 53882090 (by decide +kernel)) ; have h2791 : f 2791 ≤ (53829033 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2791 11 3 79341552394 5282991576 53829033 (by decide +kernel)) ; have h2797 : f 2797 ≤ (53670399 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2797 11 3 79363026992 5288667128 53670399 (by decide +kernel))
  rw [show (∑ p ∈ ({2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797} : Finset ℕ), f p) = f 2707 + (f 2711 + (f 2713 + (f 2719 + (f 2729 + (f 2731 + (f 2741 + (f 2749 + (f 2753 + (f 2767 + (f 2777 + (f 2789 + (f 2791 + (f 2797))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (56137470 / 1000000000000 : ℝ) + ((56023706 / 1000000000000 : ℝ) + ((55966972 / 1000000000000 : ℝ) + ((55797363 / 1000000000000 : ℝ) + ((55516638 / 1000000000000 : ℝ) + ((55460785 / 1000000000000 : ℝ) + ((55182960 / 1000000000000 : ℝ) + ((54962419 / 1000000000000 : ℝ) + ((54852716 / 1000000000000 : ℝ) + ((54471704 / 1000000000000 : ℝ) + ((54202329 / 1000000000000 : ℝ) + ((53882090 / 1000000000000 : ℝ) + ((53829033 / 1000000000000 : ℝ) + ((53670399 / 1000000000000 : ℝ)))))))))))))) ≤ (769956584 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h2707 (add_le_add h2711 (add_le_add h2713 (add_le_add h2719 (add_le_add h2729 (add_le_add h2731 (add_le_add h2741 (add_le_add h2749 (add_le_add h2753 (add_le_add h2767 (add_le_add h2777 (add_le_add h2789 (add_le_add h2791 h2797))))))))))))) hUle
private theorem block_2800_2900_k7q2 : (∑ p ∈ (Finset.Ico 2800 2900).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (628559217 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 2800 2900).filter Nat.Prime, f p) ≤ (628559217 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 2800 2900).filter Nat.Prime = ({2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h2801 : f 2801 ≤ (53565090 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2801 11 3 79377317814 5292447448 53565090 (by decide +kernel)) ; have h2803 : f 2803 ≤ (53512568 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2803 11 3 79384455574 5294336596 53512568 (by decide +kernel)) ; have h2819 : f 2819 ≤ (53095563 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2819 11 3 79441374980 5309425580 53095563 (by decide +kernel)) ; have h2833 : f 2833 ≤ (52735245 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2833 11 3 79490915073 5322593352 52735245 (by decide +kernel)) ; have h2837 : f 2837 ≤ (52633068 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2837 11 3 79505024425 5326349594 52633068 (by decide +kernel)) ; have h2843 : f 2843 ≤ (52480440 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2843 11 3 79526151196 5331978994 52480440 (by decide +kernel)) ; have h2851 : f 2851 ≤ (52278116 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2851 11 3 79554250973 5339475629 52278116 (by decide +kernel)) ; have h2857 : f 2857 ≤ (52127251 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2857 11 3 79575274109 5345091205 52127251 (by decide +kernel)) ; have h2861 : f 2861 ≤ (52027090 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2861 11 3 79589265020 5348831648 52027090 (by decide +kernel)) ; have h2879 : f 2879 ≤ (51580432 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2879 11 3 79651983007 5365631370 51580432 (by decide +kernel)) ; have h2887 : f 2887 ≤ (51384028 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2887 11 3 79679731903 5373081052 51384028 (by decide +kernel)) ; have h2897 : f 2897 ≤ (51140326 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2897 11 3 79714310091 5382378656 51140326 (by decide +kernel))
  rw [show (∑ p ∈ ({2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897} : Finset ℕ), f p) = f 2801 + (f 2803 + (f 2819 + (f 2833 + (f 2837 + (f 2843 + (f 2851 + (f 2857 + (f 2861 + (f 2879 + (f 2887 + (f 2897))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (53565090 / 1000000000000 : ℝ) + ((53512568 / 1000000000000 : ℝ) + ((53095563 / 1000000000000 : ℝ) + ((52735245 / 1000000000000 : ℝ) + ((52633068 / 1000000000000 : ℝ) + ((52480440 / 1000000000000 : ℝ) + ((52278116 / 1000000000000 : ℝ) + ((52127251 / 1000000000000 : ℝ) + ((52027090 / 1000000000000 : ℝ) + ((51580432 / 1000000000000 : ℝ) + ((51384028 / 1000000000000 : ℝ) + ((51140326 / 1000000000000 : ℝ)))))))))))) ≤ (628559217 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h2801 (add_le_add h2803 (add_le_add h2819 (add_le_add h2833 (add_le_add h2837 (add_le_add h2843 (add_le_add h2851 (add_le_add h2857 (add_le_add h2861 (add_le_add h2879 (add_le_add h2887 h2897))))))))))) hUle
private theorem block_2900_3000_k7q2 : (∑ p ∈ (Finset.Ico 2900 3000).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (549778069 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 2900 3000).filter Nat.Prime, f p) ≤ (549778069 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 2900 3000).filter Nat.Prime = ({2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h2903 : f 2903 ≤ (50995056 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2903 11 3 79734999758 5387949517 50995056 (by decide +kernel)) ; have h2909 : f 2909 ≤ (50850495 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2909 11 3 79755646708 5393514624 50850495 (by decide +kernel)) ; have h2917 : f 2917 ≤ (50658839 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2917 11 3 79783109829 5400925846 50658839 (by decide +kernel)) ; have h2927 : f 2927 ≤ (50421009 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2927 11 3 79817333006 5410175597 50421009 (by decide +kernel)) ; have h2939 : f 2939 ≤ (50138137 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2939 11 3 79858246815 5421254467 50138137 (by decide +kernel)) ; have h2953 : f 2953 ≤ (49811551 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2953 11 3 79905768984 5434151267 49811551 (by decide +kernel)) ; have h2957 : f 2957 ≤ (49718912 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2957 11 3 79919305370 5437830449 49718912 (by decide +kernel)) ; have h2963 : f 2963 ≤ (49580507 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2963 11 3 79939575654 5443344560 49580507 (by decide +kernel)) ; have h2969 : f 2969 ≤ (49442763 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2969 11 3 79959804934 5448853090 49442763 (by decide +kernel)) ; have h2971 : f 2971 ≤ (49396995 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2971 11 3 79966538943 5450688029 49396995 (by decide +kernel)) ; have h2999 : f 2999 ≤ (48763805 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 2999 11 3 80060342016 5476312628 48763805 (by decide +kernel))
  rw [show (∑ p ∈ ({2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999} : Finset ℕ), f p) = f 2903 + (f 2909 + (f 2917 + (f 2927 + (f 2939 + (f 2953 + (f 2957 + (f 2963 + (f 2969 + (f 2971 + (f 2999)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (50995056 / 1000000000000 : ℝ) + ((50850495 / 1000000000000 : ℝ) + ((50658839 / 1000000000000 : ℝ) + ((50421009 / 1000000000000 : ℝ) + ((50138137 / 1000000000000 : ℝ) + ((49811551 / 1000000000000 : ℝ) + ((49718912 / 1000000000000 : ℝ) + ((49580507 / 1000000000000 : ℝ) + ((49442763 / 1000000000000 : ℝ) + ((49396995 / 1000000000000 : ℝ) + ((48763805 / 1000000000000 : ℝ))))))))))) ≤ (549778069 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h2903 (add_le_add h2909 (add_le_add h2917 (add_le_add h2927 (add_le_add h2939 (add_le_add h2953 (add_le_add h2957 (add_le_add h2963 (add_le_add h2969 (add_le_add h2971 h2999)))))))))) hUle
private theorem block_3000_3100_k7q2 : (∑ p ∈ (Finset.Ico 3000 3100).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (572689560 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 3000 3100).filter Nat.Prime, f p) ≤ (572689560 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 3000 3100).filter Nat.Prime = ({3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h3001 : f 3001 ≤ (48719111 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3001 11 3 80067008686 5478138369 48719111 (by decide +kernel)) ; have h3011 : f 3011 ≤ (48496695 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3011 11 3 80100275533 5487257967 48496695 (by decide +kernel)) ; have h3019 : f 3019 ≤ (48320015 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3019 11 3 80126809559 5494542747 48320015 (by decide +kernel)) ; have h3023 : f 3023 ≤ (48232090 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3023 11 3 80140050217 5498181517 48232090 (by decide +kernel)) ; have h3037 : f 3037 ≤ (47926506 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3037 11 3 80186254947 5510898293 47926506 (by decide +kernel)) ; have h3041 : f 3041 ≤ (47839807 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3041 11 3 80199417181 5514526271 47839807 (by decide +kernel)) ; have h3049 : f 3049 ≤ (47667216 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3049 11 3 80225689791 5521775076 47667216 (by decide +kernel)) ; have h3061 : f 3061 ≤ (47410328 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3061 11 3 80264969737 5532630477 47410328 (by decide +kernel)) ; have h3067 : f 3067 ≤ (47282775 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3067 11 3 80284552003 5538050198 47282775 (by decide +kernel)) ; have h3079 : f 3079 ≤ (47029430 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3079 11 3 80323601871 5548873759 47029430 (by decide +kernel)) ; have h3083 : f 3083 ≤ (46945500 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3083 11 3 80336584681 5552476924 46945500 (by decide +kernel)) ; have h3089 : f 3089 ≤ (46820087 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3089 11 3 80356027348 5557877292 46820087 (by decide +kernel))
  rw [show (∑ p ∈ ({3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089} : Finset ℕ), f p) = f 3001 + (f 3011 + (f 3019 + (f 3023 + (f 3037 + (f 3041 + (f 3049 + (f 3061 + (f 3067 + (f 3079 + (f 3083 + (f 3089))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (48719111 / 1000000000000 : ℝ) + ((48496695 / 1000000000000 : ℝ) + ((48320015 / 1000000000000 : ℝ) + ((48232090 / 1000000000000 : ℝ) + ((47926506 / 1000000000000 : ℝ) + ((47839807 / 1000000000000 : ℝ) + ((47667216 / 1000000000000 : ℝ) + ((47410328 / 1000000000000 : ℝ) + ((47282775 / 1000000000000 : ℝ) + ((47029430 / 1000000000000 : ℝ) + ((46945500 / 1000000000000 : ℝ) + ((46820087 / 1000000000000 : ℝ)))))))))))) ≤ (572689560 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h3001 (add_le_add h3011 (add_le_add h3019 (add_le_add h3023 (add_le_add h3037 (add_le_add h3041 (add_le_add h3049 (add_le_add h3061 (add_le_add h3067 (add_le_add h3079 (add_le_add h3083 h3089))))))))))) hUle
private theorem block_3100_3200_k7q2 : (∑ p ∈ (Finset.Ico 3100 3200).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (454957604 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 3100 3200).filter Nat.Prime, f p) ≤ (454957604 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 3100 3200).filter Nat.Prime = ({3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h3109 : f 3109 ≤ (46406173 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3109 11 3 80420564578 5575840743 46406173 (by decide +kernel)) ; have h3119 : f 3119 ≤ (46201567 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3119 11 3 80452677675 5584800802 46201567 (by decide +kernel)) ; have h3121 : f 3121 ≤ (46160832 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3121 11 3 80459087938 5586591089 46160832 (by decide +kernel)) ; have h3137 : f 3137 ≤ (45837162 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3137 11 3 80510222652 5600892785 45837162 (by decide +kernel)) ; have h3163 : f 3163 ≤ (45319446 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3163 11 3 80592762904 5624055476 45319446 (by decide +kernel)) ; have h3167 : f 3167 ≤ (45240689 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3167 11 3 80605401153 5627610505 45240689 (by decide +kernel)) ; have h3169 : f 3169 ≤ (45201398 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3169 11 3 80611714294 5629387178 45201398 (by decide +kernel)) ; have h3181 : f 3181 ≤ (44966883 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3181 11 3 80649509667 5640035460 44966883 (by decide +kernel)) ; have h3187 : f 3187 ≤ (44850408 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3187 11 3 80668353922 5645352070 44850408 (by decide +kernel)) ; have h3191 : f 3191 ≤ (44773046 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3191 11 3 80680897060 5648893696 44773046 (by decide +kernel))
  rw [show (∑ p ∈ ({3109, 3119, 3121, 3137, 3163, 3167, 3169, 3181, 3187, 3191} : Finset ℕ), f p) = f 3109 + (f 3119 + (f 3121 + (f 3137 + (f 3163 + (f 3167 + (f 3169 + (f 3181 + (f 3187 + (f 3191))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (46406173 / 1000000000000 : ℝ) + ((46201567 / 1000000000000 : ℝ) + ((46160832 / 1000000000000 : ℝ) + ((45837162 / 1000000000000 : ℝ) + ((45319446 / 1000000000000 : ℝ) + ((45240689 / 1000000000000 : ℝ) + ((45201398 / 1000000000000 : ℝ) + ((44966883 / 1000000000000 : ℝ) + ((44850408 / 1000000000000 : ℝ) + ((44773046 / 1000000000000 : ℝ)))))))))) ≤ (454957604 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h3109 (add_le_add h3119 (add_le_add h3121 (add_le_add h3137 (add_le_add h3163 (add_le_add h3167 (add_le_add h3169 (add_le_add h3181 (add_le_add h3187 h3191))))))))) hUle
private theorem block_3200_3300_k7q2 : (∑ p ∈ (Finset.Ico 3200 3300).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (481799018 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 3200 3300).filter Nat.Prime, f p) ≤ (481799018 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 3200 3300).filter Nat.Prime = ({3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h3203 : f 3203 ≤ (44542330 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3203 11 3 80718432353 5659505278 44542330 (by decide +kernel)) ; have h3209 : f 3209 ≤ (44427736 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3209 11 3 80737147299 5664803615 44427736 (by decide +kernel)) ; have h3217 : f 3217 ≤ (44275732 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3217 11 3 80762046204 5671860364 44275732 (by decide +kernel)) ; have h3221 : f 3221 ≤ (44200064 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3221 11 3 80774472447 5675385449 44200064 (by decide +kernel)) ; have h3229 : f 3229 ≤ (44049394 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3229 11 3 80799278707 5682429058 44049394 (by decide +kernel)) ; have h3251 : f 3251 ≤ (43639570 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3251 11 3 80867180339 5701754116 43639570 (by decide +kernel)) ; have h3253 : f 3253 ≤ (43602638 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3253 11 3 80873330414 5703507692 43602638 (by decide +kernel)) ; have h3257 : f 3257 ≤ (43528935 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3257 11 3 80885619228 5707013229 43528935 (by decide +kernel)) ; have h3259 : f 3259 ≤ (43492164 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3259 11 3 80891757977 5708765190 43492164 (by decide +kernel)) ; have h3271 : f 3271 ≤ (43272654 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3271 11 3 80928511548 5719265687 43272654 (by decide +kernel)) ; have h3299 : f 3299 ≤ (42767801 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3299 11 3 81013748201 5743692192 42767801 (by decide +kernel))
  rw [show (∑ p ∈ ({3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299} : Finset ℕ), f p) = f 3203 + (f 3209 + (f 3217 + (f 3221 + (f 3229 + (f 3251 + (f 3253 + (f 3257 + (f 3259 + (f 3271 + (f 3299)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (44542330 / 1000000000000 : ℝ) + ((44427736 / 1000000000000 : ℝ) + ((44275732 / 1000000000000 : ℝ) + ((44200064 / 1000000000000 : ℝ) + ((44049394 / 1000000000000 : ℝ) + ((43639570 / 1000000000000 : ℝ) + ((43602638 / 1000000000000 : ℝ) + ((43528935 / 1000000000000 : ℝ) + ((43492164 / 1000000000000 : ℝ) + ((43272654 / 1000000000000 : ℝ) + ((42767801 / 1000000000000 : ℝ))))))))))) ≤ (481799018 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h3203 (add_le_add h3209 (add_le_add h3217 (add_le_add h3221 (add_le_add h3229 (add_le_add h3251 (add_le_add h3253 (add_le_add h3257 (add_le_add h3259 (add_le_add h3271 h3299)))))))))) hUle
private theorem block_3300_3400_k7q2 : (∑ p ∈ (Finset.Ico 3300 3400).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (629785033 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 3300 3400).filter Nat.Prime, f p) ≤ (629785033 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 3300 3400).filter Nat.Prime = ({3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h3301 : f 3301 ≤ (42732128 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3301 11 3 81019808824 5745432968 42732128 (by decide +kernel)) ; have h3307 : f 3307 ≤ (42625413 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3307 11 3 81037968686 5750652136 42625413 (by decide +kernel)) ; have h3313 : f 3313 ≤ (42519156 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3313 11 3 81056095631 5755866572 42519156 (by decide +kernel)) ; have h3319 : f 3319 ≤ (42413354 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3319 11 3 81074189778 5761076288 42413354 (by decide +kernel)) ; have h3323 : f 3323 ≤ (42343070 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3323 11 3 81086234381 5764546816 42343070 (by decide +kernel)) ; have h3329 : f 3329 ≤ (42238018 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3329 11 3 81104274129 5769748694 42238018 (by decide +kernel)) ; have h3331 : f 3331 ≤ (42203100 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3331 11 3 81110280154 5771481612 42203100 (by decide +kernel)) ; have h3343 : f 3343 ≤ (41994632 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3343 11 3 81146240754 5781868210 41994632 (by decide +kernel)) ; have h3347 : f 3347 ≤ (41925535 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3347 11 3 81158198943 5785326265 41925535 (by decide +kernel)) ; have h3359 : f 3359 ≤ (41719413 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3359 11 3 81193987953 5795688052 41719413 (by decide +kernel)) ; have h3361 : f 3361 ≤ (41685228 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3361 11 3 81199940356 5797413216 41685228 (by decide +kernel)) ; have h3371 : f 3371 ≤ (41515025 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3371 11 3 81229649342 5806031346 41515025 (by decide +kernel)) ; have h3373 : f 3373 ≤ (41481128 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3373 11 3 81235580563 5807753438 41481128 (by decide +kernel)) ; have h3389 : f 3389 ≤ (41211653 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3389 11 3 81282904119 5821511831 41211653 (by decide +kernel)) ; have h3391 : f 3391 ≤ (41178180 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3391 11 3 81288803849 5823229344 41178180 (by decide +kernel))
  rw [show (∑ p ∈ ({3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391} : Finset ℕ), f p) = f 3301 + (f 3307 + (f 3313 + (f 3319 + (f 3323 + (f 3329 + (f 3331 + (f 3343 + (f 3347 + (f 3359 + (f 3361 + (f 3371 + (f 3373 + (f 3389 + (f 3391)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (42732128 / 1000000000000 : ℝ) + ((42625413 / 1000000000000 : ℝ) + ((42519156 / 1000000000000 : ℝ) + ((42413354 / 1000000000000 : ℝ) + ((42343070 / 1000000000000 : ℝ) + ((42238018 / 1000000000000 : ℝ) + ((42203100 / 1000000000000 : ℝ) + ((41994632 / 1000000000000 : ℝ) + ((41925535 / 1000000000000 : ℝ) + ((41719413 / 1000000000000 : ℝ) + ((41685228 / 1000000000000 : ℝ) + ((41515025 / 1000000000000 : ℝ) + ((41481128 / 1000000000000 : ℝ) + ((41211653 / 1000000000000 : ℝ) + ((41178180 / 1000000000000 : ℝ))))))))))))))) ≤ (629785033 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h3301 (add_le_add h3307 (add_le_add h3313 (add_le_add h3319 (add_le_add h3323 (add_le_add h3329 (add_le_add h3331 (add_le_add h3343 (add_le_add h3347 (add_le_add h3359 (add_le_add h3361 (add_le_add h3371 (add_le_add h3373 (add_le_add h3389 h3391)))))))))))))) hUle
private theorem block_3400_3500_k7q2 : (∑ p ∈ (Finset.Ico 3400 3500).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (441424632 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 3400 3500).filter Nat.Prime, f p) ≤ (441424632 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 3400 3500).filter Nat.Prime = ({3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h3407 : f 3407 ≤ (40912069 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3407 11 3 81335876809 5836951259 40912069 (by decide +kernel)) ; have h3413 : f 3413 ≤ (40813039 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3413 11 3 81353472202 5842088667 40813039 (by decide +kernel)) ; have h3433 : f 3433 ≤ (40485893 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3433 11 3 81411900932 5859180830 40485893 (by decide +kernel)) ; have h3449 : f 3449 ≤ (40227405 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3449 11 3 81458399371 5872818744 40227405 (by decide +kernel)) ; have h3457 : f 3457 ≤ (40099223 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3457 11 3 81481567769 5879625838 40099223 (by decide +kernel)) ; have h3461 : f 3461 ≤ (40035395 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3461 11 3 81493131872 5883026432 40035395 (by decide +kernel)) ; have h3463 : f 3463 ≤ (40003546 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3463 11 3 81498908913 5884725991 40003546 (by decide +kernel)) ; have h3467 : f 3467 ≤ (39939979 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3467 11 3 81510452993 5888123640 39939979 (by decide +kernel)) ; have h3469 : f 3469 ≤ (39908261 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3469 11 3 81516220039 5889821729 39908261 (by decide +kernel)) ; have h3491 : f 3491 ≤ (39562194 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3491 11 3 81579439034 5908468498 39562194 (by decide +kernel)) ; have h3499 : f 3499 ≤ (39437628 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3499 11 3 81602329038 5915234568 39437628 (by decide +kernel))
  rw [show (∑ p ∈ ({3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499} : Finset ℕ), f p) = f 3407 + (f 3413 + (f 3433 + (f 3449 + (f 3457 + (f 3461 + (f 3463 + (f 3467 + (f 3469 + (f 3491 + (f 3499)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (40912069 / 1000000000000 : ℝ) + ((40813039 / 1000000000000 : ℝ) + ((40485893 / 1000000000000 : ℝ) + ((40227405 / 1000000000000 : ℝ) + ((40099223 / 1000000000000 : ℝ) + ((40035395 / 1000000000000 : ℝ) + ((40003546 / 1000000000000 : ℝ) + ((39939979 / 1000000000000 : ℝ) + ((39908261 / 1000000000000 : ℝ) + ((39562194 / 1000000000000 : ℝ) + ((39437628 / 1000000000000 : ℝ))))))))))) ≤ (441424632 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h3407 (add_le_add h3413 (add_le_add h3433 (add_le_add h3449 (add_le_add h3457 (add_le_add h3461 (add_le_add h3463 (add_le_add h3467 (add_le_add h3469 (add_le_add h3491 h3499)))))))))) hUle
private theorem block_3500_3600_k7q2 : (∑ p ∈ (Finset.Ico 3500 3600).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (541450321 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 3500 3600).filter Nat.Prime, f p) ≤ (541450321 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 3500 3600).filter Nat.Prime = ({3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h3511 : f 3511 ≤ (39252037 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3511 11 3 81636566112 5925369186 39252037 (by decide +kernel)) ; have h3517 : f 3517 ≤ (39159804 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3517 11 3 81653640797 5930430001 39159804 (by decide +kernel)) ; have h3527 : f 3527 ≤ (39006907 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3527 11 3 81682033984 5938855108 39006907 (by decide +kernel)) ; have h3529 : f 3529 ≤ (38976450 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3529 11 3 81687702961 5940538696 38976450 (by decide +kernel)) ; have h3533 : f 3533 ≤ (38915660 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3533 11 3 81699031285 5943904440 38915660 (by decide +kernel)) ; have h3539 : f 3539 ≤ (38824779 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3539 11 3 81715999748 5948949487 38824779 (by decide +kernel)) ; have h3541 : f 3541 ≤ (38794567 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3541 11 3 81721649510 5950630218 38794567 (by decide +kernel)) ; have h3547 : f 3547 ≤ (38704171 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3547 11 3 81738579674 5955669567 38704171 (by decide +kernel)) ; have h3557 : f 3557 ≤ (38554313 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3557 11 3 81766733080 5964059020 38554313 (by decide +kernel)) ; have h3559 : f 3559 ≤ (38524461 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3559 11 3 81772354264 5965735495 38524461 (by decide +kernel)) ; have h3571 : f 3571 ≤ (38346180 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3571 11 3 81806015180 5975784467 38346180 (by decide +kernel)) ; have h3581 : f 3581 ≤ (38198692 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3581 11 3 81833979660 5984145720 38198692 (by decide +kernel)) ; have h3583 : f 3583 ≤ (38169311 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3583 11 3 81839563185 5985816569 38169311 (by decide +kernel)) ; have h3593 : f 3593 ≤ (38022989 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3593 11 3 81867434151 5994163828 38022989 (by decide +kernel))
  rw [show (∑ p ∈ ({3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593} : Finset ℕ), f p) = f 3511 + (f 3517 + (f 3527 + (f 3529 + (f 3533 + (f 3539 + (f 3541 + (f 3547 + (f 3557 + (f 3559 + (f 3571 + (f 3581 + (f 3583 + (f 3593))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (39252037 / 1000000000000 : ℝ) + ((39159804 / 1000000000000 : ℝ) + ((39006907 / 1000000000000 : ℝ) + ((38976450 / 1000000000000 : ℝ) + ((38915660 / 1000000000000 : ℝ) + ((38824779 / 1000000000000 : ℝ) + ((38794567 / 1000000000000 : ℝ) + ((38704171 / 1000000000000 : ℝ) + ((38554313 / 1000000000000 : ℝ) + ((38524461 / 1000000000000 : ℝ) + ((38346180 / 1000000000000 : ℝ) + ((38198692 / 1000000000000 : ℝ) + ((38169311 / 1000000000000 : ℝ) + ((38022989 / 1000000000000 : ℝ)))))))))))))) ≤ (541450321 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h3511 (add_le_add h3517 (add_le_add h3527 (add_le_add h3529 (add_le_add h3533 (add_le_add h3539 (add_le_add h3541 (add_le_add h3547 (add_le_add h3557 (add_le_add h3559 (add_le_add h3571 (add_le_add h3581 (add_le_add h3583 h3593))))))))))))) hUle
private theorem block_3600_3700_k7q2 : (∑ p ∈ (Finset.Ico 3600 3700).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (483897422 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 3600 3700).filter Nat.Prime, f p) ≤ (483897422 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 3600 3700).filter Nat.Prime = ({3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h3607 : f 3607 ≤ (37819749 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3607 11 3 81906323479 6005830500 37819749 (by decide +kernel)) ; have h3613 : f 3613 ≤ (37733217 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3613 11 3 81922944155 6010823570 37733217 (by decide +kernel)) ; have h3617 : f 3617 ≤ (37675718 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3617 11 3 81934009281 6014149981 37675718 (by decide +kernel)) ; have h3623 : f 3623 ≤ (37589751 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3623 11 3 81950584050 6019136150 37589751 (by decide +kernel)) ; have h3631 : f 3631 ≤ (37475651 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3631 11 3 81972641101 6025777958 37475651 (by decide +kernel)) ; have h3637 : f 3637 ≤ (37390466 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3637 11 3 81989152025 6030754513 37390466 (by decide +kernel)) ; have h3643 : f 3643 ≤ (37305613 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3643 11 3 82005635738 6035726965 37305613 (by decide +kernel)) ; have h3659 : f 3659 ≤ (37080948 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3659 11 3 82049459950 6048966853 37080948 (by decide +kernel)) ; have h3671 : f 3671 ≤ (36913970 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3671 11 3 82082202554 6058877783 36913970 (by decide +kernel)) ; have h3673 : f 3673 ≤ (36886266 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3673 11 3 82087649249 6060528029 36886266 (by decide +kernel)) ; have h3677 : f 3677 ≤ (36830964 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3677 11 3 82098533748 6063827174 36830964 (by decide +kernel)) ; have h3691 : f 3691 ≤ (36638527 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3691 11 3 82136536486 6075360071 36638527 (by decide +kernel)) ; have h3697 : f 3697 ≤ (36556582 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3697 11 3 82152779275 6080296045 36556582 (by decide +kernel))
  rw [show (∑ p ∈ ({3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697} : Finset ℕ), f p) = f 3607 + (f 3613 + (f 3617 + (f 3623 + (f 3631 + (f 3637 + (f 3643 + (f 3659 + (f 3671 + (f 3673 + (f 3677 + (f 3691 + (f 3697)))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (37819749 / 1000000000000 : ℝ) + ((37733217 / 1000000000000 : ℝ) + ((37675718 / 1000000000000 : ℝ) + ((37589751 / 1000000000000 : ℝ) + ((37475651 / 1000000000000 : ℝ) + ((37390466 / 1000000000000 : ℝ) + ((37305613 / 1000000000000 : ℝ) + ((37080948 / 1000000000000 : ℝ) + ((36913970 / 1000000000000 : ℝ) + ((36886266 / 1000000000000 : ℝ) + ((36830964 / 1000000000000 : ℝ) + ((36638527 / 1000000000000 : ℝ) + ((36556582 / 1000000000000 : ℝ))))))))))))) ≤ (483897422 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h3607 (add_le_add h3613 (add_le_add h3617 (add_le_add h3623 (add_le_add h3631 (add_le_add h3637 (add_le_add h3643 (add_le_add h3659 (add_le_add h3671 (add_le_add h3673 (add_le_add h3677 (add_le_add h3691 h3697)))))))))))) hUle
private theorem block_3700_3800_k7q2 : (∑ p ∈ (Finset.Ico 3700 3800).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (430281902 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 3700 3800).filter Nat.Prime, f p) ≤ (430281902 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 3700 3800).filter Nat.Prime = ({3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h3701 : f 3701 ≤ (36502126 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3701 11 3 82163593166 6083584469 36502126 (by decide +kernel)) ; have h3709 : f 3709 ≤ (36393633 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3709 11 3 82185185936 6090155991 36393633 (by decide +kernel)) ; have h3719 : f 3719 ≤ (36258792 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3719 11 3 82212111510 6098360435 36258792 (by decide +kernel)) ; have h3727 : f 3727 ≤ (36151537 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3727 11 3 82233599903 6104916051 36151537 (by decide +kernel)) ; have h3733 : f 3733 ≤ (36071452 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3733 11 3 82249685957 6109828148 36071452 (by decide +kernel)) ; have h3739 : f 3739 ≤ (35991672 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3739 11 3 82265746181 6114736298 35991672 (by decide +kernel)) ; have h3761 : f 3761 ≤ (35701720 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3761 11 3 82324414028 6132699242 35701720 (by decide +kernel)) ; have h3767 : f 3767 ≤ (35623338 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3767 11 3 82340354808 6137589103 35623338 (by decide +kernel)) ; have h3769 : f 3769 ≤ (35597277 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3769 11 3 82345662761 6139218191 35597277 (by decide +kernel)) ; have h3779 : f 3779 ≤ (35467458 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3779 11 3 82372160357 6147357155 35467458 (by decide +kernel)) ; have h3793 : f 3793 ≤ (35287073 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3793 11 3 82409139460 6158733636 35287073 (by decide +kernel)) ; have h3797 : f 3797 ≤ (35235824 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3797 11 3 82419679857 6161980201 35235824 (by decide +kernel))
  rw [show (∑ p ∈ ({3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797} : Finset ℕ), f p) = f 3701 + (f 3709 + (f 3719 + (f 3727 + (f 3733 + (f 3739 + (f 3761 + (f 3767 + (f 3769 + (f 3779 + (f 3793 + (f 3797))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (36502126 / 1000000000000 : ℝ) + ((36393633 / 1000000000000 : ℝ) + ((36258792 / 1000000000000 : ℝ) + ((36151537 / 1000000000000 : ℝ) + ((36071452 / 1000000000000 : ℝ) + ((35991672 / 1000000000000 : ℝ) + ((35701720 / 1000000000000 : ℝ) + ((35623338 / 1000000000000 : ℝ) + ((35597277 / 1000000000000 : ℝ) + ((35467458 / 1000000000000 : ℝ) + ((35287073 / 1000000000000 : ℝ) + ((35235824 / 1000000000000 : ℝ)))))))))))) ≤ (430281902 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h3701 (add_le_add h3709 (add_le_add h3719 (add_le_add h3727 (add_le_add h3733 (add_le_add h3739 (add_le_add h3761 (add_le_add h3767 (add_le_add h3769 (add_le_add h3779 (add_le_add h3793 h3797))))))))))) hUle
private theorem block_3800_3900_k7q2 : (∑ p ∈ (Finset.Ico 3800 3900).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (380395145 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 3800 3900).filter Nat.Prime, f p) ≤ (380395145 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 3800 3900).filter Nat.Prime = ({3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h3803 : f 3803 ≤ (35159189 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3803 11 3 82435469655 6166846844 35159189 (by decide +kernel)) ; have h3821 : f 3821 ≤ (34930994 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3821 11 3 82482690051 6181423784 34930994 (by decide +kernel)) ; have h3823 : f 3823 ≤ (34905796 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3823 11 3 82487923028 6183041322 34905796 (by decide +kernel)) ; have h3833 : f 3833 ≤ (34780273 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3833 11 3 82514046927 6191122676 34780273 (by decide +kernel)) ; have h3847 : f 3847 ≤ (34605838 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3847 11 3 82550506146 6202418882 34605838 (by decide +kernel)) ; have h3851 : f 3851 ≤ (34556276 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3851 11 3 82560898705 6205642593 34556276 (by decide +kernel)) ; have h3853 : f 3853 ≤ (34531540 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3853 11 3 82566090938 6207253821 34531540 (by decide +kernel)) ; have h3863 : f 3863 ≤ (34408317 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3863 11 3 82592011754 6215303693 34408317 (by decide +kernel)) ; have h3877 : f 3877 ≤ (34237068 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3877 11 3 82628188426 6226556030 34237068 (by decide +kernel)) ; have h3881 : f 3881 ≤ (34188409 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3881 11 3 82638500633 6229767250 34188409 (by decide +kernel)) ; have h3889 : f 3889 ≤ (34091445 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3889 11 3 82659093211 6236184731 34091445 (by decide +kernel))
  rw [show (∑ p ∈ ({3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889} : Finset ℕ), f p) = f 3803 + (f 3821 + (f 3823 + (f 3833 + (f 3847 + (f 3851 + (f 3853 + (f 3863 + (f 3877 + (f 3881 + (f 3889)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (35159189 / 1000000000000 : ℝ) + ((34930994 / 1000000000000 : ℝ) + ((34905796 / 1000000000000 : ℝ) + ((34780273 / 1000000000000 : ℝ) + ((34605838 / 1000000000000 : ℝ) + ((34556276 / 1000000000000 : ℝ) + ((34531540 / 1000000000000 : ℝ) + ((34408317 / 1000000000000 : ℝ) + ((34237068 / 1000000000000 : ℝ) + ((34188409 / 1000000000000 : ℝ) + ((34091445 / 1000000000000 : ℝ))))))))))) ≤ (380395145 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h3803 (add_le_add h3821 (add_le_add h3823 (add_le_add h3833 (add_le_add h3847 (add_le_add h3851 (add_le_add h3853 (add_le_add h3863 (add_le_add h3877 (add_le_add h3881 h3889)))))))))) hUle
private theorem block_3900_4000_k7q2 : (∑ p ∈ (Finset.Ico 3900 4000).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (369018116 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 3900 4000).filter Nat.Prime, f p) ≤ (369018116 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 3900 4000).filter Nat.Prime = ({3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h3907 : f 3907 ≤ (33874996 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3907 11 3 82705272103 6250599971 33874996 (by decide +kernel)) ; have h3911 : f 3911 ≤ (33827217 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3911 11 3 82715505193 6253798845 33827217 (by decide +kernel)) ; have h3917 : f 3917 ≤ (33755764 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3917 11 3 82730835230 6258594091 33755764 (by decide +kernel)) ; have h3919 : f 3919 ≤ (33732004 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3919 11 3 82735940026 6260191690 33732004 (by decide +kernel)) ; have h3923 : f 3923 ≤ (33684571 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3923 11 3 82746141810 6263385665 33684571 (by decide +kernel)) ; have h3929 : f 3929 ≤ (33613634 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3929 11 3 82761425005 6268173577 33613634 (by decide +kernel)) ; have h3931 : f 3931 ≤ (33590046 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3931 11 3 82766514220 6269768735 33590046 (by decide +kernel)) ; have h3943 : f 3943 ≤ (33449111 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3943 11 3 82796995257 6279331174 33449111 (by decide +kernel)) ; have h3947 : f 3947 ≤ (33402358 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3947 11 3 82807134999 6282515419 33402358 (by decide +kernel)) ; have h3967 : f 3967 ≤ (33170267 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3967 11 3 82857680124 6298412498 33170267 (by decide +kernel)) ; have h3989 : f 3989 ≤ (32918148 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 3989 11 3 82912986387 6315853069 32918148 (by decide +kernel))
  rw [show (∑ p ∈ ({3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989} : Finset ℕ), f p) = f 3907 + (f 3911 + (f 3917 + (f 3919 + (f 3923 + (f 3929 + (f 3931 + (f 3943 + (f 3947 + (f 3967 + (f 3989)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (33874996 / 1000000000000 : ℝ) + ((33827217 / 1000000000000 : ℝ) + ((33755764 / 1000000000000 : ℝ) + ((33732004 / 1000000000000 : ℝ) + ((33684571 / 1000000000000 : ℝ) + ((33613634 / 1000000000000 : ℝ) + ((33590046 / 1000000000000 : ℝ) + ((33449111 / 1000000000000 : ℝ) + ((33402358 / 1000000000000 : ℝ) + ((33170267 / 1000000000000 : ℝ) + ((32918148 / 1000000000000 : ℝ))))))))))) ≤ (369018116 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h3907 (add_le_add h3911 (add_le_add h3917 (add_le_add h3919 (add_le_add h3923 (add_le_add h3929 (add_le_add h3931 (add_le_add h3943 (add_le_add h3947 (add_le_add h3967 h3989)))))))))) hUle
private theorem block_4000_4100_k7q2 : (∑ p ∈ (Finset.Ico 4000 4100).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (484332620 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 4000 4100).filter Nat.Prime, f p) ≤ (484332620 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 4000 4100).filter Nat.Prime = ({4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h4001 : f 4001 ≤ (32782012 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4001 11 3 82943025069 6325345840 32782012 (by decide +kernel)) ; have h4003 : f 4003 ≤ (32759417 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4003 11 3 82948022759 6326926584 32759417 (by decide +kernel)) ; have h4007 : f 4007 ≤ (32714307 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4007 11 3 82958010656 6330086887 32714307 (by decide +kernel)) ; have h4013 : f 4013 ≤ (32646841 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4013 11 3 82972973830 6334824385 32646841 (by decide +kernel)) ; have h4019 : f 4019 ≤ (32579613 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4019 11 3 82987914659 6339558344 32579613 (by decide +kernel)) ; have h4021 : f 4021 ≤ (32557257 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4021 11 3 82992889981 6341135544 32557257 (by decide +kernel)) ; have h4027 : f 4027 ≤ (32490346 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4027 11 3 83007801120 6345864795 32490346 (by decide +kernel)) ; have h4049 : f 4049 ≤ (32247013 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4049 11 3 83062285950 6363175307 32247013 (by decide +kernel)) ; have h4051 : f 4051 ≤ (32225047 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4051 11 3 83067224435 6364746656 32225047 (by decide +kernel)) ; have h4057 : f 4057 ≤ (32159303 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4057 11 3 83082025282 6369458375 32159303 (by decide +kernel)) ; have h4073 : f 4073 ≤ (31985108 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4073 11 3 83121387499 6382005954 31985108 (by decide +kernel)) ; have h4079 : f 4079 ≤ (31920202 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4079 11 3 83136108499 6386704940 31920202 (by decide +kernel)) ; have h4091 : f 4091 ≤ (31791066 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4091 11 3 83165485682 6396092557 31791066 (by decide +kernel)) ; have h4093 : f 4093 ≤ (31769630 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4093 11 3 83170373505 6397655820 31769630 (by decide +kernel)) ; have h4099 : f 4099 ≤ (31705458 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4099 12 3 83184983234 6402343321 31705458 (by decide +kernel))
  rw [show (∑ p ∈ ({4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099} : Finset ℕ), f p) = f 4001 + (f 4003 + (f 4007 + (f 4013 + (f 4019 + (f 4021 + (f 4027 + (f 4049 + (f 4051 + (f 4057 + (f 4073 + (f 4079 + (f 4091 + (f 4093 + (f 4099)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (32782012 / 1000000000000 : ℝ) + ((32759417 / 1000000000000 : ℝ) + ((32714307 / 1000000000000 : ℝ) + ((32646841 / 1000000000000 : ℝ) + ((32579613 / 1000000000000 : ℝ) + ((32557257 / 1000000000000 : ℝ) + ((32490346 / 1000000000000 : ℝ) + ((32247013 / 1000000000000 : ℝ) + ((32225047 / 1000000000000 : ℝ) + ((32159303 / 1000000000000 : ℝ) + ((31985108 / 1000000000000 : ℝ) + ((31920202 / 1000000000000 : ℝ) + ((31791066 / 1000000000000 : ℝ) + ((31769630 / 1000000000000 : ℝ) + ((31705458 / 1000000000000 : ℝ))))))))))))))) ≤ (484332620 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h4001 (add_le_add h4003 (add_le_add h4007 (add_le_add h4013 (add_le_add h4019 (add_le_add h4021 (add_le_add h4027 (add_le_add h4049 (add_le_add h4051 (add_le_add h4057 (add_le_add h4073 (add_le_add h4079 (add_le_add h4091 (add_le_add h4093 h4099)))))))))))))) hUle
private theorem block_4100_4200_k7q2 : (∑ p ∈ (Finset.Ico 4100 4200).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (281205803 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 4100 4200).filter Nat.Prime, f p) ≤ (281205803 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 4100 4200).filter Nat.Prime = ({4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h4111 : f 4111 ≤ (31577807 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4111 12 3 83214215898 6411708040 31577807 (by decide +kernel)) ; have h4127 : f 4127 ≤ (31408974 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4127 12 3 83253060327 6424173098 31408974 (by decide +kernel)) ; have h4129 : f 4129 ≤ (31387979 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4129 12 3 83257905288 6425729530 31387979 (by decide +kernel)) ; have h4133 : f 4133 ≤ (31346061 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4133 12 3 83267588174 6428841264 31346061 (by decide +kernel)) ; have h4139 : f 4139 ≤ (31283364 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4139 12 3 83282094947 6433506042 31283364 (by decide +kernel)) ; have h4153 : f 4153 ≤ (31137905 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4153 12 3 83315862466 6444377394 31137905 (by decide +kernel)) ; have h4157 : f 4157 ≤ (31096559 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4157 12 3 83325489422 6447480127 31096559 (by decide +kernel)) ; have h4159 : f 4159 ≤ (31075921 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4159 12 3 83330299427 6449030934 31075921 (by decide +kernel)) ; have h4177 : f 4177 ≤ (30891233 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4177 12 3 83373485674 6462971452 30891233 (by decide +kernel))
  rw [show (∑ p ∈ ({4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177} : Finset ℕ), f p) = f 4111 + (f 4127 + (f 4129 + (f 4133 + (f 4139 + (f 4153 + (f 4157 + (f 4159 + (f 4177)))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (31577807 / 1000000000000 : ℝ) + ((31408974 / 1000000000000 : ℝ) + ((31387979 / 1000000000000 : ℝ) + ((31346061 / 1000000000000 : ℝ) + ((31283364 / 1000000000000 : ℝ) + ((31137905 / 1000000000000 : ℝ) + ((31096559 / 1000000000000 : ℝ) + ((31075921 / 1000000000000 : ℝ) + ((30891233 / 1000000000000 : ℝ))))))))) ≤ (281205803 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h4111 (add_le_add h4127 (add_le_add h4129 (add_le_add h4133 (add_le_add h4139 (add_le_add h4153 (add_le_add h4157 (add_le_add h4159 h4177)))))))) hUle
private theorem block_4200_4300_k7q2 : (∑ p ∈ (Finset.Ico 4200 4300).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (482829714 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 4200 4300).filter Nat.Prime, f p) ≤ (482829714 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 4200 4300).filter Nat.Prime = ({4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h4201 : f 4201 ≤ (30647897 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4201 12 3 83430778741 6481512169 30647897 (by decide +kernel)) ; have h4211 : f 4211 ≤ (30547476 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4211 12 3 83454554311 6489221833 30547476 (by decide +kernel)) ; have h4217 : f 4217 ≤ (30487495 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4217 12 3 83468792567 6493843238 30487495 (by decide +kernel)) ; have h4219 : f 4219 ≤ (30467546 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4219 12 3 83473534151 6495382975 30467546 (by decide +kernel)) ; have h4229 : f 4229 ≤ (30368136 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4229 12 3 83497208404 6503076195 30368136 (by decide +kernel)) ; have h4231 : f 4231 ≤ (30348321 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4231 12 3 83501936537 6504613747 30348321 (by decide +kernel)) ; have h4241 : f 4241 ≤ (30249578 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4241 12 3 83525543724 6512296062 30249578 (by decide +kernel)) ; have h4243 : f 4243 ≤ (30229896 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4243 12 3 83530258481 6513831437 30229896 (by decide +kernel)) ; have h4253 : f 4253 ≤ (30131813 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4253 12 3 83553798982 6521502894 30131813 (by decide +kernel)) ; have h4259 : f 4259 ≤ (30073225 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4259 12 3 83567896729 6526101439 30073225 (by decide +kernel)) ; have h4261 : f 4261 ≤ (30053739 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4261 12 3 83572591564 6527633568 30053739 (by decide +kernel)) ; have h4271 : f 4271 ≤ (29956634 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4271 12 3 83596032738 6535288822 29956634 (by decide +kernel)) ; have h4273 : f 4273 ≤ (29937278 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4273 12 3 83600714386 6536818798 29937278 (by decide +kernel)) ; have h4283 : f 4283 ≤ (29840817 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4283 12 3 83624089805 6544463308 29840817 (by decide +kernel)) ; have h4289 : f 4289 ≤ (29783197 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4289 12 3 83638088874 6549045732 29783197 (by decide +kernel)) ; have h4297 : f 4297 ≤ (29706666 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4297 12 3 83656723867 6555150646 29706666 (by decide +kernel))
  rw [show (∑ p ∈ ({4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297} : Finset ℕ), f p) = f 4201 + (f 4211 + (f 4217 + (f 4219 + (f 4229 + (f 4231 + (f 4241 + (f 4243 + (f 4253 + (f 4259 + (f 4261 + (f 4271 + (f 4273 + (f 4283 + (f 4289 + (f 4297))))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (30647897 / 1000000000000 : ℝ) + ((30547476 / 1000000000000 : ℝ) + ((30487495 / 1000000000000 : ℝ) + ((30467546 / 1000000000000 : ℝ) + ((30368136 / 1000000000000 : ℝ) + ((30348321 / 1000000000000 : ℝ) + ((30249578 / 1000000000000 : ℝ) + ((30229896 / 1000000000000 : ℝ) + ((30131813 / 1000000000000 : ℝ) + ((30073225 / 1000000000000 : ℝ) + ((30053739 / 1000000000000 : ℝ) + ((29956634 / 1000000000000 : ℝ) + ((29937278 / 1000000000000 : ℝ) + ((29840817 / 1000000000000 : ℝ) + ((29783197 / 1000000000000 : ℝ) + ((29706666 / 1000000000000 : ℝ)))))))))))))))) ≤ (482829714 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h4201 (add_le_add h4211 (add_le_add h4217 (add_le_add h4219 (add_le_add h4229 (add_le_add h4231 (add_le_add h4241 (add_le_add h4243 (add_le_add h4253 (add_le_add h4259 (add_le_add h4261 (add_le_add h4271 (add_le_add h4273 (add_le_add h4283 (add_le_add h4289 h4297))))))))))))))) hUle
private theorem block_4300_4400_k7q2 : (∑ p ∈ (Finset.Ico 4300 4400).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (262116681 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 4300 4400).filter Nat.Prime, f p) ≤ (262116681 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 4300 4400).filter Nat.Prime = ({4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h4327 : f 4327 ≤ (29422660 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4327 12 3 83726297432 6577993615 29422660 (by decide +kernel)) ; have h4337 : f 4337 ≤ (29329025 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4337 12 3 83749381468 6585590330 29329025 (by decide +kernel)) ; have h4339 : f 4339 ≤ (29310360 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4339 12 3 83753991887 6587108622 29310360 (by decide +kernel)) ; have h4349 : f 4349 ≤ (29217337 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4349 12 3 83777012155 6594694837 29217337 (by decide +kernel)) ; have h4357 : f 4357 ≤ (29143284 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4357 12 3 83795390290 6600757532 29143284 (by decide +kernel)) ; have h4363 : f 4363 ≤ (29087955 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4363 12 3 83809151761 6605300901 29087955 (by decide +kernel)) ; have h4373 : f 4373 ≤ (28996139 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4373 12 3 83832045543 6612866246 28996139 (by decide +kernel)) ; have h4391 : f 4391 ≤ (28832120 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4391 12 3 83873122735 6626462102 28832120 (by decide +kernel)) ; have h4397 : f 4397 ≤ (28777801 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4397 12 3 83886777721 6630987860 28777801 (by decide +kernel))
  rw [show (∑ p ∈ ({4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397} : Finset ℕ), f p) = f 4327 + (f 4337 + (f 4339 + (f 4349 + (f 4357 + (f 4363 + (f 4373 + (f 4391 + (f 4397)))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (29422660 / 1000000000000 : ℝ) + ((29329025 / 1000000000000 : ℝ) + ((29310360 / 1000000000000 : ℝ) + ((29217337 / 1000000000000 : ℝ) + ((29143284 / 1000000000000 : ℝ) + ((29087955 / 1000000000000 : ℝ) + ((28996139 / 1000000000000 : ℝ) + ((28832120 / 1000000000000 : ℝ) + ((28777801 / 1000000000000 : ℝ))))))))) ≤ (262116681 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h4327 (add_le_add h4337 (add_le_add h4339 (add_le_add h4349 (add_le_add h4357 (add_le_add h4363 (add_le_add h4373 (add_le_add h4391 h4397)))))))) hUle
private theorem block_4400_4500_k7q2 : (∑ p ∈ (Finset.Ico 4400 4500).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (311211120 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 4400 4500).filter Nat.Prime, f p) ≤ (311211120 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 4400 4500).filter Nat.Prime = ({4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h4409 : f 4409 ≤ (28669688 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4409 12 3 83914031883 6640030120 28669688 (by decide +kernel)) ; have h4421 : f 4421 ≤ (28562270 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4421 12 3 83941211968 6649060083 28562270 (by decide +kernel)) ; have h4423 : f 4423 ≤ (28544434 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4423 12 3 83945734808 6650563885 28544434 (by decide +kernel)) ; have h4441 : f 4441 ≤ (28384768 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4441 12 3 83986348582 6664082832 28384768 (by decide +kernel)) ; have h4447 : f 4447 ≤ (28331887 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4447 12 3 83999849934 6668583057 28331887 (by decide +kernel)) ; have h4451 : f 4451 ≤ (28296726 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4451 12 3 84008840719 6671581521 28296726 (by decide +kernel)) ; have h4457 : f 4457 ≤ (28244126 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4457 12 3 84022311759 6676076692 28244126 (by decide +kernel)) ; have h4463 : f 4463 ≤ (28191693 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4463 12 3 84035764676 6680568838 28191693 (by decide +kernel)) ; have h4481 : f 4481 ≤ (28035393 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4481 12 3 84076015177 6694027188 28035393 (by decide +kernel)) ; have h4483 : f 4483 ≤ (28018118 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4483 12 3 84080477471 6695520890 28018118 (by decide +kernel)) ; have h4493 : f 4493 ≤ (27932017 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4493 12 3 84102759120 6702984409 27932017 (by decide +kernel))
  rw [show (∑ p ∈ ({4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493} : Finset ℕ), f p) = f 4409 + (f 4421 + (f 4423 + (f 4441 + (f 4447 + (f 4451 + (f 4457 + (f 4463 + (f 4481 + (f 4483 + (f 4493)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (28669688 / 1000000000000 : ℝ) + ((28562270 / 1000000000000 : ℝ) + ((28544434 / 1000000000000 : ℝ) + ((28384768 / 1000000000000 : ℝ) + ((28331887 / 1000000000000 : ℝ) + ((28296726 / 1000000000000 : ℝ) + ((28244126 / 1000000000000 : ℝ) + ((28191693 / 1000000000000 : ℝ) + ((28035393 / 1000000000000 : ℝ) + ((28018118 / 1000000000000 : ℝ) + ((27932017 / 1000000000000 : ℝ))))))))))) ≤ (311211120 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h4409 (add_le_add h4421 (add_le_add h4423 (add_le_add h4441 (add_le_add h4447 (add_le_add h4451 (add_le_add h4457 (add_le_add h4463 (add_le_add h4481 (add_le_add h4483 h4493)))))))))) hUle
private theorem block_4500_4600_k7q2 : (∑ p ∈ (Finset.Ico 4500 4600).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (329638998 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 4500 4600).filter Nat.Prime, f p) ≤ (329638998 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 4500 4600).filter Nat.Prime = ({4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h4507 : f 4507 ≤ (27812236 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4507 12 3 84133870256 6713419396 27812236 (by decide +kernel)) ; have h4513 : f 4513 ≤ (27761171 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4513 12 3 84147174028 6717886572 27761171 (by decide +kernel)) ; have h4517 : f 4517 ≤ (27727217 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4517 12 3 84156033386 6720863039 27727217 (by decide +kernel)) ; have h4519 : f 4519 ≤ (27710267 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4519 12 3 84160460123 6722350779 27710267 (by decide +kernel)) ; have h4523 : f 4523 ≤ (27676420 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4523 12 3 84169307724 6725325270 27676420 (by decide +kernel)) ; have h4547 : f 4547 ≤ (27474819 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4547 12 3 84222229568 6743144666 27474819 (by decide +kernel)) ; have h4549 : f 4549 ≤ (27458132 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4549 12 3 84226627105 6744627491 27458132 (by decide +kernel)) ; have h4561 : f 4561 ≤ (27358379 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4561 12 3 84252971796 6753517601 27358379 (by decide +kernel)) ; have h4567 : f 4567 ≤ (27308735 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4567 12 3 84266118161 6757958271 27308735 (by decide +kernel)) ; have h4583 : f 4583 ≤ (27177105 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4583 12 3 84301090874 6769785816 27177105 (by decide +kernel)) ; have h4591 : f 4591 ≤ (27111698 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4591 12 3 84318531472 6775691846 27111698 (by decide +kernel)) ; have h4597 : f 4597 ≤ (27062819 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4597 12 3 84331591987 6780117993 27062819 (by decide +kernel))
  rw [show (∑ p ∈ ({4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597} : Finset ℕ), f p) = f 4507 + (f 4513 + (f 4517 + (f 4519 + (f 4523 + (f 4547 + (f 4549 + (f 4561 + (f 4567 + (f 4583 + (f 4591 + (f 4597))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (27812236 / 1000000000000 : ℝ) + ((27761171 / 1000000000000 : ℝ) + ((27727217 / 1000000000000 : ℝ) + ((27710267 / 1000000000000 : ℝ) + ((27676420 / 1000000000000 : ℝ) + ((27474819 / 1000000000000 : ℝ) + ((27458132 / 1000000000000 : ℝ) + ((27358379 / 1000000000000 : ℝ) + ((27308735 / 1000000000000 : ℝ) + ((27177105 / 1000000000000 : ℝ) + ((27111698 / 1000000000000 : ℝ) + ((27062819 / 1000000000000 : ℝ)))))))))))) ≤ (329638998 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h4507 (add_le_add h4513 (add_le_add h4517 (add_le_add h4519 (add_le_add h4523 (add_le_add h4547 (add_le_add h4549 (add_le_add h4561 (add_le_add h4567 (add_le_add h4583 (add_le_add h4591 h4597))))))))))) hUle
private theorem block_4600_4700_k7q2 : (∑ p ∈ (Finset.Ico 4600 4700).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (319616525 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 4600 4700).filter Nat.Prime, f p) ≤ (319616525 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 4600 4700).filter Nat.Prime = ({4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h4603 : f 4603 ≤ (27014092 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4603 12 3 84344635467 6784541251 27014092 (by decide +kernel)) ; have h4621 : f 4621 ≤ (26868810 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4621 12 3 84383664138 6797793759 26868810 (by decide +kernel)) ; have h4637 : f 4637 ≤ (26740792 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4637 12 3 84418228873 6809552114 26740792 (by decide +kernel)) ; have h4639 : f 4639 ≤ (26724864 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4639 12 3 84422541077 6811020481 26724864 (by decide +kernel)) ; have h4643 : f 4643 ≤ (26693055 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4643 12 3 84431159910 6813956266 26693055 (by decide +kernel)) ; have h4649 : f 4649 ≤ (26645464 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4649 12 3 84444074246 6818357573 26645464 (by decide +kernel)) ; have h4651 : f 4651 ≤ (26629633 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4651 12 3 84448375322 6819824044 26629633 (by decide +kernel)) ; have h4657 : f 4657 ≤ (26582236 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4657 12 3 84461267459 6824221567 26582236 (by decide +kernel)) ; have h4663 : f 4663 ≤ (26534984 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4663 12 3 84474142997 6828616258 26534984 (by decide +kernel)) ; have h4673 : f 4673 ≤ (26456549 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4673 12 3 84495565456 6835934464 26456549 (by decide +kernel)) ; have h4679 : f 4679 ≤ (26409680 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4679 12 3 84508396938 6840321629 26409680 (by decide +kernel)) ; have h4691 : f 4691 ≤ (26316366 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4691 12 3 84534010613 6849087530 26316366 (by decide +kernel))
  rw [show (∑ p ∈ ({4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691} : Finset ℕ), f p) = f 4603 + (f 4621 + (f 4637 + (f 4639 + (f 4643 + (f 4649 + (f 4651 + (f 4657 + (f 4663 + (f 4673 + (f 4679 + (f 4691))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (27014092 / 1000000000000 : ℝ) + ((26868810 / 1000000000000 : ℝ) + ((26740792 / 1000000000000 : ℝ) + ((26724864 / 1000000000000 : ℝ) + ((26693055 / 1000000000000 : ℝ) + ((26645464 / 1000000000000 : ℝ) + ((26629633 / 1000000000000 : ℝ) + ((26582236 / 1000000000000 : ℝ) + ((26534984 / 1000000000000 : ℝ) + ((26456549 / 1000000000000 : ℝ) + ((26409680 / 1000000000000 : ℝ) + ((26316366 / 1000000000000 : ℝ)))))))))))) ≤ (319616525 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h4603 (add_le_add h4621 (add_le_add h4637 (add_le_add h4639 (add_le_add h4643 (add_le_add h4649 (add_le_add h4651 (add_le_add h4657 (add_le_add h4663 (add_le_add h4673 (add_le_add h4679 h4691))))))))))) hUle
private theorem block_4700_4800_k7q2 : (∑ p ∈ (Finset.Ico 4700 4800).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (309885538 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 4700 4800).filter Nat.Prime, f p) ≤ (309885538 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 4700 4800).filter Nat.Prime = ({4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h4703 : f 4703 ≤ (26223618 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4703 12 3 84559558849 6857842226 26223618 (by decide +kernel)) ; have h4721 : f 4721 ≤ (26085542 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4721 12 3 84597759235 6870953354 26085542 (by decide +kernel)) ; have h4723 : f 4723 ≤ (26070278 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4723 12 3 84601994728 6872408602 26070278 (by decide +kernel)) ; have h4729 : f 4729 ≤ (26024575 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4729 12 3 84614690456 6876772498 26024575 (by decide +kernel)) ; have h4733 : f 4733 ≤ (25994184 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4733 12 3 84623145328 6879680225 25994184 (by decide +kernel)) ; have h4751 : f 4751 ≤ (25858171 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4751 12 3 84661104041 6892749814 25858171 (by decide +kernel)) ; have h4759 : f 4759 ≤ (25798113 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4759 12 3 84677928441 6898550572 25798113 (by decide +kernel)) ; have h4783 : f 4783 ≤ (25619367 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4783 12 3 84728232466 6915923654 25619367 (by decide +kernel)) ; have h4787 : f 4787 ≤ (25589782 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4787 12 3 84736591923 6918814927 25589782 (by decide +kernel)) ; have h4789 : f 4789 ≤ (25575012 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4789 12 3 84740769033 6920260110 25575012 (by decide +kernel)) ; have h4793 : f 4793 ≤ (25545516 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4793 12 3 84749118021 6923149572 25545516 (by decide +kernel)) ; have h4799 : f 4799 ≤ (25501380 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4799 12 3 84761628448 6927481504 25501380 (by decide +kernel))
  rw [show (∑ p ∈ ({4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799} : Finset ℕ), f p) = f 4703 + (f 4721 + (f 4723 + (f 4729 + (f 4733 + (f 4751 + (f 4759 + (f 4783 + (f 4787 + (f 4789 + (f 4793 + (f 4799))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (26223618 / 1000000000000 : ℝ) + ((26085542 / 1000000000000 : ℝ) + ((26070278 / 1000000000000 : ℝ) + ((26024575 / 1000000000000 : ℝ) + ((25994184 / 1000000000000 : ℝ) + ((25858171 / 1000000000000 : ℝ) + ((25798113 / 1000000000000 : ℝ) + ((25619367 / 1000000000000 : ℝ) + ((25589782 / 1000000000000 : ℝ) + ((25575012 / 1000000000000 : ℝ) + ((25545516 / 1000000000000 : ℝ) + ((25501380 / 1000000000000 : ℝ)))))))))))) ≤ (309885538 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h4703 (add_le_add h4721 (add_le_add h4723 (add_le_add h4729 (add_le_add h4733 (add_le_add h4751 (add_le_add h4759 (add_le_add h4783 (add_le_add h4787 (add_le_add h4789 (add_le_add h4793 h4799))))))))))) hUle
private theorem block_4800_4900_k7q2 : (∑ p ∈ (Finset.Ico 4800 4900).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (201352244 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 4800 4900).filter Nat.Prime, f p) ≤ (201352244 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 4800 4900).filter Nat.Prime = ({4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h4801 : f 4801 ≤ (25486697 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4801 12 3 84765795115 6928924880 25486697 (by decide +kernel)) ; have h4813 : f 4813 ≤ (25398904 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4813 12 3 84790758722 6937578828 25398904 (by decide +kernel)) ; have h4817 : f 4817 ≤ (25369755 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4817 12 3 84799066096 6940461079 25369755 (by decide +kernel)) ; have h4831 : f 4831 ≤ (25268184 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4831 12 3 84828087675 6950539547 25268184 (by decide +kernel)) ; have h4861 : f 4861 ≤ (25052867 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4861 12 3 84889994600 6972087205 25052867 (by decide +kernel)) ; have h4871 : f 4871 ≤ (24981793 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4871 12 3 84910545368 6979254974 24981793 (by decide +kernel)) ; have h4877 : f 4877 ≤ (24939315 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4877 12 3 84922855587 6983552104 24939315 (by decide +kernel)) ; have h4889 : f 4889 ≤ (24854729 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4889 12 3 84947430655 6992138442 24854729 (by decide +kernel))
  rw [show (∑ p ∈ ({4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889} : Finset ℕ), f p) = f 4801 + (f 4813 + (f 4817 + (f 4831 + (f 4861 + (f 4871 + (f 4877 + (f 4889))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (25486697 / 1000000000000 : ℝ) + ((25398904 / 1000000000000 : ℝ) + ((25369755 / 1000000000000 : ℝ) + ((25268184 / 1000000000000 : ℝ) + ((25052867 / 1000000000000 : ℝ) + ((24981793 / 1000000000000 : ℝ) + ((24939315 / 1000000000000 : ℝ) + ((24854729 / 1000000000000 : ℝ)))))))) ≤ (201352244 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h4801 (add_le_add h4813 (add_le_add h4817 (add_le_add h4831 (add_le_add h4861 (add_le_add h4871 (add_le_add h4877 h4889))))))) hUle
private theorem block_4900_5000_k7q2 : (∑ p ∈ (Finset.Ico 4900 5000).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (366361155 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 4900 5000).filter Nat.Prime, f p) ≤ (366361155 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 4900 5000).filter Nat.Prime = ({4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h4903 : f 4903 ≤ (24756667 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4903 12 3 84976025446 7002142529 24756667 (by decide +kernel)) ; have h4909 : f 4909 ≤ (24714843 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4909 12 3 84988255370 7006425622 24714843 (by decide +kernel)) ; have h4919 : f 4919 ≤ (24645405 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4919 12 3 85008605398 7013558298 24645405 (by decide +kernel)) ; have h4931 : f 4931 ≤ (24562521 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4931 12 3 85032970892 7022107945 24562521 (by decide +kernel)) ; have h4933 : f 4933 ≤ (24548754 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4933 12 3 85037026042 7023531875 24548754 (by decide +kernel)) ; have h4937 : f 4937 ≤ (24521258 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4937 12 3 85045131412 7026378868 24521258 (by decide +kernel)) ; have h4943 : f 4943 ≤ (24480114 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4943 12 3 85057277163 7030647196 24480114 (by decide +kernel)) ; have h4951 : f 4951 ≤ (24425439 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4951 12 3 85073448583 7036334272 24425439 (by decide +kernel)) ; have h4957 : f 4957 ≤ (24384571 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4957 12 3 85085560010 7040596565 24384571 (by decide +kernel)) ; have h4967 : f 4967 ≤ (24316716 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4967 12 3 85105713181 7047694658 24316716 (by decide +kernel)) ; have h4969 : f 4969 ≤ (24303184 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4969 12 3 85109738946 7049113419 24303184 (by decide +kernel)) ; have h4973 : f 4973 ≤ (24276159 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4973 12 3 85117785617 7051950084 24276159 (by decide +kernel)) ; have h4987 : f 4987 ≤ (24181976 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4987 12 3 85145898085 7061869440 24181976 (by decide +kernel)) ; have h4993 : f 4993 ≤ (24141803 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4993 12 3 85157922135 7066116330 24141803 (by decide +kernel)) ; have h4999 : f 4999 ≤ (24101745 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 4999 12 3 85169931744 7070360669 24101745 (by decide +kernel))
  rw [show (∑ p ∈ ({4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999} : Finset ℕ), f p) = f 4903 + (f 4909 + (f 4919 + (f 4931 + (f 4933 + (f 4937 + (f 4943 + (f 4951 + (f 4957 + (f 4967 + (f 4969 + (f 4973 + (f 4987 + (f 4993 + (f 4999)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (24756667 / 1000000000000 : ℝ) + ((24714843 / 1000000000000 : ℝ) + ((24645405 / 1000000000000 : ℝ) + ((24562521 / 1000000000000 : ℝ) + ((24548754 / 1000000000000 : ℝ) + ((24521258 / 1000000000000 : ℝ) + ((24480114 / 1000000000000 : ℝ) + ((24425439 / 1000000000000 : ℝ) + ((24384571 / 1000000000000 : ℝ) + ((24316716 / 1000000000000 : ℝ) + ((24303184 / 1000000000000 : ℝ) + ((24276159 / 1000000000000 : ℝ) + ((24181976 / 1000000000000 : ℝ) + ((24141803 / 1000000000000 : ℝ) + ((24101745 / 1000000000000 : ℝ))))))))))))))) ≤ (366361155 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h4903 (add_le_add h4909 (add_le_add h4919 (add_le_add h4931 (add_le_add h4933 (add_le_add h4937 (add_le_add h4943 (add_le_add h4951 (add_le_add h4957 (add_le_add h4967 (add_le_add h4969 (add_le_add h4973 (add_le_add h4987 (add_le_add h4993 h4999)))))))))))))) hUle
private theorem block_5000_5100_k7q2 : (∑ p ∈ (Finset.Ico 5000 5100).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (285469339 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 5000 5100).filter Nat.Prime, f p) ≤ (285469339 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 5000 5100).filter Nat.Prime = ({5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h5003 : f 5003 ≤ (24075103 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5003 12 3 85177930145 7073188814 24075103 (by decide +kernel)) ; have h5009 : f 5009 ≤ (24035234 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5009 12 3 85189915764 7077428911 24035234 (by decide +kernel)) ; have h5011 : f 5011 ≤ (24021970 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5011 12 3 85193907780 7078841713 24021970 (by decide +kernel)) ; have h5021 : f 5021 ≤ (23955836 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5021 12 3 85213843990 7085901495 23955836 (by decide +kernel)) ; have h5023 : f 5023 ≤ (23942647 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5023 12 3 85217826468 7087312607 23942647 (by decide +kernel)) ; have h5039 : f 5039 ≤ (23837580 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5039 12 3 85249629317 7098591409 23837580 (by decide +kernel)) ; have h5051 : f 5051 ≤ (23759298 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5051 12 3 85273415255 7107038764 23759298 (by decide +kernel)) ; have h5059 : f 5059 ≤ (23707355 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5059 12 3 85289241173 7112664760 23707355 (by decide +kernel)) ; have h5077 : f 5077 ≤ (23591192 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5077 12 3 85324758180 7125307010 23591192 (by decide +kernel)) ; have h5081 : f 5081 ≤ (23565510 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5081 12 3 85332633746 7128113354 23565510 (by decide +kernel)) ; have h5087 : f 5087 ≤ (23527078 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5087 12 3 85344435479 7132320800 23527078 (by decide +kernel)) ; have h5099 : f 5099 ≤ (23450536 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5099 12 3 85367997241 7140728254 23450536 (by decide +kernel))
  rw [show (∑ p ∈ ({5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099} : Finset ℕ), f p) = f 5003 + (f 5009 + (f 5011 + (f 5021 + (f 5023 + (f 5039 + (f 5051 + (f 5059 + (f 5077 + (f 5081 + (f 5087 + (f 5099))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (24075103 / 1000000000000 : ℝ) + ((24035234 / 1000000000000 : ℝ) + ((24021970 / 1000000000000 : ℝ) + ((23955836 / 1000000000000 : ℝ) + ((23942647 / 1000000000000 : ℝ) + ((23837580 / 1000000000000 : ℝ) + ((23759298 / 1000000000000 : ℝ) + ((23707355 / 1000000000000 : ℝ) + ((23591192 / 1000000000000 : ℝ) + ((23565510 / 1000000000000 : ℝ) + ((23527078 / 1000000000000 : ℝ) + ((23450536 / 1000000000000 : ℝ)))))))))))) ≤ (285469339 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h5003 (add_le_add h5009 (add_le_add h5011 (add_le_add h5021 (add_le_add h5023 (add_le_add h5039 (add_le_add h5051 (add_le_add h5059 (add_le_add h5077 (add_le_add h5081 (add_le_add h5087 h5099))))))))))) hUle
private theorem block_5100_5200_k7q2 : (∑ p ∈ (Finset.Ico 5100 5200).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (254489940 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 5100 5200).filter Nat.Prime, f p) ≤ (254489940 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 5100 5200).filter Nat.Prime = ({5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h5101 : f 5101 ≤ (23437820 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5101 12 3 85371918810 7142128534 23437820 (by decide +kernel)) ; have h5107 : f 5107 ≤ (23399744 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5107 12 3 85383674297 7146327728 23399744 (by decide +kernel)) ; have h5113 : f 5113 ≤ (23361774 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5113 12 3 85395415982 7150524456 23361774 (by decide +kernel)) ; have h5119 : f 5119 ≤ (23323910 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5119 12 3 85407143896 7154718722 23323910 (by decide +kernel)) ; have h5147 : f 5147 ≤ (23148595 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5147 12 3 85461693028 7174259543 23148595 (by decide +kernel)) ; have h5153 : f 5153 ≤ (23111321 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5153 12 3 85473343515 7178439941 23111321 (by decide +kernel)) ; have h5167 : f 5167 ≤ (23024749 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5167 12 3 85500475315 7188184749 23024749 (by decide +kernel)) ; have h5171 : f 5171 ≤ (23000116 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5171 12 3 85508213756 7190966555 23000116 (by decide +kernel)) ; have h5179 : f 5179 ≤ (22950986 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5179 12 3 85523672696 7196526940 22950986 (by decide +kernel)) ; have h5189 : f 5189 ≤ (22889826 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5189 12 3 85542962826 7203471385 22889826 (by decide +kernel)) ; have h5197 : f 5197 ≤ (22841099 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5197 12 3 85558368182 7209022125 22841099 (by decide +kernel))
  rw [show (∑ p ∈ ({5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197} : Finset ℕ), f p) = f 5101 + (f 5107 + (f 5113 + (f 5119 + (f 5147 + (f 5153 + (f 5167 + (f 5171 + (f 5179 + (f 5189 + (f 5197)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (23437820 / 1000000000000 : ℝ) + ((23399744 / 1000000000000 : ℝ) + ((23361774 / 1000000000000 : ℝ) + ((23323910 / 1000000000000 : ℝ) + ((23148595 / 1000000000000 : ℝ) + ((23111321 / 1000000000000 : ℝ) + ((23024749 / 1000000000000 : ℝ) + ((23000116 / 1000000000000 : ℝ) + ((22950986 / 1000000000000 : ℝ) + ((22889826 / 1000000000000 : ℝ) + ((22841099 / 1000000000000 : ℝ))))))))))) ≤ (254489940 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h5101 (add_le_add h5107 (add_le_add h5113 (add_le_add h5119 (add_le_add h5147 (add_le_add h5153 (add_le_add h5167 (add_le_add h5171 (add_le_add h5179 (add_le_add h5189 h5197)))))))))) hUle
private theorem block_5200_5300_k7q2 : (∑ p ∈ (Finset.Ico 5200 5300).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (225071405 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 5200 5300).filter Nat.Prime, f p) ≤ (225071405 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 5200 5300).filter Nat.Prime = ({5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h5209 : f 5209 ≤ (22768342 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5209 12 3 85581431810 7217340230 22768342 (by decide +kernel)) ; have h5227 : f 5227 ≤ (22659949 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5227 12 3 85615927820 7229799443 22659949 (by decide +kernel)) ; have h5231 : f 5231 ≤ (22635981 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5231 12 3 85623577467 7232565243 22635981 (by decide +kernel)) ; have h5233 : f 5233 ≤ (22624014 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5233 12 3 85627400097 7233947746 22624014 (by decide +kernel)) ; have h5237 : f 5237 ≤ (22600112 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5237 12 3 85635040976 7236711960 22600112 (by decide +kernel)) ; have h5261 : f 5261 ≤ (22457605 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5261 12 3 85680764051 7253275122 22457605 (by decide +kernel)) ; have h5273 : f 5273 ≤ (22386929 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5273 12 3 85703547430 7261542535 22386929 (by decide +kernel)) ; have h5279 : f 5279 ≤ (22351734 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5279 12 3 85714919683 7265672714 22351734 (by decide +kernel)) ; have h5281 : f 5281 ≤ (22340023 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5281 12 3 85718707562 7267048919 22340023 (by decide +kernel)) ; have h5297 : f 5297 ≤ (22246716 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5297 12 3 85748959051 7278049189 22246716 (by decide +kernel))
  rw [show (∑ p ∈ ({5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297} : Finset ℕ), f p) = f 5209 + (f 5227 + (f 5231 + (f 5233 + (f 5237 + (f 5261 + (f 5273 + (f 5279 + (f 5281 + (f 5297))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (22768342 / 1000000000000 : ℝ) + ((22659949 / 1000000000000 : ℝ) + ((22635981 / 1000000000000 : ℝ) + ((22624014 / 1000000000000 : ℝ) + ((22600112 / 1000000000000 : ℝ) + ((22457605 / 1000000000000 : ℝ) + ((22386929 / 1000000000000 : ℝ) + ((22351734 / 1000000000000 : ℝ) + ((22340023 / 1000000000000 : ℝ) + ((22246716 / 1000000000000 : ℝ)))))))))) ≤ (225071405 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h5209 (add_le_add h5227 (add_le_add h5231 (add_le_add h5233 (add_le_add h5237 (add_le_add h5261 (add_le_add h5273 (add_le_add h5279 (add_le_add h5281 h5297))))))))) hUle
private theorem block_5300_5400_k7q2 : (∑ p ∈ (Finset.Ico 5300 5400).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (219290501 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 5300 5400).filter Nat.Prime, f p) ≤ (219290501 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 5300 5400).filter Nat.Prime = ({5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h5303 : f 5303 ≤ (22211898 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5303 12 3 85760279807 7282170006 22211898 (by decide +kernel)) ; have h5309 : f 5309 ≤ (22177173 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5309 12 3 85771587762 7286288492 22177173 (by decide +kernel)) ; have h5323 : f 5323 ≤ (22096510 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5323 12 3 85797923368 7295889253 22096510 (by decide +kernel)) ; have h5333 : f 5333 ≤ (22039201 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5333 12 3 85816692143 7302739212 22039201 (by decide +kernel)) ; have h5347 : f 5347 ≤ (21959396 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5347 12 3 85842909387 7312318373 21959396 (by decide +kernel)) ; have h5351 : f 5351 ≤ (21936686 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5351 12 3 85850387421 7315052973 21936686 (by decide +kernel)) ; have h5381 : f 5381 ≤ (21767634 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5381 12 3 85906295134 7335529974 21767634 (by decide +kernel)) ; have h5387 : f 5387 ≤ (21734092 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5387 12 3 85917439267 7339618518 21734092 (by decide +kernel)) ; have h5393 : f 5393 ≤ (21700638 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5393 12 3 85928570994 7343704787 21700638 (by decide +kernel)) ; have h5399 : f 5399 ≤ (21667273 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5399 12 3 85939690343 7347788783 21667273 (by decide +kernel))
  rw [show (∑ p ∈ ({5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399} : Finset ℕ), f p) = f 5303 + (f 5309 + (f 5323 + (f 5333 + (f 5347 + (f 5351 + (f 5381 + (f 5387 + (f 5393 + (f 5399))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (22211898 / 1000000000000 : ℝ) + ((22177173 / 1000000000000 : ℝ) + ((22096510 / 1000000000000 : ℝ) + ((22039201 / 1000000000000 : ℝ) + ((21959396 / 1000000000000 : ℝ) + ((21936686 / 1000000000000 : ℝ) + ((21767634 / 1000000000000 : ℝ) + ((21734092 / 1000000000000 : ℝ) + ((21700638 / 1000000000000 : ℝ) + ((21667273 / 1000000000000 : ℝ)))))))))) ≤ (219290501 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h5303 (add_le_add h5309 (add_le_add h5323 (add_le_add h5333 (add_le_add h5347 (add_le_add h5351 (add_le_add h5381 (add_le_add h5387 (add_le_add h5393 h5399))))))))) hUle
private theorem block_5400_5500_k7q2 : (∑ p ∈ (Finset.Ico 5400 5500).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (278494867 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 5400 5500).filter Nat.Prime, f p) ≤ (278494867 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 5400 5500).filter Nat.Prime = ({5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h5407 : f 5407 ≤ (21622922 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5407 12 3 85954496935 7353230582 21622922 (by decide +kernel)) ; have h5413 : f 5413 ≤ (21589761 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5413 12 3 85965587510 7357309290 21589761 (by decide +kernel)) ; have h5417 : f 5417 ≤ (21567703 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5417 12 3 85972974398 7360027173 21567703 (by decide +kernel)) ; have h5419 : f 5419 ≤ (21556688 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5419 12 3 85976665798 7361385739 21556688 (by decide +kernel)) ; have h5431 : f 5431 ≤ (21490801 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5431 12 3 85998785623 7369531871 21490801 (by decide +kernel)) ; have h5437 : f 5437 ≤ (21457987 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5437 12 3 86009827215 7373601562 21457987 (by decide +kernel)) ; have h5441 : f 5441 ≤ (21436158 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5441 12 3 86017181509 7376313442 21436158 (by decide +kernel)) ; have h5443 : f 5443 ≤ (21425258 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5443 12 3 86020856628 7377669008 21425258 (by decide +kernel)) ; have h5449 : f 5449 ≤ (21392616 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5449 12 3 86031873890 7381734213 21392616 (by decide +kernel)) ; have h5471 : f 5471 ≤ (21273653 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5471 12 3 86072166987 7396620850 21273653 (by decide +kernel)) ; have h5477 : f 5477 ≤ (21241405 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5477 12 3 86083127895 7400675644 21241405 (by decide +kernel)) ; have h5479 : f 5479 ≤ (21230674 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5479 12 3 86086778863 7402026749 21230674 (by decide +kernel)) ; have h5483 : f 5483 ≤ (21209241 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5483 12 3 86094076802 7404728219 21209241 (by decide +kernel))
  rw [show (∑ p ∈ ({5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483} : Finset ℕ), f p) = f 5407 + (f 5413 + (f 5417 + (f 5419 + (f 5431 + (f 5437 + (f 5441 + (f 5443 + (f 5449 + (f 5471 + (f 5477 + (f 5479 + (f 5483)))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (21622922 / 1000000000000 : ℝ) + ((21589761 / 1000000000000 : ℝ) + ((21567703 / 1000000000000 : ℝ) + ((21556688 / 1000000000000 : ℝ) + ((21490801 / 1000000000000 : ℝ) + ((21457987 / 1000000000000 : ℝ) + ((21436158 / 1000000000000 : ℝ) + ((21425258 / 1000000000000 : ℝ) + ((21392616 / 1000000000000 : ℝ) + ((21273653 / 1000000000000 : ℝ) + ((21241405 / 1000000000000 : ℝ) + ((21230674 / 1000000000000 : ℝ) + ((21209241 / 1000000000000 : ℝ))))))))))))) ≤ (278494867 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h5407 (add_le_add h5413 (add_le_add h5417 (add_le_add h5419 (add_le_add h5431 (add_le_add h5437 (add_le_add h5441 (add_le_add h5443 (add_le_add h5449 (add_le_add h5471 (add_le_add h5477 (add_le_add h5479 h5483)))))))))))) hUle
private theorem block_5500_5600_k7q2 : (∑ p ∈ (Finset.Ico 5500 5600).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (271694782 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 5500 5600).filter Nat.Prime, f p) ≤ (271694782 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 5500 5600).filter Nat.Prime = ({5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h5501 : f 5501 ≤ (21113249 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5501 12 3 86126851778 7416872656 21113249 (by decide +kernel)) ; have h5503 : f 5503 ≤ (21102629 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5503 12 3 86130486820 7418220810 21102629 (by decide +kernel)) ; have h5507 : f 5507 ≤ (21081417 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5507 12 3 86137752943 7420916385 21081417 (by decide +kernel)) ; have h5519 : f 5519 ≤ (21018000 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5519 12 3 86159519686 7428997240 21018000 (by decide +kernel)) ; have h5521 : f 5521 ≤ (21007462 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5521 12 3 86163142875 7430343195 21007462 (by decide +kernel)) ; have h5527 : f 5527 ≤ (20975903 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5527 12 3 86174004571 7434379597 20975903 (by decide +kernel)) ; have h5531 : f 5531 ≤ (20954909 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5531 12 3 86181239153 7437069315 20954909 (by decide +kernel)) ; have h5557 : f 5557 ≤ (20819322 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5557 12 3 86228136790 7454528824 20819322 (by decide +kernel)) ; have h5563 : f 5563 ≤ (20788246 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5563 12 3 86238928158 7458552138 20788246 (by decide +kernel)) ; have h5569 : f 5569 ≤ (20757250 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5569 12 3 86249707894 7462573282 20757250 (by decide +kernel)) ; have h5573 : f 5573 ≤ (20736629 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5573 12 3 86256887935 7465252842 20736629 (by decide +kernel)) ; have h5581 : f 5581 ≤ (20695494 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5581 12 3 86271232568 7470609078 20695494 (by decide +kernel)) ; have h5591 : f 5591 ≤ (20644272 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5591 12 3 86289134472 7477298977 20644272 (by decide +kernel))
  rw [show (∑ p ∈ ({5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591} : Finset ℕ), f p) = f 5501 + (f 5503 + (f 5507 + (f 5519 + (f 5521 + (f 5527 + (f 5531 + (f 5557 + (f 5563 + (f 5569 + (f 5573 + (f 5581 + (f 5591)))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (21113249 / 1000000000000 : ℝ) + ((21102629 / 1000000000000 : ℝ) + ((21081417 / 1000000000000 : ℝ) + ((21018000 / 1000000000000 : ℝ) + ((21007462 / 1000000000000 : ℝ) + ((20975903 / 1000000000000 : ℝ) + ((20954909 / 1000000000000 : ℝ) + ((20819322 / 1000000000000 : ℝ) + ((20788246 / 1000000000000 : ℝ) + ((20757250 / 1000000000000 : ℝ) + ((20736629 / 1000000000000 : ℝ) + ((20695494 / 1000000000000 : ℝ) + ((20644272 / 1000000000000 : ℝ))))))))))))) ≤ (271694782 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h5501 (add_le_add h5503 (add_le_add h5507 (add_le_add h5519 (add_le_add h5521 (add_le_add h5527 (add_le_add h5531 (add_le_add h5557 (add_le_add h5563 (add_le_add h5569 (add_le_add h5573 (add_le_add h5581 h5591)))))))))))) hUle
private theorem block_5600_5700_k7q2 : (∑ p ∈ (Finset.Ico 5600 5700).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (243644882 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 5600 5700).filter Nat.Prime, f p) ≤ (243644882 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 5600 5700).filter Nat.Prime = ({5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h5623 : f 5623 ≤ (20481813 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5623 12 3 86346206151 7498666548 20481813 (by decide +kernel)) ; have h5639 : f 5639 ≤ (20401403 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5639 12 3 86374620309 7509327533 20401403 (by decide +kernel)) ; have h5641 : f 5641 ≤ (20391390 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5641 12 3 86378166409 7510659092 20391390 (by decide +kernel)) ; have h5647 : f 5647 ≤ (20361402 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5647 12 3 86388797170 7514652353 20361402 (by decide +kernel)) ; have h5651 : f 5651 ≤ (20341451 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5651 12 3 86395878070 7517313349 20341451 (by decide +kernel)) ; have h5653 : f 5653 ≤ (20331488 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5653 12 3 86399416641 7518643494 20331488 (by decide +kernel)) ; have h5657 : f 5657 ≤ (20311588 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5657 12 3 86406490028 7521303078 20311588 (by decide +kernel)) ; have h5659 : f 5659 ≤ (20301651 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5659 12 3 86410024847 7522632517 20301651 (by decide +kernel)) ; have h5669 : f 5669 ≤ (20252088 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5669 12 3 86427680221 7529276193 20252088 (by decide +kernel)) ; have h5683 : f 5683 ≤ (20183047 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5683 12 3 86452345494 7538567503 20183047 (by decide +kernel)) ; have h5689 : f 5689 ≤ (20153582 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5689 12 3 86462897730 7542545989 20153582 (by decide +kernel)) ; have h5693 : f 5693 ≤ (20133979 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5693 12 3 86469926373 7545197147 20133979 (by decide +kernel))
  rw [show (∑ p ∈ ({5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693} : Finset ℕ), f p) = f 5623 + (f 5639 + (f 5641 + (f 5647 + (f 5651 + (f 5653 + (f 5657 + (f 5659 + (f 5669 + (f 5683 + (f 5689 + (f 5693))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (20481813 / 1000000000000 : ℝ) + ((20401403 / 1000000000000 : ℝ) + ((20391390 / 1000000000000 : ℝ) + ((20361402 / 1000000000000 : ℝ) + ((20341451 / 1000000000000 : ℝ) + ((20331488 / 1000000000000 : ℝ) + ((20311588 / 1000000000000 : ℝ) + ((20301651 / 1000000000000 : ℝ) + ((20252088 / 1000000000000 : ℝ) + ((20183047 / 1000000000000 : ℝ) + ((20153582 / 1000000000000 : ℝ) + ((20133979 / 1000000000000 : ℝ)))))))))))) ≤ (243644882 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h5623 (add_le_add h5639 (add_le_add h5641 (add_le_add h5647 (add_le_add h5651 (add_le_add h5653 (add_le_add h5657 (add_le_add h5659 (add_le_add h5669 (add_le_add h5683 (add_le_add h5689 h5693))))))))))) hUle
private theorem block_5700_5800_k7q2 : (∑ p ∈ (Finset.Ico 5700 5800).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (198819940 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 5700 5800).filter Nat.Prime, f p) ≤ (198819940 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 5700 5800).filter Nat.Prime = ({5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h5701 : f 5701 ≤ (20094872 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5701 12 3 86483968856 7550496672 20094872 (by decide +kernel)) ; have h5711 : f 5711 ≤ (20046171 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5711 12 3 86501494275 7557115851 20046171 (by decide +kernel)) ; have h5717 : f 5717 ≤ (20017048 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5717 12 3 86511994803 7561084578 20017048 (by decide +kernel)) ; have h5737 : f 5737 ≤ (19920491 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5737 12 3 86546917142 7574298647 19920491 (by decide +kernel)) ; have h5741 : f 5741 ≤ (19901276 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5741 12 3 86553886999 7576938695 19901276 (by decide +kernel)) ; have h5743 : f 5743 ≤ (19891680 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5743 12 3 86557370107 7578258375 19891680 (by decide +kernel)) ; have h5749 : f 5749 ≤ (19862940 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5749 12 3 86567812156 7582216034 19862940 (by decide +kernel)) ; have h5779 : f 5779 ≤ (19720304 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5779 12 3 86619859473 7601973427 19720304 (by decide +kernel)) ; have h5783 : f 5783 ≤ (19701418 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5783 12 3 86626778693 7604603868 19701418 (by decide +kernel)) ; have h5791 : f 5791 ≤ (19663740 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5791 12 3 86640602787 7609862022 19663740 (by decide +kernel))
  rw [show (∑ p ∈ ({5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791} : Finset ℕ), f p) = f 5701 + (f 5711 + (f 5717 + (f 5737 + (f 5741 + (f 5743 + (f 5749 + (f 5779 + (f 5783 + (f 5791))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (20094872 / 1000000000000 : ℝ) + ((20046171 / 1000000000000 : ℝ) + ((20017048 / 1000000000000 : ℝ) + ((19920491 / 1000000000000 : ℝ) + ((19901276 / 1000000000000 : ℝ) + ((19891680 / 1000000000000 : ℝ) + ((19862940 / 1000000000000 : ℝ) + ((19720304 / 1000000000000 : ℝ) + ((19701418 / 1000000000000 : ℝ) + ((19663740 / 1000000000000 : ℝ)))))))))) ≤ (198819940 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h5701 (add_le_add h5711 (add_le_add h5717 (add_le_add h5737 (add_le_add h5741 (add_le_add h5743 (add_le_add h5749 (add_le_add h5779 (add_le_add h5783 h5791))))))))) hUle
private theorem block_5800_5900_k7q2 : (∑ p ∈ (Finset.Ico 5800 5900).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (310419853 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 5800 5900).filter Nat.Prime, f p) ≤ (310419853 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 5800 5900).filter Nat.Prime = ({5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h5801 : f 5801 ≤ (19616816 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5801 12 3 86657856073 7616429609 19616816 (by decide +kernel)) ; have h5807 : f 5807 ≤ (19588754 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5807 12 3 86668193775 7620367445 19588754 (by decide +kernel)) ; have h5813 : f 5813 ≤ (19560760 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5813 12 3 86678520800 7624303246 19560760 (by decide +kernel)) ; have h5821 : f 5821 ≤ (19523542 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5821 12 3 86692273599 7629547824 19523542 (by decide +kernel)) ; have h5827 : f 5827 ≤ (19495708 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5827 12 3 86702575801 7633478892 19495708 (by decide +kernel)) ; have h5839 : f 5839 ≤ (19440244 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5839 12 3 86723148417 7641334961 19440244 (by decide +kernel)) ; have h5843 : f 5843 ≤ (19421816 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5843 12 3 86729996562 7643951857 19421816 (by decide +kernel)) ; have h5849 : f 5849 ≤ (19394231 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5849 12 3 86740259994 7647875521 19394231 (by decide +kernel)) ; have h5851 : f 5851 ≤ (19385050 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5851 12 3 86743678798 7649182962 19385050 (by decide +kernel)) ; have h5857 : f 5857 ≤ (19357554 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5857 12 3 86753928204 7653103945 19357554 (by decide +kernel)) ; have h5861 : f 5861 ≤ (19339260 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5861 12 3 86760755310 7655716818 19339260 (by decide +kernel)) ; have h5867 : f 5867 ≤ (19311875 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5867 12 3 86770987237 7659634456 19311875 (by decide +kernel)) ; have h5869 : f 5869 ≤ (19302762 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5869 12 3 86774395554 7660939890 19302762 (by decide +kernel)) ; have h5879 : f 5879 ≤ (19257304 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5879 12 3 86791419738 7667463726 19257304 (by decide +kernel)) ; have h5881 : f 5881 ≤ (19248235 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5881 12 3 86794821100 7668767828 19248235 (by decide +kernel)) ; have h5897 : f 5897 ≤ (19175942 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5897 12 3 86821990424 7679192665 19175942 (by decide +kernel))
  rw [show (∑ p ∈ ({5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897} : Finset ℕ), f p) = f 5801 + (f 5807 + (f 5813 + (f 5821 + (f 5827 + (f 5839 + (f 5843 + (f 5849 + (f 5851 + (f 5857 + (f 5861 + (f 5867 + (f 5869 + (f 5879 + (f 5881 + (f 5897))))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (19616816 / 1000000000000 : ℝ) + ((19588754 / 1000000000000 : ℝ) + ((19560760 / 1000000000000 : ℝ) + ((19523542 / 1000000000000 : ℝ) + ((19495708 / 1000000000000 : ℝ) + ((19440244 / 1000000000000 : ℝ) + ((19421816 / 1000000000000 : ℝ) + ((19394231 / 1000000000000 : ℝ) + ((19385050 / 1000000000000 : ℝ) + ((19357554 / 1000000000000 : ℝ) + ((19339260 / 1000000000000 : ℝ) + ((19311875 / 1000000000000 : ℝ) + ((19302762 / 1000000000000 : ℝ) + ((19257304 / 1000000000000 : ℝ) + ((19248235 / 1000000000000 : ℝ) + ((19175942 / 1000000000000 : ℝ)))))))))))))))) ≤ (310419853 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h5801 (add_le_add h5807 (add_le_add h5813 (add_le_add h5821 (add_le_add h5827 (add_le_add h5839 (add_le_add h5843 (add_le_add h5849 (add_le_add h5851 (add_le_add h5857 (add_le_add h5861 (add_le_add h5867 (add_le_add h5869 (add_le_add h5879 (add_le_add h5881 h5897))))))))))))))) hUle
private theorem block_5900_6000_k7q2 : (∑ p ∈ (Finset.Ico 5900 6000).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (132746728 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 5900 6000).filter Nat.Prime, f p) ≤ (132746728 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 5900 6000).filter Nat.Prime = ({5903, 5923, 5927, 5939, 5953, 5981, 5987} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h5903 : f 5903 ≤ (19148952 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5903 12 3 86832159920 7683098333 19148952 (by decide +kernel)) ; have h5923 : f 5923 ≤ (19059455 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5923 12 3 86865983742 7696102909 19059455 (by decide +kernel)) ; have h5927 : f 5927 ≤ (19041642 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5927 12 3 86872734799 7698701189 19041642 (by decide +kernel)) ; have h5939 : f 5939 ≤ (18988373 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5939 12 3 86892960669 7706490770 18988373 (by decide +kernel)) ; have h5953 : f 5953 ≤ (18926548 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5953 12 3 86916505930 7715568676 18926548 (by decide +kernel)) ; have h5981 : f 5981 ≤ (18803928 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5981 12 3 86963430788 7733692520 18803928 (by decide +kernel)) ; have h5987 : f 5987 ≤ (18777830 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 5987 12 3 86973457532 7737570678 18777830 (by decide +kernel))
  rw [show (∑ p ∈ ({5903, 5923, 5927, 5939, 5953, 5981, 5987} : Finset ℕ), f p) = f 5903 + (f 5923 + (f 5927 + (f 5939 + (f 5953 + (f 5981 + (f 5987)))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (19148952 / 1000000000000 : ℝ) + ((19059455 / 1000000000000 : ℝ) + ((19041642 / 1000000000000 : ℝ) + ((18988373 / 1000000000000 : ℝ) + ((18926548 / 1000000000000 : ℝ) + ((18803928 / 1000000000000 : ℝ) + ((18777830 / 1000000000000 : ℝ))))))) ≤ (132746728 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h5903 (add_le_add h5923 (add_le_add h5927 (add_le_add h5939 (add_le_add h5953 (add_le_add h5981 h5987)))))) hUle
private theorem block_6000_6100_k7q2 : (∑ p ∈ (Finset.Ico 6000 6100).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (221987278 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 6000 6100).filter Nat.Prime, f p) ≤ (221987278 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 6000 6100).filter Nat.Prime = ({6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h6007 : f 6007 ≤ (18691283 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6007 12 3 87006807587 7750483855 18691283 (by decide +kernel)) ; have h6011 : f 6011 ≤ (18674055 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6011 12 3 87013464272 7753063910 18674055 (by decide +kernel)) ; have h6029 : f 6029 ≤ (18596867 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6029 12 3 87043364641 7764663547 18596867 (by decide +kernel)) ; have h6037 : f 6037 ≤ (18562737 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6037 12 3 87056625052 7769813382 18562737 (by decide +kernel)) ; have h6043 : f 6043 ≤ (18537210 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6043 12 3 87066558833 7773673520 18537210 (by decide +kernel)) ; have h6047 : f 6047 ≤ (18520225 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6047 12 3 87073175875 7776245880 18520225 (by decide +kernel)) ; have h6053 : f 6053 ≤ (18494798 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6053 12 3 87083093237 7780102827 18494798 (by decide +kernel)) ; have h6067 : f 6067 ≤ (18435701 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6067 12 3 87106195571 7789094941 18435701 (by decide +kernel)) ; have h6073 : f 6073 ≤ (18410473 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6073 12 3 87116080257 7792945527 18410473 (by decide +kernel)) ; have h6079 : f 6079 ≤ (18385303 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6079 12 3 87125955181 7796794213 18385303 (by decide +kernel)) ; have h6089 : f 6089 ≤ (18343485 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6089 12 3 87142391750 7803204469 18343485 (by decide +kernel)) ; have h6091 : f 6091 ≤ (18335141 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6091 12 3 87145675824 7804485889 18335141 (by decide +kernel))
  rw [show (∑ p ∈ ({6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091} : Finset ℕ), f p) = f 6007 + (f 6011 + (f 6029 + (f 6037 + (f 6043 + (f 6047 + (f 6053 + (f 6067 + (f 6073 + (f 6079 + (f 6089 + (f 6091))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (18691283 / 1000000000000 : ℝ) + ((18674055 / 1000000000000 : ℝ) + ((18596867 / 1000000000000 : ℝ) + ((18562737 / 1000000000000 : ℝ) + ((18537210 / 1000000000000 : ℝ) + ((18520225 / 1000000000000 : ℝ) + ((18494798 / 1000000000000 : ℝ) + ((18435701 / 1000000000000 : ℝ) + ((18410473 / 1000000000000 : ℝ) + ((18385303 / 1000000000000 : ℝ) + ((18343485 / 1000000000000 : ℝ) + ((18335141 / 1000000000000 : ℝ)))))))))))) ≤ (221987278 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h6007 (add_le_add h6011 (add_le_add h6029 (add_le_add h6037 (add_le_add h6043 (add_le_add h6047 (add_le_add h6053 (add_le_add h6067 (add_le_add h6073 (add_le_add h6079 (add_le_add h6089 h6091))))))))))) hUle
private theorem block_6100_6200_k7q2 : (∑ p ∈ (Finset.Ico 6100 6200).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (199121047 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 6100 6200).filter Nat.Prime, f p) ≤ (199121047 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 6100 6200).filter Nat.Prime = ({6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h6101 : f 6101 ≤ (18293519 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6101 12 3 87162080038 7810889834 18293519 (by decide +kernel)) ; have h6113 : f 6113 ≤ (18243785 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6113 12 3 87181729640 7818567643 18243785 (by decide +kernel)) ; have h6121 : f 6121 ≤ (18210758 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6121 12 3 87194807958 7823681997 18210758 (by decide +kernel)) ; have h6131 : f 6131 ≤ (18169618 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6131 12 3 87211131839 7830070242 18169618 (by decide +kernel)) ; have h6133 : f 6133 ≤ (18161409 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6133 12 3 87214393420 7831347265 18161409 (by decide +kernel)) ; have h6143 : f 6143 ≤ (18120460 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6143 12 3 87230685387 7837729262 18120460 (by decide +kernel)) ; have h6151 : f 6151 ≤ (18087815 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6151 12 3 87243699878 7842831121 18087815 (by decide +kernel)) ; have h6163 : f 6163 ≤ (18039036 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6163 12 3 87263189911 7850477692 18039036 (by decide +kernel)) ; have h6173 : f 6173 ≤ (17998558 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6173 12 3 87279402638 7856844150 17998558 (by decide +kernel)) ; have h6197 : f 6197 ≤ (17902046 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6197 12 3 87318206278 7872102641 17902046 (by decide +kernel)) ; have h6199 : f 6199 ≤ (17894043 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6199 12 3 87321433128 7873372847 17894043 (by decide +kernel))
  rw [show (∑ p ∈ ({6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199} : Finset ℕ), f p) = f 6101 + (f 6113 + (f 6121 + (f 6131 + (f 6133 + (f 6143 + (f 6151 + (f 6163 + (f 6173 + (f 6197 + (f 6199)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (18293519 / 1000000000000 : ℝ) + ((18243785 / 1000000000000 : ℝ) + ((18210758 / 1000000000000 : ℝ) + ((18169618 / 1000000000000 : ℝ) + ((18161409 / 1000000000000 : ℝ) + ((18120460 / 1000000000000 : ℝ) + ((18087815 / 1000000000000 : ℝ) + ((18039036 / 1000000000000 : ℝ) + ((17998558 / 1000000000000 : ℝ) + ((17902046 / 1000000000000 : ℝ) + ((17894043 / 1000000000000 : ℝ))))))))))) ≤ (199121047 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h6101 (add_le_add h6113 (add_le_add h6121 (add_le_add h6131 (add_le_add h6133 (add_le_add h6143 (add_le_add h6151 (add_le_add h6163 (add_le_add h6173 (add_le_add h6197 h6199)))))))))) hUle
private theorem block_6200_6300_k7q2 : (∑ p ∈ (Finset.Ico 6200 6300).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (230001133 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 6200 6300).filter Nat.Prime, f p) ≤ (230001133 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 6200 6300).filter Nat.Prime = ({6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h6203 : f 6203 ≤ (17878056 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6203 12 3 87327883706 7875912645 17878056 (by decide +kernel)) ; have h6211 : f 6211 ≤ (17846156 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6211 12 3 87340772394 7880989785 17846156 (by decide +kernel)) ; have h6217 : f 6217 ≤ (17822294 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6217 12 3 87350428021 7884795495 17822294 (by decide +kernel)) ; have h6221 : f 6221 ≤ (17806417 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6221 12 3 87356859929 7887331614 17806417 (by decide +kernel)) ; have h6229 : f 6229 ≤ (17774735 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6229 12 3 87369711349 7892401408 17774735 (by decide +kernel)) ; have h6247 : f 6247 ≤ (17703804 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6247 12 3 87398566801 7903796556 17703804 (by decide +kernel)) ; have h6257 : f 6257 ≤ (17664607 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6257 12 3 87414561703 7910120100 17664607 (by decide +kernel)) ; have h6263 : f 6263 ≤ (17641160 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6263 12 3 87424146379 7913911801 17641160 (by decide +kernel)) ; have h6269 : f 6269 ≤ (17617767 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6269 12 3 87433721877 7917701686 17617767 (by decide +kernel)) ; have h6271 : f 6271 ≤ (17609981 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6271 12 3 87436911673 7918964578 17609981 (by decide +kernel)) ; have h6277 : f 6277 ≤ (17586658 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6277 12 3 87446474961 7922752047 17586658 (by decide +kernel)) ; have h6287 : f 6287 ≤ (17547905 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6287 12 3 87462393481 7929060473 17547905 (by decide +kernel)) ; have h6299 : f 6299 ≤ (17501593 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6299 12 3 87481462316 7936623967 17501593 (by decide +kernel))
  rw [show (∑ p ∈ ({6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299} : Finset ℕ), f p) = f 6203 + (f 6211 + (f 6217 + (f 6221 + (f 6229 + (f 6247 + (f 6257 + (f 6263 + (f 6269 + (f 6271 + (f 6277 + (f 6287 + (f 6299)))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (17878056 / 1000000000000 : ℝ) + ((17846156 / 1000000000000 : ℝ) + ((17822294 / 1000000000000 : ℝ) + ((17806417 / 1000000000000 : ℝ) + ((17774735 / 1000000000000 : ℝ) + ((17703804 / 1000000000000 : ℝ) + ((17664607 / 1000000000000 : ℝ) + ((17641160 / 1000000000000 : ℝ) + ((17617767 / 1000000000000 : ℝ) + ((17609981 / 1000000000000 : ℝ) + ((17586658 / 1000000000000 : ℝ) + ((17547905 / 1000000000000 : ℝ) + ((17501593 / 1000000000000 : ℝ))))))))))))) ≤ (230001133 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h6203 (add_le_add h6211 (add_le_add h6217 (add_le_add h6221 (add_le_add h6229 (add_le_add h6247 (add_le_add h6257 (add_le_add h6263 (add_le_add h6269 (add_le_add h6271 (add_le_add h6277 (add_le_add h6287 h6299)))))))))))) hUle
private theorem block_6300_6400_k7q2 : (∑ p ∈ (Finset.Ico 6300 6400).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (259656356 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 6300 6400).filter Nat.Prime, f p) ≤ (259656356 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 6300 6400).filter Nat.Prime = ({6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h6301 : f 6301 ≤ (17493895 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6301 12 3 87484636923 7937883848 17493895 (by decide +kernel)) ; have h6311 : f 6311 ≤ (17455491 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6311 12 3 87500494859 7944180259 17455491 (by decide +kernel)) ; have h6317 : f 6317 ≤ (17432518 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6317 12 3 87509997564 7947955712 17432518 (by decide +kernel)) ; have h6323 : f 6323 ≤ (17409597 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6323 12 3 87519491248 7951729371 17409597 (by decide +kernel)) ; have h6329 : f 6329 ≤ (17386727 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6329 12 3 87528975928 7955501241 17386727 (by decide +kernel)) ; have h6337 : f 6337 ≤ (17356314 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6337 12 3 87541608190 7960527620 17356314 (by decide +kernel)) ; have h6343 : f 6343 ≤ (17333565 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6343 12 3 87551071926 7964295323 17333565 (by decide +kernel)) ; have h6353 : f 6353 ≤ (17295762 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6353 12 3 87566824945 7970570870 17295762 (by decide +kernel)) ; have h6359 : f 6359 ≤ (17273148 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6359 12 3 87576264858 7974333827 17273148 (by decide +kernel)) ; have h6361 : f 6361 ≤ (17265621 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6361 12 3 87579409517 7975587752 17265621 (by decide +kernel)) ; have h6367 : f 6367 ≤ (17243075 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6367 12 3 87588837564 7979348344 17243075 (by decide +kernel)) ; have h6373 : f 6373 ≤ (17220579 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6373 12 3 87598256731 7983107164 17220579 (by decide +kernel)) ; have h6379 : f 6379 ≤ (17198133 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6379 12 3 87607667034 7986864215 17198133 (by decide +kernel)) ; have h6389 : f 6389 ≤ (17160835 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6389 12 3 87623331222 7993122043 17160835 (by decide +kernel)) ; have h6397 : f 6397 ≤ (17131096 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6397 12 3 87635844931 7998124780 17131096 (by decide +kernel))
  rw [show (∑ p ∈ ({6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397} : Finset ℕ), f p) = f 6301 + (f 6311 + (f 6317 + (f 6323 + (f 6329 + (f 6337 + (f 6343 + (f 6353 + (f 6359 + (f 6361 + (f 6367 + (f 6373 + (f 6379 + (f 6389 + (f 6397)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (17493895 / 1000000000000 : ℝ) + ((17455491 / 1000000000000 : ℝ) + ((17432518 / 1000000000000 : ℝ) + ((17409597 / 1000000000000 : ℝ) + ((17386727 / 1000000000000 : ℝ) + ((17356314 / 1000000000000 : ℝ) + ((17333565 / 1000000000000 : ℝ) + ((17295762 / 1000000000000 : ℝ) + ((17273148 / 1000000000000 : ℝ) + ((17265621 / 1000000000000 : ℝ) + ((17243075 / 1000000000000 : ℝ) + ((17220579 / 1000000000000 : ℝ) + ((17198133 / 1000000000000 : ℝ) + ((17160835 / 1000000000000 : ℝ) + ((17131096 / 1000000000000 : ℝ))))))))))))))) ≤ (259656356 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h6301 (add_le_add h6311 (add_le_add h6317 (add_le_add h6323 (add_le_add h6329 (add_le_add h6337 (add_le_add h6343 (add_le_add h6353 (add_le_add h6359 (add_le_add h6361 (add_le_add h6367 (add_le_add h6373 (add_le_add h6379 (add_le_add h6389 h6397)))))))))))))) hUle
private theorem block_6400_6500_k7q2 : (∑ p ∈ (Finset.Ico 6400 6500).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (135267926 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 6400 6500).filter Nat.Prime, f p) ≤ (135267926 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 6400 6500).filter Nat.Prime = ({6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h6421 : f 6421 ≤ (17042408 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6421 12 3 87673292376 8013114251 17042408 (by decide +kernel)) ; have h6427 : f 6427 ≤ (17020359 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6427 12 3 87682632368 8016857239 17020359 (by decide +kernel)) ; have h6449 : f 6449 ≤ (16939929 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6449 12 3 87716804566 8030566605 16939929 (by decide +kernel)) ; have h6451 : f 6451 ≤ (16932650 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6451 12 3 87719905347 8031811750 16932650 (by decide +kernel)) ; have h6469 : f 6469 ≤ (16867375 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6469 12 3 87747769195 8043009387 16867375 (by decide +kernel)) ; have h6473 : f 6473 ≤ (16852928 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6473 12 3 87753950632 8045495634 16852928 (by decide +kernel)) ; have h6481 : f 6481 ≤ (16824098 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6481 12 3 87766302056 8050465825 16824098 (by decide +kernel)) ; have h6491 : f 6491 ≤ (16788179 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6491 12 3 87781719913 8056674251 16788179 (by decide +kernel))
  rw [show (∑ p ∈ ({6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491} : Finset ℕ), f p) = f 6421 + (f 6427 + (f 6449 + (f 6451 + (f 6469 + (f 6473 + (f 6481 + (f 6491))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (17042408 / 1000000000000 : ℝ) + ((17020359 / 1000000000000 : ℝ) + ((16939929 / 1000000000000 : ℝ) + ((16932650 / 1000000000000 : ℝ) + ((16867375 / 1000000000000 : ℝ) + ((16852928 / 1000000000000 : ℝ) + ((16824098 / 1000000000000 : ℝ) + ((16788179 / 1000000000000 : ℝ)))))))) ≤ (135267926 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h6421 (add_le_add h6427 (add_le_add h6449 (add_le_add h6451 (add_le_add h6469 (add_le_add h6473 (add_le_add h6481 h6491))))))) hUle
private theorem block_6500_6600_k7q2 : (∑ p ∈ (Finset.Ico 6500 6600).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (181982510 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 6500 6600).filter Nat.Prime, f p) ≤ (181982510 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 6500 6600).filter Nat.Prime = ({6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h6521 : f 6521 ≤ (16681207 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6521 12 3 87827831376 8075270893 16681207 (by decide +kernel)) ; have h6529 : f 6529 ≤ (16652879 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6529 12 3 87840091941 8080222769 16652879 (by decide +kernel)) ; have h6547 : f 6547 ≤ (16589440 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6547 12 3 87867623378 8091353409 16589440 (by decide +kernel)) ; have h6551 : f 6551 ≤ (16575399 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6551 12 3 87873731196 8093824806 16575399 (by decide +kernel)) ; have h6553 : f 6553 ≤ (16568386 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6553 12 3 87876783706 8095060222 16568386 (by decide +kernel)) ; have h6563 : f 6563 ≤ (16533397 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6563 12 3 87892032298 8101234473 16533397 (by decide +kernel)) ; have h6569 : f 6569 ≤ (16512464 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6569 12 3 87901170305 8104936767 16512464 (by decide +kernel)) ; have h6571 : f 6571 ≤ (16505497 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6571 12 3 87904214453 8106170489 16505497 (by decide +kernel)) ; have h6577 : f 6577 ≤ (16484625 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6577 12 3 87913341340 8109870529 16484625 (by decide +kernel)) ; have h6581 : f 6581 ≤ (16470736 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6581 12 3 87919421307 8112336284 16470736 (by decide +kernel)) ; have h6599 : f 6599 ≤ (16408480 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6599 12 3 87946735509 8123422923 16408480 (by decide +kernel))
  rw [show (∑ p ∈ ({6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599} : Finset ℕ), f p) = f 6521 + (f 6529 + (f 6547 + (f 6551 + (f 6553 + (f 6563 + (f 6569 + (f 6571 + (f 6577 + (f 6581 + (f 6599)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (16681207 / 1000000000000 : ℝ) + ((16652879 / 1000000000000 : ℝ) + ((16589440 / 1000000000000 : ℝ) + ((16575399 / 1000000000000 : ℝ) + ((16568386 / 1000000000000 : ℝ) + ((16533397 / 1000000000000 : ℝ) + ((16512464 / 1000000000000 : ℝ) + ((16505497 / 1000000000000 : ℝ) + ((16484625 / 1000000000000 : ℝ) + ((16470736 / 1000000000000 : ℝ) + ((16408480 / 1000000000000 : ℝ))))))))))) ≤ (181982510 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h6521 (add_le_add h6529 (add_le_add h6547 (add_le_add h6551 (add_le_add h6553 (add_le_add h6563 (add_le_add h6569 (add_le_add h6571 (add_le_add h6577 (add_le_add h6581 h6599)))))))))) hUle
private theorem block_6600_6700_k7q2 : (∑ p ∈ (Finset.Ico 6600 6700).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (162117154 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 6600 6700).filter Nat.Prime, f p) ≤ (162117154 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 6600 6700).filter Nat.Prime = ({6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h6607 : f 6607 ≤ (16380941 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6607 12 3 87958851249 8128345465 16380941 (by decide +kernel)) ; have h6619 : f 6619 ≤ (16339780 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6619 12 3 87976997381 8135723692 16339780 (by decide +kernel)) ; have h6637 : f 6637 ≤ (16278370 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6637 12 3 88004154991 8146778504 16278370 (by decide +kernel)) ; have h6653 : f 6653 ≤ (16224114 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6653 12 3 88028233330 8156592425 16224114 (by decide +kernel)) ; have h6659 : f 6659 ≤ (16203848 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6659 12 3 88037247782 8160269603 16203848 (by decide +kernel)) ; have h6661 : f 6661 ≤ (16197103 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6661 12 3 88040250794 8161494961 16197103 (by decide +kernel)) ; have h6673 : f 6673 ≤ (16156730 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6673 12 3 88058249957 8168843247 16156730 (by decide +kernel)) ; have h6679 : f 6679 ≤ (16136608 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6679 12 3 88067237405 8172514912 16136608 (by decide +kernel)) ; have h6689 : f 6689 ≤ (16103167 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6689 12 3 88082198559 8178630692 16103167 (by decide +kernel)) ; have h6691 : f 6691 ≤ (16096493 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6691 12 3 88085188106 8179853299 16096493 (by decide +kernel))
  rw [show (∑ p ∈ ({6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691} : Finset ℕ), f p) = f 6607 + (f 6619 + (f 6637 + (f 6653 + (f 6659 + (f 6661 + (f 6673 + (f 6679 + (f 6689 + (f 6691))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (16380941 / 1000000000000 : ℝ) + ((16339780 / 1000000000000 : ℝ) + ((16278370 / 1000000000000 : ℝ) + ((16224114 / 1000000000000 : ℝ) + ((16203848 / 1000000000000 : ℝ) + ((16197103 / 1000000000000 : ℝ) + ((16156730 / 1000000000000 : ℝ) + ((16136608 / 1000000000000 : ℝ) + ((16103167 / 1000000000000 : ℝ) + ((16096493 / 1000000000000 : ℝ)))))))))) ≤ (162117154 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h6607 (add_le_add h6619 (add_le_add h6637 (add_le_add h6653 (add_le_add h6659 (add_le_add h6661 (add_le_add h6673 (add_le_add h6679 (add_le_add h6689 h6691))))))))) hUle
private theorem block_6700_6800_k7q2 : (∑ p ∈ (Finset.Ico 6700 6800).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (190926380 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 6700 6800).filter Nat.Prime, f p) ≤ (190926380 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 6700 6800).filter Nat.Prime = ({6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h6701 : f 6701 ≤ (16063194 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6701 12 3 88100122449 8185963596 16063194 (by decide +kernel)) ; have h6703 : f 6703 ≤ (16056549 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6703 12 3 88103106643 8187185108 16056549 (by decide +kernel)) ; have h6709 : f 6709 ≤ (16036640 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6709 12 3 88112053887 8190848551 16036640 (by decide +kernel)) ; have h6719 : f 6719 ≤ (16003553 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6719 12 3 88126948194 8196950652 16003553 (by decide +kernel)) ; have h6733 : f 6733 ≤ (15957428 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6733 12 3 88147763027 8205485969 15957428 (by decide +kernel)) ; have h6737 : f 6737 ≤ (15944291 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6737 12 3 88153702173 8207923001 15944291 (by decide +kernel)) ; have h6761 : f 6761 ≤ (15865858 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6761 12 3 88189263173 8222530024 15865858 (by decide +kernel)) ; have h6763 : f 6763 ≤ (15859352 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6763 12 3 88192220890 8223746105 15859352 (by decide +kernel)) ; have h6779 : f 6779 ≤ (15807466 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6779 12 3 88215851186 8233468284 15807466 (by decide +kernel)) ; have h6781 : f 6781 ≤ (15801001 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6781 12 3 88218801050 8234682750 15801001 (by decide +kernel)) ; have h6791 : f 6791 ≤ (15768743 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6791 12 3 88233537337 8240752392 15768743 (by decide +kernel)) ; have h6793 : f 6793 ≤ (15762305 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6793 12 3 88236481991 8241965784 15762305 (by decide +kernel))
  rw [show (∑ p ∈ ({6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793} : Finset ℕ), f p) = f 6701 + (f 6703 + (f 6709 + (f 6719 + (f 6733 + (f 6737 + (f 6761 + (f 6763 + (f 6779 + (f 6781 + (f 6791 + (f 6793))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (16063194 / 1000000000000 : ℝ) + ((16056549 / 1000000000000 : ℝ) + ((16036640 / 1000000000000 : ℝ) + ((16003553 / 1000000000000 : ℝ) + ((15957428 / 1000000000000 : ℝ) + ((15944291 / 1000000000000 : ℝ) + ((15865858 / 1000000000000 : ℝ) + ((15859352 / 1000000000000 : ℝ) + ((15807466 / 1000000000000 : ℝ) + ((15801001 / 1000000000000 : ℝ) + ((15768743 / 1000000000000 : ℝ) + ((15762305 / 1000000000000 : ℝ)))))))))))) ≤ (190926380 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h6701 (add_le_add h6703 (add_le_add h6709 (add_le_add h6719 (add_le_add h6733 (add_le_add h6737 (add_le_add h6761 (add_le_add h6763 (add_le_add h6779 (add_le_add h6781 (add_le_add h6791 h6793))))))))))) hUle
private theorem block_6800_6900_k7q2 : (∑ p ∈ (Finset.Ico 6800 6900).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (186979461 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 6800 6900).filter Nat.Prime, f p) ≤ (186979461 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 6800 6900).filter Nat.Prime = ({6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h6803 : f 6803 ≤ (15730181 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6803 12 3 88251192266 8248030067 15730181 (by decide +kernel)) ; have h6823 : f 6823 ≤ (15666271 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6823 12 3 88280548063 8260145277 15666271 (by decide +kernel)) ; have h6827 : f 6827 ≤ (15653542 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6827 12 3 88286408897 8262566187 15653542 (by decide +kernel)) ; have h6829 : f 6829 ≤ (15647185 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6829 12 3 88289338026 8263776376 15647185 (by decide +kernel)) ; have h6833 : f 6833 ≤ (15634482 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6833 12 3 88295193711 8266196223 15634482 (by decide +kernel)) ; have h6841 : f 6841 ≤ (15609131 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6841 12 3 88306894807 8271033792 15609131 (by decide +kernel)) ; have h6857 : f 6857 ≤ (15558640 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6857 12 3 88330256006 8280700453 15558640 (by decide +kernel)) ; have h6863 : f 6863 ≤ (15539777 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6863 12 3 88339002406 8284322543 15539777 (by decide +kernel)) ; have h6869 : f 6869 ≤ (15520954 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6869 12 3 88347741164 8287943049 15520954 (by decide +kernel)) ; have h6871 : f 6871 ≤ (15514689 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6871 12 3 88350652387 8289149534 15514689 (by decide +kernel)) ; have h6883 : f 6883 ≤ (15477186 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6883 12 3 88368101951 8296384754 15477186 (by decide +kernel)) ; have h6899 : f 6899 ≤ (15427423 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6899 12 3 88391320777 8306021911 15427423 (by decide +kernel))
  rw [show (∑ p ∈ ({6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899} : Finset ℕ), f p) = f 6803 + (f 6823 + (f 6827 + (f 6829 + (f 6833 + (f 6841 + (f 6857 + (f 6863 + (f 6869 + (f 6871 + (f 6883 + (f 6899))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (15730181 / 1000000000000 : ℝ) + ((15666271 / 1000000000000 : ℝ) + ((15653542 / 1000000000000 : ℝ) + ((15647185 / 1000000000000 : ℝ) + ((15634482 / 1000000000000 : ℝ) + ((15609131 / 1000000000000 : ℝ) + ((15558640 / 1000000000000 : ℝ) + ((15539777 / 1000000000000 : ℝ) + ((15520954 / 1000000000000 : ℝ) + ((15514689 / 1000000000000 : ℝ) + ((15477186 / 1000000000000 : ℝ) + ((15427423 / 1000000000000 : ℝ)))))))))))) ≤ (186979461 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h6803 (add_le_add h6823 (add_le_add h6827 (add_le_add h6829 (add_le_add h6833 (add_le_add h6841 (add_le_add h6857 (add_le_add h6863 (add_le_add h6869 (add_le_add h6871 (add_le_add h6883 h6899))))))))))) hUle
private theorem block_6900_7000_k7q2 : (∑ p ∈ (Finset.Ico 6900 7000).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (198258683 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 6900 7000).filter Nat.Prime, f p) ≤ (198258683 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 6900 7000).filter Nat.Prime = ({6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h6907 : f 6907 ≤ (15402644 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6907 12 3 88402910006 8310836299 15402644 (by decide +kernel)) ; have h6911 : f 6911 ≤ (15390280 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6911 12 3 88408699589 8313242448 15390280 (by decide +kernel)) ; have h6917 : f 6917 ≤ (15371766 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6917 12 3 88417377682 8316850365 15371766 (by decide +kernel)) ; have h6947 : f 6947 ≤ (15279767 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6947 12 3 88460655557 8334866525 15279767 (by decide +kernel)) ; have h6949 : f 6949 ≤ (15273668 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6949 12 3 88463534100 8336066218 15273668 (by decide +kernel)) ; have h6959 : f 6959 ≤ (15243232 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6959 12 3 88477914404 8342062095 15243232 (by decide +kernel)) ; have h6961 : f 6961 ≤ (15237157 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6961 12 3 88480787985 8343260753 15237157 (by decide +kernel)) ; have h6967 : f 6967 ≤ (15218958 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6967 12 3 88489403777 8346855695 15218958 (by decide +kernel)) ; have h6971 : f 6971 ≤ (15206845 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6971 12 3 88495143518 8349251463 15206845 (by decide +kernel)) ; have h6977 : f 6977 ≤ (15188708 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6977 12 3 88503746958 8352843827 15188708 (by decide +kernel)) ; have h6983 : f 6983 ≤ (15170608 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6983 12 3 88512343003 8356434646 15170608 (by decide +kernel)) ; have h6991 : f 6991 ≤ (15146532 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6991 12 3 88523792915 8361220006 15146532 (by decide +kernel)) ; have h6997 : f 6997 ≤ (15128518 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 6997 12 3 88532371754 8364807230 15128518 (by decide +kernel))
  rw [show (∑ p ∈ ({6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997} : Finset ℕ), f p) = f 6907 + (f 6911 + (f 6917 + (f 6947 + (f 6949 + (f 6959 + (f 6961 + (f 6967 + (f 6971 + (f 6977 + (f 6983 + (f 6991 + (f 6997)))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (15402644 / 1000000000000 : ℝ) + ((15390280 / 1000000000000 : ℝ) + ((15371766 / 1000000000000 : ℝ) + ((15279767 / 1000000000000 : ℝ) + ((15273668 / 1000000000000 : ℝ) + ((15243232 / 1000000000000 : ℝ) + ((15237157 / 1000000000000 : ℝ) + ((15218958 / 1000000000000 : ℝ) + ((15206845 / 1000000000000 : ℝ) + ((15188708 / 1000000000000 : ℝ) + ((15170608 / 1000000000000 : ℝ) + ((15146532 / 1000000000000 : ℝ) + ((15128518 / 1000000000000 : ℝ))))))))))))) ≤ (198258683 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h6907 (add_le_add h6911 (add_le_add h6917 (add_le_add h6947 (add_le_add h6949 (add_le_add h6959 (add_le_add h6961 (add_le_add h6967 (add_le_add h6971 (add_le_add h6977 (add_le_add h6983 (add_le_add h6991 h6997)))))))))))) hUle
private theorem block_7000_7100_k7q2 : (∑ p ∈ (Finset.Ico 7000 7100).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (135045536 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 7000 7100).filter Nat.Prime, f p) ≤ (135045536 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 7000 7100).filter Nat.Prime = ({7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h7001 : f 7001 ≤ (15116529 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7001 12 3 88538086895 8367197858 15116529 (by decide +kernel)) ; have h7013 : f 7013 ≤ (15080659 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7013 12 3 88555212748 8374365647 15080659 (by decide +kernel)) ; have h7019 : f 7019 ≤ (15062779 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7019 12 3 88563764689 8377947242 15062779 (by decide +kernel)) ; have h7027 : f 7027 ≤ (15038995 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7027 12 3 88575155915 8382720322 15038995 (by decide +kernel)) ; have h7039 : f 7039 ≤ (15003440 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7039 12 3 88592218462 8389874850 15003440 (by decide +kernel)) ; have h7043 : f 7043 ≤ (14991620 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7043 12 3 88597899515 8392258337 14991620 (by decide +kernel)) ; have h7057 : f 7057 ≤ (14950377 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7057 12 3 88617757826 8400595217 14950377 (by decide +kernel)) ; have h7069 : f 7069 ≤ (14915180 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7069 12 3 88634747909 8407734534 14915180 (by decide +kernel)) ; have h7079 : f 7079 ≤ (14885957 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7079 12 3 88648884296 8413679337 14885957 (by decide +kernel))
  rw [show (∑ p ∈ ({7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079} : Finset ℕ), f p) = f 7001 + (f 7013 + (f 7019 + (f 7027 + (f 7039 + (f 7043 + (f 7057 + (f 7069 + (f 7079)))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (15116529 / 1000000000000 : ℝ) + ((15080659 / 1000000000000 : ℝ) + ((15062779 / 1000000000000 : ℝ) + ((15038995 / 1000000000000 : ℝ) + ((15003440 / 1000000000000 : ℝ) + ((14991620 / 1000000000000 : ℝ) + ((14950377 / 1000000000000 : ℝ) + ((14915180 / 1000000000000 : ℝ) + ((14885957 / 1000000000000 : ℝ))))))))) ≤ (135045536 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h7001 (add_le_add h7013 (add_le_add h7019 (add_le_add h7027 (add_le_add h7039 (add_le_add h7043 (add_le_add h7057 (add_le_add h7069 h7079)))))))) hUle
private theorem block_7100_7200_k7q2 : (∑ p ∈ (Finset.Ico 7100 7200).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (146942663 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 7100 7200).filter Nat.Prime, f p) ≤ (146942663 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 7100 7200).filter Nat.Prime = ({7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h7103 : f 7103 ≤ (14816223 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7103 12 3 88682730323 8427929757 14816223 (by decide +kernel)) ; have h7109 : f 7109 ≤ (14798876 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7109 12 3 88691173963 8431488599 14798876 (by decide +kernel)) ; have h7121 : f 7121 ≤ (14764288 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7121 12 3 88708039887 8438601779 14764288 (by decide +kernel)) ; have h7127 : f 7127 ≤ (14747046 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7127 12 3 88716462195 8442156122 14747046 (by decide +kernel)) ; have h7129 : f 7129 ≤ (14741306 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7129 12 3 88719268056 8443340571 14741306 (by decide +kernel)) ; have h7151 : f 7151 ≤ (14678421 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7151 12 3 88750080681 8456358554 14678421 (by decide +kernel)) ; have h7159 : f 7159 ≤ (14655668 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7159 12 3 88761261777 8461087400 14655668 (by decide +kernel)) ; have h7177 : f 7177 ≤ (14604693 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7177 12 3 88786373635 8471717653 14604693 (by decide +kernel)) ; have h7187 : f 7187 ≤ (14576505 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7187 12 3 88800297470 8477617589 14576505 (by decide +kernel)) ; have h7193 : f 7193 ≤ (14559637 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7193 12 3 88808642477 8481155581 14559637 (by decide +kernel))
  rw [show (∑ p ∈ ({7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193} : Finset ℕ), f p) = f 7103 + (f 7109 + (f 7121 + (f 7127 + (f 7129 + (f 7151 + (f 7159 + (f 7177 + (f 7187 + (f 7193))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (14816223 / 1000000000000 : ℝ) + ((14798876 / 1000000000000 : ℝ) + ((14764288 / 1000000000000 : ℝ) + ((14747046 / 1000000000000 : ℝ) + ((14741306 / 1000000000000 : ℝ) + ((14678421 / 1000000000000 : ℝ) + ((14655668 / 1000000000000 : ℝ) + ((14604693 / 1000000000000 : ℝ) + ((14576505 / 1000000000000 : ℝ) + ((14559637 / 1000000000000 : ℝ)))))))))) ≤ (146942663 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h7103 (add_le_add h7109 (add_le_add h7121 (add_le_add h7127 (add_le_add h7129 (add_le_add h7151 (add_le_add h7159 (add_le_add h7177 (add_le_add h7187 h7193))))))))) hUle
private theorem block_7200_7300_k7q2 : (∑ p ∈ (Finset.Ico 7200 7300).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (158721816 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 7200 7300).filter Nat.Prime, f p) ≤ (158721816 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 7200 7300).filter Nat.Prime = ({7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h7207 : f 7207 ≤ (14520408 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7207 12 3 88828087123 8489405161 14520408 (by decide +kernel)) ; have h7211 : f 7211 ≤ (14509232 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7211 12 3 88833635799 8491760712 14509232 (by decide +kernel)) ; have h7213 : f 7213 ≤ (14503650 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7213 12 3 88836408984 8492938243 14503650 (by decide +kernel)) ; have h7219 : f 7219 ≤ (14486927 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7219 12 3 88844723926 8496469855 14486927 (by decide +kernel)) ; have h7229 : f 7229 ≤ (14459127 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7229 12 3 88858566820 8502352615 14459127 (by decide +kernel)) ; have h7237 : f 7237 ≤ (14436953 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7237 12 3 88869627357 8507055894 14436953 (by decide +kernel)) ; have h7243 : f 7243 ≤ (14420360 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7243 12 3 88877914740 8510581648 14420360 (by decide +kernel)) ; have h7247 : f 7247 ≤ (14409317 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7247 12 3 88883435850 8512931340 14409317 (by decide +kernel)) ; have h7253 : f 7253 ≤ (14392779 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7253 12 3 88891711804 8516454661 14392779 (by decide +kernel)) ; have h7283 : f 7283 ≤ (14310575 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7283 12 3 88932989164 8534049449 14310575 (by decide +kernel)) ; have h7297 : f 7297 ≤ (14272488 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7297 12 3 88952193787 8542247947 14272488 (by decide +kernel))
  rw [show (∑ p ∈ ({7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297} : Finset ℕ), f p) = f 7207 + (f 7211 + (f 7213 + (f 7219 + (f 7229 + (f 7237 + (f 7243 + (f 7247 + (f 7253 + (f 7283 + (f 7297)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (14520408 / 1000000000000 : ℝ) + ((14509232 / 1000000000000 : ℝ) + ((14503650 / 1000000000000 : ℝ) + ((14486927 / 1000000000000 : ℝ) + ((14459127 / 1000000000000 : ℝ) + ((14436953 / 1000000000000 : ℝ) + ((14420360 / 1000000000000 : ℝ) + ((14409317 / 1000000000000 : ℝ) + ((14392779 / 1000000000000 : ℝ) + ((14310575 / 1000000000000 : ℝ) + ((14272488 / 1000000000000 : ℝ))))))))))) ≤ (158721816 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h7207 (add_le_add h7211 (add_le_add h7213 (add_le_add h7219 (add_le_add h7229 (add_le_add h7237 (add_le_add h7243 (add_le_add h7247 (add_le_add h7253 (add_le_add h7283 h7297)))))))))) hUle
private theorem block_7300_7400_k7q2 : (∑ p ∈ (Finset.Ico 7300 7400).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (127404012 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 7300 7400).filter Nat.Prime, f p) ≤ (127404012 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 7300 7400).filter Nat.Prime = ({7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h7307 : f 7307 ≤ (14245389 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7307 12 3 88965888834 8548099203 14245389 (by decide +kernel)) ; have h7309 : f 7309 ≤ (14239980 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7309 12 3 88968625595 8549268974 14239980 (by decide +kernel)) ; have h7321 : f 7321 ≤ (14207599 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7321 12 3 88985030451 8556284240 14207599 (by decide +kernel)) ; have h7331 : f 7331 ≤ (14180711 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7331 12 3 88998680640 8562125904 14180711 (by decide +kernel)) ; have h7333 : f 7333 ≤ (14175344 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7333 12 3 89001408443 8563293758 14175344 (by decide +kernel)) ; have h7349 : f 7349 ≤ (14132532 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7349 12 3 89023204132 8572630868 14132532 (by decide +kernel)) ; have h7351 : f 7351 ≤ (14127196 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7351 12 3 89025925257 8573797291 14127196 (by decide +kernel)) ; have h7369 : f 7369 ≤ (14079327 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7369 12 3 89050382121 8584287972 14079327 (by decide +kernel)) ; have h7393 : f 7393 ≤ (14015934 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7393 12 3 89082898525 8598255637 14015934 (by decide +kernel))
  rw [show (∑ p ∈ ({7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393} : Finset ℕ), f p) = f 7307 + (f 7309 + (f 7321 + (f 7331 + (f 7333 + (f 7349 + (f 7351 + (f 7369 + (f 7393)))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (14245389 / 1000000000000 : ℝ) + ((14239980 / 1000000000000 : ℝ) + ((14207599 / 1000000000000 : ℝ) + ((14180711 / 1000000000000 : ℝ) + ((14175344 / 1000000000000 : ℝ) + ((14132532 / 1000000000000 : ℝ) + ((14127196 / 1000000000000 : ℝ) + ((14079327 / 1000000000000 : ℝ) + ((14015934 / 1000000000000 : ℝ))))))))) ≤ (127404012 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h7307 (add_le_add h7309 (add_le_add h7321 (add_le_add h7331 (add_le_add h7333 (add_le_add h7349 (add_le_add h7351 (add_le_add h7369 h7393)))))))) hUle
private theorem block_7400_7500_k7q2 : (∑ p ∈ (Finset.Ico 7400 7500).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (152257859 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 7400 7500).filter Nat.Prime, f p) ≤ (152257859 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 7400 7500).filter Nat.Prime = ({7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h7411 : f 7411 ≤ (13968709 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7411 12 3 89107216642 8608716512 13968709 (by decide +kernel)) ; have h7417 : f 7417 ≤ (13953028 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7417 12 3 89115309561 8612200647 13953028 (by decide +kernel)) ; have h7433 : f 7433 ≤ (13911359 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7433 12 3 89136858717 8621484790 13911359 (by decide +kernel)) ; have h7451 : f 7451 ≤ (13864736 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7451 12 3 89161046153 8631917515 13864736 (by decide +kernel)) ; have h7457 : f 7457 ≤ (13849255 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7457 12 3 89169095651 8635392289 13849255 (by decide +kernel)) ; have h7459 : f 7459 ≤ (13844101 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7459 12 3 89171777378 8636550237 13844101 (by decide +kernel)) ; have h7477 : f 7477 ≤ (13797863 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7477 12 3 89195880622 8646964785 13797863 (by decide +kernel)) ; have h7481 : f 7481 ≤ (13787624 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7481 12 3 89201229019 8649277426 13787624 (by decide +kernel)) ; have h7487 : f 7487 ≤ (13772290 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7487 12 3 89209246257 8652745229 13772290 (by decide +kernel)) ; have h7489 : f 7489 ≤ (13767185 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7489 12 3 89211917243 8653900854 13767185 (by decide +kernel)) ; have h7499 : f 7499 ≤ (13741709 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7499 12 3 89225261481 8659676668 13741709 (by decide +kernel))
  rw [show (∑ p ∈ ({7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499} : Finset ℕ), f p) = f 7411 + (f 7417 + (f 7433 + (f 7451 + (f 7457 + (f 7459 + (f 7477 + (f 7481 + (f 7487 + (f 7489 + (f 7499)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (13968709 / 1000000000000 : ℝ) + ((13953028 / 1000000000000 : ℝ) + ((13911359 / 1000000000000 : ℝ) + ((13864736 / 1000000000000 : ℝ) + ((13849255 / 1000000000000 : ℝ) + ((13844101 / 1000000000000 : ℝ) + ((13797863 / 1000000000000 : ℝ) + ((13787624 / 1000000000000 : ℝ) + ((13772290 / 1000000000000 : ℝ) + ((13767185 / 1000000000000 : ℝ) + ((13741709 / 1000000000000 : ℝ))))))))))) ≤ (152257859 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h7411 (add_le_add h7417 (add_le_add h7433 (add_le_add h7451 (add_le_add h7457 (add_le_add h7459 (add_le_add h7477 (add_le_add h7481 (add_le_add h7487 (add_le_add h7489 h7499)))))))))) hUle
private theorem block_7500_7600_k7q2 : (∑ p ∈ (Finset.Ico 7500 7600).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (204116810 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 7500 7600).filter Nat.Prime, f p) ≤ (204116810 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 7500 7600).filter Nat.Prime = ({7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h7507 : f 7507 ≤ (13721386 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7507 12 3 89235924068 8664294547 13721386 (by decide +kernel)) ; have h7517 : f 7517 ≤ (13696055 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7517 12 3 89249236339 8670063436 13696055 (by decide +kernel)) ; have h7523 : f 7523 ≤ (13680894 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7523 12 3 89257215205 8673522929 13680894 (by decide +kernel)) ; have h7529 : f 7529 ≤ (13665763 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7529 12 3 89265187711 8676981041 13665763 (by decide +kernel)) ; have h7537 : f 7537 ≤ (13645632 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7537 12 3 89275807845 8681589716 13645632 (by decide +kernel)) ; have h7541 : f 7541 ≤ (13635586 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7541 12 3 89281113686 8683893136 13635586 (by decide +kernel)) ; have h7547 : f 7547 ≤ (13620540 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7547 12 3 89289067175 8687347120 13620540 (by decide +kernel)) ; have h7549 : f 7549 ≤ (13615531 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7549 12 3 89291716933 8688498144 13615531 (by decide +kernel)) ; have h7559 : f 7559 ≤ (13590534 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7559 12 3 89304955204 8694250974 13590534 (by decide +kernel)) ; have h7561 : f 7561 ≤ (13585544 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7561 12 3 89307600757 8695401083 13585544 (by decide +kernel)) ; have h7573 : f 7573 ≤ (13555669 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7573 12 3 89323459399 8702298546 13555669 (by decide +kernel)) ; have h7577 : f 7577 ≤ (13545736 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7577 12 3 89328740030 8704596486 13545736 (by decide +kernel)) ; have h7583 : f 7583 ≤ (13530860 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7583 12 3 89336655754 8708042259 13530860 (by decide +kernel)) ; have h7589 : f 7589 ≤ (13516012 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7589 12 3 89344565218 8711486669 13516012 (by decide +kernel)) ; have h7591 : f 7591 ≤ (13511068 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7591 12 3 89347200317 8712634503 13511068 (by decide +kernel))
  rw [show (∑ p ∈ ({7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591} : Finset ℕ), f p) = f 7507 + (f 7517 + (f 7523 + (f 7529 + (f 7537 + (f 7541 + (f 7547 + (f 7549 + (f 7559 + (f 7561 + (f 7573 + (f 7577 + (f 7583 + (f 7589 + (f 7591)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (13721386 / 1000000000000 : ℝ) + ((13696055 / 1000000000000 : ℝ) + ((13680894 / 1000000000000 : ℝ) + ((13665763 / 1000000000000 : ℝ) + ((13645632 / 1000000000000 : ℝ) + ((13635586 / 1000000000000 : ℝ) + ((13620540 / 1000000000000 : ℝ) + ((13615531 / 1000000000000 : ℝ) + ((13590534 / 1000000000000 : ℝ) + ((13585544 / 1000000000000 : ℝ) + ((13555669 / 1000000000000 : ℝ) + ((13545736 / 1000000000000 : ℝ) + ((13530860 / 1000000000000 : ℝ) + ((13516012 / 1000000000000 : ℝ) + ((13511068 / 1000000000000 : ℝ))))))))))))))) ≤ (204116810 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h7507 (add_le_add h7517 (add_le_add h7523 (add_le_add h7529 (add_le_add h7537 (add_le_add h7541 (add_le_add h7547 (add_le_add h7549 (add_le_add h7559 (add_le_add h7561 (add_le_add h7573 (add_le_add h7577 (add_le_add h7583 (add_le_add h7589 h7591)))))))))))))) hUle
private theorem block_7600_7700_k7q2 : (∑ p ∈ (Finset.Ico 7600 7700).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (160253768 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 7600 7700).filter Nat.Prime, f p) ≤ (160253768 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 7600 7700).filter Nat.Prime = ({7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h7603 : f 7603 ≤ (13481474 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7603 12 3 89362996350 8719518335 13481474 (by decide +kernel)) ; have h7607 : f 7607 ≤ (13471634 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7607 12 3 89368256155 8721811738 13471634 (by decide +kernel)) ; have h7621 : f 7621 ≤ (13437290 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7621 12 3 89386643725 8729833904 13437290 (by decide +kernel)) ; have h7639 : f 7639 ≤ (13393354 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7639 12 3 89410235329 8740137298 13393354 (by decide +kernel)) ; have h7643 : f 7643 ≤ (13383624 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7643 12 3 89415470360 8742425292 13383624 (by decide +kernel)) ; have h7649 : f 7649 ≤ (13369051 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7649 12 3 89423317773 8745856161 13369051 (by decide +kernel)) ; have h7669 : f 7669 ≤ (13320672 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7669 12 3 89449431442 8757282683 13320672 (by decide +kernel)) ; have h7673 : f 7673 ≤ (13311032 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7673 12 3 89454646006 8759566199 13311032 (by decide +kernel)) ; have h7681 : f 7681 ≤ (13291788 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7681 12 3 89465066984 8764131445 13291788 (by decide +kernel)) ; have h7687 : f 7687 ≤ (13277386 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7687 12 3 89472875600 8767553820 13277386 (by decide +kernel)) ; have h7691 : f 7691 ≤ (13267800 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7691 12 3 89478077959 8769834662 13267800 (by decide +kernel)) ; have h7699 : f 7699 ≤ (13248663 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7699 12 3 89488474568 8774394566 13248663 (by decide +kernel))
  rw [show (∑ p ∈ ({7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699} : Finset ℕ), f p) = f 7603 + (f 7607 + (f 7621 + (f 7639 + (f 7643 + (f 7649 + (f 7669 + (f 7673 + (f 7681 + (f 7687 + (f 7691 + (f 7699))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (13481474 / 1000000000000 : ℝ) + ((13471634 / 1000000000000 : ℝ) + ((13437290 / 1000000000000 : ℝ) + ((13393354 / 1000000000000 : ℝ) + ((13383624 / 1000000000000 : ℝ) + ((13369051 / 1000000000000 : ℝ) + ((13320672 / 1000000000000 : ℝ) + ((13311032 / 1000000000000 : ℝ) + ((13291788 / 1000000000000 : ℝ) + ((13277386 / 1000000000000 : ℝ) + ((13267800 / 1000000000000 : ℝ) + ((13248663 / 1000000000000 : ℝ)))))))))))) ≤ (160253768 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h7603 (add_le_add h7607 (add_le_add h7621 (add_le_add h7639 (add_le_add h7643 (add_le_add h7649 (add_le_add h7669 (add_le_add h7673 (add_le_add h7681 (add_le_add h7687 (add_le_add h7691 h7699))))))))))) hUle
private theorem block_7700_7800_k7q2 : (∑ p ∈ (Finset.Ico 7700 7800).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (131370004 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 7700 7800).filter Nat.Prime, f p) ≤ (131370004 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 7700 7800).filter Nat.Prime = ({7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h7703 : f 7703 ≤ (13239112 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7703 12 3 89493668824 8776673629 13239112 (by decide +kernel)) ; have h7717 : f 7717 ≤ (13205777 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7717 12 3 89511827506 8784645695 13205777 (by decide +kernel)) ; have h7723 : f 7723 ≤ (13191535 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7723 12 3 89519599719 8788060081 13191535 (by decide +kernel)) ; have h7727 : f 7727 ≤ (13182055 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7727 12 3 89524777842 8790335602 13182055 (by decide +kernel)) ; have h7741 : f 7741 ≤ (13148965 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7741 12 3 89542880191 8798295289 13148965 (by decide +kernel)) ; have h7753 : f 7753 ≤ (13120716 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7753 12 3 89558370460 8805112151 13120716 (by decide +kernel)) ; have h7757 : f 7757 ≤ (13111323 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7757 12 3 89563528558 8807383266 13111323 (by decide +kernel)) ; have h7759 : f 7759 ≤ (13106631 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7759 12 3 89566106609 8808518604 13106631 (by decide +kernel)) ; have h7789 : f 7789 ≤ (13036590 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7789 12 3 89604697866 8825531145 13036590 (by decide +kernel)) ; have h7793 : f 7793 ≤ (13027300 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7793 12 3 89609832137 8827797007 13027300 (by decide +kernel))
  rw [show (∑ p ∈ ({7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793} : Finset ℕ), f p) = f 7703 + (f 7717 + (f 7723 + (f 7727 + (f 7741 + (f 7753 + (f 7757 + (f 7759 + (f 7789 + (f 7793))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (13239112 / 1000000000000 : ℝ) + ((13205777 / 1000000000000 : ℝ) + ((13191535 / 1000000000000 : ℝ) + ((13182055 / 1000000000000 : ℝ) + ((13148965 / 1000000000000 : ℝ) + ((13120716 / 1000000000000 : ℝ) + ((13111323 / 1000000000000 : ℝ) + ((13106631 / 1000000000000 : ℝ) + ((13036590 / 1000000000000 : ℝ) + ((13027300 / 1000000000000 : ℝ)))))))))) ≤ (131370004 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h7703 (add_le_add h7717 (add_le_add h7723 (add_le_add h7727 (add_le_add h7741 (add_le_add h7753 (add_le_add h7757 (add_le_add h7759 (add_le_add h7789 h7793))))))))) hUle
private theorem block_7800_7900_k7q2 : (∑ p ∈ (Finset.Ico 7800 7900).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (128867556 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 7800 7900).filter Nat.Prime, f p) ≤ (128867556 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 7800 7900).filter Nat.Prime = ({7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h7817 : f 7817 ≤ (12971795 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7817 12 3 89640582546 8841379982 12971795 (by decide +kernel)) ; have h7823 : f 7823 ≤ (12957982 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7823 12 3 89648255402 8844772467 12957982 (by decide +kernel)) ; have h7829 : f 7829 ≤ (12944195 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7829 12 3 89655922377 8848163651 12944195 (by decide +kernel)) ; have h7841 : f 7841 ≤ (12916695 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7841 12 3 89671238722 8854942122 12916695 (by decide +kernel)) ; have h7853 : f 7853 ≤ (12889295 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7853 12 3 89686531652 8861715409 12889295 (by decide +kernel)) ; have h7867 : f 7867 ≤ (12857454 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7867 12 3 89704343907 8869611039 12857454 (by decide +kernel)) ; have h7873 : f 7873 ≤ (12843849 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7873 12 3 89711968032 8872992730 12843849 (by decide +kernel)) ; have h7877 : f 7877 ≤ (12834793 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7877 12 3 89717047557 8875246475 12834793 (by decide +kernel)) ; have h7879 : f 7879 ≤ (12830269 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7879 12 3 89719586352 8876373133 12830269 (by decide +kernel)) ; have h7883 : f 7883 ≤ (12821229 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7883 12 3 89724662010 8878626019 12821229 (by decide +kernel))
  rw [show (∑ p ∈ ({7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883} : Finset ℕ), f p) = f 7817 + (f 7823 + (f 7829 + (f 7841 + (f 7853 + (f 7867 + (f 7873 + (f 7877 + (f 7879 + (f 7883))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (12971795 / 1000000000000 : ℝ) + ((12957982 / 1000000000000 : ℝ) + ((12944195 / 1000000000000 : ℝ) + ((12916695 / 1000000000000 : ℝ) + ((12889295 / 1000000000000 : ℝ) + ((12857454 / 1000000000000 : ℝ) + ((12843849 / 1000000000000 : ℝ) + ((12834793 / 1000000000000 : ℝ) + ((12830269 / 1000000000000 : ℝ) + ((12821229 / 1000000000000 : ℝ)))))))))) ≤ (128867556 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h7817 (add_le_add h7823 (add_le_add h7829 (add_le_add h7841 (add_le_add h7853 (add_le_add h7867 (add_le_add h7873 (add_le_add h7877 (add_le_add h7879 h7883))))))))) hUle
private theorem block_7900_8000_k7q2 : (∑ p ∈ (Finset.Ico 7900 8000).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (126982549 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 7900 8000).filter Nat.Prime, f p) ≤ (126982549 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 7900 8000).filter Nat.Prime = ({7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h7901 : f 7901 ≤ (12780684 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7901 12 3 89747470659 8888756943 12780684 (by decide +kernel)) ; have h7907 : f 7907 ≤ (12767218 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7907 12 3 89755062000 8892131353 12767218 (by decide +kernel)) ; have h7919 : f 7919 ≤ (12740359 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7919 12 3 89770227424 8898876333 12740359 (by decide +kernel)) ; have h7927 : f 7927 ≤ (12722507 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7927 12 3 89780324949 8903370148 12722507 (by decide +kernel)) ; have h7933 : f 7933 ≤ (12709146 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7933 12 3 89787891411 8906739021 12709146 (by decide +kernel)) ; have h7937 : f 7937 ≤ (12700252 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7937 12 3 89792932541 8908984229 12700252 (by decide +kernel)) ; have h7949 : f 7949 ≤ (12673633 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7949 12 3 89808040708 8915716460 12673633 (by decide +kernel)) ; have h7951 : f 7951 ≤ (12669206 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7951 12 3 89810556520 8916838004 12669206 (by decide +kernel)) ; have h7963 : f 7963 ≤ (12642699 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7963 12 3 89825638116 8923564310 12642699 (by decide +kernel)) ; have h7993 : f 7993 ≤ (12576845 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 7993 12 3 89863242938 8940357934 12576845 (by decide +kernel))
  rw [show (∑ p ∈ ({7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993} : Finset ℕ), f p) = f 7901 + (f 7907 + (f 7919 + (f 7927 + (f 7933 + (f 7937 + (f 7949 + (f 7951 + (f 7963 + (f 7993))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (12780684 / 1000000000000 : ℝ) + ((12767218 / 1000000000000 : ℝ) + ((12740359 / 1000000000000 : ℝ) + ((12722507 / 1000000000000 : ℝ) + ((12709146 / 1000000000000 : ℝ) + ((12700252 / 1000000000000 : ℝ) + ((12673633 / 1000000000000 : ℝ) + ((12669206 / 1000000000000 : ℝ) + ((12642699 / 1000000000000 : ℝ) + ((12576845 / 1000000000000 : ℝ)))))))))) ≤ (126982549 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h7901 (add_le_add h7907 (add_le_add h7919 (add_le_add h7927 (add_le_add h7933 (add_le_add h7937 (add_le_add h7949 (add_le_add h7951 (add_le_add h7963 h7993))))))))) hUle
private theorem block_8000_8100_k7q2 : (∑ p ∈ (Finset.Ico 8000 8100).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (136867521 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 8000 8100).filter Nat.Prime, f p) ≤ (136867521 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 8000 8100).filter Nat.Prime = ({8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h8009 : f 8009 ≤ (12541963 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8009 12 3 89883241197 8949301648 12541963 (by decide +kernel)) ; have h8011 : f 8011 ≤ (12537615 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8011 12 3 89885738171 8950418984 12537615 (by decide +kernel)) ; have h8017 : f 8017 ≤ (12524585 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8017 12 3 89893225356 8953770155 12524585 (by decide +kernel)) ; have h8039 : f 8039 ≤ (12477005 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8039 12 3 89920630530 8966047066 12477005 (by decide +kernel)) ; have h8053 : f 8053 ≤ (12446888 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8053 12 3 89938031182 8973850901 12446888 (by decide +kernel)) ; have h8059 : f 8059 ≤ (12434019 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8059 12 3 89945479350 8977193325 12434019 (by decide +kernel)) ; have h8069 : f 8069 ≤ (12412621 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8069 12 3 89957880655 8982761268 12412621 (by decide +kernel)) ; have h8081 : f 8081 ≤ (12387026 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8081 12 3 89972741959 8989438247 12387026 (by decide +kernel)) ; have h8087 : f 8087 ≤ (12374263 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8087 12 3 89980164341 8992774877 12374263 (by decide +kernel)) ; have h8089 : f 8089 ≤ (12370014 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8089 12 3 89982637246 8993886812 12370014 (by decide +kernel)) ; have h8093 : f 8093 ≤ (12361522 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8093 12 3 89987581222 8996110270 12361522 (by decide +kernel))
  rw [show (∑ p ∈ ({8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093} : Finset ℕ), f p) = f 8009 + (f 8011 + (f 8017 + (f 8039 + (f 8053 + (f 8059 + (f 8069 + (f 8081 + (f 8087 + (f 8089 + (f 8093)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (12541963 / 1000000000000 : ℝ) + ((12537615 / 1000000000000 : ℝ) + ((12524585 / 1000000000000 : ℝ) + ((12477005 / 1000000000000 : ℝ) + ((12446888 / 1000000000000 : ℝ) + ((12434019 / 1000000000000 : ℝ) + ((12412621 / 1000000000000 : ℝ) + ((12387026 / 1000000000000 : ℝ) + ((12374263 / 1000000000000 : ℝ) + ((12370014 / 1000000000000 : ℝ) + ((12361522 / 1000000000000 : ℝ))))))))))) ≤ (136867521 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h8009 (add_le_add h8011 (add_le_add h8017 (add_le_add h8039 (add_le_add h8053 (add_le_add h8059 (add_le_add h8069 (add_le_add h8081 (add_le_add h8087 (add_le_add h8089 h8093)))))))))) hUle
private theorem block_8100_8200_k7q2 : (∑ p ∈ (Finset.Ico 8100 8200).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (122485520 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 8100 8200).filter Nat.Prime, f p) ≤ (122485520 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 8100 8200).filter Nat.Prime = ({8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h8101 : f 8101 ≤ (12344569 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8101 12 3 89997461850 9000555538 12344569 (by decide +kernel)) ; have h8111 : f 8111 ≤ (12323434 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8111 12 3 90009798930 9006109037 12323434 (by decide +kernel)) ; have h8117 : f 8117 ≤ (12310783 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8117 12 3 90017193883 9009439494 12310783 (by decide +kernel)) ; have h8123 : f 8123 ≤ (12298154 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8123 12 3 90024583374 9012768719 12298154 (by decide +kernel)) ; have h8147 : f 8147 ≤ (12247859 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8147 12 3 90054086885 9026073343 12247859 (by decide +kernel)) ; have h8161 : f 8161 ≤ (12218683 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8161 12 3 90071257175 9033825324 12218683 (by decide +kernel)) ; have h8167 : f 8167 ≤ (12206215 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8167 12 3 90078606861 9037145567 12206215 (by decide +kernel)) ; have h8171 : f 8171 ≤ (12197916 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8171 12 3 90083503654 9039358384 12197916 (by decide +kernel)) ; have h8179 : f 8179 ≤ (12181345 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8179 12 3 90093290056 9043782394 12181345 (by decide +kernel)) ; have h8191 : f 8191 ≤ (12156562 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8191 12 3 90107951735 9050414355 12156562 (by decide +kernel))
  rw [show (∑ p ∈ ({8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191} : Finset ℕ), f p) = f 8101 + (f 8111 + (f 8117 + (f 8123 + (f 8147 + (f 8161 + (f 8167 + (f 8171 + (f 8179 + (f 8191))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (12344569 / 1000000000000 : ℝ) + ((12323434 / 1000000000000 : ℝ) + ((12310783 / 1000000000000 : ℝ) + ((12298154 / 1000000000000 : ℝ) + ((12247859 / 1000000000000 : ℝ) + ((12218683 / 1000000000000 : ℝ) + ((12206215 / 1000000000000 : ℝ) + ((12197916 / 1000000000000 : ℝ) + ((12181345 / 1000000000000 : ℝ) + ((12156562 / 1000000000000 : ℝ)))))))))) ≤ (122485520 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h8101 (add_le_add h8111 (add_le_add h8117 (add_le_add h8123 (add_le_add h8147 (add_le_add h8161 (add_le_add h8167 (add_le_add h8171 (add_le_add h8179 h8191))))))))) hUle
private theorem block_8200_8300_k7q2 : (∑ p ∈ (Finset.Ico 8200 8300).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (168373218 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 8200 8300).filter Nat.Prime, f p) ≤ (168373218 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 8200 8300).filter Nat.Prime = ({8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h8209 : f 8209 ≤ (12119543 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8209 13 3 90129863955 9060353193 12119543 (by decide +kernel)) ; have h8219 : f 8219 ≤ (12099064 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8219 13 3 90142038293 9065870063 12099064 (by decide +kernel)) ; have h8221 : f 8221 ≤ (12094975 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8221 13 3 90144471383 9066973034 12094975 (by decide +kernel)) ; have h8231 : f 8231 ≤ (12074566 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8231 13 3 90156627961 9072485877 12074566 (by decide +kernel)) ; have h8233 : f 8233 ≤ (12070492 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8233 13 3 90159057505 9073588044 12070492 (by decide +kernel)) ; have h8237 : f 8237 ≤ (12062349 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8237 13 3 90163914821 9075791976 12062349 (by decide +kernel)) ; have h8243 : f 8243 ≤ (12050154 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8243 13 3 90171196375 9079096871 12050154 (by decide +kernel)) ; have h8263 : f 8263 ≤ (12009654 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8263 13 3 90195429999 9090104509 12009654 (by decide +kernel)) ; have h8269 : f 8269 ≤ (11997549 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8269 13 3 90202688649 9093404203 11997549 (by decide +kernel)) ; have h8273 : f 8273 ≤ (11989491 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8273 13 3 90207524824 9095603333 11989491 (by decide +kernel)) ; have h8287 : f 8287 ≤ (11961361 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8287 13 3 90224433040 9103296106 11961361 (by decide +kernel)) ; have h8291 : f 8291 ≤ (11953344 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8291 13 3 90229258713 9105492847 11953344 (by decide +kernel)) ; have h8293 : f 8293 ≤ (11949339 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8293 13 3 90231670676 9106591019 11949339 (by decide +kernel)) ; have h8297 : f 8297 ≤ (11941337 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8297 13 3 90236492858 9108786966 11941337 (by decide +kernel))
  rw [show (∑ p ∈ ({8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297} : Finset ℕ), f p) = f 8209 + (f 8219 + (f 8221 + (f 8231 + (f 8233 + (f 8237 + (f 8243 + (f 8263 + (f 8269 + (f 8273 + (f 8287 + (f 8291 + (f 8293 + (f 8297))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (12119543 / 1000000000000 : ℝ) + ((12099064 / 1000000000000 : ℝ) + ((12094975 / 1000000000000 : ℝ) + ((12074566 / 1000000000000 : ℝ) + ((12070492 / 1000000000000 : ℝ) + ((12062349 / 1000000000000 : ℝ) + ((12050154 / 1000000000000 : ℝ) + ((12009654 / 1000000000000 : ℝ) + ((11997549 / 1000000000000 : ℝ) + ((11989491 / 1000000000000 : ℝ) + ((11961361 / 1000000000000 : ℝ) + ((11953344 / 1000000000000 : ℝ) + ((11949339 / 1000000000000 : ℝ) + ((11941337 / 1000000000000 : ℝ)))))))))))))) ≤ (168373218 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h8209 (add_le_add h8219 (add_le_add h8221 (add_le_add h8231 (add_le_add h8233 (add_le_add h8237 (add_le_add h8243 (add_le_add h8263 (add_le_add h8269 (add_le_add h8273 (add_le_add h8287 (add_le_add h8291 (add_le_add h8293 h8297))))))))))))) hUle
private theorem block_8300_8400_k7q2 : (∑ p ∈ (Finset.Ico 8300 8400).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (106438850 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 8300 8400).filter Nat.Prime, f p) ≤ (106438850 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 8300 8400).filter Nat.Prime = ({8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h8311 : f 8311 ≤ (11913399 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8311 13 3 90253352207 9116468614 11913399 (by decide +kernel)) ; have h8317 : f 8317 ≤ (11901460 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8317 13 3 90260568950 9119758768 11901460 (by decide +kernel)) ; have h8329 : f 8329 ≤ (11877644 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8329 13 3 90274986831 9126335518 11877644 (by decide +kernel)) ; have h8353 : f 8353 ≤ (11830256 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8353 13 3 90303760379 9139474820 11830256 (by decide +kernel)) ; have h8363 : f 8363 ≤ (11810606 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8363 13 3 90315724966 9144943958 11810606 (by decide +kernel)) ; have h8369 : f 8369 ≤ (11798843 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8369 13 3 90322896852 9148223871 11798843 (by decide +kernel)) ; have h8377 : f 8377 ≤ (11783190 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8377 13 3 90332451373 9152595260 11783190 (by decide +kernel)) ; have h8387 : f 8387 ≤ (11763674 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8387 13 3 90344381702 9158056562 11763674 (by decide +kernel)) ; have h8389 : f 8389 ≤ (11759778 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8389 13 3 90346766060 9159148432 11759778 (by decide +kernel))
  rw [show (∑ p ∈ ({8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389} : Finset ℕ), f p) = f 8311 + (f 8317 + (f 8329 + (f 8353 + (f 8363 + (f 8369 + (f 8377 + (f 8387 + (f 8389)))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (11913399 / 1000000000000 : ℝ) + ((11901460 / 1000000000000 : ℝ) + ((11877644 / 1000000000000 : ℝ) + ((11830256 / 1000000000000 : ℝ) + ((11810606 / 1000000000000 : ℝ) + ((11798843 / 1000000000000 : ℝ) + ((11783190 / 1000000000000 : ℝ) + ((11763674 / 1000000000000 : ℝ) + ((11759778 / 1000000000000 : ℝ))))))))) ≤ (106438850 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h8311 (add_le_add h8317 (add_le_add h8329 (add_le_add h8353 (add_le_add h8363 (add_le_add h8369 (add_le_add h8377 (add_le_add h8387 h8389)))))))) hUle
private theorem block_8400_8500_k7q2 : (∑ p ∈ (Finset.Ico 8400 8500).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (93289847 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 8400 8500).filter Nat.Prime, f p) ≤ (93289847 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 8400 8500).filter Nat.Prime = ({8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h8419 : f 8419 ≤ (11701594 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8419 13 3 90382463385 9175510884 11701594 (by decide +kernel)) ; have h8423 : f 8423 ≤ (11693873 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8423 13 3 90387213415 9177690341 11693873 (by decide +kernel)) ; have h8429 : f 8429 ≤ (11682309 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8429 13 3 90394334232 9180958555 11682309 (by decide +kernel)) ; have h8431 : f 8431 ≤ (11678458 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8431 13 3 90396706711 9182047701 11678458 (by decide +kernel)) ; have h8443 : f 8443 ≤ (11655401 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8443 13 3 90410929778 9188579868 11655401 (by decide +kernel)) ; have h8447 : f 8447 ≤ (11647732 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8447 13 3 90415666309 9190756225 11647732 (by decide +kernel)) ; have h8461 : f 8461 ≤ (11620961 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8461 13 3 90432226521 9198369420 11620961 (by decide +kernel)) ; have h8467 : f 8467 ≤ (11609519 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8467 13 3 90439315368 9201630290 11609519 (by decide +kernel))
  rw [show (∑ p ∈ ({8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467} : Finset ℕ), f p) = f 8419 + (f 8423 + (f 8429 + (f 8431 + (f 8443 + (f 8447 + (f 8461 + (f 8467))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (11701594 / 1000000000000 : ℝ) + ((11693873 / 1000000000000 : ℝ) + ((11682309 / 1000000000000 : ℝ) + ((11678458 / 1000000000000 : ℝ) + ((11655401 / 1000000000000 : ℝ) + ((11647732 / 1000000000000 : ℝ) + ((11620961 / 1000000000000 : ℝ) + ((11609519 / 1000000000000 : ℝ)))))))) ≤ (93289847 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h8419 (add_le_add h8423 (add_le_add h8429 (add_le_add h8431 (add_le_add h8443 (add_le_add h8447 (add_le_add h8461 h8467))))))) hUle
private theorem block_8500_8600_k7q2 : (∑ p ∈ (Finset.Ico 8500 8600).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (137452694 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 8500 8600).filter Nat.Prime, f p) ≤ (137452694 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 8500 8600).filter Nat.Prime = ({8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h8501 : f 8501 ≤ (11545048 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8501 13 3 90479390858 9220086767 11545048 (by decide +kernel)) ; have h8513 : f 8513 ≤ (11522440 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8513 13 3 90493496891 9226592003 11522440 (by decide +kernel)) ; have h8521 : f 8521 ≤ (11507410 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8521 13 3 90502889870 9230926280 11507410 (by decide +kernel)) ; have h8527 : f 8527 ≤ (11496160 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8527 13 3 90509928819 9234175653 11496160 (by decide +kernel)) ; have h8537 : f 8537 ≤ (11477451 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8537 13 3 90521649402 9239588735 11477451 (by decide +kernel)) ; have h8539 : f 8539 ≤ (11473715 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8539 13 3 90523991871 9240670971 11473715 (by decide +kernel)) ; have h8543 : f 8543 ≤ (11466250 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8543 13 3 90528675163 9242835062 11466250 (by decide +kernel)) ; have h8563 : f 8563 ≤ (11429051 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8563 13 3 90552058782 9253647929 11429051 (by decide +kernel)) ; have h8573 : f 8573 ≤ (11410528 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8573 13 3 90563730118 9259049627 11410528 (by decide +kernel)) ; have h8581 : f 8581 ≤ (11395747 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8581 13 3 90573057390 9263368717 11395747 (by decide +kernel)) ; have h8597 : f 8597 ≤ (11366284 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8597 13 3 90591685873 9272000862 11366284 (by decide +kernel)) ; have h8599 : f 8599 ≤ (11362610 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8599 13 3 90594011996 9273079315 11362610 (by decide +kernel))
  rw [show (∑ p ∈ ({8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599} : Finset ℕ), f p) = f 8501 + (f 8513 + (f 8521 + (f 8527 + (f 8537 + (f 8539 + (f 8543 + (f 8563 + (f 8573 + (f 8581 + (f 8597 + (f 8599))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (11545048 / 1000000000000 : ℝ) + ((11522440 / 1000000000000 : ℝ) + ((11507410 / 1000000000000 : ℝ) + ((11496160 / 1000000000000 : ℝ) + ((11477451 / 1000000000000 : ℝ) + ((11473715 / 1000000000000 : ℝ) + ((11466250 / 1000000000000 : ℝ) + ((11429051 / 1000000000000 : ℝ) + ((11410528 / 1000000000000 : ℝ) + ((11395747 / 1000000000000 : ℝ) + ((11366284 / 1000000000000 : ℝ) + ((11362610 / 1000000000000 : ℝ)))))))))))) ≤ (137452694 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h8501 (add_le_add h8513 (add_le_add h8521 (add_le_add h8527 (add_le_add h8537 (add_le_add h8539 (add_le_add h8543 (add_le_add h8563 (add_le_add h8573 (add_le_add h8581 (add_le_add h8597 h8599))))))))))) hUle
private theorem block_8600_8700_k7q2 : (∑ p ∈ (Finset.Ico 8600 8700).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (146332164 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 8600 8700).filter Nat.Prime, f p) ≤ (146332164 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 8600 8700).filter Nat.Prime = ({8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h8609 : f 8609 ≤ (11344272 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8609 13 3 90605634498 9278469701 11344272 (by decide +kernel)) ; have h8623 : f 8623 ≤ (11318683 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8623 13 3 90621883341 9286010984 11318683 (by decide +kernel)) ; have h8627 : f 8627 ≤ (11311390 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8627 13 3 90626521022 9288164511 11311390 (by decide +kernel)) ; have h8629 : f 8629 ≤ (11307747 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8629 13 3 90628839057 9289241088 11307747 (by decide +kernel)) ; have h8641 : f 8641 ≤ (11285928 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8641 13 3 90642735990 9295697929 11285928 (by decide +kernel)) ; have h8647 : f 8647 ≤ (11275046 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8647 13 3 90649677221 9298924669 11275046 (by decide +kernel)) ; have h8663 : f 8663 ≤ (11246115 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8663 13 3 90668163651 9307523838 11246115 (by decide +kernel)) ; have h8669 : f 8669 ≤ (11235298 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8669 13 3 90675087260 9310746479 11235298 (by decide +kernel)) ; have h8677 : f 8677 ≤ (11220904 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8677 13 3 90684311290 9315041599 11220904 (by decide +kernel)) ; have h8681 : f 8681 ≤ (11213718 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8681 13 3 90688920116 9317188417 11213718 (by decide +kernel)) ; have h8689 : f 8689 ≤ (11199371 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8689 13 3 90698131400 9321480569 11199371 (by decide +kernel)) ; have h8693 : f 8693 ≤ (11192210 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8693 13 3 90702733862 9323625904 11192210 (by decide +kernel)) ; have h8699 : f 8699 ≤ (11181482 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8699 13 3 90709633587 9326842981 11181482 (by decide +kernel))
  rw [show (∑ p ∈ ({8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699} : Finset ℕ), f p) = f 8609 + (f 8623 + (f 8627 + (f 8629 + (f 8641 + (f 8647 + (f 8663 + (f 8669 + (f 8677 + (f 8681 + (f 8689 + (f 8693 + (f 8699)))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (11344272 / 1000000000000 : ℝ) + ((11318683 / 1000000000000 : ℝ) + ((11311390 / 1000000000000 : ℝ) + ((11307747 / 1000000000000 : ℝ) + ((11285928 / 1000000000000 : ℝ) + ((11275046 / 1000000000000 : ℝ) + ((11246115 / 1000000000000 : ℝ) + ((11235298 / 1000000000000 : ℝ) + ((11220904 / 1000000000000 : ℝ) + ((11213718 / 1000000000000 : ℝ) + ((11199371 / 1000000000000 : ℝ) + ((11192210 / 1000000000000 : ℝ) + ((11181482 / 1000000000000 : ℝ))))))))))))) ≤ (146332164 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h8609 (add_le_add h8623 (add_le_add h8627 (add_le_add h8629 (add_le_add h8641 (add_le_add h8647 (add_le_add h8663 (add_le_add h8669 (add_le_add h8677 (add_le_add h8681 (add_le_add h8689 (add_le_add h8693 h8699)))))))))))) hUle
private theorem block_8700_8800_k7q2 : (∑ p ∈ (Finset.Ico 8700 8800).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (122141849 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 8700 8800).filter Nat.Prime, f p) ≤ (122141849 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 8700 8800).filter Nat.Prime = ({8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h8707 : f 8707 ≤ (11167205 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8707 13 3 90718825820 9331130692 11167205 (by decide +kernel)) ; have h8713 : f 8713 ≤ (11156519 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8713 13 3 90725714454 9334345183 11156519 (by decide +kernel)) ; have h8719 : f 8719 ≤ (11145849 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8719 13 3 90732598346 9337558567 11145849 (by decide +kernel)) ; have h8731 : f 8731 ≤ (11124563 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8731 13 3 90746351930 9343982020 11124563 (by decide +kernel)) ; have h8737 : f 8737 ≤ (11113946 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8737 13 3 90753221635 9347192091 11113946 (by decide +kernel)) ; have h8741 : f 8741 ≤ (11106877 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8741 13 3 90757798818 9349331526 11106877 (by decide +kernel)) ; have h8747 : f 8747 ≤ (11096289 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8747 13 3 90764660666 9352539762 11096289 (by decide +kernel)) ; have h8753 : f 8753 ≤ (11085718 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8753 13 3 90771517809 9355746896 11085718 (by decide +kernel)) ; have h8761 : f 8761 ≤ (11071651 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8761 13 3 90780653358 9360021367 11071651 (by decide +kernel)) ; have h8779 : f 8779 ≤ (11040110 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8779 13 3 90801177881 9369631796 11040110 (by decide +kernel)) ; have h8783 : f 8783 ≤ (11033122 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8783 13 3 90805733171 9371766108 11033122 (by decide +kernel))
  rw [show (∑ p ∈ ({8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783} : Finset ℕ), f p) = f 8707 + (f 8713 + (f 8719 + (f 8731 + (f 8737 + (f 8741 + (f 8747 + (f 8753 + (f 8761 + (f 8779 + (f 8783)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (11167205 / 1000000000000 : ℝ) + ((11156519 / 1000000000000 : ℝ) + ((11145849 / 1000000000000 : ℝ) + ((11124563 / 1000000000000 : ℝ) + ((11113946 / 1000000000000 : ℝ) + ((11106877 / 1000000000000 : ℝ) + ((11096289 / 1000000000000 : ℝ) + ((11085718 / 1000000000000 : ℝ) + ((11071651 / 1000000000000 : ℝ) + ((11040110 / 1000000000000 : ℝ) + ((11033122 / 1000000000000 : ℝ))))))))))) ≤ (122141849 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h8707 (add_le_add h8713 (add_le_add h8719 (add_le_add h8731 (add_le_add h8737 (add_le_add h8741 (add_le_add h8747 (add_le_add h8753 (add_le_add h8761 (add_le_add h8779 h8783)))))))))) hUle
private theorem block_8800_8900_k7q2 : (∑ p ∈ (Finset.Ico 8800 8900).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (142050996 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 8800 8900).filter Nat.Prime, f p) ≤ (142050996 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 8800 8900).filter Nat.Prime = ({8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h8803 : f 8803 ≤ (10998294 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8803 13 3 90828478546 9382430388 10998294 (by decide +kernel)) ; have h8807 : f 8807 ≤ (10991352 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8807 13 3 90833021420 9384561790 10991352 (by decide +kernel)) ; have h8819 : f 8819 ≤ (10970568 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8819 13 3 90846637671 9390953093 10970568 (by decide +kernel)) ; have h8821 : f 8821 ≤ (10967111 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8821 13 3 90848905244 9392017887 10967111 (by decide +kernel)) ; have h8831 : f 8831 ≤ (10949852 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8831 13 3 90860235406 9397340049 10949852 (by decide +kernel)) ; have h8837 : f 8837 ≤ (10939518 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8837 13 3 90867027347 9400531899 10939518 (by decide +kernel)) ; have h8839 : f 8839 ≤ (10936078 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8839 13 3 90869290302 9401595609 10936078 (by decide +kernel)) ; have h8849 : f 8849 ≤ (10918902 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8849 13 3 90880597404 9406912352 10918902 (by decide +kernel)) ; have h8861 : f 8861 ≤ (10898353 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8861 13 3 90894149072 9413288479 10898353 (by decide +kernel)) ; have h8863 : f 8863 ≤ (10894934 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8863 13 3 90896405899 9414350747 10894934 (by decide +kernel)) ; have h8867 : f 8867 ≤ (10888103 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8867 13 3 90900918026 9416474924 10888103 (by decide +kernel)) ; have h8887 : f 8887 ≤ (10854055 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8887 13 3 90923448169 9427088627 10854055 (by decide +kernel)) ; have h8893 : f 8893 ≤ (10843876 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8893 13 3 90930197326 9430270409 10843876 (by decide +kernel))
  rw [show (∑ p ∈ ({8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893} : Finset ℕ), f p) = f 8803 + (f 8807 + (f 8819 + (f 8821 + (f 8831 + (f 8837 + (f 8839 + (f 8849 + (f 8861 + (f 8863 + (f 8867 + (f 8887 + (f 8893)))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (10998294 / 1000000000000 : ℝ) + ((10991352 / 1000000000000 : ℝ) + ((10970568 / 1000000000000 : ℝ) + ((10967111 / 1000000000000 : ℝ) + ((10949852 / 1000000000000 : ℝ) + ((10939518 / 1000000000000 : ℝ) + ((10936078 / 1000000000000 : ℝ) + ((10918902 / 1000000000000 : ℝ) + ((10898353 / 1000000000000 : ℝ) + ((10894934 / 1000000000000 : ℝ) + ((10888103 / 1000000000000 : ℝ) + ((10854055 / 1000000000000 : ℝ) + ((10843876 / 1000000000000 : ℝ))))))))))))) ≤ (142050996 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h8803 (add_le_add h8807 (add_le_add h8819 (add_le_add h8821 (add_le_add h8831 (add_le_add h8837 (add_le_add h8839 (add_le_add h8849 (add_le_add h8861 (add_le_add h8863 (add_le_add h8867 (add_le_add h8887 h8893)))))))))))) hUle
private theorem block_8900_9000_k7q2 : (∑ p ∈ (Finset.Ico 8900 9000).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (96684566 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 8900 9000).filter Nat.Prime, f p) ≤ (96684566 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 8900 9000).filter Nat.Prime = ({8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h8923 : f 8923 ≤ (10793227 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8923 13 3 90963874951 9446163242 10793227 (by decide +kernel)) ; have h8929 : f 8929 ≤ (10783146 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8929 13 3 90970596887 9449338601 10783146 (by decide +kernel)) ; have h8933 : f 8933 ≤ (10776434 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8933 13 3 90975075669 9451454914 10776434 (by decide +kernel)) ; have h8941 : f 8941 ≤ (10763031 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8941 13 3 90984027219 9455686120 10763031 (by decide +kernel)) ; have h8951 : f 8951 ≤ (10746319 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8951 13 3 90995205400 9460972465 10746319 (by decide +kernel)) ; have h8963 : f 8963 ≤ (10726322 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8963 13 3 91008602745 9467312184 10726322 (by decide +kernel)) ; have h8969 : f 8969 ≤ (10716348 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8969 13 3 91015294693 9470480452 10716348 (by decide +kernel)) ; have h8971 : f 8971 ≤ (10713026 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8971 13 3 91017524347 9471536306 10713026 (by decide +kernel)) ; have h8999 : f 8999 ≤ (10666713 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 8999 13 3 91048687422 9486305919 10666713 (by decide +kernel))
  rw [show (∑ p ∈ ({8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999} : Finset ℕ), f p) = f 8923 + (f 8929 + (f 8933 + (f 8941 + (f 8951 + (f 8963 + (f 8969 + (f 8971 + (f 8999)))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (10793227 / 1000000000000 : ℝ) + ((10783146 / 1000000000000 : ℝ) + ((10776434 / 1000000000000 : ℝ) + ((10763031 / 1000000000000 : ℝ) + ((10746319 / 1000000000000 : ℝ) + ((10726322 / 1000000000000 : ℝ) + ((10716348 / 1000000000000 : ℝ) + ((10713026 / 1000000000000 : ℝ) + ((10666713 / 1000000000000 : ℝ))))))))) ≤ (96684566 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h8923 (add_le_add h8929 (add_le_add h8933 (add_le_add h8941 (add_le_add h8951 (add_le_add h8963 (add_le_add h8969 (add_le_add h8971 h8999)))))))) hUle
private theorem block_9000_9100_k7q2 : (∑ p ∈ (Finset.Ico 9000 9100).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (116643645 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 9000 9100).filter Nat.Prime, f p) ≤ (116643645 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 9000 9100).filter Nat.Prime = ({9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h9001 : f 9001 ≤ (10663418 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9001 13 3 91050909644 9487360012 10663418 (by decide +kernel)) ; have h9007 : f 9007 ≤ (10653543 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9007 13 3 91057573350 9490521587 10653543 (by decide +kernel)) ; have h9011 : f 9011 ≤ (10646969 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9011 13 3 91062013354 9492628719 10646969 (by decide +kernel)) ; have h9013 : f 9013 ≤ (10643684 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9013 13 3 91064232617 9493682109 10643684 (by decide +kernel)) ; have h9029 : f 9029 ≤ (10617470 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9029 13 3 91081969015 9502105029 10617470 (by decide +kernel)) ; have h9041 : f 9041 ≤ (10597882 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9041 13 3 91095250699 9508417323 10597882 (by decide +kernel)) ; have h9043 : f 9043 ≤ (10594624 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9043 13 3 91097462599 9509468965 10594624 (by decide +kernel)) ; have h9049 : f 9049 ≤ (10584858 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9049 13 3 91104095365 9512623192 10584858 (by decide +kernel)) ; have h9059 : f 9059 ≤ (10568616 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9059 13 3 91115140208 9517877914 10568616 (by decide +kernel)) ; have h9067 : f 9067 ≤ (10555653 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9067 13 3 91123967308 9522079604 10555653 (by decide +kernel)) ; have h9091 : f 9091 ≤ (10516928 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9091 13 3 91150401953 9534673565 10516928 (by decide +kernel))
  rw [show (∑ p ∈ ({9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091} : Finset ℕ), f p) = f 9001 + (f 9007 + (f 9011 + (f 9013 + (f 9029 + (f 9041 + (f 9043 + (f 9049 + (f 9059 + (f 9067 + (f 9091)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (10663418 / 1000000000000 : ℝ) + ((10653543 / 1000000000000 : ℝ) + ((10646969 / 1000000000000 : ℝ) + ((10643684 / 1000000000000 : ℝ) + ((10617470 / 1000000000000 : ℝ) + ((10597882 / 1000000000000 : ℝ) + ((10594624 / 1000000000000 : ℝ) + ((10584858 / 1000000000000 : ℝ) + ((10568616 / 1000000000000 : ℝ) + ((10555653 / 1000000000000 : ℝ) + ((10516928 / 1000000000000 : ℝ))))))))))) ≤ (116643645 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h9001 (add_le_add h9007 (add_le_add h9011 (add_le_add h9013 (add_le_add h9029 (add_le_add h9041 (add_le_add h9043 (add_le_add h9049 (add_le_add h9059 (add_le_add h9067 h9091)))))))))) hUle
private theorem block_9100_9200_k7q2 : (∑ p ∈ (Finset.Ico 9100 9200).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (125046678 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 9100 9200).filter Nat.Prime, f p) ≤ (125046678 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 9100 9200).filter Nat.Prime = ({9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h9103 : f 9103 ≤ (10497656 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9103 13 3 91163593117 9540964311 10497656 (by decide +kernel)) ; have h9109 : f 9109 ≤ (10488043 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9109 13 3 91170182179 9544108130 10488043 (by decide +kernel)) ; have h9127 : f 9127 ≤ (10459294 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9127 13 3 91189923357 9553533377 10459294 (by decide +kernel)) ; have h9133 : f 9133 ≤ (10449741 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9133 13 3 91196495099 9556673061 10449741 (by decide +kernel)) ; have h9137 : f 9137 ≤ (10443381 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9137 13 3 91200873862 9558765610 10443381 (by decide +kernel)) ; have h9151 : f 9151 ≤ (10421172 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9151 13 3 91216184451 9566085928 10421172 (by decide +kernel)) ; have h9157 : f 9157 ≤ (10411678 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9157 13 3 91222738963 9569221493 10411678 (by decide +kernel)) ; have h9161 : f 9161 ≤ (10405357 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9161 13 3 91227106252 9571311299 10405357 (by decide +kernel)) ; have h9173 : f 9173 ≤ (10386435 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9173 13 3 91240196687 9577577981 10386435 (by decide +kernel)) ; have h9181 : f 9181 ≤ (10373852 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9181 13 3 91248914133 9581753492 10373852 (by decide +kernel)) ; have h9187 : f 9187 ≤ (10364432 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9187 13 3 91255447234 9584883932 10364432 (by decide +kernel)) ; have h9199 : f 9199 ≤ (10345637 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9199 13 3 91268500646 9591141746 10345637 (by decide +kernel))
  rw [show (∑ p ∈ ({9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199} : Finset ℕ), f p) = f 9103 + (f 9109 + (f 9127 + (f 9133 + (f 9137 + (f 9151 + (f 9157 + (f 9161 + (f 9173 + (f 9181 + (f 9187 + (f 9199))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (10497656 / 1000000000000 : ℝ) + ((10488043 / 1000000000000 : ℝ) + ((10459294 / 1000000000000 : ℝ) + ((10449741 / 1000000000000 : ℝ) + ((10443381 / 1000000000000 : ℝ) + ((10421172 / 1000000000000 : ℝ) + ((10411678 / 1000000000000 : ℝ) + ((10405357 / 1000000000000 : ℝ) + ((10386435 / 1000000000000 : ℝ) + ((10373852 / 1000000000000 : ℝ) + ((10364432 / 1000000000000 : ℝ) + ((10345637 / 1000000000000 : ℝ)))))))))))) ≤ (125046678 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h9103 (add_le_add h9109 (add_le_add h9127 (add_le_add h9133 (add_le_add h9137 (add_le_add h9151 (add_le_add h9157 (add_le_add h9161 (add_le_add h9173 (add_le_add h9181 (add_le_add h9187 h9199))))))))))) hUle
private theorem block_9200_9300_k7q2 : (∑ p ∈ (Finset.Ico 9200 9300).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (112961770 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 9200 9300).filter Nat.Prime, f p) ≤ (112961770 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 9200 9300).filter Nat.Prime = ({9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h9203 : f 9203 ≤ (10339384 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9203 13 3 91272848000 9593226777 10339384 (by decide +kernel)) ; have h9209 : f 9209 ≤ (10330018 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9209 13 3 91279365489 9596353474 10330018 (by decide +kernel)) ; have h9221 : f 9221 ≤ (10311329 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9221 13 3 91292387737 9602603813 10311329 (by decide +kernel)) ; have h9227 : f 9227 ≤ (10302007 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9227 13 3 91298892507 9605727458 10302007 (by decide +kernel)) ; have h9239 : f 9239 ≤ (10283404 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9239 13 3 91311889368 9611971701 10283404 (by decide +kernel)) ; have h9241 : f 9241 ≤ (10280309 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9241 13 3 91314053871 9613012014 10280309 (by decide +kernel)) ; have h9257 : f 9257 ≤ (10255609 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9257 13 3 91331353042 9621330469 10255609 (by decide +kernel)) ; have h9277 : f 9277 ≤ (10224875 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9277 13 3 91352935008 9631718434 10224875 (by decide +kernel)) ; have h9281 : f 9281 ≤ (10218747 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9281 13 3 91357245818 9633794683 10218747 (by decide +kernel)) ; have h9283 : f 9283 ≤ (10215686 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9283 13 3 91359400526 9634832639 10215686 (by decide +kernel)) ; have h9293 : f 9293 ≤ (10200402 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9293 13 3 91370167107 9640020746 10200402 (by decide +kernel))
  rw [show (∑ p ∈ ({9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293} : Finset ℕ), f p) = f 9203 + (f 9209 + (f 9221 + (f 9227 + (f 9239 + (f 9241 + (f 9257 + (f 9277 + (f 9281 + (f 9283 + (f 9293)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (10339384 / 1000000000000 : ℝ) + ((10330018 / 1000000000000 : ℝ) + ((10311329 / 1000000000000 : ℝ) + ((10302007 / 1000000000000 : ℝ) + ((10283404 / 1000000000000 : ℝ) + ((10280309 / 1000000000000 : ℝ) + ((10255609 / 1000000000000 : ℝ) + ((10224875 / 1000000000000 : ℝ) + ((10218747 / 1000000000000 : ℝ) + ((10215686 / 1000000000000 : ℝ) + ((10200402 / 1000000000000 : ℝ))))))))))) ≤ (112961770 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h9203 (add_le_add h9209 (add_le_add h9221 (add_le_add h9227 (add_le_add h9239 (add_le_add h9241 (add_le_add h9257 (add_le_add h9277 (add_le_add h9281 (add_le_add h9283 h9293)))))))))) hUle
private theorem block_9300_9400_k7q2 : (∑ p ∈ (Finset.Ico 9300 9400).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (111242376 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 9300 9400).filter Nat.Prime, f p) ≤ (111242376 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 9300 9400).filter Nat.Prime = ({9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h9311 : f 9311 ≤ (10172989 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9311 13 3 91389517791 9649352309 10172989 (by decide +kernel)) ; have h9319 : f 9319 ≤ (10160846 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9319 13 3 91398106090 9653496775 10160846 (by decide +kernel)) ; have h9323 : f 9323 ≤ (10154783 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9323 13 3 91402397475 9655568341 10154783 (by decide +kernel)) ; have h9337 : f 9337 ≤ (10133614 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9337 13 3 91417402837 9662815324 10133614 (by decide +kernel)) ; have h9341 : f 9341 ≤ (10127580 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9341 13 3 91421685950 9664884893 10127580 (by decide +kernel)) ; have h9343 : f 9343 ≤ (10124565 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9343 13 3 91423826820 9665919511 10124565 (by decide +kernel)) ; have h9349 : f 9349 ≤ (10115530 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9349 13 3 91430246679 9669022701 10115530 (by decide +kernel)) ; have h9371 : f 9371 ≤ (10082517 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9371 13 3 91453750963 9680392554 10082517 (by decide +kernel)) ; have h9377 : f 9377 ≤ (10073546 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9377 13 3 91460151646 9683491106 10073546 (by decide +kernel)) ; have h9391 : f 9391 ≤ (10052666 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9391 13 3 91475070660 9690717207 10052666 (by decide +kernel)) ; have h9397 : f 9397 ≤ (10043740 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9397 13 3 91481457716 9693812459 10043740 (by decide +kernel))
  rw [show (∑ p ∈ ({9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397} : Finset ℕ), f p) = f 9311 + (f 9319 + (f 9323 + (f 9337 + (f 9341 + (f 9343 + (f 9349 + (f 9371 + (f 9377 + (f 9391 + (f 9397)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (10172989 / 1000000000000 : ℝ) + ((10160846 / 1000000000000 : ℝ) + ((10154783 / 1000000000000 : ℝ) + ((10133614 / 1000000000000 : ℝ) + ((10127580 / 1000000000000 : ℝ) + ((10124565 / 1000000000000 : ℝ) + ((10115530 / 1000000000000 : ℝ) + ((10082517 / 1000000000000 : ℝ) + ((10073546 / 1000000000000 : ℝ) + ((10052666 / 1000000000000 : ℝ) + ((10043740 / 1000000000000 : ℝ))))))))))) ≤ (111242376 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h9311 (add_le_add h9319 (add_le_add h9323 (add_le_add h9337 (add_le_add h9341 (add_le_add h9343 (add_le_add h9349 (add_le_add h9371 (add_le_add h9377 (add_le_add h9391 h9397)))))))))) hUle
private theorem block_9400_9500_k7q2 : (∑ p ∈ (Finset.Ico 9400 9500).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (149518198 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 9400 9500).filter Nat.Prime, f p) ≤ (149518198 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 9400 9500).filter Nat.Prime = ({9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h9403 : f 9403 ≤ (10034828 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9403 13 3 91487840695 9696906723 10034828 (by decide +kernel)) ; have h9413 : f 9413 ≤ (10020004 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9413 13 3 91498469947 9702061636 10020004 (by decide +kernel)) ; have h9419 : f 9419 ≤ (10011128 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9419 13 3 91504842080 9705153270 10011128 (by decide +kernel)) ; have h9421 : f 9421 ≤ (10008172 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9421 13 3 91506965222 9706183596 10008172 (by decide +kernel)) ; have h9431 : f 9431 ≤ (9993416 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9431 13 3 91517574177 9711333585 9993416 (by decide +kernel)) ; have h9433 : f 9433 ≤ (9990469 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9433 13 3 91519694618 9712363255 9990469 (by decide +kernel)) ; have h9437 : f 9437 ≤ (9984580 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9437 13 3 91523934152 9714422267 9984580 (by decide +kernel)) ; have h9439 : f 9439 ≤ (9981637 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9439 13 3 91526053245 9715451610 9981637 (by decide +kernel)) ; have h9461 : f 9461 ≤ (9949369 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9461 13 3 91549333679 9726767191 9949369 (by decide +kernel)) ; have h9463 : f 9463 ≤ (9946445 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9463 13 3 91551447397 9727795228 9946445 (by decide +kernel)) ; have h9467 : f 9467 ≤ (9940600 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9467 13 3 91555673493 9729850975 9940600 (by decide +kernel)) ; have h9473 : f 9473 ≤ (9931844 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9473 13 3 91562009290 9732933781 9931844 (by decide +kernel)) ; have h9479 : f 9479 ≤ (9923101 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9479 13 3 91568341076 9736015612 9923101 (by decide +kernel)) ; have h9491 : f 9491 ≤ (9905654 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9491 13 3 91580992633 9742176348 9905654 (by decide +kernel)) ; have h9497 : f 9497 ≤ (9896951 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9497 13 3 91587312414 9745255255 9896951 (by decide +kernel))
  rw [show (∑ p ∈ ({9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497} : Finset ℕ), f p) = f 9403 + (f 9413 + (f 9419 + (f 9421 + (f 9431 + (f 9433 + (f 9437 + (f 9439 + (f 9461 + (f 9463 + (f 9467 + (f 9473 + (f 9479 + (f 9491 + (f 9497)))))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (10034828 / 1000000000000 : ℝ) + ((10020004 / 1000000000000 : ℝ) + ((10011128 / 1000000000000 : ℝ) + ((10008172 / 1000000000000 : ℝ) + ((9993416 / 1000000000000 : ℝ) + ((9990469 / 1000000000000 : ℝ) + ((9984580 / 1000000000000 : ℝ) + ((9981637 / 1000000000000 : ℝ) + ((9949369 / 1000000000000 : ℝ) + ((9946445 / 1000000000000 : ℝ) + ((9940600 / 1000000000000 : ℝ) + ((9931844 / 1000000000000 : ℝ) + ((9923101 / 1000000000000 : ℝ) + ((9905654 / 1000000000000 : ℝ) + ((9896951 / 1000000000000 : ℝ))))))))))))))) ≤ (149518198 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h9403 (add_le_add h9413 (add_le_add h9419 (add_le_add h9421 (add_le_add h9431 (add_le_add h9433 (add_le_add h9437 (add_le_add h9439 (add_le_add h9461 (add_le_add h9463 (add_le_add h9467 (add_le_add h9473 (add_le_add h9479 (add_le_add h9491 h9497)))))))))))))) hUle
private theorem block_9500_9600_k7q2 : (∑ p ∈ (Finset.Ico 9500 9600).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (68832441 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 9500 9600).filter Nat.Prime, f p) ≤ (68832441 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 9500 9600).filter Nat.Prime = ({9511, 9521, 9533, 9539, 9547, 9551, 9587} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h9511 : f 9511 ≤ (9876693 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9511 13 3 91602043057 9752435593 9876693 (by decide +kernel)) ; have h9521 : f 9521 ≤ (9862267 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9521 13 3 91612551675 9757561170 9862267 (by decide +kernel)) ; have h9533 : f 9533 ≤ (9845004 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9533 13 3 91625147457 9763708311 9845004 (by decide +kernel)) ; have h9539 : f 9539 ≤ (9836391 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9539 13 3 91631439403 9766780431 9836391 (by decide +kernel)) ; have h9547 : f 9547 ≤ (9824928 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9547 13 3 91639822512 9770875088 9824928 (by decide +kernel)) ; have h9551 : f 9551 ≤ (9819205 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9551 13 3 91644011432 9772921773 9819205 (by decide +kernel)) ; have h9587 : f 9587 ≤ (9767953 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9587 13 3 91681632963 9791322688 9767953 (by decide +kernel))
  rw [show (∑ p ∈ ({9511, 9521, 9533, 9539, 9547, 9551, 9587} : Finset ℕ), f p) = f 9511 + (f 9521 + (f 9533 + (f 9539 + (f 9547 + (f 9551 + (f 9587)))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (9876693 / 1000000000000 : ℝ) + ((9862267 / 1000000000000 : ℝ) + ((9845004 / 1000000000000 : ℝ) + ((9836391 / 1000000000000 : ℝ) + ((9824928 / 1000000000000 : ℝ) + ((9819205 / 1000000000000 : ℝ) + ((9767953 / 1000000000000 : ℝ))))))) ≤ (68832441 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h9511 (add_le_add h9521 (add_le_add h9533 (add_le_add h9539 (add_le_add h9547 (add_le_add h9551 h9587)))))) hUle
private theorem block_9600_9700_k7q2 : (∑ p ∈ (Finset.Ico 9600 9700).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (125888097 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 9600 9700).filter Nat.Prime, f p) ≤ (125888097 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 9600 9700).filter Nat.Prime = ({9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h9601 : f 9601 ≤ (9748146 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9601 13 3 91696225419 9798469268 9748146 (by decide +kernel)) ; have h9613 : f 9613 ≤ (9731223 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9613 13 3 91708716312 9804590761 9731223 (by decide +kernel)) ; have h9619 : f 9619 ≤ (9722780 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9619 13 3 91714955913 9807650075 9722780 (by decide +kernel)) ; have h9623 : f 9623 ≤ (9717158 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9623 13 3 91719113485 9809689087 9717158 (by decide +kernel)) ; have h9629 : f 9629 ≤ (9708736 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9629 13 3 91725346604 9812746812 9708736 (by decide +kernel)) ; have h9631 : f 9631 ≤ (9705932 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9631 13 3 91727423447 9813765841 9705932 (by decide +kernel)) ; have h9643 : f 9643 ≤ (9689134 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9643 13 3 91739875457 9819877799 9689134 (by decide +kernel)) ; have h9649 : f 9649 ≤ (9680754 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9649 13 3 91746095652 9822932352 9680754 (by decide +kernel)) ; have h9661 : f 9661 ≤ (9664030 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9661 13 3 91758524447 9829038610 9664030 (by decide +kernel)) ; have h9677 : f 9677 ≤ (9641809 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9677 13 3 91775072181 9837174391 9641809 (by decide +kernel)) ; have h9679 : f 9679 ≤ (9639038 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9679 13 3 91777138723 9838190890 9639038 (by decide +kernel)) ; have h9689 : f 9689 ≤ (9625201 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9689 13 3 91787465036 9843271813 9625201 (by decide +kernel)) ; have h9697 : f 9697 ≤ (9614156 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9697 13 3 91795718415 9847334664 9614156 (by decide +kernel))
  rw [show (∑ p ∈ ({9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697} : Finset ℕ), f p) = f 9601 + (f 9613 + (f 9619 + (f 9623 + (f 9629 + (f 9631 + (f 9643 + (f 9649 + (f 9661 + (f 9677 + (f 9679 + (f 9689 + (f 9697)))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (9748146 / 1000000000000 : ℝ) + ((9731223 / 1000000000000 : ℝ) + ((9722780 / 1000000000000 : ℝ) + ((9717158 / 1000000000000 : ℝ) + ((9708736 / 1000000000000 : ℝ) + ((9705932 / 1000000000000 : ℝ) + ((9689134 / 1000000000000 : ℝ) + ((9680754 / 1000000000000 : ℝ) + ((9664030 / 1000000000000 : ℝ) + ((9641809 / 1000000000000 : ℝ) + ((9639038 / 1000000000000 : ℝ) + ((9625201 / 1000000000000 : ℝ) + ((9614156 / 1000000000000 : ℝ))))))))))))) ≤ (125888097 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h9601 (add_le_add h9613 (add_le_add h9619 (add_le_add h9623 (add_le_add h9629 (add_le_add h9631 (add_le_add h9643 (add_le_add h9649 (add_le_add h9661 (add_le_add h9677 (add_le_add h9679 (add_le_add h9689 h9697)))))))))))) hUle
private theorem block_9700_9800_k7q2 : (∑ p ∈ (Finset.Ico 9700 9800).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (104891231 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 9700 9800).filter Nat.Prime, f p) ≤ (104891231 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 9700 9800).filter Nat.Prime = ({9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h9719 : f 9719 ≤ (9583893 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9719 13 3 91818380147 9858498871 9583893 (by decide +kernel)) ; have h9721 : f 9721 ≤ (9581150 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9721 13 3 91820437760 9859513172 9581150 (by decide +kernel)) ; have h9733 : f 9733 ≤ (9564720 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9733 13 3 91832774556 9865596788 9564720 (by decide +kernel)) ; have h9739 : f 9739 ≤ (9556523 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9739 13 3 91838937251 9868637190 9556523 (by decide +kernel)) ; have h9743 : f 9743 ≤ (9551065 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9743 13 3 91843043606 9870663604 9551065 (by decide +kernel)) ; have h9749 : f 9749 ≤ (9542888 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9749 13 3 91849199978 9873702446 9542888 (by decide +kernel)) ; have h9767 : f 9767 ≤ (9518430 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9767 13 3 91867646386 9882813364 9518430 (by decide +kernel)) ; have h9769 : f 9769 ≤ (9515719 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9769 13 3 91869693888 9883825170 9515719 (by decide +kernel)) ; have h9781 : f 9781 ≤ (9499480 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9781 13 3 91881970105 9889893831 9499480 (by decide +kernel)) ; have h9787 : f 9787 ≤ (9491379 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9787 13 3 91888102566 9892926766 9491379 (by decide +kernel)) ; have h9791 : f 9791 ≤ (9485984 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9791 13 3 91892188785 9894948206 9485984 (by decide +kernel))
  rw [show (∑ p ∈ ({9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791} : Finset ℕ), f p) = f 9719 + (f 9721 + (f 9733 + (f 9739 + (f 9743 + (f 9749 + (f 9767 + (f 9769 + (f 9781 + (f 9787 + (f 9791)))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (9583893 / 1000000000000 : ℝ) + ((9581150 / 1000000000000 : ℝ) + ((9564720 / 1000000000000 : ℝ) + ((9556523 / 1000000000000 : ℝ) + ((9551065 / 1000000000000 : ℝ) + ((9542888 / 1000000000000 : ℝ) + ((9518430 / 1000000000000 : ℝ) + ((9515719 / 1000000000000 : ℝ) + ((9499480 / 1000000000000 : ℝ) + ((9491379 / 1000000000000 : ℝ) + ((9485984 / 1000000000000 : ℝ))))))))))) ≤ (104891231 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h9719 (add_le_add h9721 (add_le_add h9733 (add_le_add h9739 (add_le_add h9743 (add_le_add h9749 (add_le_add h9767 (add_le_add h9769 (add_le_add h9781 (add_le_add h9787 h9791)))))))))) hUle
private theorem block_9800_9900_k7q2 : (∑ p ∈ (Finset.Ico 9800 9900).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (112965408 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 9800 9900).filter Nat.Prime, f p) ≤ (112965408 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 9800 9900).filter Nat.Prime = ({9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h9803 : f 9803 ≤ (9469833 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9803 13 3 91904437435 9901010049 9469833 (by decide +kernel)) ; have h9811 : f 9811 ≤ (9459091 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9811 13 3 91912594874 9905049217 9459091 (by decide +kernel)) ; have h9817 : f 9817 ≤ (9451049 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9817 13 3 91918708589 9908077512 9451049 (by decide +kernel)) ; have h9829 : f 9829 ≤ (9434999 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9829 13 3 91930924818 9914131328 9434999 (by decide +kernel)) ; have h9833 : f 9833 ≤ (9429659 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9833 13 3 91934993580 9916148445 9429659 (by decide +kernel)) ; have h9839 : f 9839 ≤ (9421659 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9839 13 3 91941093621 9919173352 9421659 (by decide +kernel)) ; have h9851 : f 9851 ≤ (9405695 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9851 13 3 91953282551 9925220400 9405695 (by decide +kernel)) ; have h9857 : f 9857 ≤ (9397730 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9857 13 3 91959371449 9928242543 9397730 (by decide +kernel)) ; have h9859 : f 9859 ≤ (9395077 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9859 13 3 91961400258 9929249719 9395077 (by decide +kernel)) ; have h9871 : f 9871 ≤ (9379190 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9871 13 3 91973564476 9935290634 9379190 (by decide +kernel)) ; have h9883 : f 9883 ≤ (9363348 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9883 13 3 91985713916 9941327879 9363348 (by decide +kernel)) ; have h9887 : f 9887 ≤ (9358078 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9887 13 3 91989760451 9943339479 9358078 (by decide +kernel))
  rw [show (∑ p ∈ ({9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887} : Finset ℕ), f p) = f 9803 + (f 9811 + (f 9817 + (f 9829 + (f 9833 + (f 9839 + (f 9851 + (f 9857 + (f 9859 + (f 9871 + (f 9883 + (f 9887))))))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (9469833 / 1000000000000 : ℝ) + ((9459091 / 1000000000000 : ℝ) + ((9451049 / 1000000000000 : ℝ) + ((9434999 / 1000000000000 : ℝ) + ((9429659 / 1000000000000 : ℝ) + ((9421659 / 1000000000000 : ℝ) + ((9405695 / 1000000000000 : ℝ) + ((9397730 / 1000000000000 : ℝ) + ((9395077 / 1000000000000 : ℝ) + ((9379190 / 1000000000000 : ℝ) + ((9363348 / 1000000000000 : ℝ) + ((9358078 / 1000000000000 : ℝ)))))))))))) ≤ (112965408 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h9803 (add_le_add h9811 (add_le_add h9817 (add_le_add h9829 (add_le_add h9833 (add_le_add h9839 (add_le_add h9851 (add_le_add h9857 (add_le_add h9859 (add_le_add h9871 (add_le_add h9883 h9887))))))))))) hUle
private theorem block_9900_10000_k7q2 : (∑ p ∈ (Finset.Ico 9900 10000).filter Nat.Prime, Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (83649989 / 1000000000000 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)); change (∑ p ∈ (Finset.Ico 9900 10000).filter Nat.Prime, f p) ≤ (83649989 / 1000000000000 : ℝ); have hfilt : (Finset.Ico 9900 10000).filter Nat.Prime = ({9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973} : Finset ℕ) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩; interval_cases p; all_goals try norm_num at hp; all_goals norm_num
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> norm_num
  rw [hfilt]; have h9901 : f 9901 ≤ (9339671 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9901 13 3 92003910443 9950376877 9339671 (by decide +kernel)) ; have h9907 : f 9907 ≤ (9331802 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9907 13 3 92009968602 9953391381 9331802 (by decide +kernel)) ; have h9923 : f 9923 ≤ (9310872 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9923 13 3 92026105771 9961425600 9310872 (by decide +kernel)) ; have h9929 : f 9929 ≤ (9303044 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9929 13 3 92032150502 9964436762 9303044 (by decide +kernel)) ; have h9931 : f 9931 ≤ (9300437 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9931 13 3 92034164601 9965440281 9300437 (by decide +kernel)) ; have h9941 : f 9941 ≤ (9287422 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9941 13 3 92044229014 9970456358 9287422 (by decide +kernel)) ; have h9949 : f 9949 ≤ (9277032 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9949 13 3 92052273258 9974467404 9277032 (by decide +kernel)) ; have h9967 : f 9967 ≤ (9253727 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9967 13 3 92070349182 9983486364 9253727 (by decide +kernel)) ; have h9973 : f 9973 ≤ (9245982 / 1000000000000 : ℝ) := (term_bound_cert_k7q2 9973 13 3 92076367236 9986490875 9245982 (by decide +kernel))
  rw [show (∑ p ∈ ({9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973} : Finset ℕ), f p) = f 9901 + (f 9907 + (f 9923 + (f 9929 + (f 9931 + (f 9941 + (f 9949 + (f 9967 + (f 9973)))))))) by simp [Finset.sum_insert, Finset.sum_singleton]]
  have hUle : (9339671 / 1000000000000 : ℝ) + ((9331802 / 1000000000000 : ℝ) + ((9310872 / 1000000000000 : ℝ) + ((9303044 / 1000000000000 : ℝ) + ((9300437 / 1000000000000 : ℝ) + ((9287422 / 1000000000000 : ℝ) + ((9277032 / 1000000000000 : ℝ) + ((9253727 / 1000000000000 : ℝ) + ((9245982 / 1000000000000 : ℝ))))))))) ≤ (83649989 / 1000000000000 : ℝ) := by norm_num
  exact le_trans (add_le_add h9901 (add_le_add h9907 (add_le_add h9923 (add_le_add h9929 (add_le_add h9931 (add_le_add h9941 (add_le_add h9949 (add_le_add h9967 h9973)))))))) hUle
private lemma sum_Ico_split_100_k7q2 (g : ℕ → ℝ) :
    (∑ p ∈ Finset.Ico 100 10000, g p) =
      (∑ p ∈ Finset.Ico 100 200, g p) + (∑ p ∈ Finset.Ico 200 300, g p) + (∑ p ∈ Finset.Ico 300 400, g p) +
      (∑ p ∈ Finset.Ico 400 500, g p) + (∑ p ∈ Finset.Ico 500 600, g p) + (∑ p ∈ Finset.Ico 600 700, g p) +
      (∑ p ∈ Finset.Ico 700 800, g p) + (∑ p ∈ Finset.Ico 800 900, g p) + (∑ p ∈ Finset.Ico 900 1000, g p) +
      (∑ p ∈ Finset.Ico 1000 1100, g p) + (∑ p ∈ Finset.Ico 1100 1200, g p) + (∑ p ∈ Finset.Ico 1200 1300, g p) +
      (∑ p ∈ Finset.Ico 1300 1400, g p) + (∑ p ∈ Finset.Ico 1400 1500, g p) + (∑ p ∈ Finset.Ico 1500 1600, g p) +
      (∑ p ∈ Finset.Ico 1600 1700, g p) + (∑ p ∈ Finset.Ico 1700 1800, g p) + (∑ p ∈ Finset.Ico 1800 1900, g p) +
      (∑ p ∈ Finset.Ico 1900 2000, g p) + (∑ p ∈ Finset.Ico 2000 2100, g p) + (∑ p ∈ Finset.Ico 2100 2200, g p) +
      (∑ p ∈ Finset.Ico 2200 2300, g p) + (∑ p ∈ Finset.Ico 2300 2400, g p) + (∑ p ∈ Finset.Ico 2400 2500, g p) +
      (∑ p ∈ Finset.Ico 2500 2600, g p) + (∑ p ∈ Finset.Ico 2600 2700, g p) + (∑ p ∈ Finset.Ico 2700 2800, g p) +
      (∑ p ∈ Finset.Ico 2800 2900, g p) + (∑ p ∈ Finset.Ico 2900 3000, g p) + (∑ p ∈ Finset.Ico 3000 3100, g p) +
      (∑ p ∈ Finset.Ico 3100 3200, g p) + (∑ p ∈ Finset.Ico 3200 3300, g p) + (∑ p ∈ Finset.Ico 3300 3400, g p) +
      (∑ p ∈ Finset.Ico 3400 3500, g p) + (∑ p ∈ Finset.Ico 3500 3600, g p) + (∑ p ∈ Finset.Ico 3600 3700, g p) +
      (∑ p ∈ Finset.Ico 3700 3800, g p) + (∑ p ∈ Finset.Ico 3800 3900, g p) + (∑ p ∈ Finset.Ico 3900 4000, g p) +
      (∑ p ∈ Finset.Ico 4000 4100, g p) + (∑ p ∈ Finset.Ico 4100 4200, g p) + (∑ p ∈ Finset.Ico 4200 4300, g p) +
      (∑ p ∈ Finset.Ico 4300 4400, g p) + (∑ p ∈ Finset.Ico 4400 4500, g p) + (∑ p ∈ Finset.Ico 4500 4600, g p) +
      (∑ p ∈ Finset.Ico 4600 4700, g p) + (∑ p ∈ Finset.Ico 4700 4800, g p) + (∑ p ∈ Finset.Ico 4800 4900, g p) +
      (∑ p ∈ Finset.Ico 4900 5000, g p) + (∑ p ∈ Finset.Ico 5000 5100, g p) + (∑ p ∈ Finset.Ico 5100 5200, g p) +
      (∑ p ∈ Finset.Ico 5200 5300, g p) + (∑ p ∈ Finset.Ico 5300 5400, g p) + (∑ p ∈ Finset.Ico 5400 5500, g p) +
      (∑ p ∈ Finset.Ico 5500 5600, g p) + (∑ p ∈ Finset.Ico 5600 5700, g p) + (∑ p ∈ Finset.Ico 5700 5800, g p) +
      (∑ p ∈ Finset.Ico 5800 5900, g p) + (∑ p ∈ Finset.Ico 5900 6000, g p) + (∑ p ∈ Finset.Ico 6000 6100, g p) +
      (∑ p ∈ Finset.Ico 6100 6200, g p) + (∑ p ∈ Finset.Ico 6200 6300, g p) + (∑ p ∈ Finset.Ico 6300 6400, g p) +
      (∑ p ∈ Finset.Ico 6400 6500, g p) + (∑ p ∈ Finset.Ico 6500 6600, g p) + (∑ p ∈ Finset.Ico 6600 6700, g p) +
      (∑ p ∈ Finset.Ico 6700 6800, g p) + (∑ p ∈ Finset.Ico 6800 6900, g p) + (∑ p ∈ Finset.Ico 6900 7000, g p) +
      (∑ p ∈ Finset.Ico 7000 7100, g p) + (∑ p ∈ Finset.Ico 7100 7200, g p) + (∑ p ∈ Finset.Ico 7200 7300, g p) +
      (∑ p ∈ Finset.Ico 7300 7400, g p) + (∑ p ∈ Finset.Ico 7400 7500, g p) + (∑ p ∈ Finset.Ico 7500 7600, g p) +
      (∑ p ∈ Finset.Ico 7600 7700, g p) + (∑ p ∈ Finset.Ico 7700 7800, g p) + (∑ p ∈ Finset.Ico 7800 7900, g p) +
      (∑ p ∈ Finset.Ico 7900 8000, g p) + (∑ p ∈ Finset.Ico 8000 8100, g p) + (∑ p ∈ Finset.Ico 8100 8200, g p) +
      (∑ p ∈ Finset.Ico 8200 8300, g p) + (∑ p ∈ Finset.Ico 8300 8400, g p) + (∑ p ∈ Finset.Ico 8400 8500, g p) +
      (∑ p ∈ Finset.Ico 8500 8600, g p) + (∑ p ∈ Finset.Ico 8600 8700, g p) + (∑ p ∈ Finset.Ico 8700 8800, g p) +
      (∑ p ∈ Finset.Ico 8800 8900, g p) + (∑ p ∈ Finset.Ico 8900 9000, g p) + (∑ p ∈ Finset.Ico 9000 9100, g p) +
      (∑ p ∈ Finset.Ico 9100 9200, g p) + (∑ p ∈ Finset.Ico 9200 9300, g p) + (∑ p ∈ Finset.Ico 9300 9400, g p) +
      (∑ p ∈ Finset.Ico 9400 9500, g p) + (∑ p ∈ Finset.Ico 9500 9600, g p) + (∑ p ∈ Finset.Ico 9600 9700, g p) +
      (∑ p ∈ Finset.Ico 9700 9800, g p) + (∑ p ∈ Finset.Ico 9800 9900, g p) + (∑ p ∈ Finset.Ico 9900 10000, g p) := by
  have s100 := (Finset.sum_Ico_consecutive g (m := 100) (n := 200) (k := 10000) (by norm_num) (by norm_num)).symm
  have s200 := (Finset.sum_Ico_consecutive g (m := 200) (n := 300) (k := 10000) (by norm_num) (by norm_num)).symm
  have s300 := (Finset.sum_Ico_consecutive g (m := 300) (n := 400) (k := 10000) (by norm_num) (by norm_num)).symm
  have s400 := (Finset.sum_Ico_consecutive g (m := 400) (n := 500) (k := 10000) (by norm_num) (by norm_num)).symm
  have s500 := (Finset.sum_Ico_consecutive g (m := 500) (n := 600) (k := 10000) (by norm_num) (by norm_num)).symm
  have s600 := (Finset.sum_Ico_consecutive g (m := 600) (n := 700) (k := 10000) (by norm_num) (by norm_num)).symm
  have s700 := (Finset.sum_Ico_consecutive g (m := 700) (n := 800) (k := 10000) (by norm_num) (by norm_num)).symm
  have s800 := (Finset.sum_Ico_consecutive g (m := 800) (n := 900) (k := 10000) (by norm_num) (by norm_num)).symm
  have s900 := (Finset.sum_Ico_consecutive g (m := 900) (n := 1000) (k := 10000) (by norm_num) (by norm_num)).symm
  have s1000 := (Finset.sum_Ico_consecutive g (m := 1000) (n := 1100) (k := 10000) (by norm_num) (by norm_num)).symm
  have s1100 := (Finset.sum_Ico_consecutive g (m := 1100) (n := 1200) (k := 10000) (by norm_num) (by norm_num)).symm
  have s1200 := (Finset.sum_Ico_consecutive g (m := 1200) (n := 1300) (k := 10000) (by norm_num) (by norm_num)).symm
  have s1300 := (Finset.sum_Ico_consecutive g (m := 1300) (n := 1400) (k := 10000) (by norm_num) (by norm_num)).symm
  have s1400 := (Finset.sum_Ico_consecutive g (m := 1400) (n := 1500) (k := 10000) (by norm_num) (by norm_num)).symm
  have s1500 := (Finset.sum_Ico_consecutive g (m := 1500) (n := 1600) (k := 10000) (by norm_num) (by norm_num)).symm
  have s1600 := (Finset.sum_Ico_consecutive g (m := 1600) (n := 1700) (k := 10000) (by norm_num) (by norm_num)).symm
  have s1700 := (Finset.sum_Ico_consecutive g (m := 1700) (n := 1800) (k := 10000) (by norm_num) (by norm_num)).symm
  have s1800 := (Finset.sum_Ico_consecutive g (m := 1800) (n := 1900) (k := 10000) (by norm_num) (by norm_num)).symm
  have s1900 := (Finset.sum_Ico_consecutive g (m := 1900) (n := 2000) (k := 10000) (by norm_num) (by norm_num)).symm
  have s2000 := (Finset.sum_Ico_consecutive g (m := 2000) (n := 2100) (k := 10000) (by norm_num) (by norm_num)).symm
  have s2100 := (Finset.sum_Ico_consecutive g (m := 2100) (n := 2200) (k := 10000) (by norm_num) (by norm_num)).symm
  have s2200 := (Finset.sum_Ico_consecutive g (m := 2200) (n := 2300) (k := 10000) (by norm_num) (by norm_num)).symm
  have s2300 := (Finset.sum_Ico_consecutive g (m := 2300) (n := 2400) (k := 10000) (by norm_num) (by norm_num)).symm
  have s2400 := (Finset.sum_Ico_consecutive g (m := 2400) (n := 2500) (k := 10000) (by norm_num) (by norm_num)).symm
  have s2500 := (Finset.sum_Ico_consecutive g (m := 2500) (n := 2600) (k := 10000) (by norm_num) (by norm_num)).symm
  have s2600 := (Finset.sum_Ico_consecutive g (m := 2600) (n := 2700) (k := 10000) (by norm_num) (by norm_num)).symm
  have s2700 := (Finset.sum_Ico_consecutive g (m := 2700) (n := 2800) (k := 10000) (by norm_num) (by norm_num)).symm
  have s2800 := (Finset.sum_Ico_consecutive g (m := 2800) (n := 2900) (k := 10000) (by norm_num) (by norm_num)).symm
  have s2900 := (Finset.sum_Ico_consecutive g (m := 2900) (n := 3000) (k := 10000) (by norm_num) (by norm_num)).symm
  have s3000 := (Finset.sum_Ico_consecutive g (m := 3000) (n := 3100) (k := 10000) (by norm_num) (by norm_num)).symm
  have s3100 := (Finset.sum_Ico_consecutive g (m := 3100) (n := 3200) (k := 10000) (by norm_num) (by norm_num)).symm
  have s3200 := (Finset.sum_Ico_consecutive g (m := 3200) (n := 3300) (k := 10000) (by norm_num) (by norm_num)).symm
  have s3300 := (Finset.sum_Ico_consecutive g (m := 3300) (n := 3400) (k := 10000) (by norm_num) (by norm_num)).symm
  have s3400 := (Finset.sum_Ico_consecutive g (m := 3400) (n := 3500) (k := 10000) (by norm_num) (by norm_num)).symm
  have s3500 := (Finset.sum_Ico_consecutive g (m := 3500) (n := 3600) (k := 10000) (by norm_num) (by norm_num)).symm
  have s3600 := (Finset.sum_Ico_consecutive g (m := 3600) (n := 3700) (k := 10000) (by norm_num) (by norm_num)).symm
  have s3700 := (Finset.sum_Ico_consecutive g (m := 3700) (n := 3800) (k := 10000) (by norm_num) (by norm_num)).symm
  have s3800 := (Finset.sum_Ico_consecutive g (m := 3800) (n := 3900) (k := 10000) (by norm_num) (by norm_num)).symm
  have s3900 := (Finset.sum_Ico_consecutive g (m := 3900) (n := 4000) (k := 10000) (by norm_num) (by norm_num)).symm
  have s4000 := (Finset.sum_Ico_consecutive g (m := 4000) (n := 4100) (k := 10000) (by norm_num) (by norm_num)).symm
  have s4100 := (Finset.sum_Ico_consecutive g (m := 4100) (n := 4200) (k := 10000) (by norm_num) (by norm_num)).symm
  have s4200 := (Finset.sum_Ico_consecutive g (m := 4200) (n := 4300) (k := 10000) (by norm_num) (by norm_num)).symm
  have s4300 := (Finset.sum_Ico_consecutive g (m := 4300) (n := 4400) (k := 10000) (by norm_num) (by norm_num)).symm
  have s4400 := (Finset.sum_Ico_consecutive g (m := 4400) (n := 4500) (k := 10000) (by norm_num) (by norm_num)).symm
  have s4500 := (Finset.sum_Ico_consecutive g (m := 4500) (n := 4600) (k := 10000) (by norm_num) (by norm_num)).symm
  have s4600 := (Finset.sum_Ico_consecutive g (m := 4600) (n := 4700) (k := 10000) (by norm_num) (by norm_num)).symm
  have s4700 := (Finset.sum_Ico_consecutive g (m := 4700) (n := 4800) (k := 10000) (by norm_num) (by norm_num)).symm
  have s4800 := (Finset.sum_Ico_consecutive g (m := 4800) (n := 4900) (k := 10000) (by norm_num) (by norm_num)).symm
  have s4900 := (Finset.sum_Ico_consecutive g (m := 4900) (n := 5000) (k := 10000) (by norm_num) (by norm_num)).symm
  have s5000 := (Finset.sum_Ico_consecutive g (m := 5000) (n := 5100) (k := 10000) (by norm_num) (by norm_num)).symm
  have s5100 := (Finset.sum_Ico_consecutive g (m := 5100) (n := 5200) (k := 10000) (by norm_num) (by norm_num)).symm
  have s5200 := (Finset.sum_Ico_consecutive g (m := 5200) (n := 5300) (k := 10000) (by norm_num) (by norm_num)).symm
  have s5300 := (Finset.sum_Ico_consecutive g (m := 5300) (n := 5400) (k := 10000) (by norm_num) (by norm_num)).symm
  have s5400 := (Finset.sum_Ico_consecutive g (m := 5400) (n := 5500) (k := 10000) (by norm_num) (by norm_num)).symm
  have s5500 := (Finset.sum_Ico_consecutive g (m := 5500) (n := 5600) (k := 10000) (by norm_num) (by norm_num)).symm
  have s5600 := (Finset.sum_Ico_consecutive g (m := 5600) (n := 5700) (k := 10000) (by norm_num) (by norm_num)).symm
  have s5700 := (Finset.sum_Ico_consecutive g (m := 5700) (n := 5800) (k := 10000) (by norm_num) (by norm_num)).symm
  have s5800 := (Finset.sum_Ico_consecutive g (m := 5800) (n := 5900) (k := 10000) (by norm_num) (by norm_num)).symm
  have s5900 := (Finset.sum_Ico_consecutive g (m := 5900) (n := 6000) (k := 10000) (by norm_num) (by norm_num)).symm
  have s6000 := (Finset.sum_Ico_consecutive g (m := 6000) (n := 6100) (k := 10000) (by norm_num) (by norm_num)).symm
  have s6100 := (Finset.sum_Ico_consecutive g (m := 6100) (n := 6200) (k := 10000) (by norm_num) (by norm_num)).symm
  have s6200 := (Finset.sum_Ico_consecutive g (m := 6200) (n := 6300) (k := 10000) (by norm_num) (by norm_num)).symm
  have s6300 := (Finset.sum_Ico_consecutive g (m := 6300) (n := 6400) (k := 10000) (by norm_num) (by norm_num)).symm
  have s6400 := (Finset.sum_Ico_consecutive g (m := 6400) (n := 6500) (k := 10000) (by norm_num) (by norm_num)).symm
  have s6500 := (Finset.sum_Ico_consecutive g (m := 6500) (n := 6600) (k := 10000) (by norm_num) (by norm_num)).symm
  have s6600 := (Finset.sum_Ico_consecutive g (m := 6600) (n := 6700) (k := 10000) (by norm_num) (by norm_num)).symm
  have s6700 := (Finset.sum_Ico_consecutive g (m := 6700) (n := 6800) (k := 10000) (by norm_num) (by norm_num)).symm
  have s6800 := (Finset.sum_Ico_consecutive g (m := 6800) (n := 6900) (k := 10000) (by norm_num) (by norm_num)).symm
  have s6900 := (Finset.sum_Ico_consecutive g (m := 6900) (n := 7000) (k := 10000) (by norm_num) (by norm_num)).symm
  have s7000 := (Finset.sum_Ico_consecutive g (m := 7000) (n := 7100) (k := 10000) (by norm_num) (by norm_num)).symm
  have s7100 := (Finset.sum_Ico_consecutive g (m := 7100) (n := 7200) (k := 10000) (by norm_num) (by norm_num)).symm
  have s7200 := (Finset.sum_Ico_consecutive g (m := 7200) (n := 7300) (k := 10000) (by norm_num) (by norm_num)).symm
  have s7300 := (Finset.sum_Ico_consecutive g (m := 7300) (n := 7400) (k := 10000) (by norm_num) (by norm_num)).symm
  have s7400 := (Finset.sum_Ico_consecutive g (m := 7400) (n := 7500) (k := 10000) (by norm_num) (by norm_num)).symm
  have s7500 := (Finset.sum_Ico_consecutive g (m := 7500) (n := 7600) (k := 10000) (by norm_num) (by norm_num)).symm
  have s7600 := (Finset.sum_Ico_consecutive g (m := 7600) (n := 7700) (k := 10000) (by norm_num) (by norm_num)).symm
  have s7700 := (Finset.sum_Ico_consecutive g (m := 7700) (n := 7800) (k := 10000) (by norm_num) (by norm_num)).symm
  have s7800 := (Finset.sum_Ico_consecutive g (m := 7800) (n := 7900) (k := 10000) (by norm_num) (by norm_num)).symm
  have s7900 := (Finset.sum_Ico_consecutive g (m := 7900) (n := 8000) (k := 10000) (by norm_num) (by norm_num)).symm
  have s8000 := (Finset.sum_Ico_consecutive g (m := 8000) (n := 8100) (k := 10000) (by norm_num) (by norm_num)).symm
  have s8100 := (Finset.sum_Ico_consecutive g (m := 8100) (n := 8200) (k := 10000) (by norm_num) (by norm_num)).symm
  have s8200 := (Finset.sum_Ico_consecutive g (m := 8200) (n := 8300) (k := 10000) (by norm_num) (by norm_num)).symm
  have s8300 := (Finset.sum_Ico_consecutive g (m := 8300) (n := 8400) (k := 10000) (by norm_num) (by norm_num)).symm
  have s8400 := (Finset.sum_Ico_consecutive g (m := 8400) (n := 8500) (k := 10000) (by norm_num) (by norm_num)).symm
  have s8500 := (Finset.sum_Ico_consecutive g (m := 8500) (n := 8600) (k := 10000) (by norm_num) (by norm_num)).symm
  have s8600 := (Finset.sum_Ico_consecutive g (m := 8600) (n := 8700) (k := 10000) (by norm_num) (by norm_num)).symm
  have s8700 := (Finset.sum_Ico_consecutive g (m := 8700) (n := 8800) (k := 10000) (by norm_num) (by norm_num)).symm
  have s8800 := (Finset.sum_Ico_consecutive g (m := 8800) (n := 8900) (k := 10000) (by norm_num) (by norm_num)).symm
  have s8900 := (Finset.sum_Ico_consecutive g (m := 8900) (n := 9000) (k := 10000) (by norm_num) (by norm_num)).symm
  have s9000 := (Finset.sum_Ico_consecutive g (m := 9000) (n := 9100) (k := 10000) (by norm_num) (by norm_num)).symm
  have s9100 := (Finset.sum_Ico_consecutive g (m := 9100) (n := 9200) (k := 10000) (by norm_num) (by norm_num)).symm
  have s9200 := (Finset.sum_Ico_consecutive g (m := 9200) (n := 9300) (k := 10000) (by norm_num) (by norm_num)).symm
  have s9300 := (Finset.sum_Ico_consecutive g (m := 9300) (n := 9400) (k := 10000) (by norm_num) (by norm_num)).symm
  have s9400 := (Finset.sum_Ico_consecutive g (m := 9400) (n := 9500) (k := 10000) (by norm_num) (by norm_num)).symm
  have s9500 := (Finset.sum_Ico_consecutive g (m := 9500) (n := 9600) (k := 10000) (by norm_num) (by norm_num)).symm
  have s9600 := (Finset.sum_Ico_consecutive g (m := 9600) (n := 9700) (k := 10000) (by norm_num) (by norm_num)).symm
  have s9700 := (Finset.sum_Ico_consecutive g (m := 9700) (n := 9800) (k := 10000) (by norm_num) (by norm_num)).symm
  have s9800 := (Finset.sum_Ico_consecutive g (m := 9800) (n := 9900) (k := 10000) (by norm_num) (by norm_num)).symm
  rw [s100, s200, s300, s400, s500, s600, s700, s800, s900, s1000, s1100, s1200, s1300, s1400, s1500, s1600, s1700, s1800, s1900, s2000, s2100, s2200, s2300, s2400, s2500, s2600, s2700, s2800, s2900, s3000, s3100, s3200, s3300, s3400, s3500, s3600, s3700, s3800, s3900, s4000, s4100, s4200, s4300, s4400, s4500, s4600, s4700, s4800, s4900, s5000, s5100, s5200, s5300, s5400, s5500, s5600, s5700, s5800, s5900, s6000, s6100, s6200, s6300, s6400, s6500, s6600, s6700, s6800, s6900, s7000, s7100, s7200, s7300, s7400, s7500, s7600, s7700, s7800, s7900, s8000, s8100, s8200, s8300, s8400, s8500, s8600, s8700, s8800, s8900, s9000, s9100, s9200, s9300, s9400, s9500, s9600, s9700, s9800]
  ac_rfl
theorem leaf_finite_sum_bound_range_100_10000 :
    (∑ p ∈ (Finset.Ico 100 10000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.1774 : ℝ) := by
  let f : ℕ → ℝ := fun p => Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))
  let g : ℕ → ℝ := fun p => if Nat.Prime p then f p else 0
  have hfilter_all : (∑ p ∈ (Finset.Ico 100 10000).filter Nat.Prime, f p) =
      ∑ p ∈ Finset.Ico 100 10000, g p := by simp only [g, Finset.sum_filter]
  have hb0 : (∑ p ∈ Finset.Ico 100 200, g p) ≤ (61592891527 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 100 200, g p) = (∑ p ∈ (Finset.Ico 100 200).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_100_200_k7q2
  have hb1 : (∑ p ∈ Finset.Ico 200 300, g p) ≤ (22397246564 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 200 300, g p) = (∑ p ∈ (Finset.Ico 200 300).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_200_300_k7q2
  have hb2 : (∑ p ∈ Finset.Ico 300 400, g p) ≤ (14461783084 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 300 400, g p) = (∑ p ∈ (Finset.Ico 300 400).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_300_400_k7q2
  have hb3 : (∑ p ∈ Finset.Ico 400 500, g p) ≤ (10973314028 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 400 500, g p) = (∑ p ∈ (Finset.Ico 400 500).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_400_500_k7q2
  have hb4 : (∑ p ∈ Finset.Ico 500 600, g p) ≤ (6821903978 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 500 600, g p) = (∑ p ∈ (Finset.Ico 500 600).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_500_600_k7q2
  have hb5 : (∑ p ∈ Finset.Ico 600 700, g p) ≤ (6349843128 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 600 700, g p) = (∑ p ∈ (Finset.Ico 600 700).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_600_700_k7q2
  have hb6 : (∑ p ∈ Finset.Ico 700 800, g p) ≤ (4547851915 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 700 800, g p) = (∑ p ∈ (Finset.Ico 700 800).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_700_800_k7q2
  have hb7 : (∑ p ∈ Finset.Ico 800 900, g p) ≤ (4107282617 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 800 900, g p) = (∑ p ∈ (Finset.Ico 800 900).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_800_900_k7q2
  have hb8 : (∑ p ∈ Finset.Ico 900 1000, g p) ≤ (3276385084 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 900 1000, g p) = (∑ p ∈ (Finset.Ico 900 1000).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_900_1000_k7q2
  have hb9 : (∑ p ∈ Finset.Ico 1000 1100, g p) ≤ (3271527540 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 1000 1100, g p) = (∑ p ∈ (Finset.Ico 1000 1100).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_1000_1100_k7q2
  have hb10 : (∑ p ∈ Finset.Ico 1100 1200, g p) ≤ (2177120790 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 1100 1200, g p) = (∑ p ∈ (Finset.Ico 1100 1200).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_1100_1200_k7q2
  have hb11 : (∑ p ∈ Finset.Ico 1200 1300, g p) ≤ (2420270560 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 1200 1300, g p) = (∑ p ∈ (Finset.Ico 1200 1300).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_1200_1300_k7q2
  have hb12 : (∑ p ∈ Finset.Ico 1300 1400, g p) ≤ (1614677082 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 1300 1400, g p) = (∑ p ∈ (Finset.Ico 1300 1400).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_1300_1400_k7q2
  have hb13 : (∑ p ∈ Finset.Ico 1400 1500, g p) ≤ (2228865639 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 1400 1500, g p) = (∑ p ∈ (Finset.Ico 1400 1500).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_1400_1500_k7q2
  have hb14 : (∑ p ∈ Finset.Ico 1500 1600, g p) ≤ (1439100517 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 1500 1600, g p) = (∑ p ∈ (Finset.Ico 1500 1600).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_1500_1600_k7q2
  have hb15 : (∑ p ∈ Finset.Ico 1600 1700, g p) ≤ (1666675934 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 1600 1700, g p) = (∑ p ∈ (Finset.Ico 1600 1700).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_1600_1700_k7q2
  have hb16 : (∑ p ∈ Finset.Ico 1700 1800, g p) ≤ (1223426365 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 1700 1800, g p) = (∑ p ∈ (Finset.Ico 1700 1800).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_1700_1800_k7q2
  have hb17 : (∑ p ∈ Finset.Ico 1800 1900, g p) ≤ (1133458295 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 1800 1900, g p) = (∑ p ∈ (Finset.Ico 1800 1900).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_1800_1900_k7q2
  have hb18 : (∑ p ∈ Finset.Ico 1900 2000, g p) ≤ (1140958383 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 1900 2000, g p) = (∑ p ∈ (Finset.Ico 1900 2000).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_1900_2000_k7q2
  have hb19 : (∑ p ∈ Finset.Ico 2000 2100, g p) ≤ (1148444096 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 2000 2100, g p) = (∑ p ∈ (Finset.Ico 2000 2100).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_2000_2100_k7q2
  have hb20 : (∑ p ∈ Finset.Ico 2100 2200, g p) ≤ (775196324 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 2100 2200, g p) = (∑ p ∈ (Finset.Ico 2100 2200).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_2100_2200_k7q2
  have hb21 : (∑ p ∈ Finset.Ico 2200 2300, g p) ≤ (1084271025 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 2200 2300, g p) = (∑ p ∈ (Finset.Ico 2200 2300).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_2200_2300_k7q2
  have hb22 : (∑ p ∈ Finset.Ico 2300 2400, g p) ≤ (1017526988 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 2300 2400, g p) = (∑ p ∈ (Finset.Ico 2300 2400).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_2300_2400_k7q2
  have hb23 : (∑ p ∈ Finset.Ico 2400 2500, g p) ≤ (645601120 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 2400 2500, g p) = (∑ p ∈ (Finset.Ico 2400 2500).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_2400_2500_k7q2
  have hb24 : (∑ p ∈ Finset.Ico 2500 2600, g p) ≤ (670211380 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 2500 2600, g p) = (∑ p ∈ (Finset.Ico 2500 2600).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_2500_2600_k7q2
  have hb25 : (∑ p ∈ Finset.Ico 2600 2700, g p) ≤ (862578669 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 2600 2700, g p) = (∑ p ∈ (Finset.Ico 2600 2700).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_2600_2700_k7q2
  have hb26 : (∑ p ∈ Finset.Ico 2700 2800, g p) ≤ (769956584 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 2700 2800, g p) = (∑ p ∈ (Finset.Ico 2700 2800).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_2700_2800_k7q2
  have hb27 : (∑ p ∈ Finset.Ico 2800 2900, g p) ≤ (628559217 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 2800 2900, g p) = (∑ p ∈ (Finset.Ico 2800 2900).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_2800_2900_k7q2
  have hb28 : (∑ p ∈ Finset.Ico 2900 3000, g p) ≤ (549778069 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 2900 3000, g p) = (∑ p ∈ (Finset.Ico 2900 3000).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_2900_3000_k7q2
  have hb29 : (∑ p ∈ Finset.Ico 3000 3100, g p) ≤ (572689560 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 3000 3100, g p) = (∑ p ∈ (Finset.Ico 3000 3100).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_3000_3100_k7q2
  have hb30 : (∑ p ∈ Finset.Ico 3100 3200, g p) ≤ (454957604 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 3100 3200, g p) = (∑ p ∈ (Finset.Ico 3100 3200).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_3100_3200_k7q2
  have hb31 : (∑ p ∈ Finset.Ico 3200 3300, g p) ≤ (481799018 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 3200 3300, g p) = (∑ p ∈ (Finset.Ico 3200 3300).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_3200_3300_k7q2
  have hb32 : (∑ p ∈ Finset.Ico 3300 3400, g p) ≤ (629785033 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 3300 3400, g p) = (∑ p ∈ (Finset.Ico 3300 3400).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_3300_3400_k7q2
  have hb33 : (∑ p ∈ Finset.Ico 3400 3500, g p) ≤ (441424632 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 3400 3500, g p) = (∑ p ∈ (Finset.Ico 3400 3500).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_3400_3500_k7q2
  have hb34 : (∑ p ∈ Finset.Ico 3500 3600, g p) ≤ (541450321 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 3500 3600, g p) = (∑ p ∈ (Finset.Ico 3500 3600).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_3500_3600_k7q2
  have hb35 : (∑ p ∈ Finset.Ico 3600 3700, g p) ≤ (483897422 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 3600 3700, g p) = (∑ p ∈ (Finset.Ico 3600 3700).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_3600_3700_k7q2
  have hb36 : (∑ p ∈ Finset.Ico 3700 3800, g p) ≤ (430281902 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 3700 3800, g p) = (∑ p ∈ (Finset.Ico 3700 3800).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_3700_3800_k7q2
  have hb37 : (∑ p ∈ Finset.Ico 3800 3900, g p) ≤ (380395145 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 3800 3900, g p) = (∑ p ∈ (Finset.Ico 3800 3900).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_3800_3900_k7q2
  have hb38 : (∑ p ∈ Finset.Ico 3900 4000, g p) ≤ (369018116 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 3900 4000, g p) = (∑ p ∈ (Finset.Ico 3900 4000).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_3900_4000_k7q2
  have hb39 : (∑ p ∈ Finset.Ico 4000 4100, g p) ≤ (484332620 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 4000 4100, g p) = (∑ p ∈ (Finset.Ico 4000 4100).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_4000_4100_k7q2
  have hb40 : (∑ p ∈ Finset.Ico 4100 4200, g p) ≤ (281205803 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 4100 4200, g p) = (∑ p ∈ (Finset.Ico 4100 4200).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_4100_4200_k7q2
  have hb41 : (∑ p ∈ Finset.Ico 4200 4300, g p) ≤ (482829714 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 4200 4300, g p) = (∑ p ∈ (Finset.Ico 4200 4300).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_4200_4300_k7q2
  have hb42 : (∑ p ∈ Finset.Ico 4300 4400, g p) ≤ (262116681 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 4300 4400, g p) = (∑ p ∈ (Finset.Ico 4300 4400).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_4300_4400_k7q2
  have hb43 : (∑ p ∈ Finset.Ico 4400 4500, g p) ≤ (311211120 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 4400 4500, g p) = (∑ p ∈ (Finset.Ico 4400 4500).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_4400_4500_k7q2
  have hb44 : (∑ p ∈ Finset.Ico 4500 4600, g p) ≤ (329638998 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 4500 4600, g p) = (∑ p ∈ (Finset.Ico 4500 4600).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_4500_4600_k7q2
  have hb45 : (∑ p ∈ Finset.Ico 4600 4700, g p) ≤ (319616525 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 4600 4700, g p) = (∑ p ∈ (Finset.Ico 4600 4700).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_4600_4700_k7q2
  have hb46 : (∑ p ∈ Finset.Ico 4700 4800, g p) ≤ (309885538 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 4700 4800, g p) = (∑ p ∈ (Finset.Ico 4700 4800).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_4700_4800_k7q2
  have hb47 : (∑ p ∈ Finset.Ico 4800 4900, g p) ≤ (201352244 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 4800 4900, g p) = (∑ p ∈ (Finset.Ico 4800 4900).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_4800_4900_k7q2
  have hb48 : (∑ p ∈ Finset.Ico 4900 5000, g p) ≤ (366361155 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 4900 5000, g p) = (∑ p ∈ (Finset.Ico 4900 5000).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_4900_5000_k7q2
  have hb49 : (∑ p ∈ Finset.Ico 5000 5100, g p) ≤ (285469339 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 5000 5100, g p) = (∑ p ∈ (Finset.Ico 5000 5100).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_5000_5100_k7q2
  have hb50 : (∑ p ∈ Finset.Ico 5100 5200, g p) ≤ (254489940 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 5100 5200, g p) = (∑ p ∈ (Finset.Ico 5100 5200).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_5100_5200_k7q2
  have hb51 : (∑ p ∈ Finset.Ico 5200 5300, g p) ≤ (225071405 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 5200 5300, g p) = (∑ p ∈ (Finset.Ico 5200 5300).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_5200_5300_k7q2
  have hb52 : (∑ p ∈ Finset.Ico 5300 5400, g p) ≤ (219290501 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 5300 5400, g p) = (∑ p ∈ (Finset.Ico 5300 5400).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_5300_5400_k7q2
  have hb53 : (∑ p ∈ Finset.Ico 5400 5500, g p) ≤ (278494867 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 5400 5500, g p) = (∑ p ∈ (Finset.Ico 5400 5500).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_5400_5500_k7q2
  have hb54 : (∑ p ∈ Finset.Ico 5500 5600, g p) ≤ (271694782 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 5500 5600, g p) = (∑ p ∈ (Finset.Ico 5500 5600).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_5500_5600_k7q2
  have hb55 : (∑ p ∈ Finset.Ico 5600 5700, g p) ≤ (243644882 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 5600 5700, g p) = (∑ p ∈ (Finset.Ico 5600 5700).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_5600_5700_k7q2
  have hb56 : (∑ p ∈ Finset.Ico 5700 5800, g p) ≤ (198819940 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 5700 5800, g p) = (∑ p ∈ (Finset.Ico 5700 5800).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_5700_5800_k7q2
  have hb57 : (∑ p ∈ Finset.Ico 5800 5900, g p) ≤ (310419853 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 5800 5900, g p) = (∑ p ∈ (Finset.Ico 5800 5900).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_5800_5900_k7q2
  have hb58 : (∑ p ∈ Finset.Ico 5900 6000, g p) ≤ (132746728 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 5900 6000, g p) = (∑ p ∈ (Finset.Ico 5900 6000).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_5900_6000_k7q2
  have hb59 : (∑ p ∈ Finset.Ico 6000 6100, g p) ≤ (221987278 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 6000 6100, g p) = (∑ p ∈ (Finset.Ico 6000 6100).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_6000_6100_k7q2
  have hb60 : (∑ p ∈ Finset.Ico 6100 6200, g p) ≤ (199121047 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 6100 6200, g p) = (∑ p ∈ (Finset.Ico 6100 6200).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_6100_6200_k7q2
  have hb61 : (∑ p ∈ Finset.Ico 6200 6300, g p) ≤ (230001133 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 6200 6300, g p) = (∑ p ∈ (Finset.Ico 6200 6300).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_6200_6300_k7q2
  have hb62 : (∑ p ∈ Finset.Ico 6300 6400, g p) ≤ (259656356 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 6300 6400, g p) = (∑ p ∈ (Finset.Ico 6300 6400).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_6300_6400_k7q2
  have hb63 : (∑ p ∈ Finset.Ico 6400 6500, g p) ≤ (135267926 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 6400 6500, g p) = (∑ p ∈ (Finset.Ico 6400 6500).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_6400_6500_k7q2
  have hb64 : (∑ p ∈ Finset.Ico 6500 6600, g p) ≤ (181982510 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 6500 6600, g p) = (∑ p ∈ (Finset.Ico 6500 6600).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_6500_6600_k7q2
  have hb65 : (∑ p ∈ Finset.Ico 6600 6700, g p) ≤ (162117154 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 6600 6700, g p) = (∑ p ∈ (Finset.Ico 6600 6700).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_6600_6700_k7q2
  have hb66 : (∑ p ∈ Finset.Ico 6700 6800, g p) ≤ (190926380 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 6700 6800, g p) = (∑ p ∈ (Finset.Ico 6700 6800).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_6700_6800_k7q2
  have hb67 : (∑ p ∈ Finset.Ico 6800 6900, g p) ≤ (186979461 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 6800 6900, g p) = (∑ p ∈ (Finset.Ico 6800 6900).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_6800_6900_k7q2
  have hb68 : (∑ p ∈ Finset.Ico 6900 7000, g p) ≤ (198258683 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 6900 7000, g p) = (∑ p ∈ (Finset.Ico 6900 7000).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_6900_7000_k7q2
  have hb69 : (∑ p ∈ Finset.Ico 7000 7100, g p) ≤ (135045536 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 7000 7100, g p) = (∑ p ∈ (Finset.Ico 7000 7100).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_7000_7100_k7q2
  have hb70 : (∑ p ∈ Finset.Ico 7100 7200, g p) ≤ (146942663 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 7100 7200, g p) = (∑ p ∈ (Finset.Ico 7100 7200).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_7100_7200_k7q2
  have hb71 : (∑ p ∈ Finset.Ico 7200 7300, g p) ≤ (158721816 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 7200 7300, g p) = (∑ p ∈ (Finset.Ico 7200 7300).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_7200_7300_k7q2
  have hb72 : (∑ p ∈ Finset.Ico 7300 7400, g p) ≤ (127404012 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 7300 7400, g p) = (∑ p ∈ (Finset.Ico 7300 7400).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_7300_7400_k7q2
  have hb73 : (∑ p ∈ Finset.Ico 7400 7500, g p) ≤ (152257859 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 7400 7500, g p) = (∑ p ∈ (Finset.Ico 7400 7500).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_7400_7500_k7q2
  have hb74 : (∑ p ∈ Finset.Ico 7500 7600, g p) ≤ (204116810 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 7500 7600, g p) = (∑ p ∈ (Finset.Ico 7500 7600).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_7500_7600_k7q2
  have hb75 : (∑ p ∈ Finset.Ico 7600 7700, g p) ≤ (160253768 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 7600 7700, g p) = (∑ p ∈ (Finset.Ico 7600 7700).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_7600_7700_k7q2
  have hb76 : (∑ p ∈ Finset.Ico 7700 7800, g p) ≤ (131370004 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 7700 7800, g p) = (∑ p ∈ (Finset.Ico 7700 7800).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_7700_7800_k7q2
  have hb77 : (∑ p ∈ Finset.Ico 7800 7900, g p) ≤ (128867556 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 7800 7900, g p) = (∑ p ∈ (Finset.Ico 7800 7900).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_7800_7900_k7q2
  have hb78 : (∑ p ∈ Finset.Ico 7900 8000, g p) ≤ (126982549 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 7900 8000, g p) = (∑ p ∈ (Finset.Ico 7900 8000).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_7900_8000_k7q2
  have hb79 : (∑ p ∈ Finset.Ico 8000 8100, g p) ≤ (136867521 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 8000 8100, g p) = (∑ p ∈ (Finset.Ico 8000 8100).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_8000_8100_k7q2
  have hb80 : (∑ p ∈ Finset.Ico 8100 8200, g p) ≤ (122485520 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 8100 8200, g p) = (∑ p ∈ (Finset.Ico 8100 8200).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_8100_8200_k7q2
  have hb81 : (∑ p ∈ Finset.Ico 8200 8300, g p) ≤ (168373218 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 8200 8300, g p) = (∑ p ∈ (Finset.Ico 8200 8300).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_8200_8300_k7q2
  have hb82 : (∑ p ∈ Finset.Ico 8300 8400, g p) ≤ (106438850 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 8300 8400, g p) = (∑ p ∈ (Finset.Ico 8300 8400).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_8300_8400_k7q2
  have hb83 : (∑ p ∈ Finset.Ico 8400 8500, g p) ≤ (93289847 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 8400 8500, g p) = (∑ p ∈ (Finset.Ico 8400 8500).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_8400_8500_k7q2
  have hb84 : (∑ p ∈ Finset.Ico 8500 8600, g p) ≤ (137452694 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 8500 8600, g p) = (∑ p ∈ (Finset.Ico 8500 8600).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_8500_8600_k7q2
  have hb85 : (∑ p ∈ Finset.Ico 8600 8700, g p) ≤ (146332164 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 8600 8700, g p) = (∑ p ∈ (Finset.Ico 8600 8700).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_8600_8700_k7q2
  have hb86 : (∑ p ∈ Finset.Ico 8700 8800, g p) ≤ (122141849 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 8700 8800, g p) = (∑ p ∈ (Finset.Ico 8700 8800).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_8700_8800_k7q2
  have hb87 : (∑ p ∈ Finset.Ico 8800 8900, g p) ≤ (142050996 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 8800 8900, g p) = (∑ p ∈ (Finset.Ico 8800 8900).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_8800_8900_k7q2
  have hb88 : (∑ p ∈ Finset.Ico 8900 9000, g p) ≤ (96684566 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 8900 9000, g p) = (∑ p ∈ (Finset.Ico 8900 9000).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_8900_9000_k7q2
  have hb89 : (∑ p ∈ Finset.Ico 9000 9100, g p) ≤ (116643645 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 9000 9100, g p) = (∑ p ∈ (Finset.Ico 9000 9100).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_9000_9100_k7q2
  have hb90 : (∑ p ∈ Finset.Ico 9100 9200, g p) ≤ (125046678 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 9100 9200, g p) = (∑ p ∈ (Finset.Ico 9100 9200).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_9100_9200_k7q2
  have hb91 : (∑ p ∈ Finset.Ico 9200 9300, g p) ≤ (112961770 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 9200 9300, g p) = (∑ p ∈ (Finset.Ico 9200 9300).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_9200_9300_k7q2
  have hb92 : (∑ p ∈ Finset.Ico 9300 9400, g p) ≤ (111242376 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 9300 9400, g p) = (∑ p ∈ (Finset.Ico 9300 9400).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_9300_9400_k7q2
  have hb93 : (∑ p ∈ Finset.Ico 9400 9500, g p) ≤ (149518198 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 9400 9500, g p) = (∑ p ∈ (Finset.Ico 9400 9500).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_9400_9500_k7q2
  have hb94 : (∑ p ∈ Finset.Ico 9500 9600, g p) ≤ (68832441 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 9500 9600, g p) = (∑ p ∈ (Finset.Ico 9500 9600).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_9500_9600_k7q2
  have hb95 : (∑ p ∈ Finset.Ico 9600 9700, g p) ≤ (125888097 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 9600 9700, g p) = (∑ p ∈ (Finset.Ico 9600 9700).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_9600_9700_k7q2
  have hb96 : (∑ p ∈ Finset.Ico 9700 9800, g p) ≤ (104891231 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 9700 9800, g p) = (∑ p ∈ (Finset.Ico 9700 9800).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_9700_9800_k7q2
  have hb97 : (∑ p ∈ Finset.Ico 9800 9900, g p) ≤ (112965408 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 9800 9900, g p) = (∑ p ∈ (Finset.Ico 9800 9900).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_9800_9900_k7q2
  have hb98 : (∑ p ∈ Finset.Ico 9900 10000, g p) ≤ (83649989 / 1000000000000 : ℝ) := by rw [show (∑ p ∈ Finset.Ico 9900 10000, g p) = (∑ p ∈ (Finset.Ico 9900 10000).filter Nat.Prime, f p) by simp only [g, Finset.sum_filter]]; exact block_9900_10000_k7q2
  rw [hfilter_all, sum_Ico_split_100_k7q2]
  have hUle : (61592891527 / 1000000000000 : ℝ) + (22397246564 / 1000000000000 : ℝ) + (14461783084 / 1000000000000 : ℝ) + (10973314028 / 1000000000000 : ℝ) + (6821903978 / 1000000000000 : ℝ) + (6349843128 / 1000000000000 : ℝ) + (4547851915 / 1000000000000 : ℝ) + (4107282617 / 1000000000000 : ℝ) + (3276385084 / 1000000000000 : ℝ) + (3271527540 / 1000000000000 : ℝ) + (2177120790 / 1000000000000 : ℝ) + (2420270560 / 1000000000000 : ℝ) + (1614677082 / 1000000000000 : ℝ) + (2228865639 / 1000000000000 : ℝ) + (1439100517 / 1000000000000 : ℝ) + (1666675934 / 1000000000000 : ℝ) + (1223426365 / 1000000000000 : ℝ) + (1133458295 / 1000000000000 : ℝ) + (1140958383 / 1000000000000 : ℝ) + (1148444096 / 1000000000000 : ℝ) + (775196324 / 1000000000000 : ℝ) + (1084271025 / 1000000000000 : ℝ) + (1017526988 / 1000000000000 : ℝ) + (645601120 / 1000000000000 : ℝ) + (670211380 / 1000000000000 : ℝ) + (862578669 / 1000000000000 : ℝ) + (769956584 / 1000000000000 : ℝ) + (628559217 / 1000000000000 : ℝ) + (549778069 / 1000000000000 : ℝ) + (572689560 / 1000000000000 : ℝ) + (454957604 / 1000000000000 : ℝ) + (481799018 / 1000000000000 : ℝ) + (629785033 / 1000000000000 : ℝ) + (441424632 / 1000000000000 : ℝ) + (541450321 / 1000000000000 : ℝ) + (483897422 / 1000000000000 : ℝ) + (430281902 / 1000000000000 : ℝ) + (380395145 / 1000000000000 : ℝ) + (369018116 / 1000000000000 : ℝ) + (484332620 / 1000000000000 : ℝ) + (281205803 / 1000000000000 : ℝ) + (482829714 / 1000000000000 : ℝ) + (262116681 / 1000000000000 : ℝ) + (311211120 / 1000000000000 : ℝ) + (329638998 / 1000000000000 : ℝ) + (319616525 / 1000000000000 : ℝ) + (309885538 / 1000000000000 : ℝ) + (201352244 / 1000000000000 : ℝ) + (366361155 / 1000000000000 : ℝ) + (285469339 / 1000000000000 : ℝ) + (254489940 / 1000000000000 : ℝ) + (225071405 / 1000000000000 : ℝ) + (219290501 / 1000000000000 : ℝ) + (278494867 / 1000000000000 : ℝ) + (271694782 / 1000000000000 : ℝ) + (243644882 / 1000000000000 : ℝ) + (198819940 / 1000000000000 : ℝ) + (310419853 / 1000000000000 : ℝ) + (132746728 / 1000000000000 : ℝ) + (221987278 / 1000000000000 : ℝ) + (199121047 / 1000000000000 : ℝ) + (230001133 / 1000000000000 : ℝ) + (259656356 / 1000000000000 : ℝ) + (135267926 / 1000000000000 : ℝ) + (181982510 / 1000000000000 : ℝ) + (162117154 / 1000000000000 : ℝ) + (190926380 / 1000000000000 : ℝ) + (186979461 / 1000000000000 : ℝ) + (198258683 / 1000000000000 : ℝ) + (135045536 / 1000000000000 : ℝ) + (146942663 / 1000000000000 : ℝ) + (158721816 / 1000000000000 : ℝ) + (127404012 / 1000000000000 : ℝ) + (152257859 / 1000000000000 : ℝ) + (204116810 / 1000000000000 : ℝ) + (160253768 / 1000000000000 : ℝ) + (131370004 / 1000000000000 : ℝ) + (128867556 / 1000000000000 : ℝ) + (126982549 / 1000000000000 : ℝ) + (136867521 / 1000000000000 : ℝ) + (122485520 / 1000000000000 : ℝ) + (168373218 / 1000000000000 : ℝ) + (106438850 / 1000000000000 : ℝ) + (93289847 / 1000000000000 : ℝ) + (137452694 / 1000000000000 : ℝ) + (146332164 / 1000000000000 : ℝ) + (122141849 / 1000000000000 : ℝ) + (142050996 / 1000000000000 : ℝ) + (96684566 / 1000000000000 : ℝ) + (116643645 / 1000000000000 : ℝ) + (125046678 / 1000000000000 : ℝ) + (112961770 / 1000000000000 : ℝ) + (111242376 / 1000000000000 : ℝ) + (149518198 / 1000000000000 : ℝ) + (68832441 / 1000000000000 : ℝ) + (125888097 / 1000000000000 : ℝ) + (104891231 / 1000000000000 : ℝ) + (112965408 / 1000000000000 : ℝ) + (83649989 / 1000000000000 : ℝ) ≤ (0.17737317 : ℝ) := by norm_num
  exact le_trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb0 hb1) hb2) hb3) hb4) hb5) hb6) hb7) hb8) hb9) hb10) hb11) hb12) hb13) hb14) hb15) hb16) hb17) hb18) hb19) hb20) hb21) hb22) hb23) hb24) hb25) hb26) hb27) hb28) hb29) hb30) hb31) hb32) hb33) hb34) hb35) hb36) hb37) hb38) hb39) hb40) hb41) hb42) hb43) hb44) hb45) hb46) hb47) hb48) hb49) hb50) hb51) hb52) hb53) hb54) hb55) hb56) hb57) hb58) hb59) hb60) hb61) hb62) hb63) hb64) hb65) hb66) hb67) hb68) hb69) hb70) hb71) hb72) hb73) hb74) hb75) hb76) hb77) hb78) hb79) hb80) hb81) hb82) hb83) hb84) hb85) hb86) hb87) hb88) hb89) hb90) hb91) hb92) hb93) hb94) hb95) hb96) hb97) hb98) (hUle.trans (by norm_num))

private theorem sqrt_scaled_ge2_k7q2 (p : ℕ) (hp : 1 ≤ p) :
    ((Nat.sqrt (p * 100000000) : ℕ) : ℝ) / 10000 ≤ Real.sqrt (p : ℝ) := by
  have hsq : (Nat.sqrt (p * 100000000)) ^ 2 ≤ p * 100000000 := Nat.sqrt_le' _
  have hsqR : (((Nat.sqrt (p * 100000000)) ^ 2 : ℕ) : ℝ) ≤ (p * 100000000 : ℕ) := by exact_mod_cast hsq
  have h0 : (0 : ℝ) ≤ ((Nat.sqrt (p * 100000000) : ℕ) : ℝ) / 10000 := by positivity
  have hpow : (((Nat.sqrt (p * 100000000) : ℕ) : ℝ) / 10000) ^ 2 ≤ (p : ℝ) := by
    have hcast : (((Nat.sqrt (p * 100000000)) ^ 2 : ℕ) : ℝ) = (((Nat.sqrt (p * 100000000) : ℕ) : ℝ)) ^ 2 := by push_cast; ring
    rw [hcast] at hsqR
    have h100 : (((Nat.sqrt (p * 100000000) : ℕ) : ℝ)) ^ 2 / 100000000 ≤ (p * 100000000 : ℕ) / 100000000 := by
      apply div_le_div_of_nonneg_right hsqR (by norm_num)
    have e : (((Nat.sqrt (p * 100000000) : ℕ) : ℝ) / 10000) ^ 2 = (((Nat.sqrt (p * 100000000) : ℕ) : ℝ)) ^ 2 / 100000000 := by
      norm_num [div_pow]
    rw [e]
    have hcancel : ((p * 100000000 : ℕ) : ℝ) / 100000000 = (p : ℝ) := by push_cast; norm_num
    rwa [hcancel] at h100
  have hs := (Real.le_sqrt h0 (by exact_mod_cast Nat.zero_le p)).mpr hpow
  simpa [Real.sqrt_sq h0] using hs

private theorem ceil_div_le2_k7q2 (A M D : ℕ) (hM : 0 < M) (hD : 0 < D) :
    (A : ℝ) / (M : ℝ) ≤ (((A * D + M - 1) / M : ℕ) : ℝ) / (D : ℝ) := by
  set q : ℕ := (A * D + M - 1) / M with hq_def
  set t : ℕ := q * M with ht_def
  have hdiv : t + (A * D + M - 1) % M = A * D + M - 1 := by
    rw [ht_def, hq_def, mul_comm]
    exact Nat.div_add_mod (A * D + M - 1) M
  have hmodlt : (A * D + M - 1) % M < M := Nat.mod_lt _ hM
  have hqM : A * D ≤ t := by omega
  have hqM' : A * D ≤ q * M := by rwa [← ht_def]
  have hqR : (A : ℝ) * (D : ℝ) ≤ (q : ℝ) * (M : ℝ) := by exact_mod_cast hqM'
  rw [div_le_div_iff₀ (by exact_mod_cast hM) (by exact_mod_cast hD)]
  have hqdef : q = (A * D + M - 1) / M := hq_def
  rw [hqdef]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hqR

private theorem sum_range_blocks2_k7q2 {M : Type*} [AddCommMonoid M]
    (g : ℕ → M) (step k : ℕ) :
    (∑ j ∈ Finset.range (step * k), g j)
      = ∑ b ∈ Finset.range k, ∑ j ∈ Finset.range step, g (step * b + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : step * (k + 1) = step * k + step := by ring
    rw [hkn, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem chunk_sum_bound2_k7q2 (j : ℕ) (hj : j < 7735) :
    let a := 10001 + 128 * j
    let w := min 64 (495000 - 64 * j)
    let P := prodSmall w a ((survivors 10001 495000 >>> (64 * j)) % 2 ^ w)
    let M := Q * Nat.sqrt (a * 100000000) * (a - 1)
    let N := (LHi P * 1000000000000000 * 10000 + M - 1) / M
    (∑ i ∈ Finset.range w,
      if (a + 2 * i).Prime then
        Real.log ((a + 2 * i : ℕ) : ℝ) /
          (Real.sqrt ((a + 2 * i : ℕ) : ℝ) * (((a + 2 * i : ℕ) : ℝ) - 1))
      else 0)
      ≤ (N : ℝ) / (1000000000000000 : ℝ) := by
  dsimp only
  set a : ℕ := 10001 + 128 * j with ha_def
  set w : ℕ := min 64 (495000 - 64 * j) with hw_def
  set P : ℕ := prodSmall w a ((survivors 10001 495000 >>> (64 * j)) % 2 ^ w) with hP_def
  set M : ℕ := Q * Nat.sqrt (a * 100000000) * (a - 1) with hM_def
  set s : ℕ := Nat.sqrt (a * 100000000) with hs_def
  have hL : 10001 % 2 = 1 := by norm_num
  have h3 : 3 ≤ 10001 := by norm_num
  have hB : 10001 + 2 * 495000 ≤ 60001 * 60001 := by norm_num
  have hj64 : 64 * j ≤ 495000 := by nlinarith
  have hw_le : w ≤ 495000 - 64 * j := Nat.min_le_right _ _
  have hoffw : 64 * j + w ≤ 495000 := by omega
  have ha_eq : a = 10001 + 2 * (64 * j) := by omega
  have hprod := chunk_prod (L := 10001) (W := 495000) (off := 64 * j) (w := w)
    hL h3 hB hoffw
  have hprod' : P = ∏ i ∈ Finset.range w, if (a + 2 * i).Prime then a + 2 * i else 1 := by
    rw [hP_def]
    have heq : 10001 + 2 * (64 * j) = a := by omega
    simpa [heq] using hprod
  have hP1 : 1 ≤ P := by
    rw [hprod']
    apply Finset.one_le_prod''; intro i; split_ifs <;> omega
  have hlogP : oblock a w = Real.log (P : ℝ) := by
    rw [hprod', log_chunk a w (by omega)]
  have hsge := sqrt_scaled_ge2_k7q2 a (by omega)
  have hs0 : 0 < s := by
    rw [hs_def]
    apply Nat.sqrt_pos.mpr
    have : 0 < a := by omega
    nlinarith
  have hs0R : (0 : ℝ) < (s : ℝ) / 10000 := by positivity
  have ha1pos : (0 : ℝ) < (a : ℝ) - 1 := by
    have ha1R : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
    linarith
  have hbound_pos : 0 < (10000 : ℝ) / ((s : ℝ) * ((a : ℝ) - 1)) := by
    have hspos : 0 < (s : ℝ) := by exact_mod_cast hs0
    positivity
  set hb : ℝ := (10000 : ℝ) / ((s : ℝ) * ((a : ℝ) - 1)) with hb_def
  have hsumle :
      (∑ i ∈ Finset.range w,
        if (a + 2 * i).Prime then
          Real.log ((a + 2 * i : ℕ) : ℝ) /
            (Real.sqrt ((a + 2 * i : ℕ) : ℝ) * (((a + 2 * i : ℕ) : ℝ) - 1))
        else 0)
      ≤ ∑ i ∈ Finset.range w,
          (if (a + 2 * i).Prime then Real.log ((a + 2 * i : ℕ) : ℝ) else 0) * hb := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hpr : (a + 2 * i).Prime
    · rw [if_pos hpr, if_pos hpr]
      have hp3 : 3 ≤ a + 2 * i := by
        have := hpr.two_le
        have ha3 : 3 ≤ a := by omega
        omega
      have hp1 : 1 ≤ a + 2 * i := by omega
      have hpa : (a : ℝ) ≤ ((a + 2 * i : ℕ) : ℝ) := by exact_mod_cast (by omega : a ≤ a + 2 * i)
      have hspos : (0 : ℝ) < Real.sqrt ((a + 2 * i : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < a + 2 * i))
      have hpm1 : 0 < ((a + 2 * i : ℕ) : ℝ) - 1 := by
        have : (1 : ℝ) < ((a + 2 * i : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < a + 2 * i)
        linarith
      have hsqrt_le : Real.sqrt (a : ℝ) ≤ Real.sqrt ((a + 2 * i : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt hpa
      have hsa : Real.sqrt (a : ℝ) ≥ (s : ℝ) / 10000 := hsge
      have hden : (0 : ℝ) < ((s : ℝ) / 10000) * ((a : ℝ) - 1) :=
        mul_pos hs0R ha1pos
      have hden_le : ((s : ℝ) / 10000) * ((a : ℝ) - 1) ≤
          Real.sqrt ((a + 2 * i : ℕ) : ℝ) * (((a + 2 * i : ℕ) : ℝ) - 1) := by
        have ha1le : (a : ℝ) - 1 ≤ ((a + 2 * i : ℕ) : ℝ) - 1 := by linarith
        have hroot : (s : ℝ) / 10000 ≤ Real.sqrt ((a + 2 * i : ℕ) : ℝ) := hsa.trans hsqrt_le
        exact mul_le_mul hroot ha1le ha1pos.le hspos.le
      have hweight : 1 / (Real.sqrt ((a + 2 * i : ℕ) : ℝ) * (((a + 2 * i : ℕ) : ℝ) - 1)) ≤ hb := by
        rw [hb_def]
        have h := one_div_le_one_div_of_le hden hden_le
        have e : (10000 : ℝ) / ((s : ℝ) * ((a : ℝ) - 1))
            = 1 / (((s : ℝ) / 10000) * ((a : ℝ) - 1)) := by
          field_simp
        rw [e]
        exact h
      have hlog0 : 0 ≤ Real.log ((a + 2 * i : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + 2 * i))
      calc Real.log ((a + 2 * i : ℕ) : ℝ) /
            (Real.sqrt ((a + 2 * i : ℕ) : ℝ) * (((a + 2 * i : ℕ) : ℝ) - 1))
          = Real.log ((a + 2 * i : ℕ) : ℝ) *
              (1 / (Real.sqrt ((a + 2 * i : ℕ) : ℝ) * (((a + 2 * i : ℕ) : ℝ) - 1))) := by ring
        _ ≤ Real.log ((a + 2 * i : ℕ) : ℝ) * hb :=
            mul_le_mul_of_nonneg_left hweight hlog0
    · rw [if_neg hpr, if_neg hpr]; simp
  have hsum_oblock :
      (∑ i ∈ Finset.range w,
        (if (a + 2 * i).Prime then Real.log ((a + 2 * i : ℕ) : ℝ) else 0) * hb)
        = oblock a w * hb := by
    have hob : oblock a w = ∑ i ∈ Finset.range w,
        (if (a + 2 * i).Prime then Real.log ((a + 2 * i : ℕ) : ℝ) else 0) := rfl
    rw [hob, Finset.sum_mul]
  have hPpos : 1 ≤ P := hP1
  have hlog_bound : Real.log (P : ℝ) ≤ (LHi P : ℝ) / (Q : ℝ) := by
    have h := le_LHi (n := P) hPpos
    rw [le_div_iff₀ Q_pos]
    simpa [mul_comm] using h
  have hLHi0 : 0 ≤ (LHi P : ℝ) / (Q : ℝ) := by
    have hlog0 : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg (by exact_mod_cast hP1)
    have hL := le_LHi (n := P) hPpos
    have : (0 : ℝ) ≤ Q * Real.log (P : ℝ) := mul_nonneg Q_pos.le hlog0
    exact div_nonneg (by linarith) Q_pos.le
  have hb_nonneg : 0 ≤ hb := le_of_lt hbound_pos
  have hmain : (∑ i ∈ Finset.range w,
        if (a + 2 * i).Prime then
          Real.log ((a + 2 * i : ℕ) : ℝ) /
            (Real.sqrt ((a + 2 * i : ℕ) : ℝ) * (((a + 2 * i : ℕ) : ℝ) - 1))
        else 0)
      ≤ ((LHi P : ℝ) / (Q : ℝ)) * hb := by
    calc (∑ i ∈ Finset.range w,
          if (a + 2 * i).Prime then
            Real.log ((a + 2 * i : ℕ) : ℝ) /
              (Real.sqrt ((a + 2 * i : ℕ) : ℝ) * (((a + 2 * i : ℕ) : ℝ) - 1))
          else 0)
        ≤ ∑ i ∈ Finset.range w,
            (if (a + 2 * i).Prime then Real.log ((a + 2 * i : ℕ) : ℝ) else 0) * hb := hsumle
      _ = oblock a w * hb := hsum_oblock
      _ = Real.log (P : ℝ) * hb := by rw [hlogP]
      _ ≤ ((LHi P : ℝ) / (Q : ℝ)) * hb := mul_le_mul_of_nonneg_right hlog_bound hb_nonneg
  have halg : ((LHi P : ℝ) / (Q : ℝ)) * hb
      = ((LHi P * 10000 : ℕ) : ℝ) / ((Q * s * (a - 1) : ℕ) : ℝ) := by
    rw [hb_def]
    have hsub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ a)]; norm_num
    rw [show ((Q * s * (a - 1) : ℕ) : ℝ) = (Q : ℝ) * (s : ℝ) * ((a : ℝ) - 1) by
      push_cast
      rw [hsub]]
    have hLHi : ((LHi P * 10000 : ℕ) : ℝ) = (LHi P : ℝ) * 10000 := by push_cast; ring
    rw [hLHi]
    field_simp
  have hMpos : 0 < Q * s * (a - 1) := by
    have hQ0 : 0 < Q := by unfold Q; positivity
    have ha1 : 0 < a - 1 := by omega
    exact mul_pos (mul_pos hQ0 hs0) ha1
  have hceil := ceil_div_le2_k7q2 (LHi P * 10000) (Q * s * (a - 1))
    (1000000000000000) hMpos (by norm_num)
  have htargetN : (let N := (LHi P * 1000000000000000 * 10000 + M - 1) / M
      (N : ℝ) / (1000000000000000 : ℝ))
      = (((LHi P * 10000) * 1000000000000000 + (Q * s * (a - 1)) - 1) /
          (Q * s * (a - 1)) : ℕ) / (1000000000000000 : ℝ) := by
    dsimp only
    rw [hM_def, hs_def]
    have he : LHi P * 1000000000000000 * 10000 = LHi P * 10000 * 1000000000000000 := by ring
    rw [he]
  rw [htargetN]
  calc (∑ i ∈ Finset.range w, if (a + 2 * i).Prime then
          Real.log ((a + 2 * i : ℕ) : ℝ) /
            (Real.sqrt ((a + 2 * i : ℕ) : ℝ) * (((a + 2 * i : ℕ) : ℝ) - 1)) else 0)
      ≤ ((LHi P : ℝ) / (Q : ℝ)) * hb := hmain
    _ = ((LHi P * 10000 : ℕ) : ℝ) / ((Q * s * (a - 1) : ℕ) : ℝ) := halg
    _ ≤ _ := hceil


private theorem sum_target2_k7q2 :
    (∑ p ∈ (Finset.Ico 10000 1000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1)))
    = ∑ i ∈ Finset.range 495000,
        if (10001 + 2 * i).Prime then
          Real.log ((10001 + 2 * i : ℕ) : ℝ) /
            (Real.sqrt ((10001 + 2 * i : ℕ) : ℝ) * (((10001 + 2 * i : ℕ) : ℝ) - 1))
        else 0 := by
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => 10001 + 2 * i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hir, hpr⟩ := hi
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, hpr⟩
  · intro i hi j hj hij
    omega
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_Ico] at hp
    obtain ⟨⟨hp1, hp2⟩, hpr⟩ := hp
    have hpodd := hpr.odd_of_ne_two (by omega : p ≠ 2)
    rcases hpodd with ⟨k, hk⟩
    refine ⟨k - 5000, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      constructor
      · omega
      · have hpk : 10001 + 2 * (k - 5000) = p := by omega
        simpa [hpk] using hpr
    · omega
  · intro i hi
    rfl

private theorem chunk_partition2_k7q2 :
    ∀ k : ℕ, k ≤ 7735 →
    (∑ i ∈ Finset.range (min 495000 (64 * k)),
      if (10001 + 2 * i).Prime then
        Real.log ((10001 + 2 * i : ℕ) : ℝ) /
          (Real.sqrt ((10001 + 2 * i : ℕ) : ℝ) * (((10001 + 2 * i : ℕ) : ℝ) - 1))
      else 0)
    ≤ ∑ j ∈ Finset.range k,
        ((let a := 10001 + 128 * j
          let w := min 64 (495000 - 64 * j)
          let P := prodSmall w a ((survivors 10001 495000 >>> (64 * j)) % 2 ^ w)
          let M := Q * Nat.sqrt (a * 100000000) * (a - 1)
          (LHi P * 1000000000000000 * 10000 + M - 1) / M : ℕ) : ℝ) / (1000000000000000 : ℝ) := by
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ 7735 := by omega
    have hk4 : k ≤ 7734 := by omega
    have hm : min 495000 (64 * k) = 64 * k := by
      apply Nat.min_eq_right; omega
    have hmw : min 495000 (64 * (k + 1))
        = min 495000 (64 * k) + min 64 (495000 - 64 * k) := by
      rw [hm]
      by_cases hcase : 64 * k + 64 ≤ 495000
      · have h1 : min 64 (495000 - 64 * k) = 64 := by
          apply Nat.min_eq_left; omega
        have h2 : min 495000 (64 * (k + 1)) = 64 * (k + 1) := by
          apply Nat.min_eq_right; omega
        rw [h1, h2]; omega
      · have hlt : 495000 - 64 * k < 64 := by omega
        have h1 : min 64 (495000 - 64 * k) = 495000 - 64 * k := by
          apply Nat.min_eq_right; omega
        have h2 : min 495000 (64 * (k + 1)) = 495000 := by
          apply Nat.min_eq_left; omega
        rw [h1, h2]; omega
    rw [hmw, Finset.sum_range_add]
    have hIH := ih hk'
    rw [Finset.sum_range_succ]
    apply add_le_add hIH
    have hm64 : min 495000 (64 * k) = 64 * k := hm
    have hchunk := chunk_sum_bound2_k7q2 k (by omega)
    -- rewrite the second sum into the chunk form
    have hsecond :
        (∑ x ∈ Finset.range (min 64 (495000 - 64 * k)),
          if (10001 + 2 * (min 495000 (64 * k) + x)).Prime then
            Real.log ((10001 + 2 * (min 495000 (64 * k) + x) : ℕ) : ℝ) /
              (Real.sqrt ((10001 + 2 * (min 495000 (64 * k) + x) : ℕ) : ℝ) *
                (((10001 + 2 * (min 495000 (64 * k) + x) : ℕ) : ℝ) - 1))
          else 0)
        = ∑ x ∈ Finset.range (min 64 (495000 - 64 * k)),
          if (10001 + 128 * k + 2 * x).Prime then
            Real.log ((10001 + 128 * k + 2 * x : ℕ) : ℝ) /
              (Real.sqrt ((10001 + 128 * k + 2 * x : ℕ) : ℝ) *
                (((10001 + 128 * k + 2 * x : ℕ) : ℝ) - 1))
          else 0 := by
      apply Finset.sum_congr rfl
      intro x hx
      have harg : 10001 + 2 * (min 495000 (64 * k) + x) = 10001 + 128 * k + 2 * x := by
        rw [hm]; omega
      rw [harg]
    rw [hsecond]
    simpa using hchunk



private theorem leaf2_blk0_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (0 + j)) ≤ 6756058296747 := by decide +kernel
private theorem leaf2_blk1_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (100 + j)) ≤ 2645435152650 := by decide +kernel
private theorem leaf2_blk2_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (200 + j)) ≤ 1492919967421 := by decide +kernel
private theorem leaf2_blk3_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (300 + j)) ≤ 1016566494017 := by decide +kernel
private theorem leaf2_blk4_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (400 + j)) ≤ 726674639100 := by decide +kernel
private theorem leaf2_blk5_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (500 + j)) ≤ 564529354608 := by decide +kernel
private theorem leaf2_blk6_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (600 + j)) ≤ 453015803909 := by decide +kernel
private theorem leaf2_blk7_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (700 + j)) ≤ 370571364340 := by decide +kernel
private theorem leaf2_blk8_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (800 + j)) ≤ 312228381879 := by decide +kernel
private theorem leaf2_blk9_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (900 + j)) ≤ 269893685580 := by decide +kernel
private theorem leaf2_blk10_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (1000 + j)) ≤ 232913843831 := by decide +kernel
private theorem leaf2_blk11_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (1100 + j)) ≤ 204712259397 := by decide +kernel
private theorem leaf2_blk12_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (1200 + j)) ≤ 180786603567 := by decide +kernel
private theorem leaf2_blk13_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (1300 + j)) ≤ 165493983079 := by decide +kernel
private theorem leaf2_blk14_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (1400 + j)) ≤ 148343064291 := by decide +kernel
private theorem leaf2_blk15_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (1500 + j)) ≤ 135262309877 := by decide +kernel
private theorem leaf2_blk16_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (1600 + j)) ≤ 122490686165 := by decide +kernel
private theorem leaf2_blk17_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (1700 + j)) ≤ 111753456883 := by decide +kernel
private theorem leaf2_blk18_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (1800 + j)) ≤ 105128308511 := by decide +kernel
private theorem leaf2_blk19_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (1900 + j)) ≤ 95849466854 := by decide +kernel
private theorem leaf2_blk20_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (2000 + j)) ≤ 91046133681 := by decide +kernel
private theorem leaf2_blk21_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (2100 + j)) ≤ 83764097403 := by decide +kernel
private theorem leaf2_blk22_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (2200 + j)) ≤ 77338630702 := by decide +kernel
private theorem leaf2_blk23_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (2300 + j)) ≤ 74422409209 := by decide +kernel
private theorem leaf2_blk24_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (2400 + j)) ≤ 71113895345 := by decide +kernel
private theorem leaf2_blk25_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (2500 + j)) ≤ 65393000928 := by decide +kernel
private theorem leaf2_blk26_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (2600 + j)) ≤ 63105490319 := by decide +kernel
private theorem leaf2_blk27_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (2700 + j)) ≤ 58059635249 := by decide +kernel
private theorem leaf2_blk28_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (2800 + j)) ≤ 54314391937 := by decide +kernel
private theorem leaf2_blk29_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (2900 + j)) ≤ 54125201456 := by decide +kernel
private theorem leaf2_blk30_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (3000 + j)) ≤ 48902928548 := by decide +kernel
private theorem leaf2_blk31_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (3100 + j)) ≤ 48844578360 := by decide +kernel
private theorem leaf2_blk32_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (3200 + j)) ≤ 46199661090 := by decide +kernel
private theorem leaf2_blk33_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (3300 + j)) ≤ 45106272213 := by decide +kernel
private theorem leaf2_blk34_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (3400 + j)) ≤ 40845981596 := by decide +kernel
private theorem leaf2_blk35_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (3500 + j)) ≤ 40318350117 := by decide +kernel
private theorem leaf2_blk36_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (3600 + j)) ≤ 39361691308 := by decide +kernel
private theorem leaf2_blk37_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (3700 + j)) ≤ 37355679529 := by decide +kernel
private theorem leaf2_blk38_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (3800 + j)) ≤ 35508890312 := by decide +kernel
private theorem leaf2_blk39_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (3900 + j)) ≤ 35177351209 := by decide +kernel
private theorem leaf2_blk40_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (4000 + j)) ≤ 33187347579 := by decide +kernel
private theorem leaf2_blk41_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (4100 + j)) ≤ 31610883006 := by decide +kernel
private theorem leaf2_blk42_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (4200 + j)) ≤ 31213044502 := by decide +kernel
private theorem leaf2_blk43_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (4300 + j)) ≤ 29895618355 := by decide +kernel
private theorem leaf2_blk44_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (4400 + j)) ≤ 29204824749 := by decide +kernel
private theorem leaf2_blk45_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (4500 + j)) ≤ 28141176627 := by decide +kernel
private theorem leaf2_blk46_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (4600 + j)) ≤ 27322275006 := by decide +kernel
private theorem leaf2_blk47_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (4700 + j)) ≤ 26466866336 := by decide +kernel
private theorem leaf2_blk48_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (4800 + j)) ≤ 25110368037 := by decide +kernel
private theorem leaf2_blk49_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (4900 + j)) ≤ 24604700521 := by decide +kernel
private theorem leaf2_blk50_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (5000 + j)) ≤ 23802853276 := by decide +kernel
private theorem leaf2_blk51_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (5100 + j)) ≤ 23429544986 := by decide +kernel
private theorem leaf2_blk52_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (5200 + j)) ≤ 22874860315 := by decide +kernel
private theorem leaf2_blk53_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (5300 + j)) ≤ 21792627432 := by decide +kernel
private theorem leaf2_blk54_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (5400 + j)) ≤ 22092541812 := by decide +kernel
private theorem leaf2_blk55_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (5500 + j)) ≤ 20800561054 := by decide +kernel
private theorem leaf2_blk56_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (5600 + j)) ≤ 20523747153 := by decide +kernel
private theorem leaf2_blk57_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (5700 + j)) ≤ 19285782435 := by decide +kernel
private theorem leaf2_blk58_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (5800 + j)) ≤ 19481162118 := by decide +kernel
private theorem leaf2_blk59_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (5900 + j)) ≤ 18887136670 := by decide +kernel
private theorem leaf2_blk60_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (6000 + j)) ≤ 18603214209 := by decide +kernel
private theorem leaf2_blk61_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (6100 + j)) ≤ 18046673108 := by decide +kernel
private theorem leaf2_blk62_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (6200 + j)) ≤ 17509111384 := by decide +kernel
private theorem leaf2_blk63_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (6300 + j)) ≤ 17467434686 := by decide +kernel
private theorem leaf2_blk64_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (6400 + j)) ≤ 16445779499 := by decide +kernel
private theorem leaf2_blk65_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (6500 + j)) ≤ 16251347058 := by decide +kernel
private theorem leaf2_blk66_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (6600 + j)) ≤ 16332031555 := by decide +kernel
private theorem leaf2_blk67_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (6700 + j)) ≤ 15757217991 := by decide +kernel
private theorem leaf2_blk68_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (6800 + j)) ≤ 15335540327 := by decide +kernel
private theorem leaf2_blk69_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (6900 + j)) ≤ 14704409032 := by decide +kernel
private theorem leaf2_blk70_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (7000 + j)) ≤ 14869684045 := by decide +kernel
private theorem leaf2_blk71_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (7100 + j)) ≤ 14390482200 := by decide +kernel
private theorem leaf2_blk72_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (7200 + j)) ≤ 14140008228 := by decide +kernel
private theorem leaf2_blk73_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (7300 + j)) ≤ 13438375197 := by decide +kernel
private theorem leaf2_blk74_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (7400 + j)) ≤ 13548470268 := by decide +kernel
private theorem leaf2_blk75_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (7500 + j)) ≤ 13069238871 := by decide +kernel
private theorem leaf2_blk76_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 100, N (7600 + j)) ≤ 12853980657 := by decide +kernel
private theorem leaf2_blk77_k7q2 : (let X := survivors 10001 495000; let N : ℕ → ℕ := fun j => let a := 10001 + 128 * j; let w := min 64 (495000 - 64 * j); let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w); let M := Q * Nat.sqrt (a * 100000000) * (a - 1); (LHi P * 1000000000000000 * 10000 + M - 1) / M; ∑ j ∈ Finset.range 35, N (7700 + j)) ≤ 4407800978 := by decide +kernel

theorem leaf_finite_sum_bound_range_10000_1000000 :
    (∑ p ∈ (Finset.Ico 10000 1000000).filter Nat.Prime,
      Real.log (p : ℝ) / (Real.sqrt (p : ℝ) * ((p : ℝ) - 1))) ≤ (0.0180 : ℝ) := by
  set D : ℕ := 1000000000000000 with hD_def
  let X : ℕ := survivors 10001 495000
  let N : ℕ → ℕ := fun j =>
    let a := 10001 + 128 * j
    let w := min 64 (495000 - 64 * j)
    let P := prodSmall w a ((X >>> (64 * j)) % 2 ^ w)
    let M := Q * Nat.sqrt (a * 100000000) * (a - 1)
    (LHi P * 1000000000000000 * 10000 + M - 1) / M
  rw [sum_target2_k7q2]
  have hpart := chunk_partition2_k7q2 7735 (by norm_num)
  have hmin : min 495000 (64 * 7735) = 495000 := by norm_num
  have hreal : (∑ i ∈ Finset.range 495000,
      if (10001 + 2 * i).Prime then
        Real.log ((10001 + 2 * i : ℕ) : ℝ) /
          (Real.sqrt ((10001 + 2 * i : ℕ) : ℝ) * (((10001 + 2 * i : ℕ) : ℝ) - 1))
      else 0)
      ≤ (∑ j ∈ Finset.range 7735, N j) / (D : ℝ) := by
    have h := hpart
    rw [hmin] at h
    have hcast : (∑ j ∈ Finset.range 7735,
        ((let a := 10001 + 128 * j
          let w := min 64 (495000 - 64 * j)
          let P := prodSmall w a ((survivors 10001 495000 >>> (64 * j)) % 2 ^ w)
          let M := Q * Nat.sqrt (a * 100000000) * (a - 1)
          (LHi P * 1000000000000000 * 10000 + M - 1) / M : ℕ) : ℝ) / (1000000000000000 : ℝ))
        = (∑ j ∈ Finset.range 7735, N j) / (D : ℝ) := by
      rw [← Finset.sum_div]
      have hnum_eq : (∑ j ∈ Finset.range 7735,
          ((let a := 10001 + 128 * j
            let w := min 64 (495000 - 64 * j)
            let P := prodSmall w a ((survivors 10001 495000 >>> (64 * j)) % 2 ^ w)
            let M := Q * Nat.sqrt (a * 100000000) * (a - 1)
            (LHi P * 1000000000000000 * 10000 + M - 1) / M : ℕ) : ℝ))
          = ∑ j ∈ Finset.range 7735, (N j : ℝ) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp only [N, X]
      rw [hnum_eq, hD_def, Nat.cast_sum]
      rw [show ((1000000000000000 : ℕ) : ℝ) = (1000000000000000 : ℝ) by norm_num]
    rw [hcast] at h
    exact h
  have hnum : (∑ j ∈ Finset.range 7735, N j) ≤ 18000000000000 := by
    have hsplit : (∑ j ∈ Finset.range 7735, N j)
        = (∑ b ∈ Finset.range 77, ∑ j ∈ Finset.range 100, N (100 * b + j)) +
          ∑ j ∈ Finset.range 35, N (7700 + j) := by
      rw [show 7735 = 100 * 77 + 35 by norm_num, Finset.sum_range_add,
        sum_range_blocks2_k7q2 N 100 77]
    rw [hsplit]
    let U : ℕ → ℕ := fun b => match b with | 0 => 6756058296747 | 1 => 2645435152650 | 2 => 1492919967421 | 3 => 1016566494017 | 4 => 726674639100 | 5 => 564529354608 | 6 => 453015803909 | 7 => 370571364340 | 8 => 312228381879 | 9 => 269893685580 | 10 => 232913843831 | 11 => 204712259397 | 12 => 180786603567 | 13 => 165493983079 | 14 => 148343064291 | 15 => 135262309877 | 16 => 122490686165 | 17 => 111753456883 | 18 => 105128308511 | 19 => 95849466854 | 20 => 91046133681 | 21 => 83764097403 | 22 => 77338630702 | 23 => 74422409209 | 24 => 71113895345 | 25 => 65393000928 | 26 => 63105490319 | 27 => 58059635249 | 28 => 54314391937 | 29 => 54125201456 | 30 => 48902928548 | 31 => 48844578360 | 32 => 46199661090 | 33 => 45106272213 | 34 => 40845981596 | 35 => 40318350117 | 36 => 39361691308 | 37 => 37355679529 | 38 => 35508890312 | 39 => 35177351209 | 40 => 33187347579 | 41 => 31610883006 | 42 => 31213044502 | 43 => 29895618355 | 44 => 29204824749 | 45 => 28141176627 | 46 => 27322275006 | 47 => 26466866336 | 48 => 25110368037 | 49 => 24604700521 | 50 => 23802853276 | 51 => 23429544986 | 52 => 22874860315 | 53 => 21792627432 | 54 => 22092541812 | 55 => 20800561054 | 56 => 20523747153 | 57 => 19285782435 | 58 => 19481162118 | 59 => 18887136670 | 60 => 18603214209 | 61 => 18046673108 | 62 => 17509111384 | 63 => 17467434686 | 64 => 16445779499 | 65 => 16251347058 | 66 => 16332031555 | 67 => 15757217991 | 68 => 15335540327 | 69 => 14704409032 | 70 => 14869684045 | 71 => 14390482200 | 72 => 14140008228 | 73 => 13438375197 | 74 => 13548470268 | 75 => 13069238871 | 76 => 12853980657 | _ => 0
    have hpoint : ∀ b ∈ Finset.range 77, (∑ j ∈ Finset.range 100, N (100 * b + j)) ≤ U b := by
      intro b hb
      rw [Finset.mem_range] at hb
      interval_cases b
      · show (∑ j ∈ Finset.range 100, N (100 * 0 + j)) ≤ 6756058296747; exact leaf2_blk0_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 1 + j)) ≤ 2645435152650; exact leaf2_blk1_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 2 + j)) ≤ 1492919967421; exact leaf2_blk2_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 3 + j)) ≤ 1016566494017; exact leaf2_blk3_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 4 + j)) ≤ 726674639100; exact leaf2_blk4_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 5 + j)) ≤ 564529354608; exact leaf2_blk5_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 6 + j)) ≤ 453015803909; exact leaf2_blk6_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 7 + j)) ≤ 370571364340; exact leaf2_blk7_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 8 + j)) ≤ 312228381879; exact leaf2_blk8_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 9 + j)) ≤ 269893685580; exact leaf2_blk9_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 10 + j)) ≤ 232913843831; exact leaf2_blk10_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 11 + j)) ≤ 204712259397; exact leaf2_blk11_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 12 + j)) ≤ 180786603567; exact leaf2_blk12_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 13 + j)) ≤ 165493983079; exact leaf2_blk13_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 14 + j)) ≤ 148343064291; exact leaf2_blk14_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 15 + j)) ≤ 135262309877; exact leaf2_blk15_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 16 + j)) ≤ 122490686165; exact leaf2_blk16_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 17 + j)) ≤ 111753456883; exact leaf2_blk17_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 18 + j)) ≤ 105128308511; exact leaf2_blk18_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 19 + j)) ≤ 95849466854; exact leaf2_blk19_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 20 + j)) ≤ 91046133681; exact leaf2_blk20_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 21 + j)) ≤ 83764097403; exact leaf2_blk21_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 22 + j)) ≤ 77338630702; exact leaf2_blk22_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 23 + j)) ≤ 74422409209; exact leaf2_blk23_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 24 + j)) ≤ 71113895345; exact leaf2_blk24_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 25 + j)) ≤ 65393000928; exact leaf2_blk25_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 26 + j)) ≤ 63105490319; exact leaf2_blk26_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 27 + j)) ≤ 58059635249; exact leaf2_blk27_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 28 + j)) ≤ 54314391937; exact leaf2_blk28_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 29 + j)) ≤ 54125201456; exact leaf2_blk29_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 30 + j)) ≤ 48902928548; exact leaf2_blk30_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 31 + j)) ≤ 48844578360; exact leaf2_blk31_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 32 + j)) ≤ 46199661090; exact leaf2_blk32_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 33 + j)) ≤ 45106272213; exact leaf2_blk33_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 34 + j)) ≤ 40845981596; exact leaf2_blk34_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 35 + j)) ≤ 40318350117; exact leaf2_blk35_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 36 + j)) ≤ 39361691308; exact leaf2_blk36_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 37 + j)) ≤ 37355679529; exact leaf2_blk37_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 38 + j)) ≤ 35508890312; exact leaf2_blk38_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 39 + j)) ≤ 35177351209; exact leaf2_blk39_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 40 + j)) ≤ 33187347579; exact leaf2_blk40_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 41 + j)) ≤ 31610883006; exact leaf2_blk41_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 42 + j)) ≤ 31213044502; exact leaf2_blk42_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 43 + j)) ≤ 29895618355; exact leaf2_blk43_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 44 + j)) ≤ 29204824749; exact leaf2_blk44_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 45 + j)) ≤ 28141176627; exact leaf2_blk45_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 46 + j)) ≤ 27322275006; exact leaf2_blk46_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 47 + j)) ≤ 26466866336; exact leaf2_blk47_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 48 + j)) ≤ 25110368037; exact leaf2_blk48_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 49 + j)) ≤ 24604700521; exact leaf2_blk49_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 50 + j)) ≤ 23802853276; exact leaf2_blk50_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 51 + j)) ≤ 23429544986; exact leaf2_blk51_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 52 + j)) ≤ 22874860315; exact leaf2_blk52_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 53 + j)) ≤ 21792627432; exact leaf2_blk53_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 54 + j)) ≤ 22092541812; exact leaf2_blk54_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 55 + j)) ≤ 20800561054; exact leaf2_blk55_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 56 + j)) ≤ 20523747153; exact leaf2_blk56_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 57 + j)) ≤ 19285782435; exact leaf2_blk57_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 58 + j)) ≤ 19481162118; exact leaf2_blk58_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 59 + j)) ≤ 18887136670; exact leaf2_blk59_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 60 + j)) ≤ 18603214209; exact leaf2_blk60_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 61 + j)) ≤ 18046673108; exact leaf2_blk61_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 62 + j)) ≤ 17509111384; exact leaf2_blk62_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 63 + j)) ≤ 17467434686; exact leaf2_blk63_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 64 + j)) ≤ 16445779499; exact leaf2_blk64_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 65 + j)) ≤ 16251347058; exact leaf2_blk65_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 66 + j)) ≤ 16332031555; exact leaf2_blk66_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 67 + j)) ≤ 15757217991; exact leaf2_blk67_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 68 + j)) ≤ 15335540327; exact leaf2_blk68_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 69 + j)) ≤ 14704409032; exact leaf2_blk69_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 70 + j)) ≤ 14869684045; exact leaf2_blk70_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 71 + j)) ≤ 14390482200; exact leaf2_blk71_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 72 + j)) ≤ 14140008228; exact leaf2_blk72_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 73 + j)) ≤ 13438375197; exact leaf2_blk73_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 74 + j)) ≤ 13548470268; exact leaf2_blk74_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 75 + j)) ≤ 13069238871; exact leaf2_blk75_k7q2
      · show (∑ j ∈ Finset.range 100, N (100 * 76 + j)) ≤ 12853980657; exact leaf2_blk76_k7q2
    have hUtot : (∑ b ∈ Finset.range 77, U b) = 6756058296747+2645435152650+1492919967421+1016566494017+726674639100+564529354608+453015803909+370571364340+312228381879+269893685580+232913843831+204712259397+180786603567+165493983079+148343064291+135262309877+122490686165+111753456883+105128308511+95849466854+91046133681+83764097403+77338630702+74422409209+71113895345+65393000928+63105490319+58059635249+54314391937+54125201456+48902928548+48844578360+46199661090+45106272213+40845981596+40318350117+39361691308+37355679529+35508890312+35177351209+33187347579+31610883006+31213044502+29895618355+29204824749+28141176627+27322275006+26466866336+25110368037+24604700521+23802853276+23429544986+22874860315+21792627432+22092541812+20800561054+20523747153+19285782435+19481162118+18887136670+18603214209+18046673108+17509111384+17467434686+16445779499+16251347058+16332031555+15757217991+15335540327+14704409032+14869684045+14390482200+14140008228+13438375197+13548470268+13069238871+12853980657 := by
      decide +kernel
    have hblocks : (∑ b ∈ Finset.range 77, ∑ j ∈ Finset.range 100, N (100 * b + j)) ≤ 6756058296747+2645435152650+1492919967421+1016566494017+726674639100+564529354608+453015803909+370571364340+312228381879+269893685580+232913843831+204712259397+180786603567+165493983079+148343064291+135262309877+122490686165+111753456883+105128308511+95849466854+91046133681+83764097403+77338630702+74422409209+71113895345+65393000928+63105490319+58059635249+54314391937+54125201456+48902928548+48844578360+46199661090+45106272213+40845981596+40318350117+39361691308+37355679529+35508890312+35177351209+33187347579+31610883006+31213044502+29895618355+29204824749+28141176627+27322275006+26466866336+25110368037+24604700521+23802853276+23429544986+22874860315+21792627432+22092541812+20800561054+20523747153+19285782435+19481162118+18887136670+18603214209+18046673108+17509111384+17467434686+16445779499+16251347058+16332031555+15757217991+15335540327+14704409032+14869684045+14390482200+14140008228+13438375197+13548470268+13069238871+12853980657 := by
      calc (∑ b ∈ Finset.range 77, ∑ j ∈ Finset.range 100, N (100 * b + j))
          ≤ ∑ b ∈ Finset.range 77, U b := Finset.sum_le_sum hpoint
        _ = 6756058296747+2645435152650+1492919967421+1016566494017+726674639100+564529354608+453015803909+370571364340+312228381879+269893685580+232913843831+204712259397+180786603567+165493983079+148343064291+135262309877+122490686165+111753456883+105128308511+95849466854+91046133681+83764097403+77338630702+74422409209+71113895345+65393000928+63105490319+58059635249+54314391937+54125201456+48902928548+48844578360+46199661090+45106272213+40845981596+40318350117+39361691308+37355679529+35508890312+35177351209+33187347579+31610883006+31213044502+29895618355+29204824749+28141176627+27322275006+26466866336+25110368037+24604700521+23802853276+23429544986+22874860315+21792627432+22092541812+20800561054+20523747153+19285782435+19481162118+18887136670+18603214209+18046673108+17509111384+17467434686+16445779499+16251347058+16332031555+15757217991+15335540327+14704409032+14869684045+14390482200+14140008228+13438375197+13548470268+13069238871+12853980657 := hUtot
    have hlast : (∑ j ∈ Finset.range 35, N (7700 + j)) ≤ 4407800978 := by
      have h := leaf2_blk77_k7q2
      simpa only [N, X] using h
    linarith [hblocks, hlast]
  have hcastnum : ((∑ j ∈ Finset.range 7735, N j : ℕ) : ℝ) ≤ (18000000000000 : ℝ) := by
    exact_mod_cast hnum
  have hfin : (∑ j ∈ Finset.range 7735, N j) / (D : ℝ) ≤ (0.0180 : ℝ) := by
    calc (∑ j ∈ Finset.range 7735, N j) / (D : ℝ)
        ≤ (18000000000000 : ℝ) / (D : ℝ) := by
          have hsumcast : ((∑ j ∈ Finset.range 7735, N j : ℕ) : ℝ) = (∑ j ∈ Finset.range 7735, N j) := by
            push_cast; rfl
          rw [← hsumcast]
          exact div_le_div_of_nonneg_right hcastnum (by positivity)
      _ = (0.0180 : ℝ) := by
        rw [hD_def]; norm_num
  exact hreal.trans hfin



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
