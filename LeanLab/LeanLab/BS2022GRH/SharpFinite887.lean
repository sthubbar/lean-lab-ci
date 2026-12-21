/- AI wrote this Lean code. Finite lower-endpoint check for the fixed-level sharpening
   of journal Lemma 7, pp. 1219 to 1222. Goldbach is open. -/
import LeanLab.BS2022GRH.Sharp887
import LeanLab.LiuWang2002.P2M655Core

namespace LeanLab.BS2022GRH.SharpFinite887

open Finset Real
open LeanLab.LiuWang2002.P2M655.DusartCert

private def scale : ℕ := 10 ^ 12

private def trialModulus : ℕ := Nat.factorial 299

private def primeBelowAnchor (n : ℕ) : Bool :=
  if n < 300 then decide n.Prime else n.gcd trialModulus == 1

private theorem primeBelowAnchor_spec {n : ℕ} (hn : n < 90000) :
    primeBelowAnchor n = true ↔ n.Prime := by
  unfold primeBelowAnchor
  split_ifs with hs
  · simp
  rw [beq_iff_eq]
  change n.Coprime (Nat.factorial 299) ↔ n.Prime
  constructor
  · intro h
    rw [Nat.prime_def_le_sqrt]
    refine ⟨by omega, fun p hp hpn hd => ?_⟩
    have hp299 : p ≤ 299 := by
      have hpp := Nat.le_sqrt.mp hpn
      by_contra! hb
      have := Nat.mul_le_mul hb hb
      omega
    exact (by omega : p ≠ 1) (Nat.eq_one_of_dvd_coprimes h hd
      (Nat.dvd_factorial (by omega) hp299))
  · intro h
    exact h.coprime_factorial_of_lt (by omega)

private def increment (n : ℕ) : ℕ :=
  if primeBelowAnchor n then scale / n else 0

private theorem reciprocal_step {n : ℕ} (hn : n < 90000) :
    ∑ p ∈ Nat.primesBelow (n + 1), (1 : ℝ) / p =
      (∑ p ∈ Nat.primesBelow n, (1 : ℝ) / p) +
      if primeBelowAnchor n then (1 : ℝ) / n else 0 := by
  rw [Nat.primesBelow_succ]
  by_cases hp : n.Prime
  · have hb := (primeBelowAnchor_spec hn).2 hp
    simp [hp, hb, Nat.mem_primesBelow, add_comm]
  · have hb : primeBelowAnchor n = false := by
      cases h : primeBelowAnchor n
      · rfl
      · exact (hp ((primeBelowAnchor_spec hn).1 h)).elim
    simp [hp, hb]

private theorem increment_bounds (n : ℕ) :
    (increment n : ℝ) ≤ (if primeBelowAnchor n then (scale : ℝ) / n else 0) ∧
      (if primeBelowAnchor n then (scale : ℝ) / n else 0) ≤ (increment n : ℝ) + 1 := by
  unfold increment
  split_ifs
  · by_cases hn : n = 0
    · subst hn
      norm_num
    have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ⟨floor_div_le scale n (Nat.pos_of_ne_zero hn), ?_⟩
    rw [div_le_iff₀ hn']
    have h : scale ≤ (scale / n + 1) * n := by
      calc
        scale = scale % n + n * (scale / n) := (Nat.mod_add_div scale n).symm
        _ ≤ n + n * (scale / n) := Nat.add_le_add_right (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)).le _
        _ = _ := by ring
    exact_mod_cast h
  · simp

private theorem redOK_div {num den : ℕ} (hd : 0 < den) (hn : den ≤ num) :
    redOK num den (num / den).log2 = true := by
  have hq : 0 < num / den := Nat.div_pos hn hd
  have hlo : 2 ^ (num / den).log2 ≤ num / den := (Nat.le_log2 hq.ne').mp le_rfl
  have hhi : num / den < 2 ^ ((num / den).log2 + 1) := by
    apply lt_of_not_ge
    intro h
    have := (Nat.le_log2 hq.ne').mpr h
    omega
  have hlo' := (Nat.le_div_iff_mul_le hd).mp hlo
  have hhi' := (Nat.div_lt_iff_lt_mul hd).mp hhi
  rw [pow_succ] at hhi'
  simp only [redOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by simpa only [Nat.mul_comm] using hlo',
    by simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hhi'.le⟩, hd⟩

private def logUpper (n : ℕ) : ℕ := logHi scale n 1 n.log2

private def logLogUpper (n : ℕ) : ℕ :=
  let upper := logUpper n
  logHi scale upper scale (upper / scale).log2

private theorem logLogUpper_sound {n : ℕ} (hn : 400 ≤ n) :
    (scale : ℝ) * log (log (n : ℝ)) ≤ logLogUpper n := by
  have hq : (0 : ℝ) < scale := by norm_num [scale]
  have hn' : (400 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := (log_bounds scale n 1 n.log2
    (by simpa using redOK_div (by decide : 0 < (1 : ℕ)) (by omega : 1 ≤ n))).2
  have h1 : (scale : ℝ) * log (n : ℝ) ≤ logUpper n := by
    simpa [logUpper] using hlog
  have hlog1 : (1 : ℝ) ≤ log (n : ℝ) := by
    rw [le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have h2 : scale ≤ logUpper n := by
    have hmul := mul_le_mul_of_nonneg_left hlog1 hq.le
    simp only [mul_one] at hmul
    exact_mod_cast hmul.trans h1
  have h3 := (log_bounds scale (logUpper n) scale ((logUpper n) / scale).log2
    (redOK_div (by decide) h2)).2
  have h4 : log (n : ℝ) ≤ (logUpper n : ℝ) / scale := (le_div_iff₀ hq).2 (by linarith)
  exact (mul_le_mul_of_nonneg_left
    (Real.log_le_log (lt_of_lt_of_le zero_lt_one hlog1) h4) hq.le).trans h3

private def checkLower (n acc : ℕ) : Bool :=
  (logLogUpper n + 261611000000) * (n - 2) + 760000000000 ≤ acc * (n - 2)

private def scan (check : Bool) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, acc => some acc
  | count + 1, n, acc =>
    if !check || checkLower n acc then
      scan check count (n + 1) (acc + increment n)
    else none

private theorem lower_at_checked {n acc : ℕ} (hn : 400 ≤ n)
    (hcheck : checkLower n acc = true)
    (hacc : (acc : ℝ) ≤ (scale : ℝ) * ∑ p ∈ Nat.primesBelow n, (1 : ℝ) / p) :
    log (log (n : ℝ)) + 0.261611 + 0.76 / ((n : ℝ) - 2) ≤
      ∑ p ∈ Nat.primesBelow n, (1 : ℝ) / p := by
  have hn' : (400 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (0 : ℝ) < scale := by norm_num [scale]
  have hp : 0 < (n : ℝ) - 2 := by linarith
  have hcheck' : (logLogUpper n + 261611000000) * (n - 2) + 760000000000 ≤
      acc * (n - 2) := by simpa [checkLower] using hcheck
  have hR := (Nat.cast_le (α := ℝ)).2 hcheck'
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat] at hR
  have hscale : (scale : ℝ) * (0.261611 : ℝ) = 261611000000 := by norm_num [scale]
  have hcorr : (scale : ℝ) * (0.76 : ℝ) = 760000000000 := by norm_num [scale]
  have hb := logLogUpper_sound hn
  have hmul : ((scale : ℝ) * log (log (n : ℝ)) + 261611000000) * ((n : ℝ) - 2) +
      760000000000 ≤ ((scale : ℝ) * ∑ p ∈ Nat.primesBelow n, (1 : ℝ) / p) * ((n : ℝ) - 2) := by
    calc
      _ ≤ ((logLogUpper n : ℝ) + 261611000000) * ((n : ℝ) - 2) + 760000000000 := by gcongr
      _ ≤ _ := hR
      _ ≤ _ := mul_le_mul_of_nonneg_right hacc hp.le
  have hscaled : (scale : ℝ) *
        ((log (log (n : ℝ)) + 0.261611) * ((n : ℝ) - 2) + 0.76) ≤
      scale * ((∑ p ∈ Nat.primesBelow n, (1 : ℝ) / p) * ((n : ℝ) - 2)) := by
    calc
      _ = ((scale : ℝ) * log (log (n : ℝ)) + 261611000000) * ((n : ℝ) - 2) +
          760000000000 := by
        rw [mul_add, ← mul_assoc, mul_add, hscale, hcorr]
      _ ≤ (scale * (∑ p ∈ Nat.primesBelow n, (1 : ℝ) / p)) * ((n : ℝ) - 2) := hmul
      _ = _ := mul_assoc _ _ _
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  exact (mul_le_mul_iff_right₀ hq).mp hscaled

private theorem scan_sound (check : Bool) (count n acc out : ℕ) (hend : n + count ≤ 90000)
    (hstart : check = true → 400 ≤ n) (hscan : scan check count n acc = some out)
    (hlo : (acc : ℝ) ≤ (scale : ℝ) * ∑ p ∈ Nat.primesBelow n, (1 : ℝ) / p)
    (hhi : (scale : ℝ) * (∑ p ∈ Nat.primesBelow n, (1 : ℝ) / p) ≤ (acc : ℝ) + n) :
    ((out : ℝ) ≤ (scale : ℝ) * ∑ p ∈ Nat.primesBelow (n + count), (1 : ℝ) / p) ∧
    ((scale : ℝ) * (∑ p ∈ Nat.primesBelow (n + count), (1 : ℝ) / p) ≤ (out : ℝ) + (n + count : ℕ)) ∧
    (check = true → ∀ k, n ≤ k → k < n + count →
      log (log (k : ℝ)) + 0.261611 + 0.76 / ((k : ℝ) - 2) ≤
        ∑ p ∈ Nat.primesBelow k, (1 : ℝ) / p) := by
  induction count generalizing n acc with
  | zero =>
    simp only [scan, Option.some.injEq] at hscan
    subst out
    simp only [Nat.add_zero]
    exact ⟨hlo, hhi, by omega⟩
  | succ count ih =>
    rw [scan] at hscan
    split_ifs at hscan with hgate
    · have hstep := reciprocal_step (by omega : n < 90000)
      have hinc := increment_bounds n
      have hlo' : ((acc + increment n : ℕ) : ℝ) ≤
          (scale : ℝ) * ∑ p ∈ Nat.primesBelow (n + 1), (1 : ℝ) / p := by
        rw [hstep, Nat.cast_add, mul_add]
        have hs : (scale : ℝ) * (if primeBelowAnchor n then (1 : ℝ) / n else 0) =
            if primeBelowAnchor n then (scale : ℝ) / n else 0 := by split_ifs <;> ring
        rw [hs]
        exact add_le_add hlo hinc.1
      have hhi' : (scale : ℝ) * (∑ p ∈ Nat.primesBelow (n + 1), (1 : ℝ) / p) ≤
          ((acc + increment n : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) := by
        rw [hstep, Nat.cast_add, Nat.cast_add, mul_add]
        have hs : (scale : ℝ) * (if primeBelowAnchor n then (1 : ℝ) / n else 0) =
            if primeBelowAnchor n then (scale : ℝ) / n else 0 := by split_ifs <;> ring
        rw [hs]
        linarith [hinc.2]
      have hnext := ih (n + 1) (acc + increment n) (by omega)
        (fun h => by have := hstart h; omega) hscan hlo' hhi'
      have heq : n + (count + 1) = n + 1 + count := by omega
      rw [heq]
      refine ⟨hnext.1, hnext.2.1, ?_⟩
      intro hc k hk hk'
      by_cases hkn : k = n
      · subst k
        have hb : checkLower n acc = true := by simpa [hc] using hgate
        exact lower_at_checked (hstart hc) hb hlo
      · exact hnext.2.2 hc k (by omega) hk'

-- Each certificate processes a contiguous block and checks the accumulator in the kernel.
set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem checkBlock00 : scan false 400 0 0 = some 2058776526389 := by
  decide +kernel

private theorem checkBlock01 : scan true 1000 400 2058776526389 = some 2243958238781 := by
  decide +kernel

private theorem checkBlock02 : scan true 1000 1400 2243958238781 = some 2316963211835 := by
  decide +kernel

private theorem checkBlock03 : scan true 1000 2400 2316963211835 = some 2359037669524 := by
  decide +kernel

private theorem checkBlock04 : scan true 1000 3400 2359037669524 = some 2390294310978 := by
  decide +kernel

private theorem checkBlock05 : scan true 1000 4400 2390294310978 = some 2413474959772 := by
  decide +kernel

private theorem checkBlock06 : scan true 1000 5400 2413474959772 = some 2434198749571 := by
  decide +kernel

private theorem checkBlock07 : scan true 1000 6400 2434198749571 = some 2449439443137 := by
  decide +kernel

private theorem checkBlock08 : scan true 1000 7400 2449439443137 = some 2463658064149 := by
  decide +kernel

private theorem checkBlock09 : scan true 1000 8400 2463658064149 = some 2476138701901 := by
  decide +kernel

private theorem checkBlock10 : scan true 1000 9400 2476138701901 = some 2487471220449 := by
  decide +kernel

private theorem checkBlock11 : scan true 1000 10400 2487471220449 = some 2496829804187 := by
  decide +kernel

private theorem checkBlock12 : scan true 1000 11400 2496829804187 = some 2505483937214 := by
  decide +kernel

private theorem checkBlock13 : scan true 1000 12400 2505483937214 = some 2514029607067 := by
  decide +kernel

private theorem checkBlock14 : scan true 1000 13400 2514029607067 = some 2521022678389 := by
  decide +kernel

private theorem checkBlock15 : scan true 1000 14400 2521022678389 = some 2528611062765 := by
  decide +kernel

private theorem checkBlock16 : scan true 1000 15400 2528611062765 = some 2534972569561 := by
  decide +kernel

private theorem checkBlock17 : scan true 1000 16400 2534972569561 = some 2540949045901 := by
  decide +kernel

private theorem checkBlock18 : scan true 1000 17400 2540949045901 = some 2546870390671 := by
  decide +kernel

private theorem checkBlock19 : scan true 1000 18400 2546870390671 = some 2551581392341 := by
  decide +kernel

private theorem checkBlock20 : scan true 1000 19400 2551581392341 = some 2557062612777 := by
  decide +kernel

private theorem checkBlock21 : scan true 1000 20400 2557062612777 = some 2561701080534 := by
  decide +kernel

private theorem checkBlock22 : scan true 1000 21400 2561701080534 = some 2566497844351 := by
  decide +kernel

private theorem checkBlock23 : scan true 1000 22400 2566497844351 = some 2570864316344 := by
  decide +kernel

private theorem checkBlock24 : scan true 1000 23400 2570864316344 = some 2575091501400 := by
  decide +kernel

private theorem checkBlock25 : scan true 1000 24400 2575091501400 = some 2578784989437 := by
  decide +kernel

private theorem checkBlock26 : scan true 1000 25400 2578784989437 = some 2582645569515 := by
  decide +kernel

private theorem checkBlock27 : scan true 1000 26400 2582645569515 = some 2586143260540 := by
  decide +kernel

private theorem checkBlock28 : scan true 1000 27400 2586143260540 = some 2589550958821 := by
  decide +kernel

private theorem checkBlock29 : scan true 1000 28400 2589550958821 = some 2593187045743 := by
  decide +kernel

private theorem checkBlock30 : scan true 1000 29400 2593187045743 = some 2596196591770 := by
  decide +kernel

private theorem checkBlock31 : scan true 601 30400 2596196591770 = some 2598020374996 := by
  decide +kernel

private theorem checkBlock32 : scan false 5000 31001 2598020374996 = some 2612508808438 := by
  decide +kernel

private theorem checkBlock33 : scan false 5000 36001 2612508808438 = some 2624666101894 := by
  decide +kernel

private theorem checkBlock34 : scan false 5000 41001 2624666101894 = some 2635500262537 := by
  decide +kernel

private theorem checkBlock35 : scan false 5000 46001 2635500262537 = some 2645013309283 := by
  decide +kernel

private theorem checkBlock36 : scan false 5000 51001 2645013309283 = some 2653637394993 := by
  decide +kernel

private theorem checkBlock37 : scan false 5000 56001 2653637394993 = some 2661545989234 := by
  decide +kernel

private theorem checkBlock38 : scan false 5000 61001 2661545989234 = some 2668569261576 := by
  decide +kernel

private theorem checkBlock39 : scan false 5000 66001 2668569261576 = some 2675021999345 := by
  decide +kernel

private theorem checkBlock40 : scan false 5000 71001 2675021999345 = some 2681160989339 := by
  decide +kernel

private theorem checkBlock41 : scan false 5000 76001 2681160989339 = some 2686779098047 := by
  decide +kernel

private theorem checkBlock42 : scan false 5000 81001 2686779098047 = some 2692017842566 := by
  decide +kernel

private theorem checkBlock43 : scan false 2788 86001 2692017842566 = some 2694697802172 := by
  decide +kernel

private theorem checked_range :
    (∀ n : ℕ, 400 ≤ n → n ≤ 31000 →
      log (log (n : ℝ)) + 0.261611 + 0.76 / ((n : ℝ) - 2) ≤
        ∑ p ∈ Nat.primesBelow n, (1 : ℝ) / p) ∧
    (scale : ℝ) * (∑ p ∈ Nat.primesBelow 88789, (1 : ℝ) / p) ≤
      (2694697890961 : ℝ) := by
  have r00 := scan_sound false 400 0 0 2058776526389 (by decide) (by intro; contradiction)
    checkBlock00 (by simp [Nat.primesBelow]) (by simp [Nat.primesBelow])
  have r01 := scan_sound true 1000 400 2058776526389 2243958238781 (by decide) (by decide)
    checkBlock01 r00.1 r00.2.1
  have r02 := scan_sound true 1000 1400 2243958238781 2316963211835 (by decide) (by decide)
    checkBlock02 r01.1 r01.2.1
  have r03 := scan_sound true 1000 2400 2316963211835 2359037669524 (by decide) (by decide)
    checkBlock03 r02.1 r02.2.1
  have r04 := scan_sound true 1000 3400 2359037669524 2390294310978 (by decide) (by decide)
    checkBlock04 r03.1 r03.2.1
  have r05 := scan_sound true 1000 4400 2390294310978 2413474959772 (by decide) (by decide)
    checkBlock05 r04.1 r04.2.1
  have r06 := scan_sound true 1000 5400 2413474959772 2434198749571 (by decide) (by decide)
    checkBlock06 r05.1 r05.2.1
  have r07 := scan_sound true 1000 6400 2434198749571 2449439443137 (by decide) (by decide)
    checkBlock07 r06.1 r06.2.1
  have r08 := scan_sound true 1000 7400 2449439443137 2463658064149 (by decide) (by decide)
    checkBlock08 r07.1 r07.2.1
  have r09 := scan_sound true 1000 8400 2463658064149 2476138701901 (by decide) (by decide)
    checkBlock09 r08.1 r08.2.1
  have r10 := scan_sound true 1000 9400 2476138701901 2487471220449 (by decide) (by decide)
    checkBlock10 r09.1 r09.2.1
  have r11 := scan_sound true 1000 10400 2487471220449 2496829804187 (by decide) (by decide)
    checkBlock11 r10.1 r10.2.1
  have r12 := scan_sound true 1000 11400 2496829804187 2505483937214 (by decide) (by decide)
    checkBlock12 r11.1 r11.2.1
  have r13 := scan_sound true 1000 12400 2505483937214 2514029607067 (by decide) (by decide)
    checkBlock13 r12.1 r12.2.1
  have r14 := scan_sound true 1000 13400 2514029607067 2521022678389 (by decide) (by decide)
    checkBlock14 r13.1 r13.2.1
  have r15 := scan_sound true 1000 14400 2521022678389 2528611062765 (by decide) (by decide)
    checkBlock15 r14.1 r14.2.1
  have r16 := scan_sound true 1000 15400 2528611062765 2534972569561 (by decide) (by decide)
    checkBlock16 r15.1 r15.2.1
  have r17 := scan_sound true 1000 16400 2534972569561 2540949045901 (by decide) (by decide)
    checkBlock17 r16.1 r16.2.1
  have r18 := scan_sound true 1000 17400 2540949045901 2546870390671 (by decide) (by decide)
    checkBlock18 r17.1 r17.2.1
  have r19 := scan_sound true 1000 18400 2546870390671 2551581392341 (by decide) (by decide)
    checkBlock19 r18.1 r18.2.1
  have r20 := scan_sound true 1000 19400 2551581392341 2557062612777 (by decide) (by decide)
    checkBlock20 r19.1 r19.2.1
  have r21 := scan_sound true 1000 20400 2557062612777 2561701080534 (by decide) (by decide)
    checkBlock21 r20.1 r20.2.1
  have r22 := scan_sound true 1000 21400 2561701080534 2566497844351 (by decide) (by decide)
    checkBlock22 r21.1 r21.2.1
  have r23 := scan_sound true 1000 22400 2566497844351 2570864316344 (by decide) (by decide)
    checkBlock23 r22.1 r22.2.1
  have r24 := scan_sound true 1000 23400 2570864316344 2575091501400 (by decide) (by decide)
    checkBlock24 r23.1 r23.2.1
  have r25 := scan_sound true 1000 24400 2575091501400 2578784989437 (by decide) (by decide)
    checkBlock25 r24.1 r24.2.1
  have r26 := scan_sound true 1000 25400 2578784989437 2582645569515 (by decide) (by decide)
    checkBlock26 r25.1 r25.2.1
  have r27 := scan_sound true 1000 26400 2582645569515 2586143260540 (by decide) (by decide)
    checkBlock27 r26.1 r26.2.1
  have r28 := scan_sound true 1000 27400 2586143260540 2589550958821 (by decide) (by decide)
    checkBlock28 r27.1 r27.2.1
  have r29 := scan_sound true 1000 28400 2589550958821 2593187045743 (by decide) (by decide)
    checkBlock29 r28.1 r28.2.1
  have r30 := scan_sound true 1000 29400 2593187045743 2596196591770 (by decide) (by decide)
    checkBlock30 r29.1 r29.2.1
  have r31 := scan_sound true 601 30400 2596196591770 2598020374996 (by decide) (by decide)
    checkBlock31 r30.1 r30.2.1
  have r32 := scan_sound false 5000 31001 2598020374996 2612508808438 (by decide) (by intro; contradiction)
    checkBlock32 r31.1 r31.2.1
  have r33 := scan_sound false 5000 36001 2612508808438 2624666101894 (by decide) (by intro; contradiction)
    checkBlock33 r32.1 r32.2.1
  have r34 := scan_sound false 5000 41001 2624666101894 2635500262537 (by decide) (by intro; contradiction)
    checkBlock34 r33.1 r33.2.1
  have r35 := scan_sound false 5000 46001 2635500262537 2645013309283 (by decide) (by intro; contradiction)
    checkBlock35 r34.1 r34.2.1
  have r36 := scan_sound false 5000 51001 2645013309283 2653637394993 (by decide) (by intro; contradiction)
    checkBlock36 r35.1 r35.2.1
  have r37 := scan_sound false 5000 56001 2653637394993 2661545989234 (by decide) (by intro; contradiction)
    checkBlock37 r36.1 r36.2.1
  have r38 := scan_sound false 5000 61001 2661545989234 2668569261576 (by decide) (by intro; contradiction)
    checkBlock38 r37.1 r37.2.1
  have r39 := scan_sound false 5000 66001 2668569261576 2675021999345 (by decide) (by intro; contradiction)
    checkBlock39 r38.1 r38.2.1
  have r40 := scan_sound false 5000 71001 2675021999345 2681160989339 (by decide) (by intro; contradiction)
    checkBlock40 r39.1 r39.2.1
  have r41 := scan_sound false 5000 76001 2681160989339 2686779098047 (by decide) (by intro; contradiction)
    checkBlock41 r40.1 r40.2.1
  have r42 := scan_sound false 5000 81001 2686779098047 2692017842566 (by decide) (by intro; contradiction)
    checkBlock42 r41.1 r41.2.1
  have r43 := scan_sound false 2788 86001 2692017842566 2694697802172 (by decide) (by intro; contradiction)
    checkBlock43 r42.1 r42.2.1
  have hlast := r43.2.1
  rw [show (86001 + 2788 : ℕ) = 88789 by decide,
    show ((2694697802172 : ℕ) : ℝ) + ((88789 : ℕ) : ℝ) = (2694697890961 : ℝ) by norm_num] at hlast
  refine ⟨?_, hlast⟩
  intro n hlo hhi
  by_cases h01 : n < 1400
  · exact r01.2.2 rfl n (by omega) h01
  by_cases h02 : n < 2400
  · exact r02.2.2 rfl n (by omega) h02
  by_cases h03 : n < 3400
  · exact r03.2.2 rfl n (by omega) h03
  by_cases h04 : n < 4400
  · exact r04.2.2 rfl n (by omega) h04
  by_cases h05 : n < 5400
  · exact r05.2.2 rfl n (by omega) h05
  by_cases h06 : n < 6400
  · exact r06.2.2 rfl n (by omega) h06
  by_cases h07 : n < 7400
  · exact r07.2.2 rfl n (by omega) h07
  by_cases h08 : n < 8400
  · exact r08.2.2 rfl n (by omega) h08
  by_cases h09 : n < 9400
  · exact r09.2.2 rfl n (by omega) h09
  by_cases h10 : n < 10400
  · exact r10.2.2 rfl n (by omega) h10
  by_cases h11 : n < 11400
  · exact r11.2.2 rfl n (by omega) h11
  by_cases h12 : n < 12400
  · exact r12.2.2 rfl n (by omega) h12
  by_cases h13 : n < 13400
  · exact r13.2.2 rfl n (by omega) h13
  by_cases h14 : n < 14400
  · exact r14.2.2 rfl n (by omega) h14
  by_cases h15 : n < 15400
  · exact r15.2.2 rfl n (by omega) h15
  by_cases h16 : n < 16400
  · exact r16.2.2 rfl n (by omega) h16
  by_cases h17 : n < 17400
  · exact r17.2.2 rfl n (by omega) h17
  by_cases h18 : n < 18400
  · exact r18.2.2 rfl n (by omega) h18
  by_cases h19 : n < 19400
  · exact r19.2.2 rfl n (by omega) h19
  by_cases h20 : n < 20400
  · exact r20.2.2 rfl n (by omega) h20
  by_cases h21 : n < 21400
  · exact r21.2.2 rfl n (by omega) h21
  by_cases h22 : n < 22400
  · exact r22.2.2 rfl n (by omega) h22
  by_cases h23 : n < 23400
  · exact r23.2.2 rfl n (by omega) h23
  by_cases h24 : n < 24400
  · exact r24.2.2 rfl n (by omega) h24
  by_cases h25 : n < 25400
  · exact r25.2.2 rfl n (by omega) h25
  by_cases h26 : n < 26400
  · exact r26.2.2 rfl n (by omega) h26
  by_cases h27 : n < 27400
  · exact r27.2.2 rfl n (by omega) h27
  by_cases h28 : n < 28400
  · exact r28.2.2 rfl n (by omega) h28
  by_cases h29 : n < 29400
  · exact r29.2.2 rfl n (by omega) h29
  by_cases h30 : n < 30400
  · exact r30.2.2 rfl n (by omega) h30
  exact r31.2.2 rfl n (by omega) (by omega)

/-- The strict reciprocal sum pays the correction throughout the finite integer range. -/
theorem finite_reciprocal_compensation (n : ℕ) (hlo : 400 ≤ n) (hhi : n ≤ 31000) :
    log (log (n : ℝ)) + 0.261611 + 0.76 / ((n : ℝ) - 2) ≤
      ∑ p ∈ Nat.primesBelow n, (1 : ℝ) / p :=
  checked_range.1 n hlo hhi

/-- The finite sum at 88789 gives an upper bound for the journal Mertens constant. -/
theorem mertens_anchor_upper (M : ℝ) (h6 : Lemma6Input138.Lemma6J M) : M ≤ 0.261611 := by
  let l := logLo scale 88789 1 (Nat.log2 88789)
  let ll := logLo scale l scale (l / scale).log2
  have hlog := (log_bounds scale 88789 1 (Nat.log2 88789) (by decide +kernel)).1
  have hlog' : (l : ℝ) ≤ scale * log (88789 : ℝ) := by simpa [l] using hlog
  have hq : (0 : ℝ) < scale := by norm_num [scale]
  have hl : scale ≤ l := by decide +kernel
  have hl' : (scale : ℝ) ≤ l := by exact_mod_cast hl
  have hll := (log_bounds scale l scale (l / scale).log2 (redOK_div (by decide) hl)).1
  have hpos : 0 < (l : ℝ) / scale := div_pos (hq.trans_le hl') hq
  have hlogmono := log_le_log hpos ((div_le_iff₀ hq).2 (by linarith : (l : ℝ) ≤ log 88789 * scale))
  have hll' : (ll : ℝ) ≤ scale * log (log (88789 : ℝ)) :=
    hll.trans (mul_le_mul_of_nonneg_left hlogmono hq.le)
  have hnum : (2694697890961 : ℕ) ≤ ll + 261611000000 := by decide +kernel
  have hnumR : (2694697890961 : ℝ) ≤ (ll : ℝ) + 261611000000 := by exact_mod_cast hnum
  have ha := h6.1 88789 (by norm_num) (by norm_num)
  rw [show ⌈(88789 : ℝ)⌉₊ = 88789 by exact_mod_cast Nat.ceil_natCast 88789] at ha
  have hmul := mul_le_mul_of_nonneg_left ha hq.le
  have hscale : (scale : ℝ) * (0.261611 : ℝ) = 261611000000 := by norm_num [scale]
  apply (mul_le_mul_iff_right₀ hq).mp
  rw [hscale]
  linarith [checked_range.2, mul_add (scale : ℝ) (log (log (88789 : ℝ))) M]

/-- The finite compensation holds for real lower endpoints using their ceilings. -/
theorem finite_reciprocal_compensation_real (u : ℝ) (hu : 400 ≤ u) (hI : u ≤ 31000) :
    log (log u) + 0.261611 + 0.76 / (u - 1) ≤
      ∑ p ∈ Nat.primesBelow ⌈u⌉₊, (1 : ℝ) / p := by
  let n := ⌈u⌉₊
  have hn1 : 400 ≤ n := by
    have h : (400 : ℝ) ≤ (n : ℝ) := hu.trans (Nat.le_ceil u)
    exact_mod_cast h
  have hn2 : n ≤ 31000 := Nat.ceil_le.mpr (by exact_mod_cast hI)
  have hc : (n : ℝ) < u + 1 := Nat.ceil_lt_add_one (by linarith)
  have hn1' : (400 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hc' : (0.76 : ℝ) / (u - 1) ≤ 0.76 / ((n : ℝ) - 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hl : log (log u) ≤ log (log (n : ℝ)) :=
    log_le_log (log_pos (by linarith)) (log_le_log (by linarith) (Nat.le_ceil u))
  have h := finite_reciprocal_compensation n hn1 hn2
  linarith

/-- The exact fixed-level sharpening follows from the cited journal Lemma 6. -/
theorem sharp_of_lemma6 (M : ℝ) (h6 : Lemma6Input138.Lemma6J M)
    (z u : ℝ) (hz : exp 2753 < z) (hu : 400 ≤ u) (huz : u < z) :
    (∏ p ∈ (Ico ⌈u⌉₊ ⌈z⌉₊).filter Nat.Prime, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
      (1 + 1 / 39500) * (log z / log u) := by
  by_cases hI : u ≤ 31000
  · apply Sharp887.prod2_le_sharp u z hu huz
    rw [Mertens138.sum_band_eq_sub u z huz.le]
    have hlow := finite_reciprocal_compensation_real u hu hI
    have hM := mertens_anchor_upper M h6
    have hup := Lemma6Input138.upper_strict_below M h6 z hz
    have hlog : (2753 : ℝ) < log z :=
      (lt_log_iff_exp_lt ((exp_pos _).trans hz)).2 hz
    have hzerr : (2.28975e-9 : ℝ) / log z ≤ 1 / 39501 := by
      rw [div_le_iff₀ (by linarith : 0 < log z)]
      linarith
    linarith
  · exact Sharp887.sharp_tail_of_lemma6 M h6 z u hz (le_of_not_ge hI) huz

#print axioms checked_range

end LeanLab.BS2022GRH.SharpFinite887

#print axioms LeanLab.BS2022GRH.SharpFinite887.finite_reciprocal_compensation
#print axioms LeanLab.BS2022GRH.SharpFinite887.mertens_anchor_upper
#print axioms LeanLab.BS2022GRH.SharpFinite887.finite_reciprocal_compensation_real
#print axioms LeanLab.BS2022GRH.SharpFinite887.sharp_of_lemma6
