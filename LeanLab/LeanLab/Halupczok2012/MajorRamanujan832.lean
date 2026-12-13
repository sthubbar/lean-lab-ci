import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.Halupczok2012.U1462Pointwise
import LeanLab.Perelli1996.RamanujanInt400
import LeanLab.Perelli1996.Decomp400c
import LeanLab.Zinoviev1997.TotientTail
import LeanLab.PNTPort.BV.Helpers
import LeanLab.HeathBrown1985.DivMoments

/-!
The Ramanujan series in Perelli Pintz 1993 page 45.
https://doi.org/10.1112/jlms/s2-47.1.41
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Split398aMajor

open Finset Filter Topology
open scoped Classical ArithmeticFunction.Moebius
open LeanLab.Halupczok2012.Decomp398a (phase)
open LeanLab.Perelli1996

/-- The reduced representatives in the Ramanujan sum can start at zero
or at one. Negative frequencies have the same real Ramanujan sum. -/
private theorem ramanujan_neg_nat (q m : ℕ) (hq : 0 < q) :
    ramanujanSum q (-(m : ℤ)) = Ramanujan103.ramanujanSum q m := by
  have he (t : ℝ) : phase t = Kernel.e t := by
    unfold phase LeanLab.PNTPort.LargeSieve.e Kernel.e
    congr 1
  have hnat := RamanujanInt400.ramanujanSumInt_eq_natAbs q (-(m : ℤ)) hq
  simp only [Int.natAbs_neg, Int.natAbs_natCast] at hnat
  rw [← hnat]
  have hq1 : 1 ≤ q := hq
  rcases eq_or_lt_of_le hq1 with h | h
  · subst q
    have hred : redRes 1 = {1} := by decide
    unfold ramanujanSum RamanujanInt400.ramanujanSumInt
    rw [hred, sum_singleton]
    have hright : (range 1).filter (fun a => a.Coprime 1) = {0} := by decide
    rw [hright, sum_singleton]
    simp only [Nat.cast_one, one_mul, div_one, Nat.cast_zero, mul_zero]
    rw [show Kernel.e 0 = phase 0 from (he 0).symm]
    have hz : phase 0 = 1 := by
      simpa only [phase, Int.cast_zero] using LeanLab.PNTPort.LargeSieve.e_int 0
    exact (LeanLab.PNTPort.LargeSieve.e_int (-(m : ℤ))).trans hz.symm
  · have heq : redRes q = (range q).filter (fun a => Nat.Coprime a q) := by
      ext a
      simp only [redRes, mem_filter, mem_Icc, mem_range]
      have h₀ : Nat.Coprime 0 q = False := by simp [show q ≠ 1 by omega]
      have h₁ : Nat.Coprime q q = False := by simp [show q ≠ 1 by omega]
      constructor
      · rintro ⟨⟨ha, hb⟩, hc⟩
        refine ⟨lt_of_le_of_ne hb ?_, hc⟩
        rintro rfl
        simp [h₁] at hc
      · rintro ⟨ha, hc⟩
        refine ⟨⟨?_, ha.le⟩, hc⟩
        by_contra hn
        have ha0 : a = 0 := by omega
        simp [ha0, h₀] at hc
    unfold ramanujanSum RamanujanInt400.ramanujanSumInt
    rw [heq]
    exact sum_congr rfl fun a _ => by rw [he]; congr 1; ring

/-- The finite prime product for the coefficient on squarefree moduli. -/
private theorem ramanujan_prime_product (m : ℕ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    Ramanujan103.ramanujanSum (∏ p ∈ P, p) m /
      (((∏ p ∈ P, p : ℕ).totient : ℕ) : ℂ) ^ 2 =
      ((gW m P 0 : ℝ) : ℂ) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [Ramanujan103.ramanujanSum, Kernel.e, gW]
  | insert p P hpP ih =>
    have hp := hP p (mem_insert_self _ _)
    have hPP : ∀ q ∈ P, q.Prime := fun q hq => hP q (mem_insert_of_mem hq)
    have hpos : 0 < ∏ q ∈ P, q := prod_pos fun q hq => (hPP q hq).pos
    have hcop : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hp (hPP q hq)).mpr fun h => hpP (h ▸ hq)
    have hloc : Ramanujan103.ramanujanSum p m / (p.totient : ℂ) ^ 2 =
        ((cPZ p (m : ℤ) / ((p : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by
      rw [Ramanujan103.ramanujanSum_prime p m hp, Nat.totient_prime hp]
      unfold cPZ
      simp only [Int.natCast_dvd_natCast]
      push_cast [Nat.cast_sub hp.one_lt.le]
      split_ifs <;> push_cast <;> rfl
    rw [prod_insert hpP, Ramanujan103.ramanujanSum_mul _ _ m hp.pos hpos hcop,
      Nat.totient_mul hcop, Nat.cast_mul, mul_pow, mul_div_mul_comm, hloc, ih hPP]
    unfold gW
    rw [prod_insert hpP]
    push_cast
    simp

private theorem ramanujan_coeff_eq (m q : ℕ) :
    (μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 * ramanujanSum q (-(m : ℤ)) = if Squarefree q then (gS m q 0 : ℂ) else 0 := by
  by_cases hq : Squarefree q
  · have hμ : (μ q : ℂ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hq
    have hh := ramanujan_prime_product m q.primeFactors
      (fun p hp => (Nat.mem_primeFactors.mp hp).1)
    rw [Nat.prod_primeFactors_of_squarefree hq] at hh
    rw [hμ, ramanujan_neg_nat q m (Nat.pos_of_ne_zero hq.ne_zero), ite_eq_left hq]
    simpa only [gS, div_eq_inv_mul, one_mul, mul_comm] using hh
  · simp [hq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hq]

private theorem ramanujan_coeff_sum (m : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    (∑ q ∈ Icc 1 ⌊z⌋₊, (μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 * ramanujanSum q (-(m : ℤ))) = ((∑ q ∈ Zsq z z, gS m q 0 : ℝ) : ℂ) := by
  simp_rw [ramanujan_coeff_eq]
  rw [← sum_filter]
  have he : (Icc 1 ⌊z⌋₊).filter Squarefree = Zsq z z := by
    ext q
    simp only [Zsq, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2, (Nat.cast_le.mpr h.1.2).trans (Nat.floor_le hz)⟩,
      fun h => ⟨h.1, h.2.1⟩⟩
  rw [he, Complex.ofReal_sum]

/-- Perelli Pintz 1993 page 45. The Ramanujan tail agrees with the
difference between the singular series and the finite sum of coefficients. -/
theorem ramanujan_tail_identity (m : ℕ) (hm : 0 < m) (Z : ℝ) (hZ : 0 < Z) :
    ramanujanTail m Z =
      (S m : ℂ) - ∑ q ∈ Icc 1 ⌊Z⌋₊,
        (μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 * ramanujanSum q (-(m : ℤ)) := by
  let a (q : ℕ) := (μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2 * ramanujanSum q (-(m : ℤ))
  have hzero : a 0 = 0 := by simp [a]
  have ha (q : ℕ) : a q = if Squarefree q then (gS m q 0 : ℂ) else 0 :=
    ramanujan_coeff_eq m q
  have hsum : Summable a := by
    have hcomp : Summable (fun q : ℕ => (7 * (m : ℝ)) * (q : ℝ) ^ (-(7 : ℝ) / 4)) :=
      (Real.summable_nat_rpow.mpr (by norm_num : -(7 : ℝ) / 4 < -1)).mul_left _
    refine hcomp.of_norm_bounded (fun q => ?_)
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [hzero, norm_zero]
      positivity
    by_cases hs : Squarefree q
    · have hR : ‖ramanujanSum q (-(m : ℤ))‖ ≤ m := by
        rw [ramanujan_neg_nat q m hq, Decomp400c.ramanujanSum_squarefree q m hs,
          norm_mul, Complex.norm_natCast, Complex.norm_intCast]
        have hμ : |(μ (q / Nat.gcd q m) : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q / Nat.gcd q m)
        have h1 : (Nat.gcd q m).totient ≤ m :=
          (Nat.totient_le _).trans (Nat.gcd_le_right q hm)
        exact (mul_le_of_le_one_right (by positivity) hμ).trans (by exact_mod_cast h1)
      have hmμ : (μ q : ℂ) ^ 2 = 1 := by
        exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hs
      dsimp only [a]
      rw [hmμ, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
      calc
        _ ≤ (1 / (q.totient : ℝ) ^ 2) * m := mul_le_mul_of_nonneg_left hR (by positivity)
        _ ≤ (7 * (q : ℝ) ^ (-(7 : ℝ) / 4)) * m :=
          mul_le_mul_of_nonneg_right (LeanLab.Zinoviev1997.inv_totient_sq_seven q hq) (Nat.cast_nonneg _)
        _ = _ := by ring
    · rw [ha, ite_eq_right hs, norm_zero]
      positivity
  have hS : Tendsto (fun k : ℕ => ∑ q ∈ range k, a q) atTop (𝓝 (S m : ℂ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (g := fun k : ℕ => ((k - 1 : ℕ) : ℝ) ^ (-(1 / 12) : ℝ) * (Kc (1 / 12) * Hs (1 / 12) m))
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
      have hk' : 0 < k - 1 := by omega
      have hz : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr hk'
      have he : range k = insert 0 (Icc 1 (k - 1)) := by
        ext q
        simp only [mem_range, mem_insert, mem_Icc]
        omega
      have hfloor : ⌊((k - 1 : ℕ) : ℝ)⌋₊ = k - 1 := Nat.floor_natCast _
      rw [he, sum_insert (by simp), hzero, zero_add, ← hfloor,
        show (∑ q ∈ Icc 1 ⌊((k - 1 : ℕ) : ℝ)⌋₊, a q) = _ from ramanujan_coeff_sum m _ hz.le,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      simpa using tail_pointwise (σ := 1 / 12) (by norm_num) (by norm_num)
        (n := m) (m := 0) hm (z := ((k - 1 : ℕ) : ℝ)) hz le_rfl
    · have hlim : Tendsto (fun k : ℕ => ((k - 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b + 1, by intro k hk; omega⟩)
      simpa only [zero_mul, Function.comp_apply] using ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 12 : ℝ))).comp hlim).mul_const
        (Kc (1 / 12) * Hs (1 / 12) m)
  have ht : ∑' q : ℕ, a q = (S m : ℂ) := tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hS
  have hsplit : ∀ q : ℕ, a q = (if q ∈ Icc 1 ⌊Z⌋₊ then a q else 0) +
      (if Z < (q : ℝ) then a q else 0) := by
    intro q
    by_cases hq : q = 0
    · simp [hq, hzero]
    have hb : q ∈ Icc 1 ⌊Z⌋₊ ↔ (q : ℝ) ≤ Z := by
      simp only [mem_Icc, Nat.one_le_iff_ne_zero.mpr hq, true_and, Nat.le_floor_iff hZ.le]
    simp only [hb]
    by_cases h : Z < (q : ℝ)
    · simp [h, h.not_ge]
    · simp [h, le_of_not_gt h]
  have hc : Summable (fun q : ℕ => if q ∈ Icc 1 ⌊Z⌋₊ then a q else 0) :=
    summable_of_ne_finset_zero (s := Icc 1 ⌊Z⌋₊) (fun q hq => ite_eq_right hq)
  have hb : Summable (fun q : ℕ => if Z < (q : ℝ) then a q else 0) := by
    exact hsum.norm.of_norm_bounded fun q => by split_ifs <;> simp
  have hsum_fin : (∑' q : ℕ, if q ∈ Icc 1 ⌊Z⌋₊ then a q else 0) =
      ∑ q ∈ Icc 1 ⌊Z⌋₊, a q := by
    rw [tsum_eq_sum (s := Icc 1 ⌊Z⌋₊) (fun q hq => ite_eq_right hq)]
    exact sum_congr rfl fun q hq => ite_eq_left hq
  change (∑' q : ℕ, if Z < (q : ℝ) then a q else 0) = ↑(S m) - ∑ q ∈ Icc 1 ⌊Z⌋₊, a q
  apply eq_sub_of_add_eq
  rw [add_comm, ← hsum_fin, ← hc.tsum_add hb, ← tsum_congr hsplit, ht]

/-- Perelli Pintz 1993 page 45 before display 8. The Rankin bound
for the singular series tail with the same Ramanujan coefficients. -/
theorem ramanujan_tail_norm_le (m : ℕ) (hm : 0 < m) (Z σ : ℝ) (hZ : 0 < Z)
    (hσ : 0 < σ) (hσ2 : σ ≤ 1 / 2) :
    ‖ramanujanTail m Z‖ ≤ Z ^ (-σ) * (Kc σ * Hs σ m) := by
  rw [ramanujan_tail_identity m hm Z hZ, ramanujan_coeff_sum m Z hZ.le,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa using tail_pointwise hσ hσ2 (n := m) (m := 0) hm (z := Z) hZ le_rfl

/-- Perelli Pintz 1993 page 45 display 8. The second moment of the
Ramanujan tail follows by counting squarefree divisors in the window. -/
theorem a5_tail_mean_square_proved : A5Stmt := by
  intro ε A hε hA
  let σ : ℝ := 1 / 12
  have hσ : 0 < σ := by norm_num [σ]
  have hσ2 : σ ≤ 1 / 2 := by norm_num [σ]
  refine ⟨4 * Kc σ ^ 3, 8, ?_⟩
  intro N Y hN hNY hYN
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  have hε5 : ε ≤ 5 / 12 := by
    by_contra! hh
    have hp := Real.rpow_lt_rpow_of_exponent_lt hN1 (show 1 < 7 / 12 + ε by linarith)
    rw [Real.rpow_one] at hp
    linarith
  have hY : N ^ (7 / 12 : ℝ) ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hN1.le (show 7 / 12 ≤ 7 / 12 + ε by linarith)).trans hNY
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hN1.le (by norm_num)).trans hY
  have hY0 : 0 ≤ Y := by linarith
  let H := Y ^ (1 / 3 + ε)
  have hH1 : 1 ≤ H := Real.one_le_rpow hY1 (by linarith)
  have hHN : H ≤ N := by
    have he : H ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
    rw [Real.rpow_one] at he
    exact he.trans hYN
  have hHp : N ^ (1 / 6 : ℝ) ≤ H := by
    calc
      _ ≤ N ^ (7 / 12 * (1 / 3) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1.le (by norm_num)
      _ = (N ^ (7 / 12 : ℝ)) ^ (1 / 3 : ℝ) := Real.rpow_mul hN0.le _ _
      _ ≤ Y ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hY (by norm_num)
      _ ≤ H := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  let n := ⌈2 * N⌉₊ + 1
  have hn : (n : ℝ) ≤ 3 * N := by
    dsimp [n]
    push_cast
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * N by positivity)]
  have hn' : N + H < n := by
    have hh : 2 * N ≤ (⌈2 * N⌉₊ : ℝ) := Nat.le_ceil _
    dsimp [n]
    push_cast
    linarith
  let W := kRange (N / 2) (H / 2)
  have hWin (k : ℕ) (hk : k ∈ W) : N < 2 * (k : ℝ) ∧ 2 * (k : ℝ) ≤ N + H := by
    have hh := (mem_filter.mp hk).2
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have hkn (k : ℕ) (hk : k ∈ W) : 2 * k < n := by
    exact_mod_cast ((hWin k hk).2.trans_lt hn')
  have hmoment := sum_Hs_sq_le hσ hσ2 (W := W.image (fun k => n - 2 * k))
    (n := n) (x := n - N - H - 1) (y := H + 1) (by linarith) (by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
      have hkm := hkn k hk
      have hk₀ : 0 < 2 * k := by
        have hk' := (hWin k hk).1
        by_contra! he
        have hk0 : k = 0 := by omega
        simp [hk0] at hk'
        linarith
      have hk₁ := (hWin k hk).1
      have hk₂ := (hWin k hk).2
      refine ⟨?_, ?_, by omega⟩ <;> rw [Nat.cast_sub hkm.le, Nat.cast_mul, Nat.cast_ofNat] <;> linarith)
  rw [sum_image (fun k hk j hj he => by have := hkn k hk; have := hkn j hj; omega)] at hmoment
  have hm : (∑ k ∈ W, Hs σ (2 * k) ^ 2) ≤ Kc σ * (H + 1 + (n : ℝ) ^ (2 * σ)) := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hmoment
    intro k hk
    rw [show n - (n - 2 * k) = 2 * k by have := hkn k hk; omega]
  have hnH : (n : ℝ) ^ (2 * σ) ≤ 2 * H := by
    change (n : ℝ) ^ (2 * (1 / 12 : ℝ)) ≤ _
    rw [show (2 * (1 / 12) : ℝ) = 1 / 6 by norm_num]
    calc
      _ ≤ (3 * N) ^ (1 / 6 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hn (by norm_num)
      _ = (3 : ℝ) ^ (1 / 6 : ℝ) * N ^ (1 / 6 : ℝ) :=
        Real.mul_rpow (by norm_num) hN0.le
      _ ≤ 2 * H := by
        have h32 : (3 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
          have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 3)
            (by norm_num : (3 : ℝ) ≤ 64) (by norm_num : (0 : ℝ) ≤ 1 / 6)
          norm_num at h
          exact h
        gcongr
  have hsum : ∑ k ∈ W, Hs σ (2 * k) ^ 2 ≤ Kc σ * (4 * H) := by
    exact hm.trans (mul_le_mul_of_nonneg_left (by linarith) (Kc_pos σ).le)
  let L := Real.log N
  let B := bigB ε A
  let Z := L ^ B
  have hL : 0 < L := Real.log_pos hN1
  have hL1 : 1 ≤ L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by linarith))
  have hZ : 0 < Z := Real.rpow_pos_of_pos hL _
  have hB : A ≤ 2 * σ * B := by
    dsimp [B, bigB, σ]
    have hb := mul_le_mul_of_nonneg_right hε5 (show 0 ≤ A by positivity)
    field_simp
    nlinarith
  have hpow : (Z ^ (-σ)) ^ 2 ≤ L ^ (-A) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ.le, ← Real.rpow_mul hL.le]
    apply Real.rpow_le_rpow_of_exponent_le hL1
    push_cast
    nlinarith
  change (∑ k ∈ W, ‖ramanujanTail (2 * k) Z‖ ^ 2) ≤ 4 * Kc σ ^ 3 * H * L ^ (-A)
  calc
    _ ≤ ∑ k ∈ W, (Z ^ (-σ) * (Kc σ * Hs σ (2 * k))) ^ 2 := by
      apply sum_le_sum
      intro k hk
      have hpos : 0 < 2 * k := by
        have hh := (hWin k hk).1
        exact_mod_cast (show 0 < (2 : ℝ) * k by linarith)
      exact pow_le_pow_left₀ (norm_nonneg _) (ramanujan_tail_norm_le _ hpos Z σ hZ hσ hσ2) 2
    _ = (Z ^ (-σ)) ^ 2 * Kc σ ^ 2 * ∑ k ∈ W, Hs σ (2 * k) ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      ring
    _ ≤ (L ^ (-A) * Kc σ ^ 2) * (Kc σ * (4 * H)) := by gcongr
    _ = _ := by ring

/-- A mean bound for the ratio of a modulus to its totient.
This is the divisor sum used on Perelli Pintz 1993 page 45. -/
private theorem sum_ratio_totient_le (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient ≤ 4 * Q := by
  open LeanLab.PNTPort.BV in
  calc
    _ = ∑ q ∈ Icc 1 Q, ∑ d ∈ Icc 1 Q, if d ∣ q then sqfTot d else 0 := by
      apply sum_congr rfl
      intro q hq
      have hq0 : q ≠ 0 := by have := (mem_Icc.mp hq).1; omega
      rw [← sum_filter, ← LeanLab.HeathBrown1985.divisors_eq_filter Q q hq]
      calc
        _ = (q : ℝ) * (1 / (q.totient : ℝ)) := by ring
        _ = _ := by rw [LeanLab.PNTPort.BV.inv_totient_eq hq0]; field_simp
    _ = ∑ d ∈ Icc 1 Q, (((Icc 1 Q).filter (fun q => d ∣ q)).card : ℝ) * sqfTot d := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ Icc 1 Q, (Q : ℝ) * (sqfTot d / d) := by
      apply sum_le_sum
      intro d hd
      have h : (((Icc 1 Q).filter (fun q => d ∣ q)).card : ℝ) ≤ (Q : ℝ) / d := by
        rw [show Icc 1 Q = Ioc 0 Q from rfl, Nat.Ioc_filter_dvd_card_eq_div]
        exact Nat.cast_div_le
      calc
        _ ≤ ((Q : ℝ) / d) * sqfTot d := mul_le_mul_of_nonneg_right h (sqfTot_nonneg d)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (sum_inv_mul_totient_le Q) (by positivity)

/-- Perelli Pintz 1993 page 45, the two unnumbered estimates preceding
display 8. The truncated main arc term differs from the singular series
by the Ramanujan tail and the error from the integral in A3. -/
theorem a4_sigma1_proved : A4Stmt := by
  intro ε A hε hA
  obtain ⟨K, N₀, hest⟩ := a3_T_integral ε A hε hA
  refine ⟨2 + 4 * |K|, max N₀ 3, ?_⟩
  intro N Y k hN hNY hYN hk
  have hN3 : 3 ≤ N := (le_max_right _ _).trans hN
  have hN0 : 0 < N := by linarith
  let L := Real.log N
  have hL : 0 < L := Real.log_pos (by linarith)
  have hY1 : 1 ≤ Y := (Real.one_le_rpow (by linarith : 1 ≤ N)
    (show 0 ≤ 7 / 12 + ε by linarith)).trans hNY
  have hY : 0 < Y := by linarith
  let B := bigB ε A
  let m := 2 * k
  have hm : 0 < m := by
    have hh := (mem_filter.mp hk).2.1
    have hk0 : (0 : ℝ) < k := by linarith
    have hkpos := Nat.cast_pos.mp hk0
    omega
  let W := majorQ N ε A
  let Z := L ^ B
  have hZ : 0 < Z := Real.rpow_pos_of_pos hL _
  let M := ppM m N Y
  have hM₀ : 0 ≤ M := Nat.cast_nonneg _
  have hM : M ≤ 2 * Y := by
    have hsubs : (Ioo 0 m).filter (ppCond m N Y) ⊆ kRange (N - Y) Y := by
      intro n hn
      obtain ⟨_, hlo, hhi, _⟩ := mem_filter.mp hn
      exact (Fourier398.window_mem _ _ _).mpr ⟨hlo, hhi.trans_eq (sub_add_cancel N Y).symm⟩
    have hcard : M ≤ ((kRange (N - Y) Y).card : ℝ) := by
      dsimp [M, ppM]
      exact_mod_cast card_le_card hsubs
    linarith [hcard.trans (card_kRange_le (X := N - Y) hY.le)]
  let a₀ (q : ℕ) := (μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2
  let f (q a : ℕ) := phase (-(m : ℝ) * a / q)
  let J (q : ℕ) :=
    ∫ η in xiArc N Y ε A q, firstT N Y η * secondT Y η * phase (-(m : ℝ) * η)
  let E := ∑ q ∈ W, ∑ a ∈ redRes q, f q a * (a₀ q * (J q - (M : ℂ)))
  let P := ∑ q ∈ W, a₀ q * ramanujanSum q (-(m : ℤ))
  have hphase (q : ℕ) : ∑ a ∈ redRes q, f q a = ramanujanSum q (-(m : ℤ)) := by
    apply sum_congr rfl
    intro a _
    dsimp [f]
    congr 1
    push_cast
    ring
  have hσ : sigma1 N Y ε A m = E + (M : ℂ) * P := by
    unfold sigma1 E P
    rw [mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    rw [← hphase, ← mul_assoc, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by dsimp only [f, a₀, J]; ring
  have htail : ramanujanTail m Z = (S m : ℂ) - P :=
    ramanujan_tail_identity m hm Z hZ
  have hE : ‖E‖ ≤ 4 * |K| * Y * L ^ (-B) := by
    unfold E
    refine (norm_sum_le _ _).trans ?_
    have hinner (q : ℕ) (hq : q ∈ W) :
        ‖∑ a ∈ redRes q, f q a * (a₀ q * (J q - (M : ℂ)))‖ ≤
          ((q : ℝ) / q.totient) * (|K| * Y / L ^ (2 * B)) := by
      have hq0 : 0 < q := (mem_Icc.mp hq).1
      have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
      have hμ : ‖(μ q : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
      have hstep : ‖J q - (M : ℂ)‖ ≤ |K| * q * Y / L ^ (2 * B) := by
        refine (hest N Y q m ((le_max_left _ _).trans hN) hNY hYN hq).trans ?_
        gcongr
        exact le_abs_self _
      calc
        _ ≤ ∑ a ∈ redRes q, ‖f q a * (a₀ q * (J q - (M : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ _a ∈ redRes q, (1 / (q.totient : ℝ) ^ 2) *
            (|K| * (q : ℝ) * Y / L ^ (2 * B)) := by
          apply sum_le_sum
          intro a _
          rw [norm_mul, norm_mul, show ‖f q a‖ = 1 from LeanLab.PNTPort.LargeSieve.norm_e _, one_mul]
          unfold a₀
          rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
          exact mul_le_mul (div_le_div_of_nonneg_right
            (by simpa using pow_le_pow_left₀ (norm_nonneg _) hμ 2) (by positivity))
            hstep (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, card_redRes]
          field_simp
    calc
      _ ≤ ∑ q ∈ W, ((q : ℝ) / q.totient) * (|K| * Y / L ^ (2 * B)) :=
        sum_le_sum hinner
      _ ≤ (4 * Z) * (|K| * Y / L ^ (2 * B)) := by
        rw [← sum_mul]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (sum_ratio_totient_le ⌊Z⌋₊).trans
          (mul_le_mul_of_nonneg_left (Nat.floor_le hZ.le) (by norm_num))
      _ = _ := by
        dsimp only [Z]
        rw [show (2 * B : ℝ) = B + B by ring, Real.rpow_add hL, Real.rpow_neg hL.le]
        field_simp
  have hdiff : sigma1 N Y ε A m - (S m * M : ℝ) =
      E - (M : ℂ) * ramanujanTail m Z := by
    rw [hσ, htail]
    push_cast
    ring
  change ‖sigma1 N Y ε A m - (S m * M : ℝ)‖ ≤ _
  rw [hdiff]
  calc
    _ ≤ ‖E‖ + ‖(M : ℂ) * ramanujanTail m Z‖ := norm_sub_le _ _
    _ ≤ 4 * |K| * Y * L ^ (-B) + 2 * Y * ‖ramanujanTail m Z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM₀]
      exact add_le_add hE (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
    _ ≤ (2 + 4 * |K|) * (Y * ‖ramanujanTail m Z‖ + Y * L ^ (-B)) := by
      nlinarith [show 0 ≤ |K| * (Y * ‖ramanujanTail m Z‖) by positivity,
        show 0 ≤ Y * L ^ (-B) by positivity]

end LeanLab.Halupczok2012.Split398aMajor
