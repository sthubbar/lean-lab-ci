/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_lower_half_half_integer_log_cut

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real
open scoped BigOperators

set_option maxHeartbeats 1200000 in
/-- P0088 page 12 Case 3. The three arithmetic cuts are three intervals
in sums of logarithms. Half-integer thresholds keep the endpoints away
from the integer products. A uniform denominator for the gap is four
times the square of the largest index plus one. -/
theorem case_three_log_parameters (N : ℕ) (hN : 2 ≤ N) (V D : ℝ)
    (hV : 2 < V) (hVD : V ≤ D) (hDN : D ≤ (N : ℝ) + 1) :
    let U : ℝ := 4 * ((N + 1 : ℕ) : ℝ) ^ (2 : ℕ)
    ∃ (lo hi : Fin 3 → ℝ) (u v : Fin 3 → ℕ → ℝ),
      (∀ k, lo k < hi k ∧ (hi k - lo k) / 2 ≤ U) ∧
      ∀ e f : ℕ, 2 ≤ e → e ≤ N → 2 ≤ f → f ≤ N →
        (∀ k, 1 / U ≤ |u k e + v k f - lo k| ∧ 1 / U ≤ |u k e + v k f - hi k|) ∧
        ((∀ k : Fin 3, lo k < u k e + v k f ∧ u k e + v k f < hi k) ↔
          f.primeFactors.sup id < e.minFac ∧
          (D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D) ∧
          V ≤ (e : ℝ) * (f.primeFactors.sup id : ℕ)) := by
  let K := (N + 1) ^ (2 : ℕ)
  let U : ℝ := 4 * ((N + 1 : ℕ) : ℝ) ^ (2 : ℕ)
  have hKU : (4 : ℝ) * (K : ℝ) = U := by dsimp [K, U]; push_cast; ring
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNR : 0 < (N : ℝ) := by linarith
  have hKR : (K : ℝ) = ((N : ℝ) + 1) ^ 2 := by dsimp [K]; push_cast; ring
  have hU0 : 0 < U := by dsimp [U]; positivity
  have hU2 : 2 ≤ U := by rw [← hKU, hKR]; nlinarith
  let endpoint (r : ℝ) := Real.log ((⌈r⌉₊ : ℝ) - 1 / 2)
  have endPos (r : ℝ) (hr : 2 ≤ r) : 0 < (⌈r⌉₊ : ℝ) - 1 / 2 := by
    linarith [Nat.le_ceil r]
  have endNonneg (r : ℝ) (hr : 2 ≤ r) : 0 ≤ endpoint r :=
    Real.log_nonneg (by linarith [Nat.le_ceil r])
  have endUpper (r : ℝ) (hr : 2 ≤ r) : endpoint r ≤ r + 1 := by
    have h := Real.log_le_sub_one_of_pos (endPos r hr)
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ r)]
  have endLt (r s : ℝ) (hr : 2 ≤ r) (hs : r + 1 ≤ s) : endpoint r < endpoint s := by
    apply Real.log_lt_log (endPos r hr)
    have h := Nat.ceil_lt_add_one (by linarith : 0 ≤ r)
    have h' := Nat.le_ceil s
    linarith
  have hD : 2 ≤ D := hV.le.trans hVD
  have hKbig : V + 1 ≤ (K : ℝ) + 1 := by
    rw [hKR]
    nlinarith [hVD.trans hDN]
  let lo : Fin 3 → ℝ := ![-Real.log (2 * (N : ℝ)), endpoint D, endpoint V]
  let hi : Fin 3 → ℝ := ![0, endpoint (2 * D), endpoint ((K : ℝ) + 1)]
  let u : Fin 3 → ℕ → ℝ := ![
    fun e => -endpoint (e.minFac : ℝ), fun e => Real.log (e : ℝ), fun e => Real.log (e : ℝ)]
  let v : Fin 3 → ℕ → ℝ := ![
    fun f => Real.log (f.primeFactors.sup id : ℕ), fun f => Real.log (f : ℝ),
      fun f => Real.log (f.primeFactors.sup id : ℕ)]
  refine ⟨lo, hi, u, v, ?_, ?_⟩
  · intro k
    fin_cases k
    · change -Real.log (2 * (N : ℝ)) < 0 ∧ (0 - -Real.log (2 * (N : ℝ))) / 2 ≤ U
      have hh := Real.log_pos (show 1 < 2 * (N : ℝ) by linarith)
      refine ⟨by linarith, ?_⟩
      rw [← hKU, hKR]
      nlinarith [Real.log_le_sub_one_of_pos (show 0 < 2 * (N : ℝ) by positivity)]
    · change endpoint D < endpoint (2 * D) ∧ (endpoint (2 * D) - endpoint D) / 2 ≤ U
      refine ⟨endLt D (2 * D) hD (by linarith), ?_⟩
      have h := endUpper (2 * D) (by linarith)
      have hn := endNonneg D hD
      rw [← hKU, hKR]
      nlinarith
    · change endpoint V < endpoint ((K : ℝ) + 1) ∧
        (endpoint ((K : ℝ) + 1) - endpoint V) / 2 ≤ U
      refine ⟨endLt V ((K : ℝ) + 1) hV.le hKbig, ?_⟩
      have h : 2 ≤ (K : ℝ) + 1 := by rw [hKR]; nlinarith
      have h' := endUpper ((K : ℝ) + 1) h
      rw [← hKU]
      linarith [endNonneg V hV.le]
  · intro e f he heN hf hfN
    let p := e.minFac
    let q := f.primeFactors.sup id
    have hp2 : 2 ≤ p := (Nat.minFac_prime (by omega : e ≠ 1)).two_le
    have hpN : p ≤ N := (Nat.minFac_le (by omega : 0 < e)).trans heN
    have hq2 : 2 ≤ q := by
      have hmem := Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega : f ≠ 1),
        Nat.minFac_dvd f, by omega⟩
      exact ((Nat.minFac_prime (by omega : f ≠ 1)).two_le).trans (Finset.le_sup (f := id) hmem)
    have hqN : q ≤ N := by
      refine (Finset.sup_le_iff.mpr fun r hr => ?_)
      simpa only [id_eq] using (Nat.le_of_dvd (by omega : 0 < f) (Nat.dvd_of_mem_primeFactors hr)).trans hfN
    have eqLog (k l : ℕ) (hk : 0 < k) (hl : 0 < l) :
        Real.log ((k * l : ℕ) : ℝ) = Real.log (k : ℝ) + Real.log (l : ℝ) := by
      push_cast
      exact Real.log_mul (by exact_mod_cast hk.ne') (by exact_mod_cast hl.ne')
    have hef : e * f ≤ N ^ 2 := by simpa only [sq] using Nat.mul_le_mul heN hfN
    have heq : e * q ≤ N ^ 2 := by simpa only [sq] using Nat.mul_le_mul heN hqN
    have hNK : N ^ 2 < K := by dsimp [K]; nlinarith
    have hqK : q < 2 * K := by
      have hn : N ≤ N ^ 2 := by nlinarith
      omega
    have ho := half_integer_log_cut (p : ℝ) (by exact_mod_cast (show 1 ≤ p by omega)) q K (by omega) hqK
    have hef1 : 1 ≤ e * f := Nat.mul_pos (by omega) (by omega)
    have heq1 : 1 ≤ e * q := Nat.mul_pos (by omega) (by omega)
    have hlD := half_integer_log_cut D (by linarith) (e * f) K hef1 (by omega)
    have hhD := half_integer_log_cut (2 * D) (by linarith) (e * f) K hef1 (by omega)
    have hlV := half_integer_log_cut V (by linarith) (e * q) K heq1 (by omega)
    have hhV := half_integer_log_cut ((K : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) K])
      (e * q) K heq1 (by omega)
    have hlogorder : endpoint (p : ℝ) = Real.log ((p : ℝ) - 1 / 2) := by
      simp [endpoint]
    have hOrderGap : 1 / U ≤ |Real.log (q : ℝ) - endpoint (p : ℝ)| := by
      rw [← hKU]
      exact ho.2.2
    have hLeftOrder : 1 / U ≤ Real.log (q : ℝ) - endpoint (p : ℝ) + Real.log (2 * (N : ℝ)) := by
      have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
      have hpR : (p : ℝ) ≤ N := by exact_mod_cast hpN
      have hpR₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hlogp : endpoint (p : ℝ) ≤ Real.log (N : ℝ) := by
        rw [hlogorder]
        exact Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hNR.ne']
      have hdiv : 1 / U ≤ (1 / 2 : ℝ) := by gcongr
      linarith [Real.log_two_gt_d9]
    have hOrder : lo 0 < u 0 e + v 0 f ∧ u 0 e + v 0 f < hi 0 ↔ q < p := by
      change -Real.log (2 * (N : ℝ)) < -endpoint (p : ℝ) + Real.log (q : ℝ) ∧
        -endpoint (p : ℝ) + Real.log (q : ℝ) < 0 ↔ _
      have hl : -Real.log (2 * (N : ℝ)) < -endpoint (p : ℝ) + Real.log (q : ℝ) := by
        linarith [show 0 < 1 / U by positivity]
      rw [and_iff_right hl]
      have hp := ho.1
      exact (by
        have he' : -endpoint (p : ℝ) + Real.log (q : ℝ) < 0 ↔
            Real.log (q : ℝ) < endpoint (p : ℝ) := by constructor <;> intro h <;> linarith
        rw [he', hp]
        exact Nat.cast_lt)
    have hDcut : lo 1 < u 1 e + v 1 f ∧ u 1 e + v 1 f < hi 1 ↔
        D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D := by
      change (endpoint D < Real.log (e : ℝ) + Real.log (f : ℝ) ∧
        Real.log (e : ℝ) + Real.log (f : ℝ) < endpoint (2 * D)) ↔ _
      rw [← eqLog e f (by omega) (by omega), hlD.2.1, hhD.1]
    have hVcut : lo 2 < u 2 e + v 2 f ∧ u 2 e + v 2 f < hi 2 ↔ V ≤ (e : ℝ) * (q : ℝ) := by
      change (endpoint V < Real.log (e : ℝ) + Real.log (q : ℝ) ∧
        Real.log (e : ℝ) + Real.log (q : ℝ) < endpoint ((K : ℝ) + 1)) ↔ _
      rw [← eqLog e q (by omega) (by omega), hlV.2.1, hhV.1]
      have h : ((e * q : ℕ) : ℝ) < (K : ℝ) + 1 := by
        exact_mod_cast (show e * q < K + 1 by omega)
      simp only [Nat.cast_mul] at h ⊢
      exact and_iff_left h
    refine ⟨?_, ?_⟩
    · intro k
      fin_cases k
      · change 1 / U ≤ |-endpoint (p : ℝ) + Real.log (q : ℝ) - -Real.log (2 * (N : ℝ))| ∧
          1 / U ≤ |-endpoint (p : ℝ) + Real.log (q : ℝ) - 0|
        constructor
        · refine hLeftOrder.trans_eq ?_
          rw [abs_of_nonneg (by linarith [show 0 < 1 / U by positivity])]
          ring
        · simpa only [sub_zero, neg_add_eq_sub] using hOrderGap
      · change 1 / U ≤ |Real.log (e : ℝ) + Real.log (f : ℝ) - endpoint D| ∧
          1 / U ≤ |Real.log (e : ℝ) + Real.log (f : ℝ) - endpoint (2 * D)|
        rw [← hKU, ← eqLog e f (by omega) (by omega)]
        exact ⟨hlD.2.2, hhD.2.2⟩
      · change 1 / U ≤ |Real.log (e : ℝ) + Real.log (q : ℝ) - endpoint V| ∧
          1 / U ≤ |Real.log (e : ℝ) + Real.log (q : ℝ) - endpoint ((K : ℝ) + 1)|
        rw [← hKU, ← eqLog e q (by omega) (by omega)]
        exact ⟨hlV.2.2, hhV.2.2⟩
    · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
      simpa only [Fin.isValue, Fin.forall_fin_zero, and_true, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two] using and_congr hOrder (and_congr hDcut hVcut)

end LeanLab.KumchevLiu2007.BlockSplit628
