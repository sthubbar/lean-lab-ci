import LeanLab.task8572.DecompF6289R234
import LeanLab.Ported.Prove2Me.LL_Decomp368b_primorial_c3

set_option maxRecDepth 3000000
set_option maxHeartbeats 1000000

private lemma e_bool_iff_prime_k7q2 (m : ℕ) (hm : m ≤ 10000) :
    (2 ≤ m && (List.range' 2 99).all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))) = true ↔ Nat.Prime m := by
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    obtain ⟨h2, hall⟩ := h
    have h2' : 2 ≤ m := of_decide_eq_true h2
    rw [List.all_eq_true] at hall
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2', ?_⟩
    intro d hd2 hdsqrt hdvd
    have hsqrt : Nat.sqrt m ≤ 100 := by
      have := Nat.sqrt_le_sqrt hm
      norm_num at this ⊢
      exact this
    have hdle : d ≤ 100 := le_trans hdsqrt hsqrt
    have hdlt : d < m := by
      have hdd : d * d ≤ m := Nat.le_sqrt.mp hdsqrt
      by_contra hge
      have hdm : m ≤ d := by omega
      nlinarith
    have hmem : d ∈ List.range' 2 99 := List.mem_range'.mpr ⟨d - 2, by omega, by omega⟩
    have hcond := hall d hmem
    rw [Bool.or_eq_true] at hcond
    rcases hcond with hle | hmod
    · have : m ≤ d := of_decide_eq_true hle
      omega
    · have hne : m % d ≠ 0 := of_decide_eq_true hmod
      exact hne (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    rw [Bool.and_eq_true]
    have h2 : 2 ≤ m := hp.two_le
    refine ⟨by simpa using h2, ?_⟩
    rw [List.all_eq_true]
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hd
    rw [Bool.or_eq_true]
    by_cases hmd : m ≤ 2 + i
    · exact Or.inl (by simp [hmd])
    · have hdm : 2 + i < m := by omega
      have hndvd : ¬ (2 + i) ∣ m := by
        intro hdv
        exact (Nat.prime_def_lt'.mp hp).2 (2+i) (by omega) hdm hdv
      have hmod : m % (2 + i) ≠ 0 := by
        intro hz
        exact hndvd (Nat.dvd_of_mod_eq_zero hz)
      exact Or.inr (by simp [hmod])

private lemma countP_e_eq_primeCounting_k7q2 (m : ℕ) (hm : m ≤ 10000) :
    (List.range (m + 1)).countP (fun a => 2 ≤ a && (List.range' 2 99).all (fun d => decide (a ≤ d) || decide (a % d ≠ 0))) = Nat.primeCounting m := by
  have hpc : Nat.primeCounting m = (List.range (m + 1)).countP (fun a => decide (Nat.Prime a)) := rfl
  rw [hpc]
  refine List.countP_congr ?_
  intro a ha
  have hale : a < m + 1 := List.mem_range.mp ha
  have ha10000 : a ≤ 10000 := by omega
  have hiff := e_bool_iff_prime_k7q2 a ha10000
  simpa using hiff

private lemma fold_count_ok_k7q2 (e : ℕ → Bool) (cond : ℕ → ℕ → Bool) :
    ∀ N : ℕ,
      let r := (List.range' 0 N).foldl (fun (acc : ℕ × Bool) (m : ℕ) =>
        (acc.1 + (if e m then 1 else 0),
         acc.2 && (if decide (5393 ≤ m) then cond m (acc.1 + (if e m then 1 else 0)) else true)))
        (0, true)
      r.1 = (List.range N).countP e ∧
        (r.2 = true → ∀ m < N, 5393 ≤ m → cond m ((List.range (m + 1)).countP e) = true) := by
  intro N
  induction N with
  | zero =>
      simp [List.range']
  | succ N ih =>
      have hconcat : List.range' 0 (N + 1) = List.range' 0 N ++ [N] := by
        simpa using (List.range'_concat (s := 0) (n := N) (step := 1))
      set step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun (acc : ℕ × Bool) (m : ℕ) =>
        (acc.1 + (if e m then 1 else 0),
         acc.2 && (if decide (5393 ≤ m) then cond m (acc.1 + (if e m then 1 else 0)) else true))
      set rN := (List.range' 0 N).foldl step (0, true) with hrN
      obtain ⟨hcountN, hokN⟩ := ih
      rw [hconcat, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, step]
      constructor
      · rw [hcountN]
        have hr : List.range (N + 1) = List.range N ++ [N] := List.range_succ
        rw [hr, List.countP_append]
        simp
      · intro hfinal m hm hge
        rw [Bool.and_eq_true] at hfinal
        obtain ⟨hokr, hcondN⟩ := hfinal
        by_cases hmlt : m < N
        · exact hokN hokr m hmlt hge
        · have hmN : m = N := by omega
          subst hmN
          have htrig : decide (5393 ≤ m) = true := by simp [hge]
          simp only [htrig, ite_true] at hcondN
          have hcnt : rN.1 + (if e m then 1 else 0) = (List.range (m + 1)).countP e := by
            rw [hcountN]
            have hr : List.range (m + 1) = List.range m ++ [m] := List.range_succ
            rw [hr, List.countP_append]
            simp
          rw [← hcnt]
          exact hcondN


private lemma trunc_atanh_le_k7q2 (r : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∑ j ∈ Finset.range r, (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * z ^ (2 * j + 1))
      ≤ Real.log (1 + z) - Real.log (1 - z) := by
  have hzabs : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one hzabs
  refine sum_le_hasSum (Finset.range r) ?_ hs
  intro j hj
  have h1 : (0 : ℝ) ≤ 1 / (2 * (j : ℝ) + 1) := by positivity
  have h2 : (0 : ℝ) ≤ z ^ (2 * j + 1) := pow_nonneg hz0 _
  positivity

private lemma log_series_half_k7q2 :
    Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 := by
  have h1 : (1 + (1 / 3 : ℝ)) = 4 / 3 := by norm_num
  have h2 : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
  rw [h1, h2]
  have hpos1 : (0 : ℝ) < 4 / 3 := by norm_num
  have hpos2 : (0 : ℝ) < 2 / 3 := by norm_num
  rw [← Real.log_div hpos1.ne' hpos2.ne']
  norm_num

private lemma A5_le_log_k7q2 (m : ℕ) (hm1 : 5393 ≤ m) (hm2 : m ≤ 10000) :
    (2 * ∑ j ∈ Finset.range 5,
      (12 / (3 : ℝ) ^ (2 * j + 1) +
        (((m : ℝ) - 4096) / ((m : ℝ) + 4096)) ^ (2 * j + 1)) / (2 * (j : ℝ) + 1))
      ≤ Real.log (m : ℝ) := by
  set x : ℝ := (m : ℝ) with hxdef
  have hx5 : (5393 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hm1
  have hx1e : x ≤ (10000 : ℝ) := by rw [hxdef]; exact_mod_cast hm2
  have hxpos : 0 < x := by linarith
  have hx4096 : (4096 : ℝ) < x := by linarith
  set t : ℝ := (x - 4096) / (x + 4096) with htdef
  have hdenpos : 0 < x + 4096 := by linarith
  have ht0 : 0 ≤ t := by rw [htdef]; apply div_nonneg <;> linarith
  have ht1 : t < 1 := by
    rw [htdef, div_lt_one hdenpos]
    linarith
  -- split the sum
  have hAeq : (2 * ∑ j ∈ Finset.range 5,
      (12 / (3 : ℝ) ^ (2 * j + 1) + t ^ (2 * j + 1)) / (2 * (j : ℝ) + 1))
      = 12 * (∑ j ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * (1/3 : ℝ) ^ (2 * j + 1))
        + (∑ j ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * t ^ (2 * j + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hbase : (1 / 3 : ℝ) ^ (2 * j + 1) = 1 / (3 : ℝ) ^ (2 * j + 1) := by
      rw [one_div, inv_pow, one_div]
    rw [hbase]
    field_simp
  have ht_le := trunc_atanh_le_k7q2 5 ht0 ht1
  have hthird : (1 / 3 : ℝ) < 1 := by norm_num
  have hthird0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hthird_le := trunc_atanh_le_k7q2 5 hthird0 hthird
  rw [hAeq]
  have h1 : 12 * (∑ j ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * (1/3 : ℝ) ^ (2 * j + 1))
      ≤ 12 * (Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ))) := by
    exact mul_le_mul_of_nonneg_left hthird_le (by norm_num)
  have h2 := ht_le
  have hlogt : Real.log (1 + t) - Real.log (1 - t) = Real.log x - 12 * Real.log 2 := by
    have h1tpos : 0 < 1 + t := by linarith
    have h1mtpos : 0 < 1 - t := by linarith
    have hratio : (1 + t) / (1 - t) = x / 4096 := by
      rw [htdef]
      field_simp
      ring
    have h4096 : (4096 : ℝ) = 2 ^ 12 := by norm_num
    rw [← Real.log_div h1tpos.ne' h1mtpos.ne', hratio, Real.log_div hxpos.ne' (by norm_num), h4096, Real.log_pow]
    norm_num
  have hlog2 := log_series_half_k7q2
  linarith


private lemma A5_eq_ratio_k7q2 (m : ℕ) (hm : 4096 ≤ m) :
    (2 * ∑ j ∈ Finset.range 5,
      (12 / (3 : ℝ) ^ (2 * (j : ℕ) + 1) +
        (((m : ℝ) - 4096) / ((m : ℝ) + 4096)) ^ (2 * (j : ℕ) + 1)) / (2 * (j : ℝ) + 1))
      = (((6200145 * (24 * (m + 4096) ^ 1 + 6 * (m - 4096) ^ 1) * (m + 4096) ^ 8 + 229635 * (24 * (m + 4096) ^ 3 + 54 * (m - 4096) ^ 3) * (m + 4096) ^ 6 + 15309 * (24 * (m + 4096) ^ 5 + 486 * (m - 4096) ^ 5) * (m + 4096) ^ 4 + 1215 * (24 * (m + 4096) ^ 7 + 4374 * (m - 4096) ^ 7) * (m + 4096) ^ 2 + 105 * (24 * (m + 4096) ^ 9 + 39366 * (m - 4096) ^ 9) * (m + 4096) ^ 0) : ℕ) : ℝ) / (((945 * 19683 * (m + 4096) ^ 9) : ℕ) : ℝ) := by
  have hmsub : ((m - 4096 : ℕ) : ℝ) = (m : ℝ) - 4096 := by
    rw [Nat.cast_sub hm]; norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  push_cast [hmsub]
  field_simp
  ring

private theorem foldall_cert_k7q2 :
    (let e : ℕ → Bool := fun m : ℕ => 2 ≤ m && (List.range' 2 99).all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let good : ℕ → ℕ → Bool := fun m c =>
       let N := 6200145 * (24 * (m + 4096) ^ 1 + 6 * (m - 4096) ^ 1) * (m + 4096) ^ 8 + 229635 * (24 * (m + 4096) ^ 3 + 54 * (m - 4096) ^ 3) * (m + 4096) ^ 6 + 15309 * (24 * (m + 4096) ^ 5 + 486 * (m - 4096) ^ 5) * (m + 4096) ^ 4 + 1215 * (24 * (m + 4096) ^ 7 + 4374 * (m - 4096) ^ 7) * (m + 4096) ^ 2 + 105 * (24 * (m + 4096) ^ 9 + 39366 * (m - 4096) ^ 9) * (m + 4096) ^ 0
       let Q := 945 * 19683 * (m + 4096) ^ 9
       Nat.ble ((m + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if decide (5393 ≤ m) then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 0 10001).foldl step (0, true)).2) = true := by
  decide +kernel


namespace LeanLab.BS2022GRH

namespace DecompF6289Task8572

open Real
open LeanLab.BS2022GRH.PaperInputs148
open MeasureTheory intervalIntegral Filter Topology

noncomputable section

/-! ### Range leaves for the explicit lower bound on `Nat.primeCounting` -/

/-- LEAF: the base range step, namely the lower bound on `Nat.primeCounting` for all
integers from 5393 through 10000. -/
theorem pi_lower_low :
    ∀ n : ℕ, 5393 ≤ n → n ≤ 10000 →
      (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  intro n hn hn10000
  let e : ℕ → Bool := fun m => 2 ≤ m && (List.range' 2 99).all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
  let Nfun : ℕ → ℕ := fun m => 6200145 * (24 * (m + 4096) ^ 1 + 6 * (m - 4096) ^ 1) * (m + 4096) ^ 8 + 229635 * (24 * (m + 4096) ^ 3 + 54 * (m - 4096) ^ 3) * (m + 4096) ^ 6 + 15309 * (24 * (m + 4096) ^ 5 + 486 * (m - 4096) ^ 5) * (m + 4096) ^ 4 + 1215 * (24 * (m + 4096) ^ 7 + 4374 * (m - 4096) ^ 7) * (m + 4096) ^ 2 + 105 * (24 * (m + 4096) ^ 9 + 39366 * (m - 4096) ^ 9) * (m + 4096) ^ 0
  let Qfun : ℕ → ℕ := fun m => 945 * 19683 * (m + 4096) ^ 9
  let good : ℕ → ℕ → Bool := fun m c => Nat.ble ((m + c) * Qfun m) (c * Nfun m)
  have hcert : (((List.range' 0 10001).foldl (fun (acc : ℕ × Bool) (m : ℕ) =>
        (acc.1 + (if e m then 1 else 0),
         acc.2 && (if decide (5393 ≤ m) then good m (acc.1 + (if e m then 1 else 0)) else true)))
        (0, true)).2) = true := foldall_cert_k7q2
  have hok := (fold_count_ok_k7q2 e good 10001).2 hcert n (by omega) hn
  set c : ℕ := (List.range (n + 1)).countP e with hcdef
  have hgood : good n c = true := hok
  dsimp [good] at hgood
  have hleNQ : (n + c) * Qfun n ≤ c * Nfun n := Nat.le_of_ble_eq_true hgood
  have hcπ : c = Nat.primeCounting n := by
    rw [hcdef]
    dsimp [e]
    exact countP_e_eq_primeCounting_k7q2 n hn10000
  have hQpos : 0 < Qfun n := by
    dsimp [Qfun]
    positivity
  have hcpos : 0 < c := by
    by_contra hnot
    have hc0 : c = 0 := by omega
    rw [hc0] at hleNQ
    have hpos : 0 < (n + 0) * Qfun n := Nat.mul_pos (by omega) hQpos
    omega
  have hcr : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
  have hQr : (0 : ℝ) < (Qfun n : ℝ) := by exact_mod_cast hQpos
  have hNQr : ((n : ℝ) + (c : ℝ)) * (Qfun n : ℝ) ≤ (c : ℝ) * (Nfun n : ℝ) := by
    exact_mod_cast hleNQ
  have hratio2 : ((n : ℝ) + (c : ℝ)) / (c : ℝ) ≤ (Nfun n : ℝ) / (Qfun n : ℝ) := by
    rw [div_le_div_iff₀ hcr hQr]
    have hcomm : (Nfun n : ℝ) * (c : ℝ) = (c : ℝ) * (Nfun n : ℝ) := mul_comm _ _
    rw [hcomm]
    exact hNQr
  have hratio : (n : ℝ) / (c : ℝ) ≤ (Nfun n : ℝ) / (Qfun n : ℝ) - 1 := by
    have hdecomp : ((n : ℝ) + (c : ℝ)) / (c : ℝ) = (n : ℝ) / (c : ℝ) + 1 := by
      field_simp
    linarith
  have hAeq : (2 * ∑ j ∈ Finset.range 5,
      (12 / (3 : ℝ) ^ (2 * (j : ℕ) + 1) +
        (((n : ℝ) - 4096) / ((n : ℝ) + 4096)) ^ (2 * (j : ℕ) + 1)) / (2 * (j : ℝ) + 1))
      = (Nfun n : ℝ) / (Qfun n : ℝ) := by
    dsimp [Nfun, Qfun]
    exact A5_eq_ratio_k7q2 n (by omega)
  have hA5le : (2 * ∑ j ∈ Finset.range 5,
      (12 / (3 : ℝ) ^ (2 * (j : ℕ) + 1) +
        (((n : ℝ) - 4096) / ((n : ℝ) + 4096)) ^ (2 * (j : ℕ) + 1)) / (2 * (j : ℝ) + 1))
      ≤ Real.log (n : ℝ) := A5_le_log_k7q2 n hn hn10000
  have hratiole : (Nfun n : ℝ) / (Qfun n : ℝ) ≤ Real.log (n : ℝ) := by
    rw [← hAeq]
    exact hA5le
  have hnposr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hquotpos : (0 : ℝ) < (n : ℝ) / (c : ℝ) := div_pos hnposr hcr
  have hdenpos : 0 < Real.log (n : ℝ) - 1 := by linarith
  have hkey : (n : ℝ) / (c : ℝ) ≤ Real.log (n : ℝ) - 1 := by linarith
  have hcπr : (c : ℝ) = (Nat.primeCounting n : ℝ) := by exact_mod_cast hcπ
  rw [← hcπr, div_le_iff₀ hdenpos]
  have hfinal : (n : ℝ) ≤ (Real.log (n : ℝ) - 1) * (c : ℝ) := (div_le_iff₀ hcr).mp hkey
  rw [mul_comm (Real.log (n : ℝ) - 1) (c : ℝ)] at hfinal
  exact hfinal

private lemma lsumLo_mono_r8m3 (q a b : Nat) :
    ∀ k l, k ≤ l → DusartCert.lsumLo q a b k ≤ DusartCert.lsumLo q a b l := by
  intro k l hkl
  have hstep : ∀ m, DusartCert.lsumLo q a b m ≤ DusartCert.lsumLo q a b (m + 1) := by
    intro m
    rw [show DusartCert.lsumLo q a b (m + 1) =
        DusartCert.lsumLo q a b m + DusartCert.ltermLo q a b m from rfl]
    omega
  exact monotone_nat_of_le_succ hstep hkl
private lemma LLo2_lit_r8m3 : ((12786308645202655427 : Nat) : ℝ) ≤
    (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * Real.log 2 := by
  have h := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.LLo_le (n := 2) (by norm_num)
  have heq : LeanLab.Ported.Prove2Me.Task664.ThetaSieve.LLo 2 = 12786308645202655427 := by decide +kernel
  simpa [heq] using h
private lemma cheap_log_le_r8m3 (a : Nat) (ha : 1 ≤ a) :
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
    lsumLo_mono_r8m3 _ _ _ 8 16 (by norm_num)
  have hmonoR : (DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8 : ℝ) ≤
      (DusartCert.logRedLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q a p : ℝ) := by
    unfold DusartCert.logRedLo DusartCert.nterms
    exact_mod_cast hmono
  have h2 := LLo2_lit_r8m3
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
private lemma oblock_ge_lg_r8m3 (a w lg : Nat) (ha : 1 ≤ a)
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
private lemma th_two_r8m3 : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 2 = Real.log 2 := by
  have e1 := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_succ 1
  have e0 := LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th_succ 0
  have hz : LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th 0 = 0 := by unfold LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th; simp
  rw [e0, hz] at e1
  rw [show (2 : ℕ) = 1 + 1 from rfl, e1]
  simp [Nat.prime_two]
  norm_num
private lemma th_even_succ_r8m3 {m : ℕ} (hm : m % 2 = 1) (h3 : 3 ≤ m) :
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
private lemma f_mono_theta_r8m3 {x y : ℝ} (hx : 3 ≤ x) (hxy : x ≤ y) :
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
private lemma sqrt_le_two_of_le_four_r8m3 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 4) :
    Real.sqrt x ≤ 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.sqrt_le_sqrt
  norm_num
  linarith
private lemma f_neg_le_four_r8m3 {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 4) :
    x - 2.05282 * Real.sqrt x < 0 := by
  have hsq := Real.sq_sqrt hx0.le
  have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  have hs2 := sqrt_le_two_of_le_four_r8m3 hx0 hx
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  nlinarith
private lemma chk_sound_r8m3 (lo b2 : ℕ) (hb2 : 1 ≤ b2)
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
private theorem walk_sound_r8m3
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
          have hchkineq := chk_sound_r8m3 lo (a + 2 * W - 2) (by omega) hchkval' 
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
            simpa using cheap_log_le_r8m3 a (by omega)
          have hob := oblock_ge_lg_r8m3 a W (cheapLog a) (by omega) hclog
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
                    have hh := th_even_succ_r8m3 hm h3m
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
              have hfm := f_mono_theta_r8m3 hx3 ht_le_b2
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
        exact chk_sound_r8m3 lo b2 (by omega) hc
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
private theorem walk_block_step_r8m3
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
  have hwalk := walk_sound_r8m3 cheapLog hcheapLog Wfun hWfun chkfun hchkfun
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
private theorem hInit_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 12786308645202655427 3 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3 65536) := by
  intro Inv
  refine ⟨by norm_num, by norm_num, by norm_num, Or.inl (by rw [Nat.shiftRight_zero]), by norm_num, ?_, ?_⟩
  · have hle := LLo2_lit_r8m3; have hth2 := th_two_r8m3; rw [show 3 + 2 * 0 - 1 = 2 by norm_num, hth2]; exact hle
  · intro t ht4 htb; norm_num at htb; linarith
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block1_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 43451931380372916234845 2405 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2405 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 12786308645202655427 3 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 3 65536) 43451931380372916234845 2405 hInit_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block2_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 150414446909178721450998 8275 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8275 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 43451931380372916234845 2405 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 2405 65536) 150414446909178721450998 8275 block1_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block3_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 339844696366656963487332 18531 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 18531 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 150414446909178721450998 8275 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 8275 65536) 339844696366656963487332 18531 block2_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block4_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 827561701438154512954586 45101 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 45101 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 339844696366656963487332 18531 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 18531 65536) 827561701438154512954586 45101 block3_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block5_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 1584088829383138531877623 86251 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 86251 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 827561701438154512954586 45101 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 45101 65536) 1584088829383138531877623 86251 block4_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block6_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 2762892562507681847521965 150191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 150191 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 1584088829383138531877623 86251 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 86251 65536) 2762892562507681847521965 150191 block5_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block7_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 4352442523564314813514423 236569 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 236569 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 2762892562507681847521965 150191 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 150191 65536) 4352442523564314813514423 236569 block6_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block8_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 6312699873862859837902156 342739 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 342739 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 4352442523564314813514423 236569 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 236569 65536) 6312699873862859837902156 342739 block7_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block9_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 8628914332941909419605220 468731 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 468731 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 6312699873862859837902156 342739 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 342739 65536) 8628914332941909419605220 468731 block8_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block10_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 11323663677162331665596678 614573 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 614573 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 8628914332941909419605220 468731 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 468731 65536) 11323663677162331665596678 614573 block9_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block11_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 14373232863974510512063450 780287 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 780287 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 11323663677162331665596678 614573 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 614573 65536) 14373232863974510512063450 780287 block10_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block12_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 17796965846402439980825113 965885 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 965885 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 14373232863974510512063450 780287 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 780287 65536) 17796965846402439980825113 965885 block11_r8m3 (by decide +kernel)
set_option maxRecDepth 2000000 in
set_option maxHeartbeats 0 in
private theorem block13_r8m3 : let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t; Inv 21964020866660004579170902 1191323 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1191323 65536) := by
  intro Inv
  let cheapLog : Nat → Nat := fun a => let k := Nat.log2 a; let p := 2 ^ k; k * 12786308645202655427 + DusartCert.lsumLo LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q (a - p) (a + p) 8
  let Wfun : Nat → Nat := fun a => if a ≤ 20000 then max 1 (Nat.sqrt a / 20) else if a ≤ 100000 then max 1 (Nat.sqrt a / 12) else if a ≤ 1000000 then max 1 (Nat.sqrt a / 10) else max 1 (Nat.sqrt a / 9)
  let chkfun : Nat → Nat → Bool := fun lo b2 => if decide (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 ≤ lo) then true else decide (((LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q * b2 - lo) ^ 2 * 10 ^ 10 : Nat) < 205282 ^ 2 * b2 * LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q ^ 2)
  let stepFn : Option (Nat × Nat × Nat × Nat) → Option (Nat × Nat × Nat × Nat) := fun st => match st with | none => none | some (lo, L, off, x) => let a := L + 2 * off; if decide (100000008 < a) then some (lo, a, 0, 0) else let W := Wfun a; let (L1, off1, x1) := if decide (off + W ≤ 65536) then (L, off, x) else (a, 0, LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors a 65536); let c := LeanLab.Ported.Prove2Me.Task664.ThetaSieve.popcountW W (x1 % 2 ^ W); let b2 := a + 2 * W - 2; if chkfun lo b2 then some (lo + c * cheapLog a, L1, off1 + W, x1 >>> W) else none
  exact walk_block_step_r8m3 cheapLog (by rfl) Wfun (by rfl) chkfun (by rfl) stepFn (by rfl) 1000 17796965846402439980825113 965885 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 965885 65536) 21964020866660004579170902 1191323 block12_r8m3 (by decide +kernel)
private theorem theta_sqrt_lower_1e6_r8m3 (x : ℝ) (hx4 : (4 : ℝ) ≤ x) (hx1e6 : x ≤ (10 ^ 6 : ℝ)) :
    x - 2.05282 * Real.sqrt x < Chebyshev.theta x := by
  let Inv : Nat → Nat → Nat → Nat → Prop := fun lo L off x => 3 ≤ L ∧ L % 2 = 1 ∧ off ≤ 65536 ∧ (x = LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors L 65536 >>> off ∨ (off = 0 ∧ x = 0 ∧ 100000008 < L)) ∧ L + 2 * off ≤ 100002510 ∧ (lo : ℝ) ≤ (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.Q : ℝ) * LeanLab.Ported.Prove2Me.Task664.PrimC3Cert.th (L + 2 * off - 1) ∧ ∀ t : ℝ, 4 ≤ t → t ≤ ((L + 2 * off - 2 : Nat) : ℝ) → t - 2.05282 * Real.sqrt t < Chebyshev.theta t
  have hlast : Inv 21964020866660004579170902 1191323 0 (LeanLab.Ported.Prove2Me.Task664.ThetaSieve.survivors 1191323 65536) := block13_r8m3
  obtain ⟨hL3, hLodd, hoffle, hx_or, hab, hloθ, hcov⟩ := hlast
  apply hcov x hx4
  norm_num
  linarith
private lemma trunc_atanh_le_r8m3 (r : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∑ j ∈ Finset.range r, (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * z ^ (2 * j + 1))
      ≤ Real.log (1 + z) - Real.log (1 - z) := by
  have hzabs : |z| < 1 := by rwa [abs_of_nonneg hz0]
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one hzabs
  refine sum_le_hasSum (Finset.range r) ?_ hs
  intro j hj
  have h1 : (0 : ℝ) ≤ 1 / (2 * (j : ℝ) + 1) := by positivity
  have h2 : (0 : ℝ) ≤ z ^ (2 * j + 1) := pow_nonneg hz0 _
  positivity
private lemma log_series_half_r8m3 :
    Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 := by
  have h1 : (1 + (1 / 3 : ℝ)) = 4 / 3 := by norm_num
  have h2 : (1 - (1 / 3 : ℝ)) = 2 / 3 := by norm_num
  rw [h1, h2]
  have hpos1 : (0 : ℝ) < 4 / 3 := by norm_num
  have hpos2 : (0 : ℝ) < 2 / 3 := by norm_num
  rw [← Real.log_div hpos1.ne' hpos2.ne']
  norm_num
private lemma Adyn_eq_ratio_r8m3 (b k A : ℕ) (hApos : 0 < A) (hAle : A ≤ b) :
    (2 * ∑ j ∈ Finset.range 5,
      ((k : ℝ) / (3 : ℝ) ^ (2 * (j : ℕ) + 1) +
        (((b : ℝ) - (A : ℝ)) / ((b : ℝ) + (A : ℝ))) ^ (2 * (j : ℕ) + 1)) / (2 * (j : ℝ) + 1))
      = (((6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0) : ℕ) : ℝ) / (((945 * 19683 * (b + A) ^ 9) : ℕ) : ℝ) := by
  have hsub : ((b - A : ℕ) : ℝ) = (b : ℝ) - (A : ℝ) := by
    rw [Nat.cast_sub hAle]
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hApos
  have hbR : (0 : ℝ) ≤ (b : ℝ) := by positivity
  have hsumpos : (0 : ℝ) < (b : ℝ) + (A : ℝ) := by linarith
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  push_cast [hsub]
  field_simp [ne_of_gt hsumpos]
  ring
private lemma Adyn_le_log_r8m3 (b k A : ℕ) (hAdef : A = 2 ^ k) (hAle : A ≤ b) :
    (2 * ∑ j ∈ Finset.range 5,
      ((k : ℝ) / (3 : ℝ) ^ (2 * (j : ℕ) + 1) +
        (((b : ℝ) - (A : ℝ)) / ((b : ℝ) + (A : ℝ))) ^ (2 * (j : ℕ) + 1)) / (2 * (j : ℝ) + 1))
      ≤ Real.log (b : ℝ) := by
  have hAposNat : 0 < A := by rw [hAdef]; positivity
  have hbposNat : 0 < b := lt_of_lt_of_le hAposNat hAle
  set x : ℝ := (b : ℝ) with hxdef
  set a : ℝ := (A : ℝ) with hadef
  have hx0 : 0 < x := by rw [hxdef]; exact_mod_cast hbposNat
  have ha0 : 0 < a := by rw [hadef]; exact_mod_cast hAposNat
  have hax : a ≤ x := by rw [hxdef, hadef]; exact_mod_cast hAle
  set t : ℝ := (x - a) / (x + a) with htdef
  have hdenpos : 0 < x + a := by linarith
  have ht0 : 0 ≤ t := by rw [htdef]; apply div_nonneg <;> linarith
  have ht1 : t < 1 := by rw [htdef, div_lt_one hdenpos]; linarith
  have hAeq : (2 * ∑ j ∈ Finset.range 5,
      ((k : ℝ) / (3 : ℝ) ^ (2 * j + 1) + t ^ (2 * j + 1)) / (2 * (j : ℝ) + 1))
      = (k : ℝ) * (∑ j ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * (1/3 : ℝ) ^ (2 * j + 1))
        + (∑ j ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * t ^ (2 * j + 1)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hbase : (1 / 3 : ℝ) ^ (2 * j + 1) = 1 / (3 : ℝ) ^ (2 * j + 1) := by
      rw [one_div, inv_pow, one_div]
    rw [hbase]
    field_simp
  have ht_le := trunc_atanh_le_r8m3 5 ht0 ht1
  have hthird0 : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hthird : (1 / 3 : ℝ) < 1 := by norm_num
  have hthird_le := trunc_atanh_le_r8m3 5 hthird0 hthird
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
  have h1 : (k : ℝ) * (∑ j ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * (1/3 : ℝ) ^ (2 * j + 1))
      ≤ (k : ℝ) * (Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ))) :=
    mul_le_mul_of_nonneg_left hthird_le hk0
  have hlog2 : Real.log (1 + (1 / 3 : ℝ)) - Real.log (1 - (1 / 3 : ℝ)) = Real.log 2 := log_series_half_r8m3
  have hlogt : Real.log (1 + t) - Real.log (1 - t) = Real.log x - (k : ℝ) * Real.log 2 := by
    have h1tpos : 0 < 1 + t := by linarith
    have h1mtpos : 0 < 1 - t := by linarith
    have hratio : (1 + t) / (1 - t) = x / a := by
      rw [htdef]
      field_simp [hdenpos.ne', hx0.ne', ha0.ne']
      ring
    have hlogA : Real.log a = (k : ℝ) * Real.log 2 := by
      rw [hadef]
      have hcast : ((A : ℕ) : ℝ) = (2 : ℝ) ^ k := by
        rw [hAdef]
        push_cast
        ring
      rw [hcast, Real.log_pow]
    rw [← Real.log_div h1tpos.ne' h1mtpos.ne', hratio, Real.log_div hx0.ne' ha0.ne', hlogA]
  rw [hxdef] at hlogt
  rw [hAeq]
  rw [hxdef]
  have h1' : (k : ℝ) * (∑ j ∈ Finset.range 5, (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * (1/3 : ℝ) ^ (2 * j + 1))
      ≤ (k : ℝ) * Real.log 2 := h1.trans (le_of_eq (by rw [hlog2]))
  linarith [h1', ht_le, hlogt]
private theorem divs_cert_r8m3 : (List.range' 2 599).filter (fun d => decide (Nat.Prime d)) = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599] := by
  decide +kernel
private lemma mem_divs_of_le_r8m3 (p : ℕ) (hp : Nat.Prime p) (hp599 : p ≤ 599) :
    p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599] : List ℕ) := by
  rw [← divs_cert_r8m3, List.mem_filter]
  constructor
  · rw [List.mem_range'_1]
    exact ⟨hp.two_le, by omega⟩
  · simp [hp]
private lemma prime_of_mem_divs_r8m3 {d : ℕ} (hd : d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599] : List ℕ)) : Nat.Prime d := by
  rw [← divs_cert_r8m3] at hd
  exact of_decide_eq_true (List.mem_filter.mp hd).2
private lemma e_bool_iff_prime_mid_r8m3 (m : ℕ) (hm : m ≤ 340000) :
    (2 ≤ m && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599] : List ℕ).all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))) = true
      ↔ Nat.Prime m := by
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    obtain ⟨h2, hall⟩ := h
    have h2' : 2 ≤ m := of_decide_eq_true h2
    rw [List.all_eq_true] at hall
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2', ?_⟩
    intro d hd2 hdsqrt hdvd
    have hsqrt : Nat.sqrt m ≤ 599 := by
      have hlt : m < 600 * 600 := by omega
      have hlt' : Nat.sqrt m < 600 := Nat.sqrt_lt.mpr hlt
      omega
    have hdle : d ≤ 599 := le_trans hdsqrt hsqrt
    have hdlt : d < m := by
      have hdd : d * d ≤ m := Nat.le_sqrt.mp hdsqrt
      by_contra hge
      have hdm : m ≤ d := by omega
      nlinarith
    have hp : Nat.Prime (Nat.minFac d) := Nat.minFac_prime (by omega : d ≠ 1)
    have hpdvd : Nat.minFac d ∣ d := Nat.minFac_dvd d
    have hp_d : Nat.minFac d ≤ d := Nat.le_of_dvd (by omega) hpdvd
    have hp_le : Nat.minFac d ≤ 599 := by omega
    have hmem : Nat.minFac d ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599] : List ℕ) := mem_divs_of_le_r8m3 (Nat.minFac d) hp hp_le
    have hcond := hall (Nat.minFac d) hmem
    rw [Bool.or_eq_true] at hcond
    rcases hcond with hle | hmod
    · have hle' : m ≤ Nat.minFac d := of_decide_eq_true hle
      omega
    · have hne : m % Nat.minFac d ≠ 0 := of_decide_eq_true hmod
      exact hne (Nat.mod_eq_zero_of_dvd (dvd_trans hpdvd hdvd))
  · intro hp
    rw [Bool.and_eq_true]
    refine ⟨by simpa using hp.two_le, ?_⟩
    rw [List.all_eq_true]
    intro d hd
    have hdp : Nat.Prime d := prime_of_mem_divs_r8m3 hd
    rw [Bool.or_eq_true]
    by_cases hmd : m ≤ d
    · exact Or.inl (by simp [hmd])
    · have hdm : d < m := by omega
      have hndvd : ¬ d ∣ m := by
        intro hdv
        exact (Nat.prime_def_lt'.mp hp).2 d hdp.two_le hdm hdv
      have hmod : m % d ≠ 0 := by
        intro hz
        exact hndvd (Nat.dvd_of_mod_eq_zero hz)
      exact Or.inr (by simp [hmod])
private lemma countP_e_eq_primeCounting_mid_r8m3 (m : ℕ) (hm : m ≤ 340000) :
    (List.range (m + 1)).countP (fun a => 2 ≤ a && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599] : List ℕ).all (fun d => decide (a ≤ d) || decide (a % d ≠ 0))) = Nat.primeCounting m := by
  have hpc : Nat.primeCounting m = (List.range (m + 1)).countP (fun a => decide (Nat.Prime a)) := rfl
  rw [hpc]
  refine List.countP_congr ?_
  intro a ha
  have hale : a < m + 1 := List.mem_range.mp ha
  have ha340 : a ≤ 340000 := by omega
  simpa using e_bool_iff_prime_mid_r8m3 a ha340
private lemma chunk_fold_info_r8m3 (e : ℕ → Bool) (cond : ℕ → ℕ → Bool) (trig : ℕ → Bool) :
    ∀ (W a c c' : ℕ),
      (List.range' a W).foldl (fun (acc : ℕ × Bool) (m : ℕ) =>
        (acc.1 + (if e m then 1 else 0),
         acc.2 && (if trig m then cond m (acc.1 + (if e m then 1 else 0)) else true)))
        (c, true) = (c', true) →
      c' = c + (List.range' a W).countP e ∧
      ∀ m ∈ List.range' a W, trig m = true →
        cond m (c + (List.range' a (m - a + 1)).countP e) = true := by
  intro W
  induction W with
  | zero =>
      intro a c c' h
      simp only [List.range'_zero, List.foldl_nil, Prod.mk.injEq] at h
      obtain ⟨hc, _⟩ := h
      subst hc
      constructor
      · simp
      · intro m hm; simp at hm
  | succ W ih =>
      intro a c c' h
      have hconcat : List.range' a (W + 1) = List.range' a W ++ [a + W] := by
        simpa using (List.range'_concat (s := a) (n := W) (step := 1))
      rw [hconcat, List.foldl_append] at h
      simp only [List.foldl_cons, List.foldl_nil] at h
      set r := (List.range' a W).foldl (fun (acc : ℕ × Bool) (m : ℕ) =>
        (acc.1 + (if e m then 1 else 0),
         acc.2 && (if trig m then cond m (acc.1 + (if e m then 1 else 0)) else true)))
        (c, true) with hr
      have hstep : (r.1 + (if e (a + W) then 1 else 0),
          r.2 && (if trig (a + W) then cond (a + W) (r.1 + (if e (a + W) then 1 else 0)) else true))
          = (c', true) := h
      simp only [Prod.mk.injEq] at hstep
      obtain ⟨hc', hok'⟩ := hstep
      rw [Bool.and_eq_true] at hok'
      obtain ⟨hokr, hcondW⟩ := hok'
      obtain ⟨hcount, hconds⟩ := ih a c r.1 (by
        rw [hr]
        exact Prod.ext rfl hokr)
      constructor
      · rw [← hc', hcount, hconcat, List.countP_append]
        simp
        omega
      · intro m hm htrig
        rw [hconcat, List.mem_append] at hm
        rcases hm with hm | hm
        · exact hconds m hm htrig
        · simp only [List.mem_singleton] at hm
          subst hm
          have hwf : (if trig (a + W) then cond (a + W) (r.1 + (if e (a + W) then 1 else 0)) else true) = true := by
            simpa [htrig] using hcondW
          rw [if_pos (by simpa using htrig)] at hwf
          have hcountW : List.countP e (List.range' a (a + W - a + 1))
              = List.countP e (List.range' a W) + (if e (a + W) then 1 else 0) := by
            have hsub : a + W - a + 1 = W + 1 := by omega
            rw [hsub, hconcat, List.countP_append]
            simp
          rw [hcountW]
          have hrw : c + (List.countP e (List.range' a W) + (if e (a + W) then 1 else 0))
              = r.1 + (if e (a + W) then 1 else 0) := by
            rw [hcount]; omega
          rw [hrw]
          exact hwf
private lemma hasDerivAt_inv_log_pow_r8m3 (m : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    HasDerivAt (fun s : ℝ => 1 / (log s) ^ m) (-(m : ℝ) / (t * (log t) ^ (m + 1))) t := by
  have ht0 : (0 : ℝ) < t := by linarith
  rcases m with _ | m
  · have h0 : (fun s : ℝ => 1 / (log s) ^ 0) = fun _ => (1:ℝ) := by funext s; simp
    rw [h0]
    have hz : (-((0:ℕ) : ℝ) / (t * (log t) ^ (0 + 1))) = 0 := by norm_num
    rw [hz]
    exact hasDerivAt_const (x := t) (c := (1:ℝ))
  · have h1 : HasDerivAt (fun s : ℝ => log s) (1 / t) t := by
      simpa [one_div] using Real.hasDerivAt_log ht0.ne'
    have h2 : HasDerivAt (fun s : ℝ => (log s) ^ (m + 1))
        (((m + 1 : ℕ) : ℝ) * (log t) ^ m * (1 / t)) t := by
      have hh := h1.pow (m + 1)
      convert hh using 1
      simp
    have h3 : HasDerivAt (fun s : ℝ => ((log s) ^ (m + 1))⁻¹)
        (-(((m + 1 : ℕ) : ℝ) * (log t) ^ m * (1 / t)) / ((log t) ^ (m + 1)) ^ 2) t :=
      h2.inv (by have := log_pos (by linarith : (1:ℝ) < t); positivity)
    have hfun : (fun s : ℝ => 1 / (log s) ^ (m + 1)) = fun s => ((log s) ^ (m + 1))⁻¹ := by
      funext s; rw [one_div]
    rw [hfun]
    convert h3 using 1
    have hlt : (0:ℝ) < log t := log_pos (by linarith)
    have ht0' : t ≠ 0 := ht0.ne'
    have hl : log t ≠ 0 := hlt.ne'
    field_simp
    ring
private lemma inv_log_ibp_r8m3 (m : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, 1 / (log t) ^ m)
      = (b / (log b) ^ m - a / (log a) ^ m)
        + (m : ℝ) * ∫ t in a..b, 1 / (log t) ^ (m + 1) := by
  have ha0 : (0:ℝ) < a := by linarith
  have hder : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => 1 / (log s) ^ m) (-(m : ℝ) / (t * (log t) ^ (m + 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_inv_log_pow_r8m3 m (le_trans ha ht.1)
  have hder_id : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s : ℝ => s) 1 t :=
    fun t _ => hasDerivAt_id t
  have hcont : IntervalIntegrable (fun t : ℝ => -(m : ℝ) / (t * (log t) ^ (m + 1)))
      MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · refine continuousOn_id.mul ?_
      refine ContinuousOn.pow ?_ (m + 1)
      refine Real.continuousOn_log.mono ?_
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      have : (1:ℝ) < t := by linarith [ht.1]
      linarith
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht1 : (1:ℝ) < t := by linarith [ht.1]
      have h0 : (0:ℝ) < log t := log_pos ht1
      have : 0 < t * (log t) ^ (m + 1) := by positivity
      exact this.ne'
  have hcont1 : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) MeasureTheory.volume a b :=
    intervalIntegrable_const
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun s : ℝ => 1 / (log s) ^ m) (v := fun s : ℝ => s)
    (u' := fun t : ℝ => -(m : ℝ) / (t * (log t) ^ (m + 1))) (v' := fun _ => (1:ℝ))
    hder hder_id hcont hcont1
  simp only [mul_one] at hIBP
  have hkey : (∫ x in a..b, (-(m : ℝ) / (x * (log x) ^ (m + 1))) * x)
      = -(m : ℝ) * ∫ x in a..b, 1 / (log x) ^ (m + 1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx1 : (1:ℝ) < x := by linarith [hx.1]
    have hx0 : x ≠ 0 := by positivity
    have hlx : log x ≠ 0 := (log_pos hx1).ne'
    field_simp
  rw [hkey] at hIBP
  have e1 : (1 / (log b) ^ m) * b = b / (log b) ^ m := by ring
  have e2 : (1 / (log a) ^ m) * a = a / (log a) ^ m := by ring
  rw [e1, e2] at hIBP
  linarith [hIBP]
private lemma ii_inv_log_pow_r8m3 (m : ℕ) (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / (log t) ^ m) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · refine ContinuousOn.pow ?_ m
    refine Real.continuousOn_log.mono ?_
    intro t ht
    rw [Set.mem_uIcc] at ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    rcases ht with h | h <;> linarith [h.1, h.2]
  · intro t ht
    rw [Set.mem_uIcc] at ht
    have h0 : (0:ℝ) < log t := by
      rcases ht with h | h <;> exact log_pos (by linarith [h.1])
    exact pow_ne_zero m h0.ne'
private lemma inv_log_pow_nonneg_r8m3 (m : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ t in a..b, 1 / (log t) ^ m := by
  refine intervalIntegral.integral_nonneg hab (fun t ht => ?_)
  have ht2 : 2 ≤ t := le_trans ha ht.1
  have ht1 : (1:ℝ) < t := by linarith
  have hl : 0 < log t := log_pos ht1
  positivity
private lemma integral_inv_log_sq_lower_r8m3 (x : ℝ) (hx : 4 ≤ x) :
    (x / (log x) ^ 2 + 2 * (x / (log x) ^ 3) + 6 * (x / (log x) ^ 4) + 24 * (x / (log x) ^ 5))
      - (4 / (log 4) ^ 2 + 2 * (4 / (log 4) ^ 3) + 6 * (4 / (log 4) ^ 4) + 24 * (4 / (log 4) ^ 5))
      ≤ ∫ t in (4 : ℝ)..x, 1 / (log t) ^ 2 := by
  have h1 := inv_log_ibp_r8m3 2 (a := (4:ℝ)) (b := x) (by norm_num) hx
  have h2 := inv_log_ibp_r8m3 3 (a := (4:ℝ)) (b := x) (by norm_num) hx
  have h3 := inv_log_ibp_r8m3 4 (a := (4:ℝ)) (b := x) (by norm_num) hx
  have h4 := inv_log_ibp_r8m3 5 (a := (4:ℝ)) (b := x) (by norm_num) hx
  have h6 : 0 ≤ ∫ t in (4 : ℝ)..x, 1 / (log t) ^ 6 := inv_log_pow_nonneg_r8m3 6 (by norm_num) hx
  linarith
private lemma ii_inv_sqrt_log_sq_r8m3 {a b : ℝ} (ha : 4 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => 1 / (Real.sqrt t * (log t) ^ 2)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div continuousOn_const
  · refine ContinuousOn.mul ?_ (ContinuousOn.pow ?_ 2)
    · refine ContinuousOn.sqrt ?_
      exact continuousOn_id
    · refine Real.continuousOn_log.mono ?_
      intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht1 : (1:ℝ) < t := by linarith [le_trans ha ht.1]
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
  · intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : (0:ℝ) < t := by linarith [le_trans ha ht.1]
    have ht1 : (1:ℝ) < t := by linarith [le_trans ha ht.1]
    have hsq : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hl : 0 < log t := log_pos ht1
    positivity
private lemma integral_inv_sqrt_log_sq_le_interval_r8m3
    (a b sa L : ℝ) (ha : 4 ≤ a) (hab : a ≤ b) (hsa : 0 < sa) (hsa2 : sa ^ 2 ≤ a)
    (hL : 0 < L) (hLlog : L ≤ log a) :
    (∫ t in a..b, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ (b - a) / (sa * L ^ 2) := by
  have hfs : IntervalIntegrable (fun t : ℝ => 1 / (Real.sqrt t * (log t) ^ 2)) volume a b :=
    ii_inv_sqrt_log_sq_r8m3 ha hab
  have hconst : IntervalIntegrable (fun _ : ℝ => 1 / (sa * L ^ 2)) volume a b :=
    intervalIntegrable_const
  have hmono := intervalIntegral.integral_mono_on hab hfs hconst (fun t ht => by
    have ht4 : 4 ≤ t := le_trans ha ht.1
    have ht0 : 0 < t := by linarith
    have ht1 : (1:ℝ) < t := by linarith
    have hsqrt_ge : sa ≤ Real.sqrt t := by
      have hsa0 : 0 ≤ sa := hsa.le
      have hsq : sa ^ 2 ≤ t := le_trans hsa2 ht.1
      exact Real.le_sqrt_of_sq_le hsq
    have hlog_ge : L ≤ log t := le_trans hLlog (Real.log_le_log (by linarith) ht.1)
    have hLpos : 0 < log t := log_pos ht1
    have hden1 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hden2 : sa * L ^ 2 ≤ Real.sqrt t * (log t) ^ 2 := by
      apply mul_le_mul hsqrt_ge ?_ (by positivity) hden1.le
      exact pow_le_pow_left₀ hL.le hlog_ge 2
    have hdenpos : 0 < sa * L ^ 2 := by positivity
    exact one_div_le_one_div_of_le hdenpos hden2)
  have hintconst : (∫ _t in a..b, (1 : ℝ) / (sa * L ^ 2)) = (b - a) / (sa * L ^ 2) := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [ne_of_gt hsa, ne_of_gt hL]
  rw [hintconst] at hmono
  exact hmono
private lemma poly_deriv_nonpos_r8m3 (L : ℝ) (hL12 : (12 : ℝ) ≤ L) (hL14 : L ≤ 14) :
    L ^ 6 - (L - 1) ^ 2 * ((22247359 / 22350000 : ℝ) * L ^ 4 + 2 * L ^ 3 + 6 * L ^ 2 + 24 * L + 120) ≤ 0 := by
  set u : ℝ := L - 12 with hu
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hu2 : u ≤ 2 := by rw [hu]; linarith
  have hul : L = u + 12 := by rw [hu]; ring
  rw [hul]
  have h0 : 0 ≤ u := hu0
  have h2 : u ^ 2 ≤ 4 := by nlinarith
  have h3 : u ^ 3 ≤ 8 := by nlinarith [sq_nonneg u, hu0, hu2]
  have h4 : u ^ 4 ≤ 16 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2 - 4), hu0, hu2]
  have h5 : u ^ 5 ≤ 32 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2 - 4), sq_nonneg (u ^ 3 - 8), hu0, hu2]
  have h6 : u ^ 6 ≤ 64 := by nlinarith [sq_nonneg u, sq_nonneg (u ^ 2 - 4), sq_nonneg (u ^ 3 - 8), hu0, hu2]
  have hp2 : 0 ≤ u ^ 2 := pow_nonneg h0 2
  have hp3 : 0 ≤ u ^ 3 := pow_nonneg h0 3
  nlinarith [h2, h3, h4, h5, h6, hp2, hp3, h0]
private lemma B_hasDerivAt_r8m3 (L : ℝ) (hL : 1 < L) :
    HasDerivAt (fun s : ℝ =>
        (22247359 / 22350000 : ℝ) * s⁻¹ + (s⁻¹) ^ 2 + 2 * (s⁻¹) ^ 3 + 6 * (s⁻¹) ^ 4
          + 24 * (s⁻¹) ^ 5 - (s - 1)⁻¹)
      ((-(22247359 / 22350000 : ℝ)) / L ^ 2 - 2 / L ^ 3 - 6 / L ^ 4 - 24 / L ^ 5 - 120 / L ^ 6
        + 1 / (L - 1) ^ 2) L := by
  have hL0 : L ≠ 0 := by linarith
  have hLm : L - 1 ≠ 0 := by linarith
  have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-(1 / L ^ 2)) L := by
    have h := (hasDerivAt_id L).inv hL0
    convert h using 1
    · ext s; simp
    · simp
      field_simp
  have hinv2 : HasDerivAt (fun s : ℝ => (s⁻¹) ^ 2) (2 * (L⁻¹) ^ 1 * (-(1 / L ^ 2))) L :=
    hinv.pow 2
  have hinv3 : HasDerivAt (fun s : ℝ => (s⁻¹) ^ 3) (3 * (L⁻¹) ^ 2 * (-(1 / L ^ 2))) L :=
    hinv.pow 3
  have hinv4 : HasDerivAt (fun s : ℝ => (s⁻¹) ^ 4) (4 * (L⁻¹) ^ 3 * (-(1 / L ^ 2))) L :=
    hinv.pow 4
  have hinv5 : HasDerivAt (fun s : ℝ => (s⁻¹) ^ 5) (5 * (L⁻¹) ^ 4 * (-(1 / L ^ 2))) L :=
    hinv.pow 5
  have hshift : HasDerivAt (fun s : ℝ => (s - 1)⁻¹) (-(1 / (L - 1) ^ 2)) L := by
    have h := ((hasDerivAt_id L).sub_const 1).inv hLm
    convert h using 1
    · ext s; simp
    · simp
      field_simp
  have hsum := ((((hinv.const_mul (22247359 / 22350000 : ℝ)).add hinv2).add (hinv3.const_mul 2)).add
    (hinv4.const_mul 6)).add (hinv5.const_mul 24)
  have hfinal := hsum.sub hshift
  convert hfinal using 1
  field_simp
  ring
private lemma B_antitone_r8m3 {L R : ℝ} (hL : (12 : ℝ) ≤ L) (hLR : L ≤ R) (hR : R ≤ 14) :
    ((22247359 / 22350000 : ℝ) / R + 1 / R ^ 2 + 2 / R ^ 3 + 6 / R ^ 4 + 24 / R ^ 5 - 1 / (R - 1))
      ≤ ((22247359 / 22350000 : ℝ) / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4 + 24 / L ^ 5 - 1 / (L - 1)) := by
  let B : ℝ → ℝ := fun s =>
    (22247359 / 22350000 : ℝ) * s⁻¹ + (s⁻¹) ^ 2 + 2 * (s⁻¹) ^ 3 + 6 * (s⁻¹) ^ 4
      + 24 * (s⁻¹) ^ 5 - (s - 1)⁻¹
  have hBeq : ∀ s : ℝ, s ≠ 0 → s ≠ 1 →
      B s = (22247359 / 22350000 : ℝ) / s + 1 / s ^ 2 + 2 / s ^ 3 + 6 / s ^ 4 + 24 / s ^ 5 - 1 / (s - 1) := by
    intro s hs0 hs1
    dsimp [B]
    field_simp
  have hmono : AntitoneOn B (Set.Icc (12 : ℝ) 14) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 12 14) ?_ ?_ ?_
    · exact DifferentiableOn.continuousOn (fun t ht =>
        (B_hasDerivAt_r8m3 t (by linarith [ht.1])).differentiableAt.differentiableWithinAt)
    · intro t ht
      rw [interior_Icc] at ht
      exact (B_hasDerivAt_r8m3 t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htd := B_hasDerivAt_r8m3 t (by linarith [ht.1])
      rw [htd.deriv]
      set D : ℝ := (-(22247359 / 22350000 : ℝ)) / t ^ 2 - 2 / t ^ 3 - 6 / t ^ 4 - 24 / t ^ 5
        - 120 / t ^ 6 + 1 / (t - 1) ^ 2
      have hden : 0 < t ^ 6 * (t - 1) ^ 2 := by
        have ht0 : 0 < t := by linarith [ht.1]
        have htm : 0 < t - 1 := by linarith [ht.1]
        positivity
      have hEq : D * (t ^ 6 * (t - 1) ^ 2) =
          t ^ 6 - (t - 1) ^ 2 * ((22247359 / 22350000 : ℝ) * t ^ 4 + 2 * t ^ 3 + 6 * t ^ 2 + 24 * t + 120) := by
        dsimp [D]
        have ht0' : t ≠ 0 := by linarith [ht.1]
        have htm' : t - 1 ≠ 0 := by linarith [ht.1]
        field_simp [ht0', htm']
        ring
      have hP := poly_deriv_nonpos_r8m3 t ht.1.le ht.2.le
      have hmul : D * (t ^ 6 * (t - 1) ^ 2) ≤ 0 := by rw [hEq]; exact hP
      by_contra hpos
      have hDpos : 0 < D := lt_of_not_ge hpos
      have : 0 < D * (t ^ 6 * (t - 1) ^ 2) := mul_pos hDpos hden
      linarith
  have hLRmem : L ∈ Set.Icc (12 : ℝ) 14 := ⟨hL, le_trans hLR hR⟩
  have hRmem : R ∈ Set.Icc (12 : ℝ) 14 := ⟨le_trans hL hLR, hR⟩
  have hbr := hmono hLRmem hRmem hLR
  have hL0 : L ≠ 0 := by linarith
  have hL1 : L ≠ 1 := by linarith
  have hR0 : R ≠ 0 := by linarith
  have hR1 : R ≠ 1 := by linarith
  rw [hBeq L hL0 hL1, hBeq R hR0 hR1] at hbr
  exact hbr
private lemma exp_two_le_10000_r8m3 : Real.exp (2 : ℝ) ≤ 10000 := by
  rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.exp_add]
  have h1 := Real.exp_one_lt_d9
  have hp := Real.exp_pos 1
  nlinarith
private lemma f_deriv_r8m3 (x : ℝ) (hx : (10000 : ℝ) ≤ x) :
    HasDerivAt (fun t : ℝ => t / (Real.log t - 1)) ((Real.log x - 2) / (Real.log x - 1) ^ 2) x := by
  have hx0 : 0 < x := by linarith
  have hlog2 : (2 : ℝ) ≤ Real.log x := by
    exact (Real.le_log_iff_exp_le hx0).mpr (le_trans exp_two_le_10000_r8m3 hx)
  have hden : Real.log x - 1 ≠ 0 := by linarith
  have hlogderiv : HasDerivAt (fun t : ℝ => Real.log t - 1) (1 / x) x := by
    simpa [one_div] using (Real.hasDerivAt_log hx0.ne').sub_const 1
  have hq := (hasDerivAt_id x).div hlogderiv hden
  convert hq using 1
  · ext s; simp [Pi.div_apply]
  · simp only [id_eq]
    field_simp
    ring
private lemma f_mono_r8m3 {a b : ℝ} (ha : (10000 : ℝ) ≤ a) (hab : a ≤ b) :
    a / (Real.log a - 1) ≤ b / (Real.log b - 1) := by
  have hmono : MonotoneOn (fun t : ℝ => t / (Real.log t - 1)) (Set.Ici (10000 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 10000) ?_ ?_ ?_
    · exact DifferentiableOn.continuousOn (fun t ht =>
        (f_deriv_r8m3 t ht).differentiableAt.differentiableWithinAt)
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      exact (f_deriv_r8m3 t ht.le).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(f_deriv_r8m3 t ht.le).deriv]
      have ht0 : 0 < t := by linarith
      have hlog2 : (2 : ℝ) ≤ Real.log t :=
        (Real.le_log_iff_exp_le ht0).mpr (le_trans exp_two_le_10000_r8m3 ht.le)
      have hden : 0 < (Real.log t - 1) ^ 2 := by nlinarith
      exact div_nonneg (by linarith) hden.le
  exact hmono ha (le_trans ha hab) hab
private lemma log_two_ge_r8m3 : (693147 / 1000000 : ℝ) ≤ log 2 := by
  linarith [Real.log_two_gt_d9]
private lemma log_three_ge_r8m3 : (1098612 / 1000000 : ℝ) ≤ log 3 := by
  linarith [Real.log_three_gt_d9]
private lemma log_five_ge_r8m3 : (1609437 / 1000000 : ℝ) ≤ log 5 := by
  linarith [Real.log_five_gt_d9]
private lemma log_ten_ge_r8m3 : (2302584 / 1000000 : ℝ) ≤ log 10 := by
  have h2 := log_two_ge_r8m3
  have h5 := log_five_ge_r8m3
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith
private lemma log_four_ge_r8m3 : (1386294 / 1000000 : ℝ) ≤ log 4 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  have h2 := log_two_ge_r8m3
  norm_num
  linarith
private lemma log_17_ge_r8m3 : (2772588 / 1000000 : ℝ) ≤ log 17 := by
  have hle : log (16 : ℝ) ≤ log 17 := Real.log_le_log (by norm_num) (by norm_num)
  have heq : log (16 : ℝ) = 4 * log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h2 := log_two_ge_r8m3
  linarith
private lemma log_30_ge_r8m3 : (3401196 / 1000000 : ℝ) ≤ log 30 := by
  have h2 := log_two_ge_r8m3
  have h3 := log_three_ge_r8m3
  have h5 := log_five_ge_r8m3
  rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_mul (by norm_num) (by norm_num)]
  linarith
private lemma log_100_ge_r8m3 : (4605168 / 1000000 : ℝ) ≤ log 100 := by
  have h10 := log_ten_ge_r8m3
  rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.log_pow]
  norm_num
  linarith
private lemma log_1000_ge_r8m3 : (6907752 / 1000000 : ℝ) ≤ log 1000 := by
  have h10 := log_ten_ge_r8m3
  rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, Real.log_pow]
  norm_num
  linarith
private lemma log_10000_ge_r8m3 : (9210336 / 1000000 : ℝ) ≤ log 10000 := by
  have h10 := log_ten_ge_r8m3
  rw [show (10000 : ℝ) = 10 ^ 4 by norm_num, Real.log_pow]
  norm_num
  linarith
private lemma log_20000_ge_r8m3 : (9903483 / 1000000 : ℝ) ≤ log 20000 := by
  have h2 := log_two_ge_r8m3
  have h10 := log_ten_ge_r8m3
  rw [show (20000 : ℝ) = 2 * 10 ^ 4 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  norm_num
  linarith
private lemma log_50000_ge_r8m3 : (10819773 / 1000000 : ℝ) ≤ log 50000 := by
  have h5 := log_five_ge_r8m3
  have h10 := log_ten_ge_r8m3
  rw [show (50000 : ℝ) = 5 * 10 ^ 4 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  norm_num
  linarith
private lemma log_100000_ge_r8m3 : (11512920 / 1000000 : ℝ) ≤ log 100000 := by
  have h10 := log_ten_ge_r8m3
  rw [show (100000 : ℝ) = 10 ^ 5 by norm_num, Real.log_pow]
  norm_num
  linarith
private lemma log_200000_ge_r8m3 : (12206067 / 1000000 : ℝ) ≤ log 200000 := by
  have h2 := log_two_ge_r8m3
  have h10 := log_ten_ge_r8m3
  rw [show (200000 : ℝ) = 2 * 10 ^ 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  norm_num
  linarith
private lemma log_300000_ge_r8m3 : (12611532 / 1000000 : ℝ) ≤ log 300000 := by
  have h3 := log_three_ge_r8m3
  have h10 := log_ten_ge_r8m3
  rw [show (300000 : ℝ) = 3 * 10 ^ 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow]
  norm_num
  linarith
private lemma integral_E_le_33_r8m3 (x : ℝ) (hx300 : (300000 : ℝ) ≤ x) (hxU : x ≤ 1000000) :
    (∫ t in (4 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 33 := by
  have hfii : ∀ {a b : ℝ}, (4 : ℝ) ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => 1 / (Real.sqrt t * (log t) ^ 2)) volume a b :=
    fun ha hab => ii_inv_sqrt_log_sq_r8m3 ha hab
  have hs1 : (∫ t in (4 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2))
      = (∫ t in (4 : ℝ)..17, 1 / (Real.sqrt t * (log t) ^ 2))
        + (∫ t in (17 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfii (by norm_num) (by norm_num))
      (hfii (by norm_num) (by linarith))).symm
  have hs2 : (∫ t in (17 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2))
      = (∫ t in (17 : ℝ)..30, 1 / (Real.sqrt t * (log t) ^ 2))
        + (∫ t in (30 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfii (by norm_num) (by norm_num))
      (hfii (by norm_num) (by linarith))).symm
  have hs3 : (∫ t in (30 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2))
      = (∫ t in (30 : ℝ)..100, 1 / (Real.sqrt t * (log t) ^ 2))
        + (∫ t in (100 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfii (by norm_num) (by norm_num))
      (hfii (by norm_num) (by linarith))).symm
  have hs4 : (∫ t in (100 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2))
      = (∫ t in (100 : ℝ)..1000, 1 / (Real.sqrt t * (log t) ^ 2))
        + (∫ t in (1000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfii (by norm_num) (by norm_num))
      (hfii (by norm_num) (by linarith))).symm
  have hs5 : (∫ t in (1000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2))
      = (∫ t in (1000 : ℝ)..10000, 1 / (Real.sqrt t * (log t) ^ 2))
        + (∫ t in (10000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfii (by norm_num) (by norm_num))
      (hfii (by norm_num) (by linarith))).symm
  have hs6 : (∫ t in (10000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2))
      = (∫ t in (10000 : ℝ)..20000, 1 / (Real.sqrt t * (log t) ^ 2))
        + (∫ t in (20000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfii (by norm_num) (by norm_num))
      (hfii (by norm_num) (by linarith))).symm
  have hs7 : (∫ t in (20000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2))
      = (∫ t in (20000 : ℝ)..50000, 1 / (Real.sqrt t * (log t) ^ 2))
        + (∫ t in (50000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfii (by norm_num) (by norm_num))
      (hfii (by norm_num) (by linarith))).symm
  have hs8 : (∫ t in (50000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2))
      = (∫ t in (50000 : ℝ)..100000, 1 / (Real.sqrt t * (log t) ^ 2))
        + (∫ t in (100000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfii (by norm_num) (by norm_num))
      (hfii (by norm_num) (by linarith))).symm
  have hs9 : (∫ t in (100000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2))
      = (∫ t in (100000 : ℝ)..200000, 1 / (Real.sqrt t * (log t) ^ 2))
        + (∫ t in (200000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfii (by norm_num) (by norm_num))
      (hfii (by norm_num) (by linarith))).symm
  have hs10 : (∫ t in (200000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2))
      = (∫ t in (200000 : ℝ)..300000, 1 / (Real.sqrt t * (log t) ^ 2))
        + (∫ t in (300000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hfii (by norm_num) (by norm_num))
      (hfii (by norm_num) hx300)).symm
  have h1 := integral_inv_sqrt_log_sq_le_interval_r8m3 4 17 2 (1386294 / 1000000 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [log_four_ge_r8m3])
  have h2 := integral_inv_sqrt_log_sq_le_interval_r8m3 17 30 4 (2772588 / 1000000 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [log_17_ge_r8m3])
  have h3 := integral_inv_sqrt_log_sq_le_interval_r8m3 30 100 5 (3401196 / 1000000 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [log_30_ge_r8m3])
  have h4 := integral_inv_sqrt_log_sq_le_interval_r8m3 100 1000 10 (4605168 / 1000000 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [log_100_ge_r8m3])
  have h5 := integral_inv_sqrt_log_sq_le_interval_r8m3 1000 10000 31 (6907752 / 1000000 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [log_1000_ge_r8m3])
  have h6 := integral_inv_sqrt_log_sq_le_interval_r8m3 10000 20000 100 (9210336 / 1000000 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [log_10000_ge_r8m3])
  have h7 := integral_inv_sqrt_log_sq_le_interval_r8m3 20000 50000 141 (9903483 / 1000000 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [log_20000_ge_r8m3])
  have h8 := integral_inv_sqrt_log_sq_le_interval_r8m3 50000 100000 223 (10819773 / 1000000 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [log_50000_ge_r8m3])
  have h9 := integral_inv_sqrt_log_sq_le_interval_r8m3 100000 200000 316 (11512920 / 1000000 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [log_100000_ge_r8m3])
  have h10 := integral_inv_sqrt_log_sq_le_interval_r8m3 200000 300000 447 (12206067 / 1000000 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith [log_200000_ge_r8m3])
  have h11 := integral_inv_sqrt_log_sq_le_interval_r8m3 300000 x 547 (12611532 / 1000000 : ℝ)
    (by norm_num) hx300 (by norm_num) (by norm_num) (by norm_num)
    (by linarith [log_300000_ge_r8m3])
  have h11' : (∫ t in (300000 : ℝ)..x, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 161 / 20 := by
    refine h11.trans ?_
    have hdenpos : (0 : ℝ) < 547 * (12611532 / 1000000 : ℝ) ^ 2 := by norm_num
    rw [div_le_iff₀ hdenpos]
    nlinarith [hxU]
  have hb1 : (∫ t in (4 : ℝ)..17, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 339 / 100 := h1.trans (by norm_num)
  have hb2 : (∫ t in (17 : ℝ)..30, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 43 / 100 := h2.trans (by norm_num)
  have hb3 : (∫ t in (30 : ℝ)..100, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 61 / 50 := h3.trans (by norm_num)
  have hb4 : (∫ t in (100 : ℝ)..1000, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 17 / 4 := h4.trans (by norm_num)
  have hb5 : (∫ t in (1000 : ℝ)..10000, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 609 / 100 := h5.trans (by norm_num)
  have hb6 : (∫ t in (10000 : ℝ)..20000, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 59 / 50 := h6.trans (by norm_num)
  have hb7 : (∫ t in (20000 : ℝ)..50000, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 217 / 100 := h7.trans (by norm_num)
  have hb8 : (∫ t in (50000 : ℝ)..100000, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 48 / 25 := h8.trans (by norm_num)
  have hb9 : (∫ t in (100000 : ℝ)..200000, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 239 / 100 := h9.trans (by norm_num)
  have hb10 : (∫ t in (200000 : ℝ)..300000, 1 / (Real.sqrt t * (log t) ^ 2)) ≤ 151 / 100 := h10.trans (by norm_num)
  rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10]
  linarith
private lemma exp13_ge_400000_r8m3 : (400000 : ℝ) ≤ Real.exp 13 := by
  have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) he1 13
  have heq : Real.exp (13 : ℝ) = Real.exp 1 ^ 13 := by
    rw [show (13 : ℝ) = ((13 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [heq]
  norm_num at hpow ⊢
  linarith
private lemma exp14_ge_1000000_r8m3 : (1000000 : ℝ) ≤ Real.exp 14 := by
  have he1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7) he1 14
  have heq : Real.exp (14 : ℝ) = Real.exp 1 ^ 14 := by
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
  rw [heq]
  norm_num at hpow ⊢
  linarith
private lemma B_mul_ge_99_r8m3 (L x : ℝ) (hL12 : (12 : ℝ) ≤ L) (hL14 : L ≤ 14)
    (hxexp : Real.exp L = x) (hx340 : (340000 : ℝ) ≤ x) :
    (99 : ℝ) ≤ x * ((22247359 / 22350000 : ℝ) / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4
      + 24 / L ^ 5 - 1 / (L - 1)) := by
  by_cases h1 : L ≤ 25 / 2
  · have hBanti := B_antitone_r8m3 hL12 h1 (by norm_num : (25 / 2 : ℝ) ≤ 14)
    have hB25 : (22247359 / 22350000 : ℝ) / (25 / 2) + 1 / (25 / 2) ^ 2
        + 2 / (25 / 2) ^ 3 + 6 / (25 / 2) ^ 4 + 24 / (25 / 2) ^ 5
        - 1 / ((25 / 2) - 1) ≥ (1 / 2500 : ℝ) := by norm_num
    have hBL : (1 / 2500 : ℝ) ≤ (22247359 / 22350000 : ℝ) / L + 1 / L ^ 2 + 2 / L ^ 3
        + 6 / L ^ 4 + 24 / L ^ 5 - 1 / (L - 1) := by linarith
    nlinarith [hBL, hx340]
  · have hL125 : (25 / 2 : ℝ) ≤ L := le_of_not_ge h1
    by_cases h2 : L ≤ 13
    · have hBanti := B_antitone_r8m3 (le_trans (by norm_num : (12:ℝ) ≤ 25/2) hL125) h2 (by norm_num : (13 : ℝ) ≤ 14)
      have hB13 : (22247359 / 22350000 : ℝ) / 13 + 1 / 13 ^ 2 + 2 / 13 ^ 3
          + 6 / 13 ^ 4 + 24 / 13 ^ 5 - 1 / (13 - 1) ≥ (1 / 3000 : ℝ) := by norm_num
      have hBL : (1 / 3000 : ℝ) ≤ (22247359 / 22350000 : ℝ) / L + 1 / L ^ 2 + 2 / L ^ 3
          + 6 / L ^ 4 + 24 / L ^ 5 - 1 / (L - 1) := by linarith
      nlinarith [hBL, hx340]
    · have hL13 : (13 : ℝ) ≤ L := le_of_not_ge h2
      by_cases h3 : L ≤ 27 / 2
      · have hBanti := B_antitone_r8m3 (le_trans (by norm_num : (12:ℝ) ≤ 13) hL13) h3 (by norm_num : (27 / 2 : ℝ) ≤ 14)
        have hB135 : (22247359 / 22350000 : ℝ) / (27 / 2) + 1 / (27 / 2) ^ 2
            + 2 / (27 / 2) ^ 3 + 6 / (27 / 2) ^ 4 + 24 / (27 / 2) ^ 5
            - 1 / ((27 / 2) - 1) ≥ (1 / 4000 : ℝ) := by norm_num
        have hBL : (1 / 4000 : ℝ) ≤ (22247359 / 22350000 : ℝ) / L + 1 / L ^ 2 + 2 / L ^ 3
            + 6 / L ^ 4 + 24 / L ^ 5 - 1 / (L - 1) := by linarith
        have hexp13 : (400000 : ℝ) ≤ x := by
          rw [← hxexp]
          exact le_trans exp13_ge_400000_r8m3 (Real.exp_le_exp.mpr hL13)
        nlinarith [hBL, hexp13]
      · have hL135 : (27 / 2 : ℝ) ≤ L := le_of_not_ge h3
        have hBanti := B_antitone_r8m3 (le_trans (by norm_num : (12:ℝ) ≤ 27/2) hL135) hL14 le_rfl
        have hB14 : (22247359 / 22350000 : ℝ) / 14 + 1 / 14 ^ 2 + 2 / 14 ^ 3
            + 6 / 14 ^ 4 + 24 / 14 ^ 5 - 1 / (14 - 1) ≥ (1 / 5000 : ℝ) := by norm_num
        have hBL : (1 / 5000 : ℝ) ≤ (22247359 / 22350000 : ℝ) / L + 1 / L ^ 2 + 2 / L ^ 3
            + 6 / L ^ 4 + 24 / L ^ 5 - 1 / (L - 1) := by linarith
        have hx135 : (600000 : ℝ) ≤ x := by
          rw [← hxexp]
          have h13 : Real.exp 13 ≤ Real.exp L := Real.exp_le_exp.mpr (le_trans (by norm_num : (13:ℝ) ≤ 27/2) hL135)
          have h05 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
            have := Real.add_one_le_exp (1 / 2 : ℝ)
            norm_num at this ⊢
            linarith
          have hsplit : Real.exp L = Real.exp 13 * Real.exp (L - 13) := by
            rw [← Real.exp_add]; ring_nf
          have hLm13 : (1 / 2 : ℝ) ≤ L - 13 := by linarith
          have he2 : Real.exp (1 / 2) ≤ Real.exp (L - 13) := Real.exp_le_exp.mpr hLm13
          rw [hsplit]
          nlinarith [exp13_ge_400000_r8m3, h05, he2, Real.exp_pos 13, Real.exp_pos (L - 13)]
        nlinarith [hBL, hx135]
private lemma pi_reals_lower_from_theta_r8m3 (x : ℝ) (hx340 : (340000 : ℝ) ≤ x)
    (hxU : x ≤ 1000000)
    (hth : ∀ t : ℝ, 4 ≤ t → t ≤ x → t - 2.05282 * Real.sqrt t < Chebyshev.theta t) :
    x / (Real.log x - 1) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx4 : (4 : ℝ) ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hLdef
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hL12 : (12 : ℝ) ≤ L := by
    have h300 : (300000 : ℝ) ≤ x := by linarith
    have hlog := Real.log_le_log (by norm_num : (0:ℝ) < 300000) h300
    have := log_300000_ge_r8m3
    rw [hLdef]; linarith
  have hL14 : L ≤ 14 := by
    have hxexp14 : x ≤ Real.exp 14 := le_trans hxU exp14_ge_1000000_r8m3
    have hlog := Real.log_le_log hx0 hxexp14
    rw [Real.log_exp] at hlog
    rw [hLdef]
    exact hlog
  set c : ℝ := 102641 / 50000 with hcdef
  have hcval : c = 2.05282 := by rw [hcdef]; norm_num
  -- integrability of theta integrand
  have hθint : ∀ {a b : ℝ}, (2 : ℝ) ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ => Chebyshev.theta t / (t * Real.log t ^ 2)) volume a b := by
    intro a b ha hab
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 ?_
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set
      (fun t ht => ⟨le_trans ha ht.1, ht.2⟩)
  have hthetaSplit : (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2))
      = (∫ t in (2 : ℝ)..4, Chebyshev.theta t / (t * Real.log t ^ 2))
        + (∫ t in (4 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hθint (by norm_num) (by norm_num))
      (hθint (by norm_num) hx4)).symm
  have h24nonneg : 0 ≤ ∫ t in (2 : ℝ)..4, Chebyshev.theta t / (t * Real.log t ^ 2) := by
    refine intervalIntegral.integral_nonneg (by norm_num) (fun t ht => ?_)
    have ht1 : (1 : ℝ) < t := by linarith [ht.1]
    have hθnn := Chebyshev.theta_nonneg t
    have hlogp : 0 < Real.log t := Real.log_pos ht1
    positivity
  have hlowfunint : IntervalIntegrable
      (fun t : ℝ => 1 / (Real.log t) ^ 2 - c / (Real.sqrt t * (Real.log t) ^ 2)) volume 4 x := by
    have h1 := ii_inv_log_pow_r8m3 2 (4:ℝ) x (by norm_num) (by linarith)
    have h2 := (ii_inv_sqrt_log_sq_r8m3 (a := (4:ℝ)) (b := x) (by norm_num) hx4).const_mul c
    convert h1.sub h2 using 1
    · ext t; ring
  have hlowInt : (∫ t in (4 : ℝ)..x,
      1 / (Real.log t) ^ 2 - c / (Real.sqrt t * (Real.log t) ^ 2))
      ≤ ∫ t in (4 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2) := by
    refine intervalIntegral.integral_mono_on hx4 hlowfunint (hθint (by norm_num) hx4) (fun t ht => ?_)
    have ht4 : (4 : ℝ) ≤ t := ht.1
    have ht0 : 0 < t := by linarith
    have ht1 : (1 : ℝ) < t := by linarith
    have hlogp : 0 < Real.log t := Real.log_pos ht1
    have hθlow : t - c * Real.sqrt t ≤ Chebyshev.theta t := by
      have := hth t ht4 ht.2
      rw [hcval]
      exact le_of_lt this
    have hden : 0 ≤ t * (Real.log t) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hθlow hden
    have hsqrtpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
    have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
    have heq : (t - c * Real.sqrt t) / (t * (Real.log t) ^ 2)
        = 1 / (Real.log t) ^ 2 - c / (Real.sqrt t * (Real.log t) ^ 2) := by
      have hlogne : Real.log t ≠ 0 := hlogp.ne'
      have hsqrtne : Real.sqrt t ≠ 0 := hsqrtpos.ne'
      have hnum : t - c * Real.sqrt t = Real.sqrt t * (Real.sqrt t - c) := by
        linarith [hsq]
      have hden : t * (Real.log t) ^ 2 = Real.sqrt t * (Real.sqrt t * (Real.log t) ^ 2) := by
        linear_combination ((Real.log t) ^ 2) * hsq.symm
      calc (t - c * Real.sqrt t) / (t * (Real.log t) ^ 2)
          = (Real.sqrt t * (Real.sqrt t - c)) / (Real.sqrt t * (Real.sqrt t * (Real.log t) ^ 2)) := by
            rw [hnum, hden]
        _ = (Real.sqrt t - c) / (Real.sqrt t * (Real.log t) ^ 2) := by
            field_simp [hsqrtne, hlogne]
        _ = 1 / (Real.log t) ^ 2 - c / (Real.sqrt t * (Real.log t) ^ 2) := by
            field_simp [hsqrtne, hlogne]
    linarith
  have hlowSplit : (∫ t in (4 : ℝ)..x,
      1 / (Real.log t) ^ 2 - c / (Real.sqrt t * (Real.log t) ^ 2))
      = (∫ t in (4 : ℝ)..x, 1 / (Real.log t) ^ 2)
        - c * (∫ t in (4 : ℝ)..x, 1 / (Real.sqrt t * (Real.log t) ^ 2)) := by
    have h1 := ii_inv_log_pow_r8m3 2 (4:ℝ) x (by norm_num) (by linarith)
    have h2 := (ii_inv_sqrt_log_sq_r8m3 (a := (4:ℝ)) (b := x) (by norm_num) hx4).const_mul c
    have h2int : IntervalIntegrable (fun t : ℝ => c / (Real.sqrt t * (Real.log t) ^ 2)) volume 4 x := by
      convert h2 using 1
      · ext t
        rw [div_eq_mul_inv]
        ring
    have h2' : (∫ t in (4 : ℝ)..x, c / (Real.sqrt t * (Real.log t) ^ 2))
        = c * (∫ t in (4 : ℝ)..x, 1 / (Real.sqrt t * (Real.log t) ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      ring
    rw [intervalIntegral.integral_sub h1 h2int, h2']
  have hloglower := integral_inv_log_sq_lower_r8m3 x hx4
  have hE := integral_E_le_33_r8m3 x (by linarith) hxU
  have hcpos : 0 < c := by rw [hcdef]; norm_num
  have hc33 : c * 33 ≤ 68 := by rw [hcdef]; norm_num
  have hE68 : c * (∫ t in (4 : ℝ)..x, 1 / (Real.sqrt t * (Real.log t) ^ 2)) ≤ 68 := by
    nlinarith [hE, hcpos]
  have hC4 : 4 / (Real.log 4) ^ 2 + 2 * (4 / (Real.log 4) ^ 3) + 6 * (4 / (Real.log 4) ^ 4)
      + 24 * (4 / (Real.log 4) ^ 5) ≤ 31 := by
    have hlog4 : (1386294 / 1000000 : ℝ) ≤ Real.log 4 := log_four_ge_r8m3
    have hlog4pos : 0 < Real.log 4 := by linarith
    -- monotone in log: larger denominator => smaller value; bound at lower log
    have hbase : (4 / (1386294 / 1000000 : ℝ) ^ 2 + 2 * (4 / (1386294 / 1000000 : ℝ) ^ 3)
        + 6 * (4 / (1386294 / 1000000 : ℝ) ^ 4)
        + 24 * (4 / (1386294 / 1000000 : ℝ) ^ 5)) ≤ 31 := by norm_num
    have hL2 : (1386294 / 1000000 : ℝ) ^ 2 ≤ (Real.log 4) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hlog4 2
    have hL3 : (1386294 / 1000000 : ℝ) ^ 3 ≤ (Real.log 4) ^ 3 :=
      pow_le_pow_left₀ (by norm_num) hlog4 3
    have hL4 : (1386294 / 1000000 : ℝ) ^ 4 ≤ (Real.log 4) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hlog4 4
    have hL5 : (1386294 / 1000000 : ℝ) ^ 5 ≤ (Real.log 4) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) hlog4 5
    have hpos : 0 < (1386294 / 1000000 : ℝ) := by norm_num
    have e2 : 4 / (Real.log 4) ^ 2 ≤ 4 / (1386294 / 1000000 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 2) hL2
    have e3 : 2 * (4 / (Real.log 4) ^ 3) ≤ 2 * (4 / (1386294 / 1000000 : ℝ) ^ 3) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 3) hL3
    have e4 : 6 * (4 / (Real.log 4) ^ 4) ≤ 6 * (4 / (1386294 / 1000000 : ℝ) ^ 4) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 4) hL4
    have e5 : 24 * (4 / (Real.log 4) ^ 5) ≤ 24 * (4 / (1386294 / 1000000 : ℝ) ^ 5) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 5) hL5
    linarith
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx2
  -- hpi : Nat.primeCounting floor x = theta x / log x + integral 2..x
  have hthetaDiv : Chebyshev.theta x / Real.log x ≥ x / L - c * (x / 447) / L := by
    have hθlow : x - c * Real.sqrt x ≤ Chebyshev.theta x := by
      have := hth x hx4 le_rfl
      rw [hcval]
      exact le_of_lt this
    have hsqrt_le : Real.sqrt x ≤ x / 447 := by
      have hsqrt_ge : (447 : ℝ) ≤ Real.sqrt x := by
        apply Real.le_sqrt_of_sq_le
        norm_num
        linarith
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 447)]
      nlinarith [hsqrt_ge, hsq, Real.sqrt_nonneg x]
    have hmain : (x - c * Real.sqrt x) / L ≥ x / L - c * (x / 447) / L := by
      have hcx : c * Real.sqrt x ≤ c * (x / 447) := mul_le_mul_of_nonneg_left hsqrt_le hcpos.le
      have := div_le_div_of_nonneg_right hcx hLpos.le
      rw [sub_div]
      linarith
    have hθdiv2 : (x - c * Real.sqrt x) / L ≤ Chebyshev.theta x / Real.log x := by
      have := div_le_div_of_nonneg_right hθlow hLpos.le
      rw [hLdef]
      simpa [sub_div] using this
    linarith
  -- combine integral lower
  have hintlow : (∫ t in (4 : ℝ)..x, Chebyshev.theta t / (t * Real.log t ^ 2))
      ≥ x / L ^ 2 + 2 * (x / L ^ 3) + 6 * (x / L ^ 4) + 24 * (x / L ^ 5) - 99 := by
    have hsplitlow := hlowInt
    rw [hlowSplit] at hsplitlow
    rw [← hLdef] at hloglower
    have hloglower' : (x / L ^ 2 + 2 * (x / L ^ 3) + 6 * (x / L ^ 4) + 24 * (x / L ^ 5))
        - (4 / (Real.log 4) ^ 2 + 2 * (4 / (Real.log 4) ^ 3) + 6 * (4 / (Real.log 4) ^ 4)
          + 24 * (4 / (Real.log 4) ^ 5)) ≤ ∫ t in (4 : ℝ)..x, 1 / (Real.log t) ^ 2 := by
      exact hloglower
    have hE' : c * (∫ t in (4 : ℝ)..x, 1 / (Real.sqrt t * (Real.log t) ^ 2)) ≤ 68 := hE68
    linarith
  have hpiLower : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≥
      x * ((22247359 / 22350000 : ℝ) / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4 + 24 / L ^ 5) - 99 := by
    have hcA : c / 447 = 102641 / (50000 * 447) := by rw [hcdef]; ring
    have hA : 1 - c / 447 = (22247359 / 22350000 : ℝ) := by
      rw [hcdef]; norm_num
    rw [hpi]
    have hthetaDiv' := hthetaDiv
    have hfrac : x / L - c * (x / 447) / L = x * ((1 - c / 447) / L) := by
      field_simp [hLpos.ne']
    rw [hfrac, hA] at hthetaDiv'
    have hdist : x * ((22247359 / 22350000 : ℝ) / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4
        + 24 / L ^ 5) = x * ((22247359 / 22350000 : ℝ) / L)
        + (x / L ^ 2 + 2 * (x / L ^ 3) + 6 * (x / L ^ 4) + 24 * (x / L ^ 5)) := by ring
    linarith [hintlow, hthetaDiv', hthetaSplit, h24nonneg, hdist]
  have hxexp : Real.exp L = x := by rw [hLdef, Real.exp_log hx0]
  have hxB := B_mul_ge_99_r8m3 L x hL12 hL14 hxexp hx340
  have hBexpr : x * ((22247359 / 22350000 : ℝ) / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4
      + 24 / L ^ 5) - 99
      = x * ((22247359 / 22350000 : ℝ) / L + 1 / L ^ 2 + 2 / L ^ 3 + 6 / L ^ 4
      + 24 / L ^ 5 - 1 / (L - 1)) - 99 + x / (L - 1) := by
    ring
  have htarget : x / (L - 1) ≤ x * ((22247359 / 22350000 : ℝ) / L + 1 / L ^ 2 + 2 / L ^ 3
      + 6 / L ^ 4 + 24 / L ^ 5) - 99 := by
    rw [hBexpr]
    linarith [hxB]
  rw [hLdef] at htarget hpiLower
  linarith [htarget, hpiLower]
set_option maxHeartbeats 0 in
private theorem mid_chunk0_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 0 20000).foldl step (0, true) = (2262, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk1_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 20000 20000).foldl step (2262, true) = (4203, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk2_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 40000 20000).foldl step (4203, true) = (6057, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk3_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 60000 20000).foldl step (6057, true) = (7837, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk4_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 80000 20000).foldl step (7837, true) = (9592, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk5_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 100000 20000).foldl step (9592, true) = (11301, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk6_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 120000 20000).foldl step (11301, true) = (13010, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk7_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 140000 20000).foldl step (13010, true) = (14683, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk8_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 160000 20000).foldl step (14683, true) = (16342, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk9_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 180000 20000).foldl step (16342, true) = (17984, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk10_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 200000 20000).foldl step (17984, true) = (19618, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk11_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 220000 20000).foldl step (19618, true) = (21221, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk12_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 240000 20000).foldl step (21221, true) = (22837, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk13_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 260000 20000).foldl step (22837, true) = (24432, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk14_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 280000 20000).foldl step (24432, true) = (25997, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk15_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 300000 20000).foldl step (25997, true) = (27608, true))) := by
  decide +kernel
set_option maxHeartbeats 0 in
private theorem mid_chunk16_r8m3 :
    (let divs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599]
     let e : ℕ → Bool := fun m => 2 ≤ m && divs.all (fun d => decide (m ≤ d) || decide (m % d ≠ 0))
     let trig : ℕ → Bool := fun m => decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)
     let good : ℕ → ℕ → Bool := fun m c =>
       let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + c) * Q) (c * N)
     let step : (ℕ × Bool) → ℕ → (ℕ × Bool) := fun acc m =>
       (acc.1 + (if e m then 1 else 0),
        acc.2 && (if trig m then good m (acc.1 + (if e m then 1 else 0)) else true))
     ((List.range' 320000 20000).foldl step (27608, true) = (29182, true))) := by
  decide +kernel
private theorem mid_chunks_ok_r8m3 :
    ∀ m : ℕ, m < 340000 →
      (decide (10000 ≤ m) && decide (m ≤ 339970) && decide ((m - 10000) % 30 = 0)) = true →
      (let b := m + 30
       let k := Nat.log2 b
       let A := 2 ^ k
       let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
       let Q := 945 * 19683 * (b + A) ^ 9
       Nat.ble ((b + (List.range (m + 1)).countP (fun a => 2 ≤ a && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599] : List ℕ).all (fun d => decide (a ≤ d) || decide (a % d ≠ 0)))) * Q)
               ((List.range (m + 1)).countP (fun a => 2 ≤ a && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599] : List ℕ).all (fun d => decide (a ≤ d) || decide (a % d ≠ 0))) * N)) = true := by
  intro m hm htrig
  let e : ℕ → Bool := fun a => 2 ≤ a && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599] : List ℕ).all (fun d => decide (a ≤ d) || decide (a % d ≠ 0))
  let trig : ℕ → Bool := fun a => decide (10000 ≤ a) && decide (a ≤ 339970) && decide ((a - 10000) % 30 = 0)
  let cond : ℕ → ℕ → Bool := fun a c =>
    let b := a + 30
    let k := Nat.log2 b
    let A := 2 ^ k
    let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
    let Q := 945 * 19683 * (b + A) ^ 9
    Nat.ble ((b + c) * Q) (c * N)
  change cond m ((List.range (m + 1)).countP e) = true
  have htrig' : trig m = true := htrig
  have hklt : m / 20000 < 17 := by
    have hdiv : m / 20000 ≤ 16 := by
      have hlt : m < 20000 * 17 := by norm_num; omega
      have := Nat.div_lt_of_lt_mul hlt
      omega
    omega
  set k : ℕ := m / 20000 with hkdef
  have hklt' : k < 17 := hklt
  have hs0 : (List.range' 0 (0 * 20000)).countP e = 0 := by simp
  have hs1 : (List.range' 0 (20000)).countP e = 2262 := by
    have hinfo : 2262 = 0 + (List.range' (0) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (0) 0 2262 (by exact mid_chunk0_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (20000) = List.range' 0 (0) ++ List.range' (0) 20000 := by
      have hsum : 0 + 20000 = 20000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 0) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs0]
    exact hinfo.symm
  have hs2 : (List.range' 0 (40000)).countP e = 4203 := by
    have hinfo : 4203 = 2262 + (List.range' (20000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (20000) 2262 4203 (by exact mid_chunk1_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (40000) = List.range' 0 (20000) ++ List.range' (20000) 20000 := by
      have hsum : 20000 + 20000 = 40000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 20000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs1]
    exact hinfo.symm
  have hs3 : (List.range' 0 (60000)).countP e = 6057 := by
    have hinfo : 6057 = 4203 + (List.range' (40000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (40000) 4203 6057 (by exact mid_chunk2_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (60000) = List.range' 0 (40000) ++ List.range' (40000) 20000 := by
      have hsum : 40000 + 20000 = 60000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 40000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs2]
    exact hinfo.symm
  have hs4 : (List.range' 0 (80000)).countP e = 7837 := by
    have hinfo : 7837 = 6057 + (List.range' (60000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (60000) 6057 7837 (by exact mid_chunk3_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (80000) = List.range' 0 (60000) ++ List.range' (60000) 20000 := by
      have hsum : 60000 + 20000 = 80000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 60000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs3]
    exact hinfo.symm
  have hs5 : (List.range' 0 (100000)).countP e = 9592 := by
    have hinfo : 9592 = 7837 + (List.range' (80000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (80000) 7837 9592 (by exact mid_chunk4_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (100000) = List.range' 0 (80000) ++ List.range' (80000) 20000 := by
      have hsum : 80000 + 20000 = 100000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 80000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs4]
    exact hinfo.symm
  have hs6 : (List.range' 0 (120000)).countP e = 11301 := by
    have hinfo : 11301 = 9592 + (List.range' (100000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (100000) 9592 11301 (by exact mid_chunk5_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (120000) = List.range' 0 (100000) ++ List.range' (100000) 20000 := by
      have hsum : 100000 + 20000 = 120000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 100000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs5]
    exact hinfo.symm
  have hs7 : (List.range' 0 (140000)).countP e = 13010 := by
    have hinfo : 13010 = 11301 + (List.range' (120000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (120000) 11301 13010 (by exact mid_chunk6_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (140000) = List.range' 0 (120000) ++ List.range' (120000) 20000 := by
      have hsum : 120000 + 20000 = 140000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 120000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs6]
    exact hinfo.symm
  have hs8 : (List.range' 0 (160000)).countP e = 14683 := by
    have hinfo : 14683 = 13010 + (List.range' (140000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (140000) 13010 14683 (by exact mid_chunk7_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (160000) = List.range' 0 (140000) ++ List.range' (140000) 20000 := by
      have hsum : 140000 + 20000 = 160000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 140000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs7]
    exact hinfo.symm
  have hs9 : (List.range' 0 (180000)).countP e = 16342 := by
    have hinfo : 16342 = 14683 + (List.range' (160000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (160000) 14683 16342 (by exact mid_chunk8_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (180000) = List.range' 0 (160000) ++ List.range' (160000) 20000 := by
      have hsum : 160000 + 20000 = 180000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 160000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs8]
    exact hinfo.symm
  have hs10 : (List.range' 0 (200000)).countP e = 17984 := by
    have hinfo : 17984 = 16342 + (List.range' (180000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (180000) 16342 17984 (by exact mid_chunk9_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (200000) = List.range' 0 (180000) ++ List.range' (180000) 20000 := by
      have hsum : 180000 + 20000 = 200000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 180000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs9]
    exact hinfo.symm
  have hs11 : (List.range' 0 (220000)).countP e = 19618 := by
    have hinfo : 19618 = 17984 + (List.range' (200000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (200000) 17984 19618 (by exact mid_chunk10_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (220000) = List.range' 0 (200000) ++ List.range' (200000) 20000 := by
      have hsum : 200000 + 20000 = 220000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 200000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs10]
    exact hinfo.symm
  have hs12 : (List.range' 0 (240000)).countP e = 21221 := by
    have hinfo : 21221 = 19618 + (List.range' (220000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (220000) 19618 21221 (by exact mid_chunk11_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (240000) = List.range' 0 (220000) ++ List.range' (220000) 20000 := by
      have hsum : 220000 + 20000 = 240000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 220000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs11]
    exact hinfo.symm
  have hs13 : (List.range' 0 (260000)).countP e = 22837 := by
    have hinfo : 22837 = 21221 + (List.range' (240000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (240000) 21221 22837 (by exact mid_chunk12_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (260000) = List.range' 0 (240000) ++ List.range' (240000) 20000 := by
      have hsum : 240000 + 20000 = 260000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 240000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs12]
    exact hinfo.symm
  have hs14 : (List.range' 0 (280000)).countP e = 24432 := by
    have hinfo : 24432 = 22837 + (List.range' (260000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (260000) 22837 24432 (by exact mid_chunk13_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (280000) = List.range' 0 (260000) ++ List.range' (260000) 20000 := by
      have hsum : 260000 + 20000 = 280000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 260000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs13]
    exact hinfo.symm
  have hs15 : (List.range' 0 (300000)).countP e = 25997 := by
    have hinfo : 25997 = 24432 + (List.range' (280000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (280000) 24432 25997 (by exact mid_chunk14_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (300000) = List.range' 0 (280000) ++ List.range' (280000) 20000 := by
      have hsum : 280000 + 20000 = 300000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 280000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs14]
    exact hinfo.symm
  have hs16 : (List.range' 0 (320000)).countP e = 27608 := by
    have hinfo : 27608 = 25997 + (List.range' (300000) 20000).countP e := by
      have h := (chunk_fold_info_r8m3 e cond trig 20000 (300000) 25997 27608 (by exact mid_chunk15_r8m3)).1
      simpa using h
    have hconcat : List.range' 0 (320000) = List.range' 0 (300000) ++ List.range' (300000) 20000 := by
      have hsum : 300000 + 20000 = 320000 := by norm_num
      have hh := List.range'_append_1 (s := 0) (m := 300000) (n := 20000)
      rw [hsum] at hh
      exact hh.symm
    rw [hconcat, List.countP_append, hs15]
    exact hinfo.symm
  have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 := by omega
  rcases hcases with hk0 | hk1 | hk2 | hk3 | hk4 | hk5 | hk6 | hk7 | hk8 | hk9 | hk10 | hk11 | hk12 | hk13 | hk14 | hk15 | hk16
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 0 ≤ m := by omega
    have hmhi : m < 20000 := by omega
    have hmem : m ∈ List.range' 0 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 0 0 2262 (by exact mid_chunk0_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 0 + (List.range' (0) (m - 0 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (0) ++ List.range' (0) (m - 0 + 1) := by
        have hsum : 0 + (m - 0 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 0) (n := m - 0 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs0]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 20000 ≤ m := by omega
    have hmhi : m < 40000 := by omega
    have hmem : m ∈ List.range' 20000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 20000 2262 4203 (by exact mid_chunk1_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 2262 + (List.range' (20000) (m - 20000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (20000) ++ List.range' (20000) (m - 20000 + 1) := by
        have hsum : 20000 + (m - 20000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 20000) (n := m - 20000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs1]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 40000 ≤ m := by omega
    have hmhi : m < 60000 := by omega
    have hmem : m ∈ List.range' 40000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 40000 4203 6057 (by exact mid_chunk2_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 4203 + (List.range' (40000) (m - 40000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (40000) ++ List.range' (40000) (m - 40000 + 1) := by
        have hsum : 40000 + (m - 40000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 40000) (n := m - 40000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs2]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 60000 ≤ m := by omega
    have hmhi : m < 80000 := by omega
    have hmem : m ∈ List.range' 60000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 60000 6057 7837 (by exact mid_chunk3_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 6057 + (List.range' (60000) (m - 60000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (60000) ++ List.range' (60000) (m - 60000 + 1) := by
        have hsum : 60000 + (m - 60000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 60000) (n := m - 60000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs3]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 80000 ≤ m := by omega
    have hmhi : m < 100000 := by omega
    have hmem : m ∈ List.range' 80000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 80000 7837 9592 (by exact mid_chunk4_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 7837 + (List.range' (80000) (m - 80000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (80000) ++ List.range' (80000) (m - 80000 + 1) := by
        have hsum : 80000 + (m - 80000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 80000) (n := m - 80000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs4]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 100000 ≤ m := by omega
    have hmhi : m < 120000 := by omega
    have hmem : m ∈ List.range' 100000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 100000 9592 11301 (by exact mid_chunk5_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 9592 + (List.range' (100000) (m - 100000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (100000) ++ List.range' (100000) (m - 100000 + 1) := by
        have hsum : 100000 + (m - 100000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 100000) (n := m - 100000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs5]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 120000 ≤ m := by omega
    have hmhi : m < 140000 := by omega
    have hmem : m ∈ List.range' 120000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 120000 11301 13010 (by exact mid_chunk6_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 11301 + (List.range' (120000) (m - 120000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (120000) ++ List.range' (120000) (m - 120000 + 1) := by
        have hsum : 120000 + (m - 120000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 120000) (n := m - 120000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs6]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 140000 ≤ m := by omega
    have hmhi : m < 160000 := by omega
    have hmem : m ∈ List.range' 140000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 140000 13010 14683 (by exact mid_chunk7_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 13010 + (List.range' (140000) (m - 140000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (140000) ++ List.range' (140000) (m - 140000 + 1) := by
        have hsum : 140000 + (m - 140000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 140000) (n := m - 140000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs7]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 160000 ≤ m := by omega
    have hmhi : m < 180000 := by omega
    have hmem : m ∈ List.range' 160000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 160000 14683 16342 (by exact mid_chunk8_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 14683 + (List.range' (160000) (m - 160000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (160000) ++ List.range' (160000) (m - 160000 + 1) := by
        have hsum : 160000 + (m - 160000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 160000) (n := m - 160000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs8]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 180000 ≤ m := by omega
    have hmhi : m < 200000 := by omega
    have hmem : m ∈ List.range' 180000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 180000 16342 17984 (by exact mid_chunk9_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 16342 + (List.range' (180000) (m - 180000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (180000) ++ List.range' (180000) (m - 180000 + 1) := by
        have hsum : 180000 + (m - 180000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 180000) (n := m - 180000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs9]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 200000 ≤ m := by omega
    have hmhi : m < 220000 := by omega
    have hmem : m ∈ List.range' 200000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 200000 17984 19618 (by exact mid_chunk10_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 17984 + (List.range' (200000) (m - 200000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (200000) ++ List.range' (200000) (m - 200000 + 1) := by
        have hsum : 200000 + (m - 200000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 200000) (n := m - 200000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs10]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 220000 ≤ m := by omega
    have hmhi : m < 240000 := by omega
    have hmem : m ∈ List.range' 220000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 220000 19618 21221 (by exact mid_chunk11_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 19618 + (List.range' (220000) (m - 220000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (220000) ++ List.range' (220000) (m - 220000 + 1) := by
        have hsum : 220000 + (m - 220000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 220000) (n := m - 220000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs11]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 240000 ≤ m := by omega
    have hmhi : m < 260000 := by omega
    have hmem : m ∈ List.range' 240000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 240000 21221 22837 (by exact mid_chunk12_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 21221 + (List.range' (240000) (m - 240000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (240000) ++ List.range' (240000) (m - 240000 + 1) := by
        have hsum : 240000 + (m - 240000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 240000) (n := m - 240000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs12]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 260000 ≤ m := by omega
    have hmhi : m < 280000 := by omega
    have hmem : m ∈ List.range' 260000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 260000 22837 24432 (by exact mid_chunk13_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 22837 + (List.range' (260000) (m - 260000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (260000) ++ List.range' (260000) (m - 260000 + 1) := by
        have hsum : 260000 + (m - 260000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 260000) (n := m - 260000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs13]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 280000 ≤ m := by omega
    have hmhi : m < 300000 := by omega
    have hmem : m ∈ List.range' 280000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 280000 24432 25997 (by exact mid_chunk14_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 24432 + (List.range' (280000) (m - 280000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (280000) ++ List.range' (280000) (m - 280000 + 1) := by
        have hsum : 280000 + (m - 280000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 280000) (n := m - 280000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs14]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 300000 ≤ m := by omega
    have hmhi : m < 320000 := by omega
    have hmem : m ∈ List.range' 300000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 300000 25997 27608 (by exact mid_chunk15_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 25997 + (List.range' (300000) (m - 300000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (300000) ++ List.range' (300000) (m - 300000 + 1) := by
        have hsum : 300000 + (m - 300000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 300000) (n := m - 300000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs15]
    rw [← hcnt]
    exact hc
  · subst k
    have hdivmod := Nat.div_add_mod m 20000
    have hmodlt : m % 20000 < 20000 := Nat.mod_lt m (by norm_num)
    have hmlo : 320000 ≤ m := by omega
    have hmhi : m < 340000 := by omega
    have hmem : m ∈ List.range' 320000 20000 := by
      rw [List.mem_range'_1]
      omega
    have hinfo := (chunk_fold_info_r8m3 e cond trig 20000 320000 27608 29182 (by exact mid_chunk16_r8m3)).2
    have hc := hinfo m hmem htrig
    have hcnt : 27608 + (List.range' (320000) (m - 320000 + 1)).countP e
        = (List.range (m + 1)).countP e := by
      have hconcat : List.range' 0 (m + 1) = List.range' 0 (320000) ++ List.range' (320000) (m - 320000 + 1) := by
        have hsum : 320000 + (m - 320000 + 1) = m + 1 := by omega
        have hh := List.range'_append_1 (s := 0) (m := 320000) (n := m - 320000 + 1)
        rw [hsum] at hh
        exact hh.symm
      rw [List.range_eq_range', hconcat, List.countP_append, hs16]
    rw [← hcnt]
    exact hc
private lemma finite_block_ineq_r8m3 (s c : ℕ) (hs1 : 10000 ≤ s) :
    (let b := s + 30
     let k := Nat.log2 b
     let A := 2 ^ k
     let N := 6200145 * (2 * k * (b + A) ^ 1 + 6 * (b - A) ^ 1) * (b + A) ^ 8 + 229635 * (2 * k * (b + A) ^ 3 + 54 * (b - A) ^ 3) * (b + A) ^ 6 + 15309 * (2 * k * (b + A) ^ 5 + 486 * (b - A) ^ 5) * (b + A) ^ 4 + 1215 * (2 * k * (b + A) ^ 7 + 4374 * (b - A) ^ 7) * (b + A) ^ 2 + 105 * (2 * k * (b + A) ^ 9 + 39366 * (b - A) ^ 9) * (b + A) ^ 0
     let Q := 945 * 19683 * (b + A) ^ 9
     Nat.ble ((b + c) * Q) (c * N) = true) →
    ((s + 30 : ℕ) : ℝ) / (Real.log ((s + 30 : ℕ) : ℝ) - 1) ≤ (c : ℝ) := by
  intro hble
  dsimp only at hble
  let b : ℕ := s + 30
  let kk : ℕ := Nat.log2 b
  let AA : ℕ := 2 ^ kk
  have hb_pos : 0 < b := by dsimp [b]; omega
  have hAle : AA ≤ b := by
    dsimp [AA, kk]
    exact Nat.log2_self_le (by omega)
  have hApos : 0 < AA := by dsimp [AA, kk]; positivity
  have hleNQ : (b + c) * (945 * 19683 * (b + AA) ^ 9 : ℕ) ≤ c * (6200145 * (2 * kk * (b + AA) ^ 1 + 6 * (b - AA) ^ 1) * (b + AA) ^ 8 + 229635 * (2 * kk * (b + AA) ^ 3 + 54 * (b - AA) ^ 3) * (b + AA) ^ 6 + 15309 * (2 * kk * (b + AA) ^ 5 + 486 * (b - AA) ^ 5) * (b + AA) ^ 4 + 1215 * (2 * kk * (b + AA) ^ 7 + 4374 * (b - AA) ^ 7) * (b + AA) ^ 2 + 105 * (2 * kk * (b + AA) ^ 9 + 39366 * (b - AA) ^ 9) * (b + AA) ^ 0 : ℕ) := by
    exact Nat.le_of_ble_eq_true hble
  have hQpos : 0 < (945 * 19683 * (b + AA) ^ 9 : ℕ) := by positivity
  have hcpos : 0 < c := by
    by_contra hnot
    have hc0 : c = 0 := by omega
    rw [hc0] at hleNQ
    have hpos : 0 < (b + 0) * (945 * 19683 * (b + AA) ^ 9 : ℕ) := Nat.mul_pos (by omega) hQpos
    omega
  have hcr : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
  have hQr : (0 : ℝ) < ((945 * 19683 * (b + AA) ^ 9 : ℕ) : ℝ) := by exact_mod_cast hQpos
  have hNQr : ((b : ℝ) + (c : ℝ)) * ((945 * 19683 * (b + AA) ^ 9 : ℕ) : ℝ) ≤ (c : ℝ) * ((6200145 * (2 * kk * (b + AA) ^ 1 + 6 * (b - AA) ^ 1) * (b + AA) ^ 8 + 229635 * (2 * kk * (b + AA) ^ 3 + 54 * (b - AA) ^ 3) * (b + AA) ^ 6 + 15309 * (2 * kk * (b + AA) ^ 5 + 486 * (b - AA) ^ 5) * (b + AA) ^ 4 + 1215 * (2 * kk * (b + AA) ^ 7 + 4374 * (b - AA) ^ 7) * (b + AA) ^ 2 + 105 * (2 * kk * (b + AA) ^ 9 + 39366 * (b - AA) ^ 9) * (b + AA) ^ 0 : ℕ) : ℝ) := by
    exact_mod_cast hleNQ
  have hratio2 : ((b : ℝ) + (c : ℝ)) / (c : ℝ) ≤ ((6200145 * (2 * kk * (b + AA) ^ 1 + 6 * (b - AA) ^ 1) * (b + AA) ^ 8 + 229635 * (2 * kk * (b + AA) ^ 3 + 54 * (b - AA) ^ 3) * (b + AA) ^ 6 + 15309 * (2 * kk * (b + AA) ^ 5 + 486 * (b - AA) ^ 5) * (b + AA) ^ 4 + 1215 * (2 * kk * (b + AA) ^ 7 + 4374 * (b - AA) ^ 7) * (b + AA) ^ 2 + 105 * (2 * kk * (b + AA) ^ 9 + 39366 * (b - AA) ^ 9) * (b + AA) ^ 0 : ℕ) : ℝ) / ((945 * 19683 * (b + AA) ^ 9 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ hcr hQr]
    have hcomm : ((6200145 * (2 * kk * (b + AA) ^ 1 + 6 * (b - AA) ^ 1) * (b + AA) ^ 8 + 229635 * (2 * kk * (b + AA) ^ 3 + 54 * (b - AA) ^ 3) * (b + AA) ^ 6 + 15309 * (2 * kk * (b + AA) ^ 5 + 486 * (b - AA) ^ 5) * (b + AA) ^ 4 + 1215 * (2 * kk * (b + AA) ^ 7 + 4374 * (b - AA) ^ 7) * (b + AA) ^ 2 + 105 * (2 * kk * (b + AA) ^ 9 + 39366 * (b - AA) ^ 9) * (b + AA) ^ 0 : ℕ) : ℝ) * (c : ℝ) = (c : ℝ) * ((6200145 * (2 * kk * (b + AA) ^ 1 + 6 * (b - AA) ^ 1) * (b + AA) ^ 8 + 229635 * (2 * kk * (b + AA) ^ 3 + 54 * (b - AA) ^ 3) * (b + AA) ^ 6 + 15309 * (2 * kk * (b + AA) ^ 5 + 486 * (b - AA) ^ 5) * (b + AA) ^ 4 + 1215 * (2 * kk * (b + AA) ^ 7 + 4374 * (b - AA) ^ 7) * (b + AA) ^ 2 + 105 * (2 * kk * (b + AA) ^ 9 + 39366 * (b - AA) ^ 9) * (b + AA) ^ 0 : ℕ) : ℝ) := mul_comm _ _
    rw [hcomm]
    exact hNQr
  have hratio : (b : ℝ) / (c : ℝ) ≤ ((6200145 * (2 * kk * (b + AA) ^ 1 + 6 * (b - AA) ^ 1) * (b + AA) ^ 8 + 229635 * (2 * kk * (b + AA) ^ 3 + 54 * (b - AA) ^ 3) * (b + AA) ^ 6 + 15309 * (2 * kk * (b + AA) ^ 5 + 486 * (b - AA) ^ 5) * (b + AA) ^ 4 + 1215 * (2 * kk * (b + AA) ^ 7 + 4374 * (b - AA) ^ 7) * (b + AA) ^ 2 + 105 * (2 * kk * (b + AA) ^ 9 + 39366 * (b - AA) ^ 9) * (b + AA) ^ 0 : ℕ) : ℝ) / ((945 * 19683 * (b + AA) ^ 9 : ℕ) : ℝ) - 1 := by
    have hdecomp : ((b : ℝ) + (c : ℝ)) / (c : ℝ) = (b : ℝ) / (c : ℝ) + 1 := by field_simp
    linarith
  have hAeq := Adyn_eq_ratio_r8m3 b kk AA hApos hAle
  have hA5le := Adyn_le_log_r8m3 b kk AA rfl hAle
  have hratiole : ((6200145 * (2 * kk * (b + AA) ^ 1 + 6 * (b - AA) ^ 1) * (b + AA) ^ 8 + 229635 * (2 * kk * (b + AA) ^ 3 + 54 * (b - AA) ^ 3) * (b + AA) ^ 6 + 15309 * (2 * kk * (b + AA) ^ 5 + 486 * (b - AA) ^ 5) * (b + AA) ^ 4 + 1215 * (2 * kk * (b + AA) ^ 7 + 4374 * (b - AA) ^ 7) * (b + AA) ^ 2 + 105 * (2 * kk * (b + AA) ^ 9 + 39366 * (b - AA) ^ 9) * (b + AA) ^ 0 : ℕ) : ℝ) / ((945 * 19683 * (b + AA) ^ 9 : ℕ) : ℝ) ≤ Real.log (b : ℝ) := by
    rw [← hAeq]
    exact hA5le
  have hbposr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hquotpos : (0 : ℝ) < (b : ℝ) / (c : ℝ) := div_pos hbposr hcr
  have hdenpos : 0 < Real.log (b : ℝ) - 1 := by linarith
  have hkey : (b : ℝ) / (c : ℝ) ≤ Real.log (b : ℝ) - 1 := by linarith
  rw [div_le_iff₀ hdenpos]
  have := (div_le_iff₀ hcr).mp hkey
  rw [mul_comm (Real.log (b : ℝ) - 1) (c : ℝ)] at this
  have hbcast : ((s + 30 : ℕ) : ℝ) = (b : ℝ) := by dsimp [b]
  rw [hbcast]
  exact this

/-- LEAF: the lower-middle range step, namely the lower bound on `Nat.primeCounting` for all
integers from 10000 through 1000000. -/
theorem pi_lower_mid :
    ∀ n : ℕ, 10000 ≤ n → n ≤ 1000000 →
      (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  intro n hn hn1e6
  by_cases hnT : n ≤ 340000
  · let s : ℕ := if n = 10000 then 10000 else 10000 + ((n - 10001) / 30) * 30
    have hs1 : 10000 ≤ s := by
      dsimp [s]; split_ifs with h
      · omega
      · have hdiv : (n - 10001) / 30 ≤ 10999 := by
          have hlt : n - 10001 < 30 * 11000 := by omega
          have := Nat.div_lt_of_lt_mul hlt
          omega
        omega
    have hs2 : s ≤ 339970 := by
      dsimp [s]; split_ifs with h
      · omega
      · have hdiv : (n - 10001) / 30 ≤ 10999 := by
          have hlt : n - 10001 < 30 * 11000 := by omega
          have := Nat.div_lt_of_lt_mul hlt
          omega
        omega
    have hs_n : s ≤ n := by
      dsimp [s]; split_ifs with h
      · omega
      · have hdm := Nat.div_add_mod (n - 10001) 30
        have hmod := Nat.mod_lt (n - 10001) (by norm_num : 0 < 30)
        omega
    have hnb : n ≤ s + 30 := by
      dsimp [s]; split_ifs with h
      · omega
      · have hdm := Nat.div_add_mod (n - 10001) 30
        have hmod := Nat.mod_lt (n - 10001) (by norm_num : 0 < 30)
        omega
    have hmod_s : (s - 10000) % 30 = 0 := by
      dsimp [s]; split_ifs with h
      · norm_num
      · have hval : 10000 + (n - 10001) / 30 * 30 - 10000 = ((n - 10001) / 30) * 30 := by omega
        rw [hval]
        simpa [Nat.mul_comm] using Nat.mul_mod_right 30 ((n - 10001) / 30)
    have htrig : (decide (10000 ≤ s) && decide (s ≤ 339970) && decide ((s - 10000) % 30 = 0)) = true := by
      simp [hs1, hs2, hmod_s]
    have hcond := mid_chunks_ok_r8m3 s (by omega) htrig
    have hπs : (List.range (s + 1)).countP (fun a => 2 ≤ a && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599] : List ℕ).all (fun d => decide (a ≤ d) || decide (a % d ≠ 0))) = Nat.primeCounting s :=
      countP_e_eq_primeCounting_mid_r8m3 s (by omega)
    rw [hπs] at hcond
    have hblock : ((s + 30 : ℕ) : ℝ) / (Real.log ((s + 30 : ℕ) : ℝ) - 1) ≤ (Nat.primeCounting s : ℝ) :=
      finite_block_ineq_r8m3 s (Nat.primeCounting s) hs1 hcond
    have hfmono : (n : ℝ) / (Real.log (n : ℝ) - 1)
        ≤ ((s + 30 : ℕ) : ℝ) / (Real.log ((s + 30 : ℕ) : ℝ) - 1) := by
      have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hbR : (n : ℝ) ≤ ((s + 30 : ℕ) : ℝ) := by exact_mod_cast hnb
      exact f_mono_r8m3 hnR hbR
    have hpi_mono : (Nat.primeCounting s : ℝ) ≤ (Nat.primeCounting n : ℝ) := by
      exact_mod_cast Nat.monotone_primeCounting hs_n
    linarith
  · have hnT' : (340000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_of_not_ge hnT)
    have hnU : (n : ℝ) ≤ 1000000 := by exact_mod_cast hn1e6
    have hreal := pi_reals_lower_from_theta_r8m3 (n : ℝ) hnT' hnU (fun t ht4 htn => by
      have ht1e6 : t ≤ (10 ^ 6 : ℝ) := by
        have h : t ≤ 1000000 := le_trans htn hnU
        norm_num at h ⊢
        exact h
      exact theta_sqrt_lower_1e6_r8m3 t ht4 ht1e6)
    rw [Nat.floor_natCast] at hreal
    exact hreal

/-- LEAF: the upper-middle range step, namely the lower bound on `Nat.primeCounting` for all
integers from 1000000 through 1000000000. -/
theorem pi_lower_high :
    ∀ n : ℕ, 1000000 ≤ n → n ≤ 1000000000 →
      (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-- LEAF: the tail step, namely the lower bound on `Nat.primeCounting` for all integers at
least 1000000000. -/
theorem pi_lower_tail :
    ∀ n : ℕ, 1000000000 ≤ n →
      (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

/-- The four range steps assemble the full lower bound by cutting the integer line at
10000, 1000000 and 1000000000. -/
theorem dusart1999_pi_lower_split :
    ∀ n : ℕ, 5393 ≤ n → (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  intro n hn
  by_cases h1 : n ≤ 10000
  · exact pi_lower_low n hn h1
  · by_cases h2 : n ≤ 1000000
    · exact pi_lower_mid n (by omega) h2
    · by_cases h3 : n ≤ 1000000000
      · exact pi_lower_high n (by omega) h3
      · exact pi_lower_tail n (by omega)

end

end DecompF6289Task8572

end LeanLab.BS2022GRH
