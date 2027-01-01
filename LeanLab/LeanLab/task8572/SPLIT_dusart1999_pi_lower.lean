import LeanLab.task8572.DecompF6289R234

set_option maxRecDepth 1000000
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

/-- LEAF: the lower-middle range step, namely the lower bound on `Nat.primeCounting` for all
integers from 10000 through 1000000. -/
theorem pi_lower_mid :
    ∀ n : ℕ, 10000 ≤ n → n ≤ 1000000 →
      (n : ℝ) / (log (n : ℝ) - 1) ≤ (Nat.primeCounting n : ℝ) := by
  sorry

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
