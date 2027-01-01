/-
Split of the sealed leaf schoenfeld_psi of Zinoviev1997/Decomp575c into four interval
leaves and an assembly with no sorry. The lower three leaves are bounded interval
estimates on 75 < x <= 100, 100 < x <= 1000 and 1000 < x <= 10000, each finite in terms
of the integer blocks of the step function psi. The fourth leaf is the analytic tail
estimate under GRH on x >= 10000. The assembly is a case split over the four intervals.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Zinoviev1997.Decomp575c

namespace LeanLab.Zinoviev1997.Decomp575c
open LeanLab.Zinoviev1997.State1546 ArithmeticFunction

set_option maxRecDepth 50000
set_option maxHeartbeats 0

/-! ### Finite range certificate helpers -/

private theorem lcmUpto_succ_z4v9c (m : ℕ) :
    Nat.lcmUpto (m + 1) = Nat.lcm (Nat.lcmUpto m) (m + 1) := by
  unfold Nat.lcmUpto
  have hset : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hset, Finset.lcm_insert]
  exact Nat.lcm_comm _ _

private theorem step_bound_z4v9c {l p k n : ℕ} (hn : 0 < n)
    (hp : p = 2 ^ k) (hl1 : p ≤ l) (hl2 : l < 2 * p) :
    p * 2 ^ ((Nat.lcm l n) / p).log2 = 2 ^ (k + ((Nat.lcm l n) / p).log2) ∧
      p * 2 ^ ((Nat.lcm l n) / p).log2 ≤ Nat.lcm l n ∧
      Nat.lcm l n < 2 * (p * 2 ^ ((Nat.lcm l n) / p).log2) := by
  set L := Nat.lcm l n with hL
  set d := (L / p).log2 with hd
  have hLle : l ≤ L := Nat.le_lcm_left l hn
  have hp0 : 0 < p := by rw [hp]; positivity
  have hq1 : 0 < L / p := Nat.div_pos (Nat.le_trans hl1 hLle) hp0
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, Nat.pow_add]
  · have hle : 2 ^ d ≤ L / p := Nat.log2_self_le (Nat.ne_of_gt hq1)
    have hm := Nat.mul_le_mul_left p hle
    have hdiv : p * (L / p) ≤ L := Nat.mul_div_le L p
    exact hm.trans hdiv
  · have hqlt : L / p < 2 ^ (d + 1) := Nat.lt_log2_self
    have hqle : L / p + 1 ≤ 2 ^ (d + 1) := Nat.succ_le_of_lt hqlt
    have hLlt : L < p * (L / p + 1) := by
      have hdecomp : p * (L / p) + L % p = L := Nat.div_add_mod L p
      have hmod : L % p < p := Nat.mod_lt L hp0
      calc L = p * (L / p) + L % p := hdecomp.symm
        _ < p * (L / p) + p := Nat.add_lt_add_left hmod _
        _ = p * (L / p + 1) := by ring
    have hmul : p * (L / p + 1) ≤ p * 2 ^ (d + 1) := Nat.mul_le_mul_left p hqle
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; ring
    calc L < p * (L / p + 1) := hLlt
      _ ≤ p * 2 ^ (d + 1) := hmul
      _ = 2 * (p * 2 ^ d) := by rw [hpow]; ring

private theorem foldl_cert_sound_z4v9c
    (P : ℕ → ℕ → ℕ → Bool)
    (step : ℕ × ℕ × ℕ × Bool → ℕ → ℕ × ℕ × ℕ × Bool)
    (hstep : ∀ (acc : ℕ × ℕ × ℕ × Bool) (n : ℕ), 0 < n →
       acc.2.1 = 2 ^ acc.2.2.1 → acc.2.1 ≤ acc.1 → acc.1 < 2 * acc.2.1 →
       step acc n = (Nat.lcm acc.1 n,
                     acc.2.1 * 2 ^ ((Nat.lcm acc.1 n / acc.2.1).log2),
                     acc.2.2.1 + (Nat.lcm acc.1 n / acc.2.1).log2,
                     acc.2.2.2 && P n (Nat.lcm acc.1 n) (acc.2.2.1 + (Nat.lcm acc.1 n / acc.2.1).log2))) :
    ∀ (m klen p0 k0 : ℕ) (b0 : Bool), 0 < m →
      p0 = 2 ^ k0 → p0 ≤ Nat.lcmUpto m → Nat.lcmUpto m < 2 * p0 →
      let res := (List.range' (m + 1) klen).foldl step (Nat.lcmUpto m, p0, k0, b0)
      res.1 = Nat.lcmUpto (m + klen) ∧
        res.2.1 = 2 ^ res.2.2.1 ∧ res.2.1 ≤ res.1 ∧ res.1 < 2 * res.2.1 ∧
        (res.2.2.2 = true → b0 = true ∧
          ∀ j, j < klen → ∃ pj kj, pj = 2 ^ kj ∧ pj ≤ Nat.lcmUpto (m + 1 + j) ∧
            Nat.lcmUpto (m + 1 + j) < 2 * pj ∧
            P (m + 1 + j) (Nat.lcmUpto (m + 1 + j)) kj = true) := by
  intro m klen p0 k0 b0 hm hp0 hp1 hp2
  induction klen generalizing m p0 k0 b0 with
  | zero =>
    dsimp only [List.range'_zero, List.foldl_nil, Nat.add_zero]
    refine ⟨rfl, hp0, hp1, hp2, ?_⟩
    intro h
    exact ⟨h, by omega⟩
  | succ klen ih =>
    rw [List.range'_succ, List.foldl_cons]
    let n0 := m + 1
    have hn0 : 0 < n0 := by omega
    have hs1 : step (Nat.lcmUpto m, p0, k0, b0) n0 =
        (Nat.lcmUpto n0,
         p0 * 2 ^ ((Nat.lcmUpto n0 / p0).log2),
         k0 + (Nat.lcmUpto n0 / p0).log2,
         b0 && P n0 (Nat.lcmUpto n0) (k0 + (Nat.lcmUpto n0 / p0).log2)) := by
      rw [hstep _ _ hn0 hp0 hp1 hp2]
      simp only [n0, ← lcmUpto_succ_z4v9c m]
    rw [hs1]
    have hb := step_bound_z4v9c (l := Nat.lcmUpto m) (p := p0) (k := k0) (n := n0)
      hn0 hp0 hp1 hp2
    simp only [n0, ← lcmUpto_succ_z4v9c m] at hb
    have hih := ih (m + 1) (p0 * 2 ^ ((Nat.lcmUpto (m + 1) / p0).log2))
      (k0 + (Nat.lcmUpto (m + 1) / p0).log2)
      (b0 && P (m + 1) (Nat.lcmUpto (m + 1)) (k0 + (Nat.lcmUpto (m + 1) / p0).log2))
      (by omega) hb.1 hb.2.1 hb.2.2
    dsimp only at hih
    obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := hih
    refine ⟨?_, hi2, hi3, hi4, ?_⟩
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi1
    · intro hfinal
      obtain ⟨hb1, htail⟩ := hi5 hfinal
      obtain ⟨hb0, hPf⟩ := Bool.and_eq_true_iff.mp hb1
      refine ⟨hb0, ?_⟩
      intro j hj
      cases j with
      | zero =>
        refine ⟨p0 * 2 ^ ((Nat.lcmUpto (m + 1) / p0).log2),
          k0 + (Nat.lcmUpto (m + 1) / p0).log2, hb.1, hb.2.1, hb.2.2, ?_⟩
        simpa using hPf
      | succ j =>
        have hj' : j < klen := by omega
        obtain ⟨pj, kj, hpj, hle, hlt, hP⟩ := htail j hj'
        have hidx : m + 1 + (j + 1) = m + 1 + 1 + j := by omega
        refine ⟨pj, kj, hpj, ?_, ?_, ?_⟩
        · rw [hidx]; exact hle
        · rw [hidx]; exact hlt
        · rw [hidx]; exact hP

private theorem psi_window_bound_z4v9c (x : ℝ) (hx : 73 < x) (hxt : x < 10001) :
    |Chebyshev.psi x - x| ≤
      (((if (⌊x⌋₊) < 90 then 6000000000
        else if (⌊x⌋₊) < 140 then 7600000000
        else (⌊x⌋₊).sqrt * ((⌊x⌋₊).log2 * 693147180) ^ 2 / (8 * 31416 * 100000) : ℕ) : ℝ) /
        1000000000) := by
  let n := ⌊x⌋₊
  change |Chebyshev.psi x - x| ≤
    (((if n < 90 then 6000000000
      else if n < 140 then 7600000000
      else n.sqrt * (n.log2 * 693147180) ^ 2 / (8 * 31416 * 100000) : ℕ) : ℝ) /
      1000000000)
  have hx0 : 0 ≤ x := by linarith
  have hn : 73 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hnt : n ≤ 10000 := by
    have h := (Nat.floor_lt' (by norm_num : (10001 : ℕ) ≠ 0)).2 (by exact_mod_cast hxt)
    change ⌊x⌋₊ < 10001 at h
    omega
  let P : ℕ → ℕ → ℕ → Bool := fun n l k => decide (
    (n + 1) * 1000000000 ≤ k * 693147180 +
      (if n < 90 then 6000000000
       else if n < 140 then 7600000000
       else n.sqrt * (n.log2 * 693147180) ^ 2 / (8 * 31416 * 100000)) ∧
    (k + 1) * 693147181 ≤ n * 1000000000 +
      (if n < 90 then 6000000000
       else if n < 140 then 7600000000
       else n.sqrt * (n.log2 * 693147180) ^ 2 / (8 * 31416 * 100000)))
  let step : ℕ × ℕ × ℕ × Bool → ℕ → ℕ × ℕ × ℕ × Bool := fun acc n =>
    let l' := Nat.lcm acc.1 n
    let d := (l' / acc.2.1).log2
    (l', acc.2.1 * 2 ^ d, acc.2.2.1 + d, acc.2.2.2 && P n l' (acc.2.2.1 + d))
  have hstep : ∀ (acc : ℕ × ℕ × ℕ × Bool) (n : ℕ), 0 < n →
       acc.2.1 = 2 ^ acc.2.2.1 → acc.2.1 ≤ acc.1 → acc.1 < 2 * acc.2.1 →
       step acc n = (Nat.lcm acc.1 n,
                     acc.2.1 * 2 ^ ((Nat.lcm acc.1 n / acc.2.1).log2),
                     acc.2.2.1 + (Nat.lcm acc.1 n / acc.2.1).log2,
                     acc.2.2.2 && P n (Nat.lcm acc.1 n) (acc.2.2.1 + (Nat.lcm acc.1 n / acc.2.1).log2)) := by
    intro acc n _ _ _ _
    rfl
  have hinv1 : 2 ^ (Nat.lcmUpto 72).log2 ≤ Nat.lcmUpto 72 :=
    Nat.log2_self_le (Nat.lcmUpto_ne_zero 72)
  have hinv2 : Nat.lcmUpto 72 < 2 * 2 ^ (Nat.lcmUpto 72).log2 := by
    calc Nat.lcmUpto 72 < 2 ^ ((Nat.lcmUpto 72).log2 + 1) := Nat.lt_log2_self
      _ = 2 * 2 ^ (Nat.lcmUpto 72).log2 := by rw [Nat.pow_succ, Nat.mul_comm]
  have hcert_local :
      ((List.range' (72 + 1) 9928).foldl step
        (Nat.lcmUpto 72, 2 ^ (Nat.lcmUpto 72).log2, (Nat.lcmUpto 72).log2, true)).2.2.2 =
        true := by
    decide +kernel
  have hcs := foldl_cert_sound_z4v9c P step hstep 72 9928
    (2 ^ (Nat.lcmUpto 72).log2) ((Nat.lcmUpto 72).log2) true (by norm_num) rfl hinv1 hinv2
  obtain ⟨hcs1, hcs2, hcs3, hcs4, hcs5⟩ := hcs
  have hcert := hcs5 hcert_local
  have hj : n - 73 < 9928 := by omega
  obtain ⟨pj, kj, hpj, hple, hplt, hPk⟩ := hcert.2 (n - 73) hj
  have hidx : 72 + 1 + (n - 73) = n := by omega
  rw [hidx] at hple hplt hPk
  dsimp only [P] at hPk
  obtain ⟨hc1, hc2⟩ := of_decide_eq_true hPk
  have hkj0 : 0 ≤ (kj : ℝ) := Nat.cast_nonneg _
  have hlo : (kj : ℝ) * Real.log 2 ≥ (kj : ℝ) * 0.693147180 :=
    mul_le_mul_of_nonneg_left
      (show (0.693147180 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hkj0
  have hloglo := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ kj)
    (by exact_mod_cast (by rw [← hpj]; exact hple) : (2 : ℝ) ^ kj ≤ n.lcmUpto)
  rw [Real.log_pow] at hloglo
  have huppow : n.lcmUpto ≤ 2 ^ (kj + 1) := by
    have hlt := hplt
    rw [hpj] at hlt
    calc n.lcmUpto ≤ 2 * 2 ^ kj := Nat.le_of_lt hlt
      _ = 2 ^ (kj + 1) := by rw [Nat.pow_succ]; ring
  have hloghi := Real.log_le_log (by exact_mod_cast Nat.lcmUpto_pos n : (0 : ℝ) < n.lcmUpto)
    (by exact_mod_cast huppow : (n.lcmUpto : ℝ) ≤ 2 ^ (kj + 1))
  rw [Real.log_pow] at hloghi
  have hL := mul_le_mul_of_nonneg_left
    (show (0.693147180 : ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) hkj0
  have hU := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show (0 : ℝ) ≤ (kj : ℝ) + 1 by positivity)
  have hψ : Chebyshev.psi x = Real.log (n.lcmUpto : ℝ) := by
    rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have hnlo : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hnhi : x < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hψ, abs_le]
  push_cast at hloghi
  norm_num at hloglo hloghi hL hU ⊢
  constructor
  · -- lower bound on psi from hc1
    have hc1' : ((n : ℝ) + 1) * 1000000000 ≤ (kj : ℝ) * 693147180 +
        ((if n < 90 then 6000000000
          else if n < 140 then 7600000000
          else n.sqrt * (n.log2 * 693147180) ^ 2 / (8 * 31416 * 100000) : ℕ) : ℝ) := by
      exact_mod_cast hc1
    push_cast at hc1'
    norm_num at hc1'
    linarith only [hc1', hloglo, hL, hnhi]
  · -- upper bound on psi from hc2
    have hc2' : ((kj : ℝ) + 1) * 693147181 ≤ (n : ℝ) * 1000000000 +
        ((if n < 90 then 6000000000
          else if n < 140 then 7600000000
          else n.sqrt * (n.log2 * 693147180) ^ 2 / (8 * 31416 * 100000) : ℕ) : ℝ) := by
      exact_mod_cast hc2
    push_cast at hc2'
    norm_num at hc2'
    linarith only [hc2', hloghi, hU, hnlo]

private theorem psi_band_z4v9c (x : ℝ) (hx : 73 < x) (hxt : x < 10001) :
    |Chebyshev.psi x - x| ≤ 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
  have hψ := psi_window_bound_z4v9c x hx hxt
  let n := ⌊x⌋₊
  change |Chebyshev.psi x - x| ≤
    (((if n < 90 then 6000000000
      else if n < 140 then 7600000000
      else n.sqrt * (n.log2 * 693147180) ^ 2 / (8 * 31416 * 100000) : ℕ) : ℝ) /
      1000000000) at hψ
  have hn : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hπ : 8 * Real.pi ≤ 8 * (3.1416 : ℝ) := by linarith [Real.pi_lt_d4]
  have hCompare (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
      (ha : a ≤ Real.sqrt x) (hb : b ≤ Real.log x) :
      a * b ^ 2 / (8 * 3.1416) ≤ Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by
    have hprod := mul_le_mul ha (pow_le_pow_left₀ hb0 hb 2) (sq_nonneg _) (Real.sqrt_nonneg x)
    exact (div_le_div_of_nonneg_right hprod (by norm_num)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hπ)
  have hbound :
      (((if n < 90 then 6000000000
        else if n < 140 then 7600000000
        else n.sqrt * (n.log2 * 693147180) ^ 2 / (8 * 31416 * 100000) : ℕ) : ℝ) /
        1000000000) ≤ Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := by
    by_cases h90 : n < 90
    · have hroot : (8.5 : ℝ) ≤ Real.sqrt x :=
        (Real.le_sqrt (by norm_num) (by linarith)).2 (by norm_num; linarith)
      have hL : (4.25 : ℝ) ≤ Real.log x := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 72) (by linarith : (72 : ℝ) ≤ x)
        rw [show (72 : ℝ) = 2 ^ 3 * 3 ^ 2 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
        norm_num at h
        linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
      rw [ite_eq_left h90]
      exact (by norm_num : ((6000000000 : ℕ) : ℝ) / 1000000000 ≤
        8.5 * 4.25 ^ 2 / (8 * 3.1416)).trans (hCompare 8.5 4.25 (by norm_num) (by norm_num) hroot hL)
    by_cases h140 : n < 140
    · have hx90 : (90 : ℝ) ≤ x := (by exact_mod_cast (show 90 ≤ n by omega) : (90 : ℝ) ≤ n).trans hn
      have hroot : (9.48 : ℝ) ≤ Real.sqrt x :=
        (Real.le_sqrt (by norm_num) (by linarith)).2 (by norm_num; linarith)
      have hL : (4.49 : ℝ) ≤ Real.log x := by
        have h := Real.log_le_log (by norm_num : (0 : ℝ) < 90) hx90
        have hq := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 10 / 9)
        rw [show (90 : ℝ) = 3 ^ 4 * (10 / 9) by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h
        norm_num at h hq
        linarith [Real.log_three_gt_d9]
      rw [ite_eq_right h90, ite_eq_left h140]
      exact (by norm_num : ((7600000000 : ℕ) : ℝ) / 1000000000 ≤
        9.48 * 4.49 ^ 2 / (8 * 3.1416)).trans (hCompare 9.48 4.49 (by norm_num) (by norm_num) hroot hL)
    · have hn0 : n ≠ 0 := by omega
      have hroot : (n.sqrt : ℝ) ≤ Real.sqrt x := by
        apply (Real.le_sqrt (by positivity) (by linarith)).2
        exact (by exact_mod_cast Nat.sqrt_le' n : (n.sqrt : ℝ) ^ 2 ≤ n).trans hn
      have hlog2 := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ n.log2)
        ((by exact_mod_cast Nat.log2_self_le hn0 : (2 : ℝ) ^ n.log2 ≤ n).trans hn)
      rw [Real.log_pow] at hlog2
      have hL : (n.log2 : ℝ) * 0.693147180 ≤ Real.log x :=
        (mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg _)).trans hlog2
      rw [ite_eq_right h90, ite_eq_right h140]
      calc
        _ ≤ (((n.sqrt : ℝ) * ((n.log2 : ℝ) * 693147180) ^ 2) / (8 * 31416 * 100000)) /
            1000000000 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact_mod_cast (Nat.cast_div_le (α := ℝ) (m := n.sqrt * (n.log2 * 693147180) ^ 2)
            (n := 8 * 31416 * 100000))
        _ = (n.sqrt : ℝ) * ((n.log2 : ℝ) * 0.693147180) ^ 2 / (8 * 3.1416) := by ring
        _ ≤ _ := hCompare _ _ (by positivity) (by positivity) hroot hL
  calc |Chebyshev.psi x - x| ≤ Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi) := hψ.trans hbound
    _ = 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring

/-- LEAF: first bounded interval step of the psi error estimate. On the initial interval
75 < x <= 100 the inequality is checked on the finitely many integer blocks of the step
function psi, with the tightest block near 96 and 97. No analytic input is used here. -/
theorem schoenfeld_psi_low_band {x : ℝ} (hx : 75 < x) (hx100 : x ≤ 100) :
    |Chebyshev.psi x - x| ≤ 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
  exact psi_band_z4v9c x (by linarith) (by linarith)

/-- LEAF: second bounded interval step of the psi error estimate. On the interval
100 < x <= 1000 the same inequality is checked on the finitely many integer blocks of
psi after the tightest low block and before the scale of one thousand. -/
theorem schoenfeld_psi_mid_band {x : ℝ} (hx : 100 < x) (hx1000 : x ≤ 1000) :
    |Chebyshev.psi x - x| ≤ 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
  exact psi_band_z4v9c x (by linarith) (by linarith)

/-- LEAF: third bounded interval step of the psi error estimate. On the interval
1000 < x <= 10000 the same inequality is checked on the finitely many integer blocks of
psi before the analytic tail takes over at ten thousand. -/
theorem schoenfeld_psi_high_band {x : ℝ} (hx : 1000 < x) (hx10000 : x ≤ 10000) :
    |Chebyshev.psi x - x| ≤ 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
  exact psi_band_z4v9c x (by linarith) (by linarith)

/-- LEAF: asymptotic tail step of the psi error estimate. Under GRH and for x >= 10000,
the explicit formula for psi bounds the zero sum and the elementary terms jointly by the
square root x log squared x divided by eight pi term. This is the analytic step carrying
the full constant on the unbounded range. -/
theorem schoenfeld_psi_tail (hG : LeanLab.DERZ1997.GRH) {x : ℝ} (hx : 10000 ≤ x) :
    |Chebyshev.psi x - x| ≤ 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
  sorry

/-- Assembly of the four interval leaves into the full psi error bound. -/
theorem schoenfeld_psi_split (hG : LeanLab.DERZ1997.GRH) {x : ℝ} (hx : 75 < x) :
    |Chebyshev.psi x - x| ≤ 1 / (8 * Real.pi) * Real.sqrt x * Real.log x ^ 2 := by
  by_cases h1 : x ≤ 100
  · exact schoenfeld_psi_low_band hx h1
  · have hx100 : 100 < x := lt_of_not_ge h1
    by_cases h2 : x ≤ 1000
    · exact schoenfeld_psi_mid_band hx100 h2
    · have hx1000 : 1000 < x := lt_of_not_ge h2
      by_cases h3 : x ≤ 10000
      · exact schoenfeld_psi_high_band hx1000 h3
      · have hx10000 : 10000 ≤ x := le_of_not_ge h3
        exact schoenfeld_psi_tail hG hx10000

end LeanLab.Zinoviev1997.Decomp575c
