import LeanLab.LiuWang2002.SPLIT_buthe2018_16
import LeanLab.BS2022GRH.SchoenfeldRW599bS76
import LeanLab.LiuWang2002.P2M655Core

open LeanLab.BS2022GRH.SchoenfeldRW599bS76
open LeanLab.LiuWang2002.P2M655.DusartCert

namespace LeanLab.LiuWang2002.RSMertensButhe1122

private lemma L_filter_eq_k7q2 :
    (L.filter (· ≤ 1426)) =
      (2 : ℕ) :: (LeanLab.LiuWang2002.P2M655.ThetaSieve.smallPrimes.filter (· ≤ 1426)) := by
  decide +kernel

private lemma mem_L_of_prime_le_k7q2 {p : ℕ} (hp : p.Prime) (hle : p ≤ 1426) : p ∈ L := by
  rcases hp.eq_two_or_odd' with h2 | hodd
  · subst h2
    have hmem : (2 : ℕ) ∈ L.filter (· ≤ 1426) := by
      rw [L_filter_eq_k7q2]
      exact List.mem_cons_self
    exact List.mem_of_mem_filter hmem
  · have hp3 : 3 ≤ p := hp.odd_iff.mp hodd
    have hsp : p ∈ LeanLab.LiuWang2002.P2M655.ThetaSieve.smallPrimes :=
      LeanLab.LiuWang2002.P2M655.ThetaSieve.smallPrimes_complete hp hp3 (by omega)
    have hmem : p ∈ L.filter (· ≤ 1426) := by
      rw [L_filter_eq_k7q2]
      refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hsp, ?_⟩)
      simp [hle]
    exact List.mem_of_mem_filter hmem

private lemma L_filter_toFinset_k7q2 :
    (L.filter (· ≤ 1426)).toFinset = Nat.primesLE 1426 := by
  ext p
  constructor
  · intro hp
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.2, L_prime p hp.1⟩
  · intro hp
    rw [Nat.mem_primesLE] at hp
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨mem_L_of_prime_le_k7q2 hp.2 hp.1, hp.1⟩

private lemma theta_1426_eq_logP_k7q2 :
    Chebyshev.theta ((1426 : ℕ) : ℝ) = Real.log (P 1426) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  unfold P
  push_cast
  rw [Real.log_prod]
  · rw [L_filter_toFinset_k7q2]
  · intro p hp
    simp only [List.mem_toFinset, List.mem_filter] at hp
    exact_mod_cast (L_prime p hp.1).ne_zero

private lemma theta_142699_100_eq_logP_k7q2 :
    Chebyshev.theta (142699 / 100 : ℝ) = Real.log (P 1426) := by
  rw [Chebyshev.theta_eq_theta_coe_floor]
  have hfloor : ⌊(142699 / 100 : ℝ)⌋₊ = 1426 := by norm_num
  rw [hfloor]
  exact theta_1426_eq_logP_k7q2

set_option maxRecDepth 20000 in
private lemma theta_142699_100_le_k7q2 :
    Chebyshev.theta (142699 / 100 : ℝ) ≤ 1352.83 := by
  rw [theta_142699_100_eq_logP_k7q2]
  have hred : redOK (P 1426) 1 1951 = true := by decide +kernel
  have hb := (log_bounds (10 ^ 14) (P 1426) 1 1951 hred).2
  have hhi : (logHi 100000000000000 (P 1426) 1 1951 : ℕ) ≤ 135283000000000000 := by
    decide +kernel
  have hhiR : ((logHi 100000000000000 (P 1426) 1 1951 : ℕ) : ℝ) ≤ 135283000000000000 := by
    exact_mod_cast hhi
  norm_num only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, div_one] at hb
  linarith [hb, hhiR]

theorem not_buthe2018_16_small :
    ¬ (type_of% @LeanLab.LiuWang2002.RSMertensButhe1122.buthe2018_16_small) := by
  intro h
  have hle := h (142699 / 100 : ℝ) (by norm_num) (by norm_num)
  have htheta := theta_142699_100_le_k7q2
  have hsqrt : √(142699 / 100 : ℝ) < 38 := by
    rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 38)]
    norm_num
  have hb : 1.95 * √(142699 / 100 : ℝ) < 74.16 := by
    nlinarith [hsqrt, Real.sqrt_nonneg (142699 / 100 : ℝ)]
  have hx : (142699 / 100 : ℝ) - 1352.83 = 74.16 := by norm_num
  linarith

end LeanLab.LiuWang2002.RSMertensButhe1122
