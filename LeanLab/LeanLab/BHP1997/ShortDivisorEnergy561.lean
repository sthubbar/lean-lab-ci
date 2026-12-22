import Mathlib
import LeanLab.BHP1997.EnergyLogC165
import LeanLab.BHP1997.Route512Large

namespace LeanLab.BHP1997.Decomp561e

open Finset

private theorem divisors_card_prod_prime_powers (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (e : ℕ → ℕ) :
    (∏ p ∈ S, p ^ e p).divisors.card = ∏ p ∈ S, (e p + 1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    rw [Finset.prod_insert hpS, Finset.prod_insert hpS]
    have hp := hS p (Finset.mem_insert_self _ _)
    have hprime : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : (p ^ e p).Coprime (∏ q ∈ S, q ^ e q) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes hp (hprime q hq)).2
        (fun h => hpS (h ▸ hq)))
    rw [Nat.Coprime.card_divisors_mul hcop, ih hprime, Nat.divisors_prime_pow hp,
      Finset.card_map, Finset.card_range]

/-- P0069 page 9, the divisor moment before display 2.11.
Every positive integer has a divisor no larger than its square root whose
divisor count squared is at least half the original divisor count. -/
theorem small_divisor_card_domination561 {n : ℕ} (hn : n ≠ 0) :
    ∃ d : ℕ, d ∣ n ∧ d ^ 2 ≤ n ∧ n.divisors.card ≤ 2 * d.divisors.card ^ 2 := by
  classical
  let S := n.primeFactors
  let a := n.factorization
  let R := S.filter (fun p => a p = 1)
  have hRS : R ⊆ S := Finset.filter_subset _ _
  have hprime : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have haR : ∀ p ∈ R, a p = 1 := fun _ hp => (Finset.mem_filter.mp hp).2
  obtain ⟨J₁, hJ₁, hJ₁card⟩ := Finset.exists_subset_card_eq
    (s := R) (Nat.div_le_self R.card 2)
  let J₂ := R \ J₁
  have hJ₂ : J₂ ⊆ R := Finset.sdiff_subset
  have hJ₂card : J₂.card = R.card - J₁.card := Finset.card_sdiff_of_subset hJ₁
  let e₁ (p : ℕ) := if p ∈ R then if p ∈ J₁ then 1 else 0 else a p / 2
  let e₂ (p : ℕ) := if p ∈ R then if p ∈ J₂ then 1 else 0 else a p - a p / 2
  let d₁ := ∏ p ∈ S, p ^ e₁ p
  let d₂ := ∏ p ∈ S, p ^ e₂ p
  have hsplit (p : ℕ) : e₁ p + e₂ p = a p := by
    by_cases hpR : p ∈ R
    · by_cases hpJ : p ∈ J₁
      · simp [e₁, e₂, hpR, hpJ, J₂, haR p hpR]
      · simp [e₁, e₂, hpR, hpJ, J₂, haR p hpR]
    · simp only [e₁, e₂, hpR, ite_false]
      omega
  have hd : d₁ * d₂ = n := by
    change (∏ p ∈ S, p ^ e₁ p) * (∏ p ∈ S, p ^ e₂ p) = n
    rw [← Finset.prod_mul_distrib, Nat.prod_primeFactors_pow_factorization hn]
    exact Finset.prod_congr rfl fun p _ => by rw [← pow_add, hsplit]
  have hdom {J : Finset ℕ} (hJR : J ⊆ R) (hsize : R.card ≤ 2 * J.card + 1) (e : ℕ → ℕ)
      (heR : ∀ p ∈ R, e p = if p ∈ J then 1 else 0)
      (heLarge : ∀ p ∈ S \ R, a p / 2 ≤ e p) :
      n.divisors.card ≤ 2 * (∏ p ∈ S, p ^ e p).divisors.card ^ 2 := by
    have hprodR : (∏ p ∈ R, (a p + 1)) = 2 ^ R.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun p hp => by simp [haR p hp]
    have hprodJ : (∏ p ∈ J, (e p + 1)) = 2 ^ J.card := by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun p hp => by simp [heR p (hJR hp), hp]
    have hprodGap : (∏ p ∈ R \ J, (e p + 1)) = 1 :=
      Finset.prod_eq_one fun p hp => by
        obtain ⟨hpR, hpJ⟩ := Finset.mem_sdiff.mp hp
        simp [heR p hpR, hpJ]
    have hprodER : (∏ p ∈ R, (e p + 1)) = 2 ^ J.card := by
      rw [← Finset.prod_sdiff hJR, hprodGap, one_mul, hprodJ]
    have hout : (∏ p ∈ S \ R, (a p + 1)) ≤ (∏ p ∈ S \ R, (e p + 1)) ^ 2 := by
      rw [← Finset.prod_pow]
      apply Finset.prod_le_prod
      intro p hp
      obtain ⟨hpS, hpR⟩ := Finset.mem_sdiff.mp hp
      have ha₁ : a p ≠ 1 := fun h => hpR (Finset.mem_filter.mpr ⟨hpS, h⟩)
      by_cases ha₀ : a p = 0
      · rw [ha₀, zero_add]
        exact Nat.one_le_pow 2 _ (by omega)
      · have hhalf : 2 ≤ a p / 2 + 1 := by omega
        calc
          _ ≤ (a p / 2 + 1) * 2 := by omega
          _ ≤ (a p / 2 + 1) * (a p / 2 + 1) := Nat.mul_le_mul_left _ hhalf
          _ ≤ _ := by
            rw [pow_two]
            exact Nat.mul_le_mul (by have := heLarge p hp; omega)
              (by have := heLarge p hp; omega)
    have hpow : 2 ^ R.card ≤ 2 * (2 ^ J.card) ^ 2 := by
      calc
        _ ≤ 2 ^ (2 * J.card + 1) := Nat.pow_le_pow_right (by norm_num) hsize
        _ = _ := by rw [pow_succ, ← pow_mul]; simp only [mul_comm]
    rw [Nat.card_divisors hn, divisors_card_prod_prime_powers S hprime e]
    change (∏ p ∈ S, (a p + 1)) ≤ _
    rw [← Finset.prod_sdiff hRS (f := fun p => a p + 1),
      ← Finset.prod_sdiff hRS (f := fun p => e p + 1), hprodR, hprodER]
    exact (Nat.mul_le_mul hout hpow).trans_eq (by ring)
  have hd₁ : n.divisors.card ≤ 2 * d₁.divisors.card ^ 2 :=
    hdom hJ₁ (by omega) e₁ (fun p hp => by simp [e₁, hp])
      (fun p hp => by simp [e₁, (Finset.mem_sdiff.mp hp).2])
  have hd₂ : n.divisors.card ≤ 2 * d₂.divisors.card ^ 2 :=
    hdom hJ₂ (by omega) e₂ (fun p hp => by simp [e₂, hp])
      (fun p hp => by simp only [e₂, (Finset.mem_sdiff.mp hp).2, ite_false]; omega)
  rcases le_total d₁ d₂ with h | h
  · refine ⟨d₁, ⟨d₂, hd.symm⟩, ?_, hd₁⟩
    rw [pow_two, ← hd]
    exact Nat.mul_le_mul_left _ h
  · refine ⟨d₂, ⟨d₁, by rw [mul_comm, hd]⟩, ?_, hd₂⟩
    rw [pow_two, ← hd]
    exact Nat.mul_le_mul_right _ h

/-- P0069 page 9, the divisor moment before display 2.11.
If the interval length is at most twice H and the upper endpoint is at most H
squared, the integer divisor moment is bounded by H times a fixed logarithmic
power. The harmonic moment supplies the fixed power. -/
theorem divisor_moment_window561 (j : ℕ) {u v H : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (hH : 1 ≤ H) (hlen : v - u ≤ 2 * H) (hv : v ≤ H ^ 2) :
    (∑ n ∈ Ioc ⌊u⌋₊ ⌊v⌋₊, (n.divisors.card : ℝ) ^ j) ≤
      (3 * (2 : ℝ) ^ j) * H * (1 + Real.log (⌊H⌋₊ : ℕ)) ^ (2 ^ (2 * j)) := by
  classical
  let W := Ioc ⌊u⌋₊ ⌊v⌋₊
  let D := Icc 1 ⌊H⌋₊
  let f (d : ℕ) : ℝ := (d.divisors.card : ℝ) ^ (2 * j)
  have h0H : 0 ≤ H := zero_le_one.trans hH
  have hv0 : 0 ≤ v := hu.trans huv
  have hnrange : ∀ n ∈ W, 0 < n ∧ (n : ℝ) ≤ v := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp hn
    exact ⟨(Nat.zero_le _).trans_lt hn₁, (Nat.cast_le.mpr hn₂).trans (Nat.floor_le hv0)⟩
  have hmultiples (d : ℕ) (hd : d ∈ D) :
      ((W.filter (fun n => d ∣ n)).card : ℝ) ≤ 3 * H / (d : ℝ) := by
    obtain ⟨hd1, hdH⟩ := mem_Icc.mp hd
    have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hdH' : (d : ℝ) ≤ H := (Nat.cast_le.mpr hdH).trans (Nat.floor_le h0H)
    have hsub : W.filter (fun n => d ∣ n) ⊆
        (Icc ⌈u⌉₊ ⌊u + (v - u)⌋₊).filter (fun n => d ∣ n) := by
      intro n hn
      obtain ⟨hnW, hdn⟩ := mem_filter.mp hn
      obtain ⟨hn₁, hn₂⟩ := mem_Ioc.mp hnW
      have hnu : u ≤ (n : ℝ) := (Nat.lt_of_floor_lt hn₁).le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.ceil_le.mpr hnu, by simpa using hn₂⟩, hdn⟩
    have hcard : ((W.filter (fun n => d ∣ n)).card : ℝ) ≤ (v - u) / d + 1 :=
      (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans
        (Route512.card_multiples_le512 u (v - u) hu (sub_nonneg.mpr huv) d hd1)
    refine hcard.trans ?_
    rw [show (1 : ℝ) = (d : ℝ) / d from (div_self hd0.ne').symm, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hd0.le
  have hpoint (n : ℕ) (hn : n ∈ W) : (n.divisors.card : ℝ) ^ j ≤
      (2 : ℝ) ^ j * ∑ d ∈ D.filter (fun d => d ∣ n), f d := by
    obtain ⟨hn0, hnv⟩ := hnrange n hn
    obtain ⟨d, hdn, hdsq, hdiv⟩ := small_divisor_card_domination561 hn0.ne'
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn hn0
    have hdH : (d : ℝ) ≤ H := (sq_le_sq₀ (Nat.cast_nonneg d) h0H).mp
      ((show (d : ℝ) ^ 2 ≤ (n : ℝ) by exact_mod_cast hdsq).trans (hnv.trans hv))
    have hd : d ∈ D.filter (fun d => d ∣ n) :=
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, Nat.le_floor hdH⟩, hdn⟩
    have hdiv' : (n.divisors.card : ℝ) ≤ 2 * (d.divisors.card : ℝ) ^ 2 := by
      exact_mod_cast hdiv
    calc
      _ ≤ (2 * (d.divisors.card : ℝ) ^ 2) ^ j :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hdiv' j
      _ = (2 : ℝ) ^ j * f d := by rw [mul_pow, ← pow_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (single_le_sum (fun i _ => show 0 ≤ f i by positivity) hd) (by positivity)
  change ∑ n ∈ W, (n.divisors.card : ℝ) ^ j ≤ _
  calc
    _ ≤ ∑ n ∈ W, (2 : ℝ) ^ j * ∑ d ∈ D.filter (fun d => d ∣ n), f d :=
      sum_le_sum hpoint
    _ = (2 : ℝ) ^ j * ∑ d ∈ D, ((W.filter (fun n => d ∣ n)).card : ℝ) * f d := by
      rw [← Finset.mul_sum]
      congr 1
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ j * ∑ d ∈ D, (3 * H / (d : ℝ)) * f d :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun d hd =>
        mul_le_mul_of_nonneg_right (hmultiples d hd) (by positivity)) (by positivity)
    _ = (3 * (2 : ℝ) ^ j) * H * EnergyLogC165.harmonicDivisorMoment (2 * j) ⌊H⌋₊ := by
      have hsum : (∑ d ∈ D, (3 * H / (d : ℝ)) * f d) =
          (3 * H) * EnergyLogC165.harmonicDivisorMoment (2 * j) ⌊H⌋₊ := by
        rw [EnergyLogC165.harmonicDivisorMoment, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun d _ => by dsimp [f]; ring)
      rw [hsum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (EnergyLogC165.harmonicDivisorMoment_le _ _) (by positivity)

end LeanLab.BHP1997.Decomp561e
