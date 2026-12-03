/-
Split of the OPEN leaf `leaf_err_rearrange` of SPLIT_Decomp409b.lean, P0069 page 27,
display (4.13), first inequality. The statement is restated verbatim in
`leaf_err_rearrange_of_leaves`.

The split follows the proof described in the leaf's doc comment.
Leaf 1, the sum swap and interval count: the sum of c double prime over I1 is a sum over m, n
and d of |a_m b_n| times the number of k in I1 divisible by mnd, at most y1/(mnd) + 2.
Leaf 2, the harmonic weight sums: the sums over m ~ M of |a_m|/m and over n ~ N of |b_n|/n
have product at most L^K, from the bound of tau(m)^B/m summed over m up to 2M.
Leaf 3, the remainder size: the plain weight sums times the number of d below gamma w
are O(x^0.96) under (4.8) or (4.9) once epsilon is small.
The assembly is proved. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BakerHarmanPintz1997.Decomp409b
set_option maxHeartbeats 1000000

noncomputable section
namespace LeanLab.BakerHarmanPintz1997.Decomp409b
open Finset Filter Topology Decomp1518
attribute [local instance] Classical.propDecidable

/-! ### Private helper lemmas transplanted verbatim from the in-tree
`LeanLab/BakerHarmanPintz1997/SPLIT_leaf_err_rearrange.lean` (main, sorry-free),
where they carry the same names and are used by that file's `leaf_err_count`,
`leaf_err_main` and `leaf_err_remainder`, which prove the same display (4.13).
Credit to that file. -/

/-! ### Private helpers for `leaf_err_count` -/

/-- The number of multiples of `q` in a natural interval, in closed form. -/
private lemma card_multiples (A B q : ℕ) (hq : 0 < q) :
    #((Ioc A B).filter (fun k => q ∣ k)) = B / q - A / q := by
  classical
  calc #((Ioc A B).filter (fun k => q ∣ k)) = #(Ioc (A / q) (B / q)) := by
        apply Finset.card_bij (fun k _ => k / q)
        · intro k hk
          obtain ⟨hk, hd⟩ := Finset.mem_filter.mp hk
          obtain ⟨hAk, hkB⟩ := Finset.mem_Ioc.mp hk
          exact Finset.mem_Ioc.mpr
            ⟨(Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.div_mul_cancel hd]; exact hAk),
             Nat.div_le_div_right hkB⟩
        · intro k hk l hl hkl
          have hkq := Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
          have hlq := Nat.div_mul_cancel (Finset.mem_filter.mp hl).2
          exact hkq.symm.trans ((congrArg (fun t => t * q) hkl).trans hlq)
        · intro j hj
          obtain ⟨hAj, hjB⟩ := Finset.mem_Ioc.mp hj
          exact ⟨j * q, Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr
              ⟨(Nat.div_lt_iff_lt_mul hq).mp hAj,
               (Nat.le_div_iff_mul_le hq).mp hjB⟩, dvd_mul_left q j⟩,
            Nat.mul_div_cancel j hq⟩
    _ = B / q - A / q := Nat.card_Ioc _ _

/-- The number of multiples of `t` in `Ioc A B`, bounded by the length over `t` plus one. -/
private lemma card_multiples_le (A B t : ℕ) (ht : 0 < t) :
    (#((Ioc A B).filter (fun k => t ∣ k)) : ℝ) ≤ ((B - A : ℕ) : ℝ) / (t : ℝ) + 1 := by
  classical
  by_cases hAB : A ≤ B
  · have hle : A / t ≤ B / t := Nat.div_le_div_right hAB
    have hcard : #((Ioc A B).filter (fun k => t ∣ k)) = B / t - A / t :=
      card_multiples A B t ht
    have hmod : (A : ℝ) = ((A / t : ℕ) : ℝ) * (t : ℝ) + ((A % t : ℕ) : ℝ) := by
      have h := Nat.div_add_mod A t
      have hh : A / t * t + A % t = A := by
        rw [Nat.mul_comm (A / t) t]; exact h
      have hc : ((A / t * t + A % t : ℕ) : ℝ) = (A : ℝ) := by rw [hh]
      push_cast at hc
      linarith
    have hmodlt : ((A % t : ℕ) : ℝ) < (t : ℝ) := by exact_mod_cast Nat.mod_lt A ht
    have ht0 : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hA : (A : ℝ) / (t : ℝ) < ((A / t : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ ht0]
      nlinarith
    have hB : ((B / t : ℕ) : ℝ) ≤ (B : ℝ) / (t : ℝ) := Nat.cast_div_le
    have hcast : ((B / t - A / t : ℕ) : ℝ) =
        ((B / t : ℕ) : ℝ) - ((A / t : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]
    have hsub : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ) := by rw [Nat.cast_sub hAB]
    have hkey : (B : ℝ) / (t : ℝ) - (A : ℝ) / (t : ℝ) = ((B - A : ℕ) : ℝ) / (t : ℝ) := by
      rw [hsub]
      field_simp
    rw [hcard, hcast]
    linarith [hA, hB, hkey]
  · have hAB' : B ≤ A := by omega
    have hB0 : B - A = 0 := Nat.sub_eq_zero_of_le hAB'
    have hempty : Ioc A B = ∅ := Finset.Ioc_eq_empty_of_le hAB'
    rw [hempty, hB0]
    simp

/-- `psiErr`, written as the indicator sum over the divisor window of `siftingProduct w`. -/
private lemma psiErr_eq_sum (l : ℕ) (w γ : ℝ) :
    psiErr l w γ = ∑ d ∈ (siftingProduct w).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w), (if d ∣ l then (1 : ℝ) else 0) := by
  classical
  have hfil : ((siftingProduct w).divisors.filter
        (fun d => d ∣ l ∧ γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w))
      = ((siftingProduct w).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)).filter (fun d => d ∣ l) := by
    rw [Finset.filter_filter]
    exact Finset.filter_congr fun d _ => by tauto
  rw [psiErr, hfil, Finset.natCast_card_filter]

/-- The divisor window sum over the cast real divisors equals the sum over the natural divisors. -/
private lemma Dcast_sum (w γ : ℝ) (g : ℝ → ℝ) :
    (∑ d ∈ (do let a ← (siftingProduct w).divisors; pure (↑a : ℝ)).filter
        (fun d : ℝ => γ ≤ d ∧ d < γ * w), g d)
      = ∑ k ∈ (siftingProduct w).divisors.filter (fun k : ℕ => γ ≤ (k:ℝ) ∧ (k:ℝ) < γ * w),
          g (k:ℝ) := by
  have hf : ((do let a ← (siftingProduct w).divisors; pure (↑a : ℝ)).filter
      (fun d : ℝ => γ ≤ d ∧ d < γ * w))
      = ((siftingProduct w).divisors.filter (fun k : ℕ => γ ≤ (k:ℝ) ∧ (k:ℝ) < γ * w)).image
          (fun k : ℕ => (k:ℝ)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_image, Finset.bind_def, Finset.mem_sup]
    constructor
    · rintro ⟨⟨i, hi, hdi⟩, h1, h2⟩
      have hds : d = (i : ℝ) := by simpa using hdi
      subst hds
      exact ⟨i, ⟨hi, h1, h2⟩, rfl⟩
    · rintro ⟨a, ⟨ha, h1, h2⟩, rfl⟩
      exact ⟨⟨a, ha, by simp⟩, h1, h2⟩
  rw [hf, Finset.sum_image]
  intro x _ y _ hxy
  exact Nat.cast_injective hxy

/-- For fixed `m`, `n`: the sum over `k` of the error coefficients is the sum over the window
divisors `d` of the number of multiples of `m n d` in the interval. -/
private lemma err_count_inner (a b : ℕ → ℂ) (w γ x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x)
    (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∑ k ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊,
        (if m * n ∣ k then ‖a m‖ * ‖b n‖ * psiErr (k / (m * n)) w γ else 0) ≤
      ∑ d ∈ (siftingProduct w).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
        ‖a m‖ * ‖b n‖ * (y / ((m : ℝ) * n * d) + 2) := by
  classical
  have hfac1 : ∑ k ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊,
        (if m * n ∣ k then ‖a m‖ * ‖b n‖ * psiErr (k / (m * n)) w γ else 0)
      = ‖a m‖ * ‖b n‖ * ∑ k ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊,
        (if m * n ∣ k then psiErr (k / (m * n)) w γ else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by by_cases h : m * n ∣ k <;> simp [h]
  have hfac2 : ∑ d ∈ (siftingProduct w).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
        ‖a m‖ * ‖b n‖ * (y / ((m : ℝ) * n * d) + 2)
      = ‖a m‖ * ‖b n‖ * ∑ d ∈ (siftingProduct w).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
          (y / ((m : ℝ) * n * d) + 2) := by
    rw [Finset.mul_sum]
  rw [hfac1, hfac2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hstep : ∑ k ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊,
        (if m * n ∣ k then psiErr (k / (m * n)) w γ else 0)
      = ∑ d ∈ (siftingProduct w).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
          (#((Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun k => m * n * d ∣ k)) : ℝ) := by
    calc ∑ k ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊, (if m * n ∣ k then psiErr (k / (m * n)) w γ else 0)
        = ∑ k ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊, ∑ d ∈ (siftingProduct w).divisors.filter
            (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
            (if (m * n ∣ k ∧ d ∣ k / (m * n)) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [psiErr_eq_sum]
          by_cases h : m * n ∣ k
          · simp only [h, if_true, if_pos, true_and]
          · simp only [h, if_false, if_neg, false_and, Finset.sum_const_zero]
      _ = ∑ d ∈ (siftingProduct w).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
            ∑ k ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊,
              (if (m * n ∣ k ∧ d ∣ k / (m * n)) then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ d ∈ (siftingProduct w).divisors.filter (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
          (#((Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun k => m * n * d ∣ k)) : ℝ) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          have hdvd : ∀ k : ℕ, (m * n ∣ k ∧ d ∣ k / (m * n)) ↔ (m * n * d ∣ k) := by
            intro k
            constructor
            · rintro ⟨hmn, ⟨q, hq⟩⟩
              refine ⟨q, ?_⟩
              have hk : k = m * n * (k / (m * n)) := (Nat.mul_div_cancel' hmn).symm
              rw [hk, hq]
              ring
            · rintro ⟨q, hq⟩
              have hk : k = (m * n) * (d * q) := by rw [hq]; ring
              refine ⟨⟨d * q, hk⟩, ⟨q, ?_⟩⟩
              rw [hq, show m * n * d * q = (d * q) * (m * n) by ring,
                Nat.mul_div_cancel _ (by positivity)]
          calc ∑ k ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊,
                (if (m * n ∣ k ∧ d ∣ k / (m * n)) then (1 : ℝ) else 0)
              = ∑ k ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊,
                (if (m * n * d ∣ k) then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases h : m * n * d ∣ k
                · rw [if_pos h, if_pos ((hdvd k).2 h)]
                · rw [if_neg h]
                  by_cases h2 : (m * n ∣ k ∧ d ∣ k / (m * n))
                  · exact absurd ((hdvd k).1 h2) h
                  · rw [if_neg h2]
            _ = (#((Ioc ⌊x - y⌋₊ ⌊x⌋₊).filter (fun k => m * n * d ∣ k)) : ℝ) := by
                rw [Finset.natCast_card_filter]
  rw [hstep]
  refine Finset.sum_le_sum fun d hd => ?_
  have hdP : d ∈ (siftingProduct w).divisors := (Finset.mem_filter.mp hd).1
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hdP
  have ht : 0 < m * n * d := by positivity
  have h1 := card_multiples_le ⌊x - y⌋₊ ⌊x⌋₊ (m * n * d) ht
  have hx0 : 0 ≤ x := le_trans hy hyx
  have hBle : ((⌊x⌋₊ : ℕ) : ℝ) ≤ x := Nat.floor_le hx0
  have hAlt : x - y < ((⌊x - y⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (x - y)
  have hxy : ⌊x - y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono (by linarith)
  have hlen : ((⌊x⌋₊ - ⌊x - y⌋₊ : ℕ) : ℝ) ≤ y + 1 := by
    rw [Nat.cast_sub hxy]
    linarith
  have ht1 : (1 : ℝ) ≤ ((m * n * d : ℕ) : ℝ) := by
    have hpos : 0 < m * n * d := by positivity
    have : 1 ≤ m * n * d := hpos
    exact_mod_cast this
  have ht0 : (0 : ℝ) < ((m * n * d : ℕ) : ℝ) := lt_of_lt_of_le zero_lt_one ht1
  have hcast : ((m : ℝ) * n * d) = ((m * n * d : ℕ) : ℝ) := by push_cast; ring
  rw [hcast]
  have h2 : ((⌊x⌋₊ - ⌊x - y⌋₊ : ℕ) : ℝ) / ((m * n * d : ℕ) : ℝ) + 1 ≤
      y / ((m * n * d : ℕ) : ℝ) + 2 := by
    have hle : ((⌊x⌋₊ - ⌊x - y⌋₊ : ℕ) : ℝ) ≤ y + ((m * n * d : ℕ) : ℝ) := by linarith
    have h3 := div_le_div_of_nonneg_right hle ht0.le
    rw [add_div, div_self ht0.ne'] at h3
    linarith
  linarith

/-- LEAF: display (4.13), the swap of sums and the interval count. MEDIUM.
For k = mnl in (x - y, x], psiErr l counts the d | P(w), gamma at most d below gamma w,
with d | l, that is mnd | k. The multiples of mnd in the window number at most
(y + 1)/(mnd) + 1, at most y/(mnd) + 2 as mnd is at least 1. Needs 0 at most y at most x.
Non-vacuity: a = b = 0 gives 0 at most 0; for a = b = 1 both sides are positive. -/
private theorem leaf_err_count_aux (a b : ℕ → ℂ) (M N w γ x y : ℝ) (hy : 0 ≤ y) (hyx : y ≤ x) :
    ∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, conv2E a b M N w γ k ≤
      ∑ m ∈ Finset.Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ d ∈ (siftingProduct w).divisors.filter (fun d => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
          ‖a m‖ * ‖b n‖ * (y / ((m : ℝ) * n * d) + 2) := by
  classical
  have hL : ∑ k ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊, conv2E a b M N w γ k
      = ∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ k ∈ Ioc ⌊x - y⌋₊ ⌊x⌋₊,
            (if m * n ∣ k then ‖a m‖ * ‖b n‖ * psiErr (k / (m * n)) w γ else 0) := by
    simp only [conv2E]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
  rw [hL]
  refine Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun n hn => ?_
  have hm0 : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  have hn0 : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
  rw [Dcast_sum w γ (fun d : ℝ => ‖a m‖ * ‖b n‖ * (y / ((m : ℝ) * n * d) + 2))]
  exact err_count_inner a b w γ x y hy hyx m n hm0 hn0


/-! ### Private helpers for the two analytic leaves (divisor moment chain)

Copied from `Decomp409a` (private there, so no clash): the divisor function mean value
`Σ_{k ≤ N} τ(k)^m / k ≤ (1 + log N)^(2^m)` and its consequences. -/

private lemma tau_eq_card (n : ℕ) : tau n = (n.divisors.card : ℝ) := by
  simp only [tau, ArithmeticFunction.sigma_zero_apply]

private lemma tau_nonneg (n : ℕ) : 0 ≤ tau n := by
  rw [tau_eq_card]; positivity

private lemma tau_zero : tau 0 = 0 := by
  rw [tau_eq_card]; simp

private lemma one_le_tau {n : ℕ} (hn : 1 ≤ n) : 1 ≤ tau n := by
  rw [tau_eq_card]
  have hd : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr (by omega)
  have hc : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, hd⟩
  exact_mod_cast hc

private lemma tau_eq_sum_one (n : ℕ) : tau n = ∑ _d ∈ n.divisors, (1 : ℝ) := by
  rw [tau_eq_card, Finset.card_eq_sum_ones]
  simp only [Nat.cast_sum, Nat.cast_one]

private lemma card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have hsub : a.primeFactors ⊆ (a * b).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_mul_of_dvd_left hp.2.1 b, hab⟩
  have hA : ∏ p ∈ (a * b).primeFactors, (a.factorization p + 1)
      = ∏ p ∈ a.primeFactors, (a.factorization p + 1) := by
    refine (Finset.prod_subset hsub ?_).symm
    intro p hpab hpa
    rw [Nat.mem_primeFactors] at hpab
    have hpd : ¬ p ∣ a := fun h => hpa (Nat.mem_primeFactors.mpr ⟨hpab.1, h, ha⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hpd]
    rfl
  have hsub' : b.primeFactors ⊆ (a * b).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp ⊢
    exact ⟨hp.1, dvd_mul_of_dvd_right hp.2.1 a, hab⟩
  have hB : ∏ p ∈ (a * b).primeFactors, (b.factorization p + 1)
      = ∏ p ∈ b.primeFactors, (b.factorization p + 1) := by
    refine (Finset.prod_subset hsub' ?_).symm
    intro p hpab hpb
    rw [Nat.mem_primeFactors] at hpab
    have hpd : ¬ p ∣ b := fun h => hpb (Nat.mem_primeFactors.mpr ⟨hpab.1, h, hb⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hpd]
    rfl
  calc (a * b).divisors.card
      = (a * b).primeFactors.prod ((a * b).factorization · + 1) := Nat.card_divisors hab
    _ = (a * b).primeFactors.prod
          (fun p => a.factorization p + b.factorization p + 1) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [Nat.factorization_mul ha hb]
        simp
    _ ≤ (a * b).primeFactors.prod
          (fun p => (a.factorization p + 1) * (b.factorization p + 1)) := by
        refine Finset.prod_le_prod fun p _ => ?_
        have h : (a.factorization p + 1) * (b.factorization p + 1)
            = a.factorization p * b.factorization p + a.factorization p
              + b.factorization p + 1 := by ring
        omega
    _ = (∏ p ∈ (a * b).primeFactors, (a.factorization p + 1))
          * ∏ p ∈ (a * b).primeFactors, (b.factorization p + 1) := Finset.prod_mul_distrib
    _ = a.divisors.card * b.divisors.card := by
        rw [hA, hB, Nat.card_divisors ha, Nat.card_divisors hb]

private lemma tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  rw [tau_eq_card, tau_eq_card, tau_eq_card, ← Nat.cast_mul]
  exact_mod_cast card_divisors_mul_le a b

private lemma inv_sum_Ioc_le (N : ℕ) : ∑ n ∈ Ioc 0 N, ((n : ℝ))⁻¹ ≤ 1 + Real.log N := by
  have hI : Ioc 0 N = Icc 1 N := by
    ext x; simp only [mem_Ioc, mem_Icc]; omega
  rw [hI]
  have hcast : ∑ i ∈ Icc 1 N, ((i : ℝ))⁻¹ = ((harmonic N : ℚ) : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  rw [hcast]
  exact harmonic_le_one_add_log N

private lemma sum_divisors_mul_swap (f : ℕ → ℝ) (hf : f 0 = 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, f d * f (n / d)
      = ∑ n ∈ Ioc 0 N, f n * ∑ m ∈ Ioc 0 (N / n), f m := by
  let F : ArithmeticFunction ℝ := ⟨f, hf⟩
  have h2 : ∀ n : ℕ, (F * F) n = ∑ d ∈ n.divisors, f d * f (n / d) := by
    intro n
    rw [ArithmeticFunction.mul_apply]
    exact Nat.sum_divisorsAntidiagonal (fun i j => F i * F j)
  calc ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, f d * f (n / d)
      = ∑ n ∈ Ioc 0 N, (F * F) n := by
        refine Finset.sum_congr rfl fun n _ => ?_
        exact (h2 n).symm
    _ = ∑ n ∈ Ioc 0 N, f n * ∑ m ∈ Ioc 0 (N / n), f m := by
        rw [ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
        rfl

private lemma one_add_log_nonneg (N : ℕ) : 0 ≤ 1 + Real.log N := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · rw [hN]; simp
  · have h1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN
    have : 0 ≤ Real.log N := Real.log_nonneg h1
    linarith

private lemma tau_pow_div_nonneg (m n : ℕ) : 0 ≤ tau n ^ m / (n : ℝ) :=
  div_nonneg (pow_nonneg (tau_nonneg n) m) (Nat.cast_nonneg n)

private lemma S_one (N : ℕ) :
    ∑ n ∈ Ioc 0 N, tau n ^ 1 / n ≤ (1 + Real.log N) ^ 2 := by
  have hEq : ∑ n ∈ Ioc 0 N, tau n ^ 1 / n
      = ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors, ((d : ℝ))⁻¹ * ((((n / d : ℕ)) : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [pow_one, tau_eq_sum_one, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    rw [one_div, ← mul_inv]
    congr 1
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  rw [hEq, sum_divisors_mul_swap (fun n : ℕ => ((n : ℝ))⁻¹) (by simp) N]
  have hterm : ∀ n ∈ Ioc 0 N,
      ((n : ℝ))⁻¹ * ∑ m ∈ Ioc 0 (N / n), ((m : ℝ))⁻¹
        ≤ ((n : ℝ))⁻¹ * (1 + Real.log N) := by
    intro n hn
    have hn0 : 0 ≤ ((n : ℝ))⁻¹ := by positivity
    have hsub : Ioc 0 (N / n) ⊆ Ioc 0 N := by
      intro x hx
      simp only [mem_Ioc] at hx ⊢
      exact ⟨hx.1, hx.2.trans (Nat.div_le_self N n)⟩
    have hmono : ∑ m ∈ Ioc 0 (N / n), ((m : ℝ))⁻¹ ≤ ∑ m ∈ Ioc 0 N, ((m : ℝ))⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => by positivity : ∀ x ∈ Ioc 0 N, x ∉ Ioc 0 (N / n) → 0 ≤ ((x : ℝ))⁻¹)
    exact mul_le_mul_of_nonneg_left (hmono.trans (inv_sum_Ioc_le N)) hn0
  calc ∑ n ∈ Ioc 0 N, ((n : ℝ))⁻¹ * ∑ m ∈ Ioc 0 (N / n), ((m : ℝ))⁻¹
      ≤ ∑ n ∈ Ioc 0 N, ((n : ℝ))⁻¹ * (1 + Real.log N) := Finset.sum_le_sum hterm
    _ = (∑ n ∈ Ioc 0 N, ((n : ℝ))⁻¹) * (1 + Real.log N) := by rw [Finset.sum_mul]
    _ ≤ (1 + Real.log N) * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_right (inv_sum_Ioc_le N) (one_add_log_nonneg N)
    _ = (1 + Real.log N) ^ 2 := by ring

set_option maxHeartbeats 1000000 in
private lemma S_succ (m : ℕ) (_hm : 1 ≤ m) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, tau n ^ (m + 1) / n
      ≤ (∑ n ∈ Ioc 0 N, tau n ^ m / n) ^ 2 := by
  have hstep : ∑ n ∈ Ioc 0 N, tau n ^ (m + 1) / n
      ≤ ∑ n ∈ Ioc 0 N, ∑ d ∈ n.divisors,
          (tau d ^ m / d) * (tau (n / d) ^ m / ((((n / d : ℕ)) : ℝ))) := by
    refine Finset.sum_le_sum fun n hn => ?_
    simp only [mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have h1 : tau n ^ (m + 1) / (n : ℝ) = ∑ _d ∈ n.divisors, tau n ^ m / (n : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, tau_eq_card, pow_succ]
      ring
    rw [h1]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : (0 : ℝ) < d := by
      have := Nat.pos_of_mem_divisors hd
      exact_mod_cast this
    have htaule : tau n ≤ tau d * tau (n / d) := by
      have h := tau_mul_le d (n / d)
      rwa [Nat.mul_div_cancel' hdvd] at h
    have hpow : tau n ^ m ≤ (tau d * tau (n / d)) ^ m :=
      pow_le_pow_left₀ (tau_nonneg n) htaule m
    have hD : (d : ℝ) * (((n / d : ℕ)) : ℝ) = (n : ℝ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    have hqne : ((((n / d : ℕ)) : ℝ)) ≠ 0 := by
      have hpos : 0 < n / d :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (Nat.pos_of_mem_divisors hd)
      exact_mod_cast hpos.ne'
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hd0
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn0
    have hdiv : tau n ^ m / (n : ℝ) ≤ (tau d * tau (n / d)) ^ m / (n : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (by positivity : (0:ℝ) ≤ ((n : ℝ))⁻¹)
    refine hdiv.trans (le_of_eq ?_)
    rw [mul_pow, ← hD]
    field_simp
  rw [sum_divisors_mul_swap (fun n => tau n ^ m / (n : ℝ))
    (by simp only [tau_zero]; simp) N] at hstep
  refine hstep.trans ?_
  have hf : ∀ n : ℕ, 0 ≤ tau n ^ m / (n : ℝ) := fun n => tau_pow_div_nonneg m n
  have hinner : ∀ n ∈ Ioc 0 N,
      ∑ x ∈ Ioc 0 (N / n), tau x ^ m / (x : ℝ) ≤ ∑ x ∈ Ioc 0 N, tau x ^ m / (x : ℝ) := by
    intro n hn
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf x)
    intro x hx
    simp only [mem_Ioc] at hx ⊢
    exact ⟨hx.1, hx.2.trans (Nat.div_le_self N n)⟩
  calc ∑ n ∈ Ioc 0 N, tau n ^ m / (n : ℝ) * ∑ x ∈ Ioc 0 (N / n), tau x ^ m / (x : ℝ)
      ≤ ∑ n ∈ Ioc 0 N, tau n ^ m / (n : ℝ) * ∑ x ∈ Ioc 0 N, tau x ^ m / (x : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        exact mul_le_mul_of_nonneg_left (hinner n hn) (hf n)
    _ = (∑ n ∈ Ioc 0 N, tau n ^ m / (n : ℝ)) * ∑ x ∈ Ioc 0 N, tau x ^ m / (x : ℝ) := by
        rw [Finset.sum_mul]
    _ = (∑ n ∈ Ioc 0 N, tau n ^ m / (n : ℝ)) ^ 2 := by ring

set_option maxHeartbeats 1000000 in
private lemma S_le (N : ℕ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ n ∈ Ioc 0 N, tau n ^ m / n ≤ (1 + Real.log N) ^ (2 ^ m) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using S_one N
  | succ m hm ih =>
      refine (S_succ m hm N).trans ?_
      have h2 : (∑ n ∈ Ioc 0 N, tau n ^ m / n) ^ 2
          ≤ ((1 + Real.log N) ^ 2 ^ m) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => tau_pow_div_nonneg m n) ih 2
      refine h2.trans (le_of_eq ?_)
      rw [← pow_mul]
      congr 1


/-- `τ^B` is dominated by an integer power of `τ` (the base is at least one). -/
private lemma tau_rpow_le_nat {B : ℝ} {m : ℕ} (hm1 : 1 ≤ m) (hmB : B ≤ (m : ℝ))
    (k : ℕ) (hk : 1 ≤ k) : tau k ^ B ≤ tau k ^ m := by
  have h1 : (1 : ℝ) ≤ tau k := one_le_tau hk
  calc tau k ^ B ≤ tau k ^ ((m : ℝ)) := Real.rpow_le_rpow_of_exponent_le h1 hmB
    _ = tau k ^ m := Real.rpow_natCast (tau k) m

/-- `Σ_{k ≤ N} τ(k)^B / k` is at most a fixed power of `1 + log N`. -/
private lemma sum_tau_div_le (B : ℝ) :
    ∃ K : ℕ, ∀ N : ℕ, (∑ k ∈ Ioc 0 N, tau k ^ B / (k : ℝ)) ≤ (1 + Real.log N) ^ K := by
  obtain ⟨m, hm1, hmB⟩ : ∃ m : ℕ, 1 ≤ m ∧ B ≤ (m : ℝ) := by
    refine ⟨max 1 ⌈B⌉₊, le_max_left 1 ⌈B⌉₊, ?_⟩
    have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    have h2 : (⌈B⌉₊ : ℝ) ≤ ((max 1 ⌈B⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast le_max_right 1 ⌈B⌉₊
    linarith
  refine ⟨2 ^ m, fun N => ?_⟩
  refine (Finset.sum_le_sum fun k hk => ?_).trans (S_le N m hm1)
  simp only [Finset.mem_Ioc] at hk
  have hk1 : 1 ≤ k := hk.1
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  exact div_le_div_of_nonneg_right (tau_rpow_le_nat hm1 hmB k hk1) hk0.le

/-- `Σ_{k ≤ N} τ(k)^B` is at most `N` times a fixed power of `1 + log N`. -/
private lemma sum_tau_le (B : ℝ) :
    ∃ K : ℕ, ∀ N : ℕ, (∑ k ∈ Ioc 0 N, tau k ^ B) ≤ (N : ℝ) * (1 + Real.log N) ^ K := by
  obtain ⟨K, hK⟩ := sum_tau_div_le B
  refine ⟨K, fun N => ?_⟩
  calc ∑ k ∈ Ioc 0 N, tau k ^ B
      = ∑ k ∈ Ioc 0 N, (tau k ^ B / (k : ℝ)) * (k : ℝ) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Ioc] at hk
        have hk0 : (k : ℝ) ≠ 0 := by
          have : 0 < k := hk.1
          exact_mod_cast this.ne'
        field_simp
    _ ≤ ∑ k ∈ Ioc 0 N, (tau k ^ B / (k : ℝ)) * (N : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        simp only [Finset.mem_Ioc] at hk
        have h0 : 0 ≤ tau k ^ B / (k : ℝ) :=
          div_nonneg (Real.rpow_nonneg (tau_nonneg k) _) (by positivity)
        have hkN : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
        exact mul_le_mul_of_nonneg_left hkN h0
    _ = (∑ k ∈ Ioc 0 N, tau k ^ B / (k : ℝ)) * (N : ℝ) := by rw [Finset.sum_mul]
    _ ≤ (1 + Real.log N) ^ K * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (hK N) (Nat.cast_nonneg N)
    _ = (N : ℝ) * (1 + Real.log N) ^ K := by ring

/-- The first range hypothesis bounds `M` by `x^(0.775 - b)`. -/
private lemma le_pow_sub_left (x M N a b : ℝ) (hx : (0 : ℝ) < x)
    (h : max (x ^ a) M * max (x ^ b) N ≤ x ^ (0.775 : ℝ)) :
    M ≤ x ^ (0.775 - b) := by
  have hB : (0 : ℝ) < x ^ b := Real.rpow_pos_of_pos hx b
  have h1 : max (x ^ a) M ≤ x ^ (0.775 : ℝ) / max (x ^ b) N := by
    rw [le_div_iff₀ (lt_of_lt_of_le hB (le_max_left _ _))]
    linarith [h]
  have h2 : x ^ (0.775 : ℝ) / max (x ^ b) N ≤ x ^ (0.775 : ℝ) / x ^ b :=
    div_le_div_of_nonneg_left (by positivity) hB (le_max_left _ _)
  have h3 : x ^ (0.775 : ℝ) / x ^ b = x ^ (0.775 - b) := (Real.rpow_sub hx 0.775 b).symm
  calc M ≤ max (x ^ a) M := le_max_right _ _
    _ ≤ x ^ (0.775 : ℝ) / max (x ^ b) N := h1
    _ ≤ x ^ (0.775 : ℝ) / x ^ b := h2
    _ = x ^ (0.775 - b) := h3

/-- The first range hypothesis bounds `N` by `x^(0.775 - a)`. -/
private lemma le_pow_sub_right (x M N a b : ℝ) (hx : (0 : ℝ) < x)
    (h : max (x ^ a) M * max (x ^ b) N ≤ x ^ (0.775 : ℝ)) :
    N ≤ x ^ (0.775 - a) := by
  have hA : (0 : ℝ) < x ^ a := Real.rpow_pos_of_pos hx a
  have h1 : max (x ^ b) N ≤ x ^ (0.775 : ℝ) / max (x ^ a) M := by
    rw [le_div_iff₀ (lt_of_lt_of_le hA (le_max_left _ _)), mul_comm]
    exact h
  have h2 : x ^ (0.775 : ℝ) / max (x ^ a) M ≤ x ^ (0.775 : ℝ) / x ^ a :=
    div_le_div_of_nonneg_left (by positivity) hA (le_max_left _ _)
  have h3 : x ^ (0.775 : ℝ) / x ^ a = x ^ (0.775 - a) := (Real.rpow_sub hx 0.775 a).symm
  calc N ≤ max (x ^ b) N := le_max_right _ _
    _ ≤ x ^ (0.775 : ℝ) / max (x ^ a) M := h1
    _ ≤ x ^ (0.775 : ℝ) / x ^ a := h2
    _ = x ^ (0.775 - a) := h3

/-- Pull a constant out of a double sum. -/
private lemma sum_sum_mul_const (s t : Finset ℕ) (X : ℕ → ℕ → ℝ) (c : ℝ) :
    (∑ m ∈ s, ∑ n ∈ t, X m n * c) = (∑ m ∈ s, ∑ n ∈ t, X m n) * c := by
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => (Finset.sum_mul ..).symm

/-! ### Private helpers for `leaf_err_main` -/

/-- `max U 0 ≤ x^(0.55)` makes any `1 + log` of the range length at most `8 L x`. -/
private lemma one_add_log_le_eight (x T : ℝ) (hx0 : (0 : ℝ) < x) (hL1 : (1 : ℝ) ≤ L x)
    (hT1 : (1 : ℝ) ≤ T) (hT : T ≤ 4 * x ^ (0.55 : ℝ)) :
    1 + Real.log T ≤ 8 * L x := by
  have hTpos : (0 : ℝ) < T := by linarith
  have h5 : Real.log T ≤ Real.log 4 + 0.55 * Real.log x := by
    have h := Real.log_le_log hTpos hT
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h
  have hlog4' : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    linarith
  have hLdef : L x = Real.log x := rfl
  linarith

/-- The harmonic sum of `‖a x m‖` over `m ~ U` is at most a fixed power of `L x`. -/
private lemma sum_norm_div_le (a : ℝ → ℕ → ℂ) (B : ℝ) (K : ℕ)
    (ha : ∀ x k, ‖a x k‖ ≤ tau k ^ B)
    (hK : ∀ N : ℕ, (∑ k ∈ Ioc 0 N, tau k ^ B / (k : ℝ)) ≤ (1 + Real.log N) ^ K)
    (U x : ℝ) (hx1 : (1 : ℝ) ≤ x) (hL1 : (1 : ℝ) ≤ L x)
    (hU : max U 0 ≤ x ^ (0.55 : ℝ)) :
    (∑ m ∈ Ioc ⌊U⌋₊ ⌊2 * U⌋₊, ‖a x m‖ / (m : ℝ)) ≤ (8 * L x) ^ K := by
  classical
  set Na := ⌊2 * U⌋₊ with hNa
  have hTa : (1 : ℝ) ≤ max 1 (2 * U) := le_max_left _ _
  have hNaT : (Na : ℝ) ≤ max 1 (2 * U) := by
    by_cases h : (0 : ℝ) ≤ 2 * U
    · exact (Nat.floor_le h).trans (le_max_right _ _)
    · have h0 : Na = 0 := by
        rw [hNa]
        exact Nat.floor_eq_zero.mpr (by linarith)
      rw [h0]
      simp only [Nat.cast_zero]
      linarith
  have hx55 : (1 : ℝ) ≤ x ^ (0.55 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hTle : max 1 (2 * U) ≤ 4 * x ^ (0.55 : ℝ) := by
    refine max_le (by linarith) ?_
    have hUle : U ≤ max U 0 := le_max_left _ _
    have h2 : 2 * U ≤ 2 * x ^ (0.55 : ℝ) := by linarith [hUle, hU]
    linarith
  have hsub : Ioc ⌊U⌋₊ ⌊2 * U⌋₊ ⊆ Ioc 0 Na := by
    intro m hm
    simp only [Finset.mem_Ioc] at hm ⊢
    exact ⟨by omega, hm.2⟩
  have hstep : (∑ m ∈ Ioc ⌊U⌋₊ ⌊2 * U⌋₊, ‖a x m‖ / (m : ℝ)) ≤
      ∑ m ∈ Ioc ⌊U⌋₊ ⌊2 * U⌋₊, tau m ^ B / (m : ℝ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    simp only [Finset.mem_Ioc] at hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      have h1 : 0 < m := by omega
      exact_mod_cast h1
    exact div_le_div_of_nonneg_right (ha x m) hm0.le
  have hmono : (∑ m ∈ Ioc ⌊U⌋₊ ⌊2 * U⌋₊, ‖a x m‖ / (m : ℝ)) ≤
      ∑ k ∈ Ioc 0 Na, tau k ^ B / (k : ℝ) :=
    hstep.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => div_nonneg (Real.rpow_nonneg (tau_nonneg k) _) (by positivity)))
  have hlog : Real.log (Na : ℝ) ≤ Real.log (max 1 (2 * U)) := by
    rcases Nat.eq_zero_or_pos Na with h | h
    · rw [h]
      simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg hTa
    · exact Real.log_le_log (by exact_mod_cast h) hNaT
  have hpow : (1 + Real.log (Na : ℝ)) ^ K ≤ (1 + Real.log (max 1 (2 * U))) ^ K := by
    refine pow_le_pow_left₀ ?_ ?_ K
    · rcases Nat.eq_zero_or_pos Na with h | h
      · rw [h]; simp
      · have hh : (0 : ℝ) ≤ Real.log (Na : ℝ) := Real.log_nonneg (by exact_mod_cast h)
        linarith
    · linarith
  have hx0' : (0 : ℝ) < x := by linarith
  have hfin : (1 + Real.log (max 1 (2 * U))) ^ K ≤ (8 * L x) ^ K := by
    refine pow_le_pow_left₀ (by have := Real.log_nonneg hTa; linarith) ?_ K
    exact one_add_log_le_eight x (max 1 (2 * U)) hx0' hL1 hTa hTle
  exact hmono.trans ((hK Na).trans (hpow.trans hfin))

/-! ### Private helpers for `leaf_err_remainder` -/

/-- A logarithm is dominated by a positive multiple of any positive power. -/
private lemma log_le_mul_rpow {η : ℝ} (hη : 0 < η) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ≤ (1 / η) * x ^ η := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hp : (0 : ℝ) < x ^ η := Real.rpow_pos_of_pos hx0 η
  have h1 : Real.log (x ^ η) ≤ x ^ η - 1 := Real.log_le_sub_one_of_pos hp
  rw [Real.log_rpow hx0] at h1
  have h2 : (1 : ℝ) ≤ x ^ η := Real.one_le_rpow hx hη.le
  have h3 : η * Real.log x ≤ x ^ η := by linarith
  rw [show (1 / η) * x ^ η = x ^ η / η by ring, le_div_iff₀ hη]
  linarith

/-- A power of `1 + log` is dominated by a positive multiple of any positive power of `x`. -/
private lemma one_add_log_pow_le {K : ℕ} {η : ℝ} (hη : 0 < η) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → (1 + Real.log x) ^ K ≤ C * x ^ η := by
  have hη' : (0 : ℝ) < η / ((K : ℝ) + 1) := by positivity
  refine ⟨(1 + 1 / (η / ((K : ℝ) + 1))) ^ K, 1, by positivity, fun x hx => ?_⟩
  have hx1 : (1 : ℝ) ≤ x := hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hp1 : (1 : ℝ) ≤ x ^ (η / ((K : ℝ) + 1)) := Real.one_le_rpow hx1 hη'.le
  have hlog := log_le_mul_rpow hη' x hx1
  have hbase : 1 + Real.log x ≤ (1 + 1 / (η / ((K : ℝ) + 1))) * x ^ (η / ((K : ℝ) + 1)) := by
    nlinarith [hlog, hp1]
  have hb0 : (0 : ℝ) ≤ 1 + Real.log x := by
    have := Real.log_nonneg hx1; linarith
  have h1 : (1 + Real.log x) ^ K
      ≤ ((1 + 1 / (η / ((K : ℝ) + 1))) * x ^ (η / ((K : ℝ) + 1))) ^ K :=
    pow_le_pow_left₀ hb0 hbase K
  rw [mul_pow] at h1
  refine h1.trans ?_
  have hexp : η / ((K : ℝ) + 1) * (K : ℝ) ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)]
    nlinarith [hη.le]
  have h2 : (x ^ (η / ((K : ℝ) + 1))) ^ K ≤ x ^ η := by
    rw [← Real.rpow_natCast (x ^ (η / ((K : ℝ) + 1))) K, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hexp
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- A single `‖a x m‖` sum over `m ~ U` is bounded by `U` times a fixed power of `L x`. -/
private lemma sum_norm_le (a : ℝ → ℕ → ℂ) (B : ℝ) (K : ℕ)
    (ha : ∀ x k, ‖a x k‖ ≤ tau k ^ B)
    (hK : ∀ N : ℕ, (∑ k ∈ Ioc 0 N, tau k ^ B) ≤ (N : ℝ) * (1 + Real.log N) ^ K)
    (U x : ℝ) :
    (∑ m ∈ Ioc ⌊U⌋₊ ⌊2 * U⌋₊, ‖a x m‖) ≤
      max 1 (2 * U) * (1 + Real.log (max 1 (2 * U))) ^ K := by
  classical
  set Na := ⌊2 * U⌋₊ with hNa
  have hTa : (1 : ℝ) ≤ max 1 (2 * U) := le_max_left _ _
  have hNaT : (Na : ℝ) ≤ max 1 (2 * U) := by
    by_cases h : (0 : ℝ) ≤ 2 * U
    · exact (Nat.floor_le h).trans (le_max_right _ _)
    · have h0 : Na = 0 := by
        rw [hNa]
        exact Nat.floor_eq_zero.mpr (by linarith)
      rw [h0]
      simp only [Nat.cast_zero]
      linarith
  have hsub : Ioc ⌊U⌋₊ ⌊2 * U⌋₊ ⊆ Ioc 0 Na := by
    intro m hm
    simp only [Finset.mem_Ioc] at hm ⊢
    exact ⟨by omega, hm.2⟩
  have hmono : (∑ m ∈ Ioc ⌊U⌋₊ ⌊2 * U⌋₊, ‖a x m‖) ≤ ∑ k ∈ Ioc 0 Na, tau k ^ B := by
    refine (Finset.sum_le_sum fun m _ => ha x m).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => Real.rpow_nonneg (tau_nonneg k) _)
  refine hmono.trans ((hK Na).trans ?_)
  have hlogmono : Real.log (Na : ℝ) ≤ Real.log (max 1 (2 * U)) := by
    rcases Nat.eq_zero_or_pos Na with h | h
    · rw [h]
      simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg hTa
    · exact Real.log_le_log (by exact_mod_cast h) hNaT
  have hb0 : (0 : ℝ) ≤ 1 + Real.log (Na : ℝ) := by
    rcases Nat.eq_zero_or_pos Na with h | h
    · rw [h]; simp
    · have hh : (0 : ℝ) ≤ Real.log (Na : ℝ) := Real.log_nonneg (by exact_mod_cast h)
      linarith
  have hpow : (1 + Real.log (Na : ℝ)) ^ K ≤ (1 + Real.log (max 1 (2 * U))) ^ K := by
    refine pow_le_pow_left₀ hb0 ?_ K
    linarith
  have hR0 : (0 : ℝ) ≤ 1 + Real.log (max 1 (2 * U)) := by
    have := Real.log_nonneg hTa; linarith
  calc (Na : ℝ) * (1 + Real.log (Na : ℝ)) ^ K
      ≤ max 1 (2 * U) * (1 + Real.log (max 1 (2 * U))) ^ K :=
        mul_le_mul hNaT hpow (pow_nonneg hb0 K) (le_trans zero_le_one hTa)

/-! ### The three leaves -/

/-- The harmonic sum of `‖a x m‖` over `m ~ U` is at most a fixed power of `L x`, whenever
`max U 0 ≤ x^θ`. Generalises `sum_norm_div_le` from `θ = 0.55` to an arbitrary exponent. -/
private lemma harm_div_le_pow (a : ℝ → ℕ → ℂ) (B : ℝ) (K : ℕ)
    (ha : ∀ x k, ‖a x k‖ ≤ tau k ^ B)
    (hK : ∀ N : ℕ, (∑ k ∈ Ioc 0 N, tau k ^ B / (k : ℝ)) ≤ (1 + Real.log N) ^ K)
    (θ U x : ℝ) (hθ : 0 ≤ θ) (hx1 : (1 : ℝ) ≤ x) (hL1 : (1 : ℝ) ≤ L x)
    (hU : max U 0 ≤ x ^ θ) :
    (∑ m ∈ Ioc ⌊U⌋₊ ⌊2 * U⌋₊, ‖a x m‖ / (m : ℝ)) ≤ (2 * (2 + θ)) ^ K * L x ^ K := by
  classical
  have hx0 : (0 : ℝ) < x := by linarith
  set Na := ⌊2 * U⌋₊ with hNa
  have hxp : (1 : ℝ) ≤ x ^ θ := Real.one_le_rpow hx1 hθ
  have hNaT : (Na : ℝ) ≤ 2 * x ^ θ := by
    by_cases h : (0 : ℝ) ≤ 2 * U
    · have h2 : 2 * U ≤ 2 * max U 0 := by
        have h3 : U ≤ max U 0 := le_max_left _ _
        linarith
      exact (Nat.floor_le h).trans (by linarith)
    · have h0 : Na = 0 := by
        rw [hNa]
        exact Nat.floor_eq_zero.mpr (by linarith)
      rw [h0]
      simp only [Nat.cast_zero]
      linarith
  have hsub : Ioc ⌊U⌋₊ ⌊2 * U⌋₊ ⊆ Ioc 0 Na := by
    intro m hm
    simp only [Finset.mem_Ioc] at hm ⊢
    exact ⟨by omega, hm.2⟩
  have hstep : (∑ m ∈ Ioc ⌊U⌋₊ ⌊2 * U⌋₊, ‖a x m‖ / (m : ℝ)) ≤
      ∑ m ∈ Ioc ⌊U⌋₊ ⌊2 * U⌋₊, tau m ^ B / (m : ℝ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    simp only [Finset.mem_Ioc] at hm
    have hm1 : 0 < m := by omega
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    exact div_le_div_of_nonneg_right (ha x m) hm0.le
  have hmono : (∑ m ∈ Ioc ⌊U⌋₊ ⌊2 * U⌋₊, ‖a x m‖ / (m : ℝ)) ≤
      ∑ k ∈ Ioc 0 Na, tau k ^ B / (k : ℝ) :=
    hstep.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ => div_nonneg (Real.rpow_nonneg (tau_nonneg k) _) (by positivity)))
  have hlogNa : 1 + Real.log (Na : ℝ) ≤ 2 * (2 + θ) * L x := by
    have hlog2' : Real.log 2 ≤ 1 := by
      have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlogx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hLdef : L x = Real.log x := rfl
    rcases Nat.eq_zero_or_pos Na with h | h
    · rw [h]
      simp only [Nat.cast_zero, Real.log_zero]
      nlinarith
    · have hNpos : (0 : ℝ) < (Na : ℝ) := by exact_mod_cast h
      have hlog : Real.log (Na : ℝ) ≤ Real.log 2 + θ * Real.log x := by
        have hle := Real.log_le_log hNpos hNaT
        rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 θ).ne', Real.log_rpow hx0]
          at hle
      have h1 : 1 + Real.log (Na : ℝ) ≤ 2 + θ * Real.log x := by linarith
      have h2 : 2 + θ * Real.log x ≤ (2 + θ) * (1 + Real.log x) := by nlinarith
      have h3 : (2 + θ) * (1 + Real.log x) ≤ (2 + θ) * (2 * L x) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        linarith
      linarith
  have hb0 : (0 : ℝ) ≤ 1 + Real.log (Na : ℝ) := by
    rcases Nat.eq_zero_or_pos Na with h | h
    · rw [h]
      simp
    · have hh : (0 : ℝ) ≤ Real.log (Na : ℝ) := Real.log_nonneg (by exact_mod_cast h)
      linarith
  have hbase0 : (0 : ℝ) ≤ 2 * (2 + θ) * L x := by
    have : (0 : ℝ) ≤ θ := hθ
    nlinarith
  calc (∑ m ∈ Ioc ⌊U⌋₊ ⌊2 * U⌋₊, ‖a x m‖ / (m : ℝ))
      ≤ (1 + Real.log (Na : ℝ)) ^ K := hmono.trans (hK Na)
    _ ≤ (2 * (2 + θ) * L x) ^ K := pow_le_pow_left₀ hb0 hlogNa K
    _ = (2 * (2 + θ)) ^ K * L x ^ K := by rw [mul_pow]

/-- LEAF: display (4.13), first step, the sum swap. MEDIUM.
Summing c double prime over k in I1 and swapping, the pairs m, n with mn | k and the d with
d | k/(mn) give, for each m, n and each d | P(w) with gamma at most d below gamma w, the
number of k in I1 divisible by mnd, at most (y1 + 1)/(mnd) + 1 at most y1/(mnd) + 2. The d
counted number at most gamma w + 1, since they are positive integers below gamma w.
Non-vacuity: every x at least 1 and every a, b, M, N; equality-free for a = b = 0. -/
theorem leaf_err_swap (x M N w γ : ℝ) (a b : ℕ → ℂ) (hx : 1 ≤ x) (hγ : 1 ≤ γ) (hw : 1 ≤ w) :
    ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, conv2E a b M N w γ k ≤
      y1 x * ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖ / (m : ℝ)) *
          (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖ / (n : ℝ))) *
        ∑ d ∈ (siftingProduct w).divisors.filter
          (fun d => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w), (1 / (d : ℝ)) +
      2 * ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖) * (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖)) *
        (γ * w + 1) := by
  classical
  set Dw := (do let a ← (siftingProduct w).divisors; pure (↑a : ℝ)).filter
      (fun d : ℝ => γ ≤ d ∧ d < γ * w) with hDw
  have hx0 : (0 : ℝ) < x := by linarith
  have hy : 0 ≤ y1 x := (y1_pos hx0).le
  have hyx : y1 x ≤ x := by
    unfold y1
    have h0 : 0 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.rpow_nonneg (Real.log_nonneg hx) _
    have h1 : Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  have hcnt := leaf_err_count_aux a b M N w γ x (y1 x) hy hyx
  have hcnt' : ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, conv2E a b M N w γ k ≤
      ∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * (y1 x / ((m : ℝ) * n * d) + 2) := by
    simpa only [hDw] using hcnt
  have hsplit : (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * (y1 x / ((m : ℝ) * n * d) + 2))
      = (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * (y1 x / ((m : ℝ) * n * d))) +
        (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * 2) := by
    simp only [mul_add, Finset.sum_add_distrib]
  have hpart1 : (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * (y1 x / ((m : ℝ) * n * d)))
      = y1 x * ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖ / (m : ℝ)) *
          (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖ / (n : ℝ))) * ∑ d ∈ Dw, (1 / d) := by
    have hinner : ∀ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∀ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        (∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * (y1 x / ((m : ℝ) * n * d)))
        = (‖a m‖ / (m : ℝ)) * (‖b n‖ / (n : ℝ)) * (y1 x * ∑ d ∈ Dw, (1 / d)) := by
      intro m hm n hn
      rw [hDw]
      rw [Dcast_sum w γ
        (fun d : ℝ => ‖a m‖ * ‖b n‖ * (y1 x / ((m : ℝ) * n * d)))]
      rw [Dcast_sum w γ (fun d : ℝ => 1 / d)]
      have hm0 : (0 : ℝ) < (m : ℝ) := by
        have h1 : 0 < m := by
          simp only [Finset.mem_Ioc] at hm
          omega
        exact_mod_cast h1
      have hn0 : (0 : ℝ) < (n : ℝ) := by
        have h1 : 0 < n := by
          simp only [Finset.mem_Ioc] at hn
          omega
        exact_mod_cast h1
      have hk0 : ∀ k ∈ (siftingProduct w).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w), (0 : ℝ) < (k : ℝ) := by
        intro k hk
        have h1 : 0 < k := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hk).1
        exact_mod_cast h1
      have step : ∀ k ∈ (siftingProduct w).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w),
          ‖a m‖ * ‖b n‖ * (y1 x / ((m : ℝ) * n * k))
            = ((‖a m‖ / (m : ℝ)) * (‖b n‖ / (n : ℝ)) * y1 x) * (1 / (k : ℝ)) := by
        intro k hk
        have h1 := hk0 k hk
        field_simp
      rw [Finset.sum_congr rfl step, ← Finset.mul_sum]
      ring
    calc (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * (y1 x / ((m : ℝ) * n * d)))
        = ∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            (‖a m‖ / (m : ℝ)) * (‖b n‖ / (n : ℝ)) * (y1 x * ∑ d ∈ Dw, (1 / d)) :=
          Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hinner m hm n hn
      _ = ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖ / (m : ℝ)) *
            (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖ / (n : ℝ))) * (y1 x * ∑ d ∈ Dw, (1 / d)) := by
          rw [sum_sum_mul_const, Finset.sum_mul_sum]
      _ = y1 x * ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖ / (m : ℝ)) *
            (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖ / (n : ℝ))) * ∑ d ∈ Dw, (1 / d) := by ring
  have hcardD : (#((siftingProduct w).divisors.filter
      (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ) ≤ γ * w + 1 := by
    have hsub : (siftingProduct w).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w) ⊆ Finset.range ⌈γ * w⌉₊ := by
      intro k hk
      have hk' := Finset.mem_filter.mp hk
      have hklt : (k : ℝ) < γ * w := hk'.2.2
      rw [Finset.mem_range]
      exact Nat.lt_ceil.mpr hklt
    have h1 : (#((siftingProduct w).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℕ) ≤ ⌈γ * w⌉₊ := by
      simpa using Finset.card_le_card hsub
    have h2 : (⌈γ * w⌉₊ : ℝ) ≤ γ * w + 1 :=
      le_of_lt (Nat.ceil_lt_add_one (by nlinarith : (0 : ℝ) ≤ γ * w))
    calc (#((siftingProduct w).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ) ≤ (⌈γ * w⌉₊ : ℝ) := by
          exact_mod_cast h1
      _ ≤ γ * w + 1 := h2
  have hconstN : (∑ d ∈ (siftingProduct w).divisors.filter
      (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w), (2 : ℝ))
      = (#((siftingProduct w).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ) * 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have hconst : (∑ d ∈ Dw, (2 : ℝ))
      = (#((siftingProduct w).divisors.filter
        (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ) * 2 := by
    rw [hDw, Dcast_sum w γ (fun _ : ℝ => (2 : ℝ))]
    exact hconstN
  have hpart2 : (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
        ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * 2)
      ≤ 2 * ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖) *
          (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖)) * (γ * w + 1) := by
    have hinner : ∀ m n : ℕ,
        (∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * 2)
        = ‖a m‖ * ‖b n‖ * (2 * (#((siftingProduct w).divisors.filter
            (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ)) := by
      intro m n
      calc (∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * 2)
          = ∑ d ∈ Dw, (‖a m‖ * ‖b n‖) * 2 :=
            Finset.sum_congr rfl fun d _ => by ring
        _ = (‖a m‖ * ‖b n‖) * (∑ d ∈ Dw, (2 : ℝ)) := (Finset.mul_sum ..).symm
        _ = ‖a m‖ * ‖b n‖ * (2 * (#((siftingProduct w).divisors.filter
              (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ)) := by
            rw [hconst]
            ring
    have hfac : (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * 2)
        = (2 * (#((siftingProduct w).divisors.filter
              (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ)) *
            ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖) *
              (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖)) := by
      calc (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
            ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * 2)
          = ∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
              ‖a m‖ * ‖b n‖ * (2 * (#((siftingProduct w).divisors.filter
                (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ)) :=
            Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => hinner m n
        _ = ∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊,
              (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a m‖ * ‖b n‖) *
                (2 * (#((siftingProduct w).divisors.filter
                  (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ)) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [← Finset.sum_mul]
        _ = (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖a m‖ * ‖b n‖) *
              (2 * (#((siftingProduct w).divisors.filter
                (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ)) := by
            rw [← Finset.sum_mul]
        _ = (2 * (#((siftingProduct w).divisors.filter
              (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ)) *
              ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖) *
                (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖)) := by
            rw [Finset.sum_mul_sum]
            ring
    rw [hfac]
    calc (2 * (#((siftingProduct w).divisors.filter
          (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ)) *
          ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖) * (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖))
        = 2 * ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖) *
            (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖)) *
            (#((siftingProduct w).divisors.filter
              (fun d : ℕ => γ ≤ (d : ℝ) ∧ (d : ℝ) < γ * w)) : ℝ) := by ring
      _ ≤ 2 * ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖) *
            (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖)) * (γ * w + 1) :=
          mul_le_mul_of_nonneg_left hcardD (by positivity)
  calc ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊, conv2E a b M N w γ k
      ≤ (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * (y1 x / ((m : ℝ) * n * d) + 2)) := hcnt'
    _ = (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * (y1 x / ((m : ℝ) * n * d))) +
        (∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ d ∈ Dw, ‖a m‖ * ‖b n‖ * 2) := hsplit
    _ ≤ y1 x * ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖ / (m : ℝ)) *
          (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖ / (n : ℝ))) * ∑ d ∈ Dw, (1 / d) +
      2 * ((∑ m ∈ Ioc ⌊M⌋₊ ⌊2 * M⌋₊, ‖a m‖) * (∑ n ∈ Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖b n‖)) *
        (γ * w + 1) := by
        rw [hpart1]
        exact add_le_add le_rfl hpart2

/-- LEAF: display (4.13), "using sum over m ~ M of tau(m)^B/m at most L^K". HARD, CITED.
The harmonic sums of tau to the B over m up to 2M with 2M at most x are O(L^K), K depending
on B, the classical mean value of the divisor function; the ranges (4.8) or (4.9) give
M and N at most x. Non-vacuity: a = b = 0 gives the product zero. -/
theorem leaf_err_harmonic (ε : ℝ) (hε : 0 < ε) (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N : ℝ → ℝ)
    (ha : ∀ x k, ‖a x k‖ ≤ tau k ^ B) (hb : ∀ x k, ‖b x k‖ ≤ tau k ^ B)
    (hr : ∀ x, max (x ^ (0.45 : ℝ)) (M x) * max (x ^ (0.225 : ℝ)) (N x) ≤ x ^ (0.775 : ℝ) ∨
        max (M x) (N x) ≤ x ^ (0.46 + ε / 8)) :
    ∃ C K X0 : ℝ, 0 ≤ K ∧ ∀ x : ℝ, X0 ≤ x →
      (∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖ / (m : ℝ)) *
          (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖ / (n : ℝ)) ≤ C * L x ^ K := by
  classical
  obtain ⟨K₀, hK₀⟩ := sum_tau_div_le B
  set θ := max (0.55 : ℝ) (0.46 + ε / 8) with hθdef
  have hθ0 : (0 : ℝ) ≤ θ := le_trans (by norm_num) (le_max_left 0.55 (0.46 + ε / 8))
  have h55 : (0.55 : ℝ) ≤ θ := le_max_left 0.55 (0.46 + ε / 8)
  have hrng : (0.46 + ε / 8) ≤ θ := le_max_right 0.55 (0.46 + ε / 8)
  refine ⟨(2 * (2 + θ)) ^ (2 * K₀), ((2 * K₀ : ℕ) : ℝ), 3, by positivity, ?_⟩
  intro x hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hL1 : (1 : ℝ) ≤ L x := by
    rw [L, show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    exact Real.log_le_log (Real.exp_pos 1) (by
      have := Real.exp_one_lt_three
      linarith)
  have h55' : (0.775 - 0.225 : ℝ) ≤ θ := by linarith
  have h55'' : (0.775 - 0.45 : ℝ) ≤ θ := by linarith
  have hMθ : max (M x) 0 ≤ x ^ θ := by
    rcases hr x with h1 | h2
    · have h := le_pow_sub_left x (M x) (N x) 0.45 0.225 hx0 h1
      exact max_le (h.trans (Real.rpow_le_rpow_of_exponent_le hx1 h55'))
        (Real.rpow_nonneg hx0.le _)
    · have hM : M x ≤ x ^ (0.46 + ε / 8) := le_trans (le_max_left _ _) h2
      exact max_le (hM.trans (Real.rpow_le_rpow_of_exponent_le hx1 hrng))
        (Real.rpow_nonneg hx0.le _)
  have hNθ : max (N x) 0 ≤ x ^ θ := by
    rcases hr x with h1 | h2
    · have h := le_pow_sub_right x (M x) (N x) 0.45 0.225 hx0 h1
      exact max_le (h.trans (Real.rpow_le_rpow_of_exponent_le hx1 h55''))
        (Real.rpow_nonneg hx0.le _)
    · have hM : N x ≤ x ^ (0.46 + ε / 8) := le_trans (le_max_right _ _) h2
      exact max_le (hM.trans (Real.rpow_le_rpow_of_exponent_le hx1 hrng))
        (Real.rpow_nonneg hx0.le _)
  have hA := harm_div_le_pow a B K₀ ha hK₀ θ (M x) x hθ0 hx1 hL1 hMθ
  have hB := harm_div_le_pow b B K₀ hb hK₀ θ (N x) x hθ0 hx1 hL1 hNθ
  have h1 : (2 * (2 + θ)) ^ K₀ * L x ^ K₀ * ((2 * (2 + θ)) ^ K₀ * L x ^ K₀)
      = (2 * (2 + θ)) ^ (2 * K₀) * L x ^ ((2 * K₀ : ℕ) : ℝ) := by
    have hcc : (2 * (2 + θ)) ^ K₀ * (2 * (2 + θ)) ^ K₀ = (2 * (2 + θ)) ^ (K₀ + K₀) :=
      (pow_add _ _ _).symm
    have hLL : L x ^ K₀ * L x ^ K₀ = L x ^ (K₀ + K₀) := (pow_add _ _ _).symm
    calc (2 * (2 + θ)) ^ K₀ * L x ^ K₀ * ((2 * (2 + θ)) ^ K₀ * L x ^ K₀)
        = ((2 * (2 + θ)) ^ K₀ * (2 * (2 + θ)) ^ K₀) * (L x ^ K₀ * L x ^ K₀) := by ring
      _ = (2 * (2 + θ)) ^ (K₀ + K₀) * L x ^ (K₀ + K₀) := by rw [hcc, hLL]
      _ = (2 * (2 + θ)) ^ (2 * K₀) * L x ^ ((2 * K₀ : ℕ) : ℝ) := by
          rw [show K₀ + K₀ = 2 * K₀ by ring, Real.rpow_natCast]
  calc (∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖ / (m : ℝ)) *
        (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖ / (n : ℝ))
      ≤ ((2 * (2 + θ)) ^ K₀ * L x ^ K₀) * ((2 * (2 + θ)) ^ K₀ * L x ^ K₀) :=
        mul_le_mul hA hB (by positivity) (by positivity)
    _ = (2 * (2 + θ)) ^ (2 * K₀) * L x ^ ((2 * K₀ : ℕ) : ℝ) := h1

/-- LEAF: display (4.13), the remainder "at most M N gamma w times x^o(1), below x^0.96
under (4.8) or (4.9) once epsilon is small". MEDIUM.
The plain sums are at most (M + 1) and (N + 1) times x^o(1) by the divisor bound, MN is at
most x^0.775 under (4.8) and x^(0.92 + ε/4) under (4.9), and gamma w is x^(ε/12 + o(1)).
Non-vacuity: a = b = 0 makes the left side zero. -/
theorem leaf_err_remainder :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
      ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      (∀ x, max (x ^ (0.45 : ℝ)) (M x) * max (x ^ (0.225 : ℝ)) (N x) ≤ x ^ (0.775 : ℝ) ∨
        max (M x) (N x) ≤ x ^ (0.46 + ε / 8)) →
      ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
        2 * ((∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) * (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖)) *
          (cutoff ε x * wof x + 1) ≤ C * x ^ (0.96 : ℝ) := by
  classical
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε hεs B a b M N ha hb hr
  obtain ⟨K, hK⟩ := sum_tau_le B
  obtain ⟨Clog, Xlog, hClog, hlogb⟩ := one_add_log_pow_le (K := 2 * K) (η := 1 / 50) (by norm_num)
  obtain ⟨Xc, hcut⟩ := cutoff_inflation hε
  refine ⟨64 * 8 ^ (2 * K) * Clog, max (max Xc Xlog) 3, ?_⟩
  intro x hx
  have hxXc : Xc ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxXlog : Xlog ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hL1 : (1 : ℝ) ≤ L x := by
    rw [L, show (1 : ℝ) = Real.log (Real.exp 1) from (Real.log_exp 1).symm]
    exact Real.log_le_log (Real.exp_pos 1) (by
      have := Real.exp_one_lt_three
      linarith)
  have hLx : 0 ≤ L x := le_trans zero_le_one hL1
  obtain ⟨hc1, hc2⟩ := hcut x hxXc
  have hc2' : (1 : ℝ) ≤ cutoff ε x := le_trans (by norm_num) (le_max_left 2 _)
  have hw1 : (1 : ℝ) ≤ wof x := by
    rw [wof]
    exact Real.one_le_exp (Real.rpow_nonneg hLx _)
  have hgwx : cutoff ε x * wof x + 1 ≤ 2 * x ^ (ε / 8) := by
    have h1 : (1 : ℝ) ≤ x ^ (ε / 8) :=
      Real.one_le_rpow hx1 (by positivity)
    nlinarith
  set Ta := max 1 (2 * M x) with hTa
  set Tb := max 1 (2 * N x) with hTb
  have hTa1 : (1 : ℝ) ≤ Ta := le_max_left _ _
  have hTb1 : (1 : ℝ) ≤ Tb := le_max_left _ _
  have hsumA : (∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) ≤ Ta * (1 + Real.log Ta) ^ K :=
    sum_norm_le a B K ha hK (M x) x
  have hsumB : (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖) ≤ Tb * (1 + Real.log Tb) ^ K :=
    sum_norm_le b B K hb hK (N x) x
  have hM55 : max (M x) 0 ≤ x ^ (0.55 : ℝ) := by
    rcases hr x with h1 | h2
    · have h := le_pow_sub_left x (M x) (N x) 0.45 0.225 hx0 h1
      exact max_le (h.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
        (Real.rpow_nonneg hx0.le _)
    · have hM : M x ≤ x ^ (0.46 + ε / 8) := le_trans (le_max_left _ _) h2
      refine max_le ?_ (Real.rpow_nonneg hx0.le _)
      refine hM.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
      nlinarith [hεs]
  have hN55 : max (N x) 0 ≤ x ^ (0.55 : ℝ) := by
    rcases hr x with h1 | h2
    · have h := le_pow_sub_right x (M x) (N x) 0.45 0.225 hx0 h1
      exact max_le (h.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)))
        (Real.rpow_nonneg hx0.le _)
    · have hM : N x ≤ x ^ (0.46 + ε / 8) := le_trans (le_max_right _ _) h2
      refine max_le ?_ (Real.rpow_nonneg hx0.le _)
      refine hM.trans (Real.rpow_le_rpow_of_exponent_le hx1 ?_)
      nlinarith [hεs]
  have hTa_le : Ta ≤ 2 * (1 + max (M x) 0) := by
    have h : max 1 (2 * M x) ≤ 2 * (1 + max (M x) 0) := by
      rcases le_or_gt (M x) 0 with hc | hc
      · have h2M : 2 * M x ≤ 0 := by linarith
        rw [max_eq_left (by linarith)]
        have h0 : (0 : ℝ) ≤ max (M x) 0 := le_max_right _ _
        linarith
      · have h2 : 2 * M x ≤ 2 * (1 + max (M x) 0) := by
          have h3 : M x ≤ max (M x) 0 := le_max_left _ _
          linarith
        exact max_le (by have := le_max_right (M x) (0 : ℝ); linarith) h2
    simpa only [hTa] using h
  have hTb_le : Tb ≤ 2 * (1 + max (N x) 0) := by
    have h : max 1 (2 * N x) ≤ 2 * (1 + max (N x) 0) := by
      rcases le_or_gt (N x) 0 with hc | hc
      · have h2N : 2 * N x ≤ 0 := by linarith
        rw [max_eq_left (by linarith)]
        have h0 : (0 : ℝ) ≤ max (N x) 0 := le_max_right _ _
        linarith
      · have h2 : 2 * N x ≤ 2 * (1 + max (N x) 0) := by
          have h3 : N x ≤ max (N x) 0 := le_max_left _ _
          linarith
        exact max_le (by have := le_max_right (N x) (0 : ℝ); linarith) h2
    simpa only [hTb] using h
  have hlogTgen : ∀ (T W : ℝ), (1 : ℝ) ≤ T → T ≤ 2 * (1 + W) → W ≤ x ^ (0.55 : ℝ) →
      1 + Real.log T ≤ 8 * L x := by
    intro T W hT hTle hW
    have hTpos : (0 : ℝ) < T := by linarith
    have hx55 : (1 : ℝ) ≤ x ^ (0.55 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have h4 : T ≤ 4 * x ^ (0.55 : ℝ) := by
      nlinarith
    have h5 : Real.log T ≤ Real.log 4 + 0.55 * Real.log x := by
      have h := Real.log_le_log hTpos h4
      rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h
    have hlog4' : Real.log 4 ≤ 3 := by
      have h6 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    have hLdef : L x = Real.log x := rfl
    linarith
  have hlogTa : 1 + Real.log Ta ≤ 8 * L x := hlogTgen Ta (max (M x) 0) hTa1 hTa_le hM55
  have hlogTb : 1 + Real.log Tb ≤ 8 * L x := hlogTgen Tb (max (N x) 0) hTb1 hTb_le hN55
  have hA0 : (0 : ℝ) ≤ ∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hB0 : (0 : ℝ) ≤ ∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hTa0 : (0 : ℝ) ≤ Ta := le_trans zero_le_one hTa1
  have hTb0 : (0 : ℝ) ≤ Tb := le_trans zero_le_one hTb1
  have hLA0 : (0 : ℝ) ≤ 8 * L x := by linarith
  have hAB : ((∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) *
        (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖))
      ≤ Ta * Tb * (8 * L x) ^ (2 * K) := by
    have h1 : (∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) ≤ Ta * (8 * L x) ^ K := by
      refine hsumA.trans ?_
      have h0 : (0 : ℝ) ≤ 1 + Real.log Ta := by
        have := Real.log_nonneg hTa1
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hlogTa K) hTa0
    have h2 : (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖) ≤ Tb * (8 * L x) ^ K := by
      refine hsumB.trans ?_
      have h0 : (0 : ℝ) ≤ 1 + Real.log Tb := by
        have := Real.log_nonneg hTb1
        linarith
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hlogTb K) hTb0
    calc (∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) * (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖)
        ≤ (Ta * (8 * L x) ^ K) * (Tb * (8 * L x) ^ K) := mul_le_mul h1 h2 hB0 (by positivity)
      _ = Ta * Tb * (8 * L x) ^ (2 * K) := by ring
  have finish : ∀ θ : ℝ, (0.47 : ℝ) ≤ θ → θ + 1 / 50 + ε / 8 ≤ 0.96 →
      Ta * Tb ≤ 16 * x ^ θ →
      2 * ((∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) *
          (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖)) * (cutoff ε x * wof x + 1)
        ≤ 64 * 8 ^ (2 * K) * Clog * x ^ (0.96 : ℝ) := by
    intro θ hθ hθfin hTT
    have hLle : L x ^ (2 * K) ≤ Clog * x ^ (1 / 50 : ℝ) := by
      have h1 : L x ≤ 1 + Real.log x := by
        have hLdef : L x = Real.log x := rfl
        linarith
      exact (pow_le_pow_left₀ hLx h1 _).trans (hlogb x hxXlog)
    have hL2 : (8 * L x : ℝ) ^ (2 * K) ≤ 8 ^ (2 * K) * Clog * x ^ (1 / 50 : ℝ) := by
      rw [mul_pow]
      calc 8 ^ (2 * K) * L x ^ (2 * K) ≤ 8 ^ (2 * K) * (Clog * x ^ (1 / 50 : ℝ)) :=
            mul_le_mul_of_nonneg_left hLle (by positivity)
        _ = 8 ^ (2 * K) * Clog * x ^ (1 / 50 : ℝ) := by ring
    have hstep1 : 2 * ((∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) *
          (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖)) * (cutoff ε x * wof x + 1)
        ≤ 2 * (Ta * Tb * (8 * L x) ^ (2 * K)) * (2 * x ^ (ε / 8)) := by
      have h1 : 2 * ((∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) *
            (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖)) * (cutoff ε x * wof x + 1)
          ≤ 2 * ((∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) *
            (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖)) * (2 * x ^ (ε / 8)) :=
        mul_le_mul_of_nonneg_left hgwx (by positivity)
      refine h1.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left hAB (by norm_num)
    have hstep2 : 2 * (Ta * Tb * (8 * L x) ^ (2 * K)) * (2 * x ^ (ε / 8))
        ≤ 2 * ((16 * x ^ θ) * (8 ^ (2 * K) * Clog * x ^ (1 / 50 : ℝ))) * (2 * x ^ (ε / 8)) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul hTT hL2 (by positivity) (by positivity)
    have hstep3 : 2 * ((16 * x ^ θ) * (8 ^ (2 * K) * Clog * x ^ (1 / 50 : ℝ))) *
        (2 * x ^ (ε / 8)) = 64 * 8 ^ (2 * K) * Clog * x ^ (ε / 8 + θ + 1 / 50 : ℝ) := by
      have hcomb : x ^ (ε / 8) * (x ^ θ * x ^ (1 / 50 : ℝ)) = x ^ (ε / 8 + θ + 1 / 50 : ℝ) := by
        have e1 : x ^ (θ + 1 / 50 : ℝ) = x ^ θ * x ^ (1 / 50 : ℝ) := Real.rpow_add hx0 θ (1 / 50)
        have e2 : x ^ (ε / 8 + θ + 1 / 50 : ℝ) = x ^ (ε / 8) * x ^ (θ + 1 / 50 : ℝ) := by
          rw [show ε / 8 + θ + 1 / 50 = ε / 8 + (θ + 1 / 50) by ring]
          exact Real.rpow_add hx0 (ε / 8) (θ + 1 / 50)
        rw [e2, e1]
      calc 2 * ((16 * x ^ θ) * (8 ^ (2 * K) * Clog * x ^ (1 / 50 : ℝ))) * (2 * x ^ (ε / 8))
          = (64 * 8 ^ (2 * K) * Clog) * (x ^ (ε / 8) * (x ^ θ * x ^ (1 / 50 : ℝ))) := by ring
        _ = (64 * 8 ^ (2 * K) * Clog) * x ^ (ε / 8 + θ + 1 / 50 : ℝ) := by rw [hcomb]
        _ = 64 * 8 ^ (2 * K) * Clog * x ^ (ε / 8 + θ + 1 / 50 : ℝ) := by ring
    have hstep4 : 64 * 8 ^ (2 * K) * Clog * x ^ (ε / 8 + θ + 1 / 50 : ℝ)
        ≤ 64 * 8 ^ (2 * K) * Clog * x ^ (0.96 : ℝ) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hexp : ε / 8 + θ + 1 / 50 = θ + 1 / 50 + ε / 8 := by ring
      rw [hexp]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hθfin
    exact hstep1.trans (hstep2.trans (hstep3.trans_le hstep4))
  rcases hr x with h1 | h2
  · have hx775 : (1 : ℝ) ≤ x ^ (0.775 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
    have ht1 : max (M x) 0 ≤ x ^ (0.775 : ℝ) :=
      hM55.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    have ht2 : max (N x) 0 ≤ x ^ (0.775 : ℝ) :=
      hN55.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    have hprod : max (M x) 0 * max (N x) 0 ≤ x ^ (0.775 : ℝ) := by
      have hx45 : (0 : ℝ) < x ^ (0.45 : ℝ) := Real.rpow_pos_of_pos hx0 _
      have hx225 : (0 : ℝ) < x ^ (0.225 : ℝ) := Real.rpow_pos_of_pos hx0 _
      have h1' : max (M x) 0 ≤ max (x ^ (0.45 : ℝ)) (M x) :=
        max_le (le_max_right _ _) (le_trans hx45.le (le_max_left _ _))
      have h2' : max (N x) 0 ≤ max (x ^ (0.225 : ℝ)) (N x) :=
        max_le (le_max_right _ _) (le_trans hx225.le (le_max_left _ _))
      exact (mul_le_mul h1' h2' (le_max_right _ _) (le_trans hx45.le (le_max_left _ _))).trans h1
    have hexp : (1 + max (M x) 0) * (1 + max (N x) 0) ≤ 4 * x ^ (0.775 : ℝ) := by
      have h0a : (0 : ℝ) ≤ max (M x) 0 := le_max_right _ _
      have h0b : (0 : ℝ) ≤ max (N x) 0 := le_max_right _ _
      nlinarith [hprod, ht1, ht2, hx775, mul_nonneg h0a h0b]
    have hTT : Ta * Tb ≤ 16 * x ^ (0.775 : ℝ) := by
      nlinarith [hTa_le, hTb_le, hexp, hprod, ht1, ht2, hx775,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + max (M x) 0)
          (by linarith : (0 : ℝ) ≤ 1 + max (N x) 0)]
    exact finish 0.775 (by norm_num) (by nlinarith [hεs]) hTT
  · have ht_le : max (M x) 0 ≤ x ^ (0.46 + ε / 8) :=
      max_le ((le_trans (le_max_left _ _) h2))
        (le_trans (by linarith) (Real.one_le_rpow hx1 (by linarith)))
    have ht2_le : max (N x) 0 ≤ x ^ (0.46 + ε / 8) :=
      max_le ((le_trans (le_max_right _ _) h2))
        (le_trans (by linarith) (Real.one_le_rpow hx1 (by linarith)))
    have htge1 : (1 : ℝ) ≤ x ^ (0.46 + ε / 8) := Real.one_le_rpow hx1 (by linarith)
    have hprod : max (M x) 0 * max (N x) 0 ≤ x ^ (2 * (0.46 + ε / 8)) := by
      rw [show 2 * (0.46 + ε / 8) = (0.46 + ε / 8) + (0.46 + ε / 8) by ring,
        Real.rpow_add hx0]
      exact mul_le_mul ht_le ht2_le (le_max_right _ _) (le_trans zero_le_one htge1)
    have hexp : (1 + max (M x) 0) * (1 + max (N x) 0) ≤ 4 * x ^ (2 * (0.46 + ε / 8)) := by
      have h1' : 1 + max (M x) 0 ≤ 1 + x ^ (0.46 + ε / 8) := by linarith
      have h2' : 1 + max (N x) 0 ≤ 1 + x ^ (0.46 + ε / 8) := by linarith
      have hpos : (0 : ℝ) ≤ 1 + x ^ (0.46 + ε / 8) := by linarith
      have h3 : (1 + x ^ (0.46 + ε / 8)) * (1 + x ^ (0.46 + ε / 8))
          ≤ 4 * (x ^ (0.46 + ε / 8)) ^ 2 := by
        nlinarith [htge1, Real.rpow_pos_of_pos hx0 (0.46 + ε / 8)]
      refine (mul_le_mul h1' h2' (by linarith) hpos).trans (h3.trans (le_of_eq ?_))
      rw [sq, ← Real.rpow_add hx0]
      ring_nf
    have hexp2 : 2 * (0.46 + ε / 8) = 0.92 + ε / 4 := by ring
    have hTT : Ta * Tb ≤ 16 * x ^ (0.92 + ε / 4) := by
      rw [← hexp2]
      nlinarith [hTa_le, hTb_le, hexp,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + max (M x) 0)
          (by linarith : (0 : ℝ) ≤ 1 + max (N x) 0)]
    exact finish (0.92 + ε / 4) (by nlinarith [hε]) (by nlinarith [hεs]) hTT


/-- `leaf_err_rearrange` of SPLIT_Decomp409b, verbatim. CONDITIONAL ON `leaf_err_swap`,
`leaf_err_harmonic` and `leaf_err_remainder`. -/
theorem leaf_err_rearrange_of_leaves :
    ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
      ∀ (B : ℝ) (a b : ℝ → ℕ → ℂ) (M N : ℝ → ℝ),
      (∀ x k, ‖a x k‖ ≤ tau k ^ B) → (∀ x k, ‖b x k‖ ≤ tau k ^ B) →
      (∀ x, max (x ^ (0.45 : ℝ)) (M x) * max (x ^ (0.225 : ℝ)) (N x) ≤ x ^ (0.775 : ℝ) ∨
        max (M x) (N x) ≤ x ^ (0.46 + ε / 8)) →
      ∃ C K X0 : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ x : ℝ, X0 ≤ x →
        ∑ k ∈ Finset.Ioc ⌊x - y1 x⌋₊ ⌊x⌋₊,
          conv2E (a x) (b x) (M x) (N x) (wof x) (cutoff ε x) k ≤
            C * (y1 x * L x ^ K *
              ∑ d ∈ (siftingProduct (wof x)).divisors.filter
                (fun d => cutoff ε x ≤ (d : ℝ) ∧ (d : ℝ) < cutoff ε x * wof x), (1 / (d : ℝ))
              + x ^ (0.96 : ℝ)) := by
  obtain ⟨ε0, hε0, hrem⟩ := leaf_err_remainder
  refine ⟨ε0, hε0, ?_⟩
  intro ε hε hεs B a b M N ha hb hr
  obtain ⟨C1, K, X1, hK, h1⟩ := leaf_err_harmonic ε hε B a b M N ha hb hr
  obtain ⟨C2, X2, h2⟩ := hrem ε hε hεs B a b M N ha hb hr
  refine ⟨max (max C1 C2) 0, K, max (max X1 X2) 1, le_max_right _ _, hK, ?_⟩
  intro x hx
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (1 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  have hγ : (1 : ℝ) ≤ cutoff ε x := le_trans (by norm_num) (le_max_left _ _)
  have hw : (1 : ℝ) ≤ wof x := by
    unfold wof
    exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg hx3) _)
  have hy : 0 ≤ y1 x := (y1_pos (by linarith)).le
  have hL : 0 ≤ L x ^ K := Real.rpow_nonneg (Real.log_nonneg hx3) _
  set S := ∑ d ∈ (siftingProduct (wof x)).divisors.filter
    (fun d => cutoff ε x ≤ (d : ℝ) ∧ (d : ℝ) < cutoff ε x * wof x), (1 / (d : ℝ)) with hS
  have hS0 : 0 ≤ S := by
    rw [hS]
    refine Finset.sum_nonneg fun d hd => ?_
    have h1 : cutoff ε x ≤ d := (Finset.mem_filter.mp hd).2.1
    exact one_div_nonneg.mpr (by linarith)
  have hsw := leaf_err_swap x (M x) (N x) (wof x) (cutoff ε x) (a x) (b x) hx3 hγ hw
  have hh := h1 x hx1
  have hrr := h2 x hx2
  have hxp : 0 ≤ x ^ (0.96 : ℝ) := Real.rpow_nonneg (by linarith) _
  set C := max (max C1 C2) 0
  have hC1 : C1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC2 : C2 ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hmain : y1 x * ((∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖ / (m : ℝ)) *
          (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖ / (n : ℝ))) * S ≤
        C * (y1 x * L x ^ K * S) := by
    have hyS : 0 ≤ y1 x * S := mul_nonneg hy hS0
    calc _ = (y1 x * S) * ((∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖ / (m : ℝ)) *
          (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖ / (n : ℝ))) := by ring
      _ ≤ (y1 x * S) * (C1 * L x ^ K) := mul_le_mul_of_nonneg_left hh hyS
      _ ≤ (y1 x * S) * (C * L x ^ K) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC1 hL) hyS
      _ = C * (y1 x * L x ^ K * S) := by ring
  have hrem' : 2 * ((∑ m ∈ Ioc ⌊M x⌋₊ ⌊2 * M x⌋₊, ‖a x m‖) *
      (∑ n ∈ Ioc ⌊N x⌋₊ ⌊2 * N x⌋₊, ‖b x n‖)) * (cutoff ε x * wof x + 1) ≤
        C * x ^ (0.96 : ℝ) := hrr.trans (mul_le_mul_of_nonneg_right hC2 hxp)
  calc _ ≤ _ := hsw
    _ ≤ C * (y1 x * L x ^ K * S) + C * x ^ (0.96 : ℝ) := add_le_add hmain hrem'
    _ = _ := by ring

#print axioms leaf_err_swap
#print axioms leaf_err_harmonic
#print axioms leaf_err_remainder
#print axioms leaf_err_rearrange_of_leaves

end LeanLab.BakerHarmanPintz1997.Decomp409b
