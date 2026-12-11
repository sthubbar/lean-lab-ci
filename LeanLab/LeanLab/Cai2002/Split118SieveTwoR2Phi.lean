/-
P0044, Cai 2002, page 603, display 4.11: the split of the LEAF leaf118TwoR_R2_totient_recip_S3R2 of
Split118SieveTwoR2.lean, the sum of 1/φ(m) over 1 ≤ m ≤ n at most C (1 + log n), into the two
classical facts behind it: the divisor identity m/φ(m) = Σ_{d ∣ m} μ(d)²/φ(d), and the convergence of
Σ_d μ(d)²/(d φ(d)). Swapping the sums, Σ_{m ≤ n} 1/φ(m) = Σ_{d ≤ n} μ(d)²/φ(d) Σ_{k ≤ n/d} 1/(d k),
at most (1 + log n) times the convergent series. The swap and the harmonic bound are proved here.
AI wrote the Lean code, Claude, burst-20261209 session S3 and burst-20261210 session S4 (both LEAFs proved). Binary Goldbach is open.
-/
import Mathlib
import LeanLab.Cai2002.Split118SieveTwoR3

open Finset Real

noncomputable section
namespace LeanLab.Cai2002

open ArithmeticFunction in
/-- Cai 2002 page 603, display 4.11, the 1/φ sum used there; the divisor identity
m/φ(m) = the sum over d ∣ m of μ(d)²/φ(d), both sides multiplicative and equal to p/(p - 1) at
prime powers p^k. PROVED in burst-20261210 S4, formerly an EASY LEAF. -/
theorem leaf118TwoR2Phi_identity (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) / (Nat.totient m : ℝ) =
      ∑ d ∈ m.divisors, (if Squarefree d then (1 : ℝ) else 0) / (Nat.totient d : ℝ) := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun d => (if Squarefree d then (1 : ℝ) else 0) / (Nat.totient d : ℝ), by simp⟩
  let h : ArithmeticFunction ℝ :=
    ⟨fun d => (d : ℝ) / (Nat.totient d : ℝ), by simp⟩
  have hf : f.IsMultiplicative := by
    refine ⟨by simp [f], ?_⟩
    intro a b hab
    show (if Squarefree (a * b) then (1 : ℝ) else 0) / (Nat.totient (a * b) : ℝ) =
      ((if Squarefree a then (1 : ℝ) else 0) / (Nat.totient a : ℝ)) *
      ((if Squarefree b then (1 : ℝ) else 0) / (Nat.totient b : ℝ))
    rw [Nat.totient_mul hab]
    push_cast
    have e : Squarefree (a * b) ↔ Squarefree a ∧ Squarefree b := by
      rw [Nat.squarefree_mul_iff]; exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hab, h⟩⟩
    by_cases ha : Squarefree a <;> by_cases hb : Squarefree b <;> simp [e, ha, hb, mul_comm]
  have hh : h.IsMultiplicative := by
    refine ⟨by simp [h], ?_⟩
    intro a b hab
    show ((a * b : ℕ) : ℝ) / (Nat.totient (a * b) : ℝ) =
      ((a : ℝ) / (Nat.totient a : ℝ)) * ((b : ℝ) / (Nat.totient b : ℝ))
    rw [Nat.totient_mul hab]
    push_cast
    rw [div_mul_div_comm]
  have hg : (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative := by
    have := hf.mul (isMultiplicative_zeta.natCast (R := ℝ))
    simpa using this
  have key : h = (f * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) := by
    rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ hh _ hg]
    intro p i hp
    rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpm : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hfx : ∀ x : ℕ, f (p ^ x) =
        if x = 0 then 1 else if x = 1 then 1 / ((p : ℝ) - 1) else 0 := by
      intro x
      show (if Squarefree (p ^ x) then (1 : ℝ) else 0) / (Nat.totient (p ^ x) : ℝ) = _
      rcases Nat.eq_zero_or_pos x with rfl | hx
      · simp
      · obtain ⟨k, rfl⟩ : ∃ k, x = k + 1 := ⟨x - 1, by omega⟩
        rw [Nat.totient_prime_pow_succ hp]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · have : Squarefree p := hp.squarefree
          simp [this, Nat.cast_sub hp.one_le]
        · have : ¬ Squarefree (p ^ (k + 1)) := by
            rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
            omega
          simp [this]
          intro h0
          omega
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [h, f]
    · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
      have hsub : ({0, 1} : Finset ℕ) ⊆ range (k + 1 + 1) := by
        intro x hx
        simp at hx
        simp
        omega
      rw [← Finset.sum_subset hsub (by
        intro x hx hx2
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton, not_or] at hx hx2
        rw [hfx]
        simp [hx2.1, hx2.2])]
      rw [Finset.sum_pair (by norm_num), hfx, hfx]
      show (p ^ (k + 1) : ℕ) / (Nat.totient (p ^ (k + 1)) : ℝ) = _
      rw [Nat.totient_prime_pow_succ hp]
      push_cast [Nat.cast_sub hp.one_le]
      field_simp
      ring
  have := congrArg (fun F : ArithmeticFunction ℝ => F m) key
  simp only [coe_mul_zeta_apply] at this
  exact this

lemma tele_aux118R2Phi (n : ℕ) :
    ∑ k ∈ Icc 2 (n+1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    have h1 : (m : ℝ) + 1 > 0 := by positivity
    field_simp
    ring

lemma tele_le118R2Phi (n : ℕ) :
    ∑ k ∈ Icc 2 n, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ 1 := by
  rcases n with _ | m
  · simp
  · rw [tele_aux118R2Phi]
    have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
    linarith

lemma summand_eq118R2Phi (d : ℕ) (hd : Squarefree d) :
    (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) =
      ∏ p ∈ d.primeFactors, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  have h1 := Nat.totient_mul_prod_primeFactors d
  have h2 := Nat.prod_primeFactors_of_squarefree hd
  rw [h2] at h1
  have h3 : Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
    have : d ≠ 0 := hd0
    have h4 : Nat.totient d * d = d * ∏ p ∈ d.primeFactors, (p - 1) := h1
    rw [mul_comm] at h4
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd0) h4
  have h5 : (Nat.totient d : ℝ) = ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    rw [h3]
    push_cast
    apply Finset.prod_congr rfl
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub this]
    simp
  have h6 : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← h2]
    push_cast
    rfl
  rw [h5]
  conv_lhs => rw [h6]
  rw [← Finset.prod_mul_distrib, one_div, ← Finset.prod_inv_distrib]
  simp [one_div]

/-- Cai 2002 page 603, display 4.11, the 1/φ sum used there; the series of
μ(d)²/(d φ(d)) has bounded partial sums, since its Euler product over p of 1 + 1/(p (p - 1))
converges; the proof bounds the partial sums by exp 1. PROVED in burst-20261210 S4, formerly an
EASY LEAF. -/
theorem leaf118TwoR2Phi_series :
    ∃ S : ℝ, ∀ n : ℕ,
      ∑ d ∈ Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤ S := by
  refine ⟨Real.exp 1, fun n => ?_⟩
  set g : ℕ → ℝ := fun p => (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) with hg
  set P : Finset ℕ := (Finset.range (n+1)).filter Nat.Prime with hP
  have hgnn : ∀ p ∈ P, 0 ≤ g p := by
    intro p hp
    have hpp : Nat.Prime p := (Finset.mem_filter.mp hp).2
    have : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    simp only [hg]
    apply div_nonneg zero_le_one
    apply mul_nonneg <;> linarith
  -- rewrite the sum
  have e1 : ∑ d ∈ Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) / ((d : ℝ) * (Nat.totient d : ℝ))
      = ∑ d ∈ (Icc 1 n).filter Squarefree, ∏ p ∈ d.primeFactors, g p := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro d _
    split_ifs with h
    · rw [one_div, ← one_div]
      exact summand_eq118R2Phi d h
    · simp
  rw [e1]
  have hinj : Set.InjOn (fun d : ℕ => d.primeFactors) ↑((Icc 1 n).filter Squarefree) := by
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    simp only at hab
    rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb', hab]
  have e2 : ∑ d ∈ (Icc 1 n).filter Squarefree, ∏ p ∈ d.primeFactors, g p
      = ∑ s ∈ ((Icc 1 n).filter Squarefree).image (fun d => d.primeFactors), ∏ p ∈ s, g p := by
    rw [Finset.sum_image hinj]
  rw [e2]
  have hsub : ((Icc 1 n).filter Squarefree).image (fun d => d.primeFactors) ⊆ P.powerset := by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    have hd1 := (Finset.mem_filter.mp hd).1
    rw [Finset.mem_Icc] at hd1
    rw [Finset.mem_powerset]
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have : p ≤ d := Nat.le_of_dvd (by omega) hpd
    simp only [hP, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hpp⟩
  have e3 : ∑ s ∈ ((Icc 1 n).filter Squarefree).image (fun d => d.primeFactors), ∏ p ∈ s, g p
      ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, g p := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro s hs _
    apply Finset.prod_nonneg
    intro p hp
    exact hgnn p (Finset.mem_powerset.mp hs hp)
  have e4 : ∑ s ∈ P.powerset, ∏ p ∈ s, g p = ∏ p ∈ P, (1 + g p) := by
    rw [Finset.prod_one_add]
  have e5 : ∏ p ∈ P, (1 + g p) ≤ ∏ p ∈ P, Real.exp (g p) := by
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
    · have := hgnn p hp
      linarith
    · have := Real.add_one_le_exp (g p)
      linarith
  have e6 : ∏ p ∈ P, Real.exp (g p) = Real.exp (∑ p ∈ P, g p) := by
    rw [Real.exp_sum]
  have hPsub : P ⊆ Icc 2 n := by
    intro p hp
    simp only [hP, Finset.mem_filter, Finset.mem_range] at hp
    rw [Finset.mem_Icc]
    exact ⟨hp.2.two_le, by omega⟩
  have e7 : ∑ p ∈ P, g p ≤ ∑ k ∈ Icc 2 n, g k := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hPsub
    intro k hk _
    have hk2 := (Finset.mem_Icc.mp hk).1
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    simp only [hg]
    apply div_nonneg zero_le_one
    apply mul_nonneg <;> linarith
  have e8 : ∑ k ∈ Icc 2 n, g k ≤ 1 := tele_le118R2Phi n
  calc _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, g p := e3
    _ = ∏ p ∈ P, (1 + g p) := e4
    _ ≤ ∏ p ∈ P, Real.exp (g p) := e5
    _ = Real.exp (∑ p ∈ P, g p) := e6
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)

/-- The inner sum of the swap: the sum of 1/m over m ≤ n with d ∣ m is at most (1 + log n)/d. -/
theorem inner_mult_le118R2Phi (n d : ℕ) (hd : 1 ≤ d) :
    ∑ m ∈ (Icc 1 n).filter (fun m => d ∣ m), (1 : ℝ) / m ≤ (1 + Real.log n) / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hsub : ∑ m ∈ (Icc 1 n).filter (fun m => d ∣ m), (1 : ℝ) / m =
      ∑ k ∈ (Icc 1 (n / d)), (1 : ℝ) / ((d * k : ℕ) : ℝ) := by
    symm
    apply Finset.sum_nbij' (fun k => d * k) (fun m => m / d)
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right d k⟩
      calc d * k ≤ d * (n / d) := Nat.mul_le_mul_left d hk.2
        _ ≤ n := Nat.mul_div_le n d
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      obtain ⟨⟨h1, h2⟩, ⟨c, rfl⟩⟩ := hm
      have hc : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h | h
        · simp [h] at h1
        · exact h
      rw [Nat.mul_div_cancel_left c (by omega)]
      exact ⟨hc, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [Nat.mul_comm d c])⟩
    · intro k _
      simp [Nat.mul_div_cancel_left k (by omega : 0 < d)]
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter] at hm
      exact Nat.mul_div_cancel' hm.2
    · intro k _
      rfl
  rw [hsub]
  have h := sum_Icc_inv_le_one_add_log_S3 (n / d)
  have hlog : Real.log ((n / d : ℕ) : ℝ) ≤ Real.log n := by
    rcases Nat.eq_zero_or_pos (n / d) with h0 | h0
    · rw [h0]; simp [Real.log_nonneg_iff, Real.log_natCast_nonneg]
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast Nat.div_le_self n d)
  have e : ∑ k ∈ Icc 1 (n / d), (1 : ℝ) / ((d * k : ℕ) : ℝ) =
      (∑ k ∈ Icc 1 (n / d), (1 : ℝ) / k) / d := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    field_simp
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hd0.le

/-- Page 603 display 4.11: the statement of leaf118TwoR_R2_totient_recip_S3R2, from the two LEAF
pieces above, by swapping the sums over m and d ∣ m. -/
theorem leaf118TwoR_R2_totient_recip_split118R2Phi : ∃ C : ℝ, ∀ n : ℕ,
    (∑ m ∈ Finset.Icc 1 n, (1 / (Nat.totient m : ℝ))) ≤ C * (1 + Real.log n) := by
  obtain ⟨S, hS⟩ := leaf118TwoR2Phi_series
  refine ⟨S, fun n => ?_⟩
  set g : ℕ → ℝ := fun d => (if Squarefree d then (1 : ℝ) else 0) / (Nat.totient d : ℝ) with hg
  have hg0 : ∀ d, 0 ≤ g d := fun d => by
    simp only [hg]; split_ifs <;> positivity
  have h1 : ∑ m ∈ Icc 1 n, (1 / (Nat.totient m : ℝ)) =
      ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, g d * (1 / (m : ℝ)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [← Finset.sum_mul, ← leaf118TwoR2Phi_identity m hm1]
    have ht : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm1
    field_simp
  have h2 : ∑ m ∈ Icc 1 n, ∑ d ∈ m.divisors, g d * (1 / (m : ℝ)) =
      ∑ d ∈ Icc 1 n, ∑ m ∈ (Icc 1 n).filter (fun m => d ∣ m), g d * (1 / (m : ℝ)) := by
    rw [Finset.sum_comm' (t' := Icc 1 n) (s' := fun d => (Icc 1 n).filter (fun m => d ∣ m))]
    intro m d
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨a1, a2⟩, hdv, -⟩
      exact ⟨⟨⟨a1, a2⟩, hdv⟩, Nat.pos_of_dvd_of_pos hdv (by omega),
        le_trans (Nat.le_of_dvd (by omega) hdv) a2⟩
    · rintro ⟨⟨⟨a1, a2⟩, hdv⟩, -⟩
      exact ⟨⟨a1, a2⟩, hdv, by omega⟩
  have h3 : ∀ d ∈ Icc 1 n, ∑ m ∈ (Icc 1 n).filter (fun m => d ∣ m), g d * (1 / (m : ℝ)) ≤
      (if Squarefree d then (1 : ℝ) else 0) / ((d : ℝ) * (Nat.totient d : ℝ)) * (1 + Real.log n) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (inner_mult_le118R2Phi n d hd1) (hg0 d)
    refine this.trans (le_of_eq ?_)
    simp only [hg]
    have ht : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd1
    field_simp
  have hlog : 0 ≤ 1 + Real.log n := by linarith [Real.log_natCast_nonneg n]
  rw [h1, h2]
  calc _ ≤ ∑ d ∈ Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) /
        ((d : ℝ) * (Nat.totient d : ℝ)) * (1 + Real.log n) := Finset.sum_le_sum h3
    _ = (∑ d ∈ Icc 1 n, (if Squarefree d then (1 : ℝ) else 0) /
        ((d : ℝ) * (Nat.totient d : ℝ))) * (1 + Real.log n) := by rw [Finset.sum_mul]
    _ ≤ S * (1 + Real.log n) := mul_le_mul_of_nonneg_right (hS n) hlog

end LeanLab.Cai2002
