import LeanLab.Teravainen2016.Prop51Split1122b
import LeanLab.Teravainen2016.SingularLower1122d

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016
open SingularLower1122d

/-! ### Split of `display71_half` -/

private theorem singularLocal_nonneg (K c : ℤ) (p : ℕ) (hp : p.Prime) :
    0 ≤ singularLocal K c p := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcard_le : ((#((range p).filter (fun n : ℕ => (K * n + c) % p = 0)) : ℝ) ≤ p) := by
    exact_mod_cast card_filter_le (range p) _
  have hcard_le01 :
      ((#((range p).filter
        (fun n : ℕ => (K * n + c) % p = 0 ∨ (K * n + c) % p = 1)) : ℝ) ≤ p) := by
    exact_mod_cast card_filter_le (range p) _
  unfold singularLocal
  split_ifs with h4 h3
  · exact zero_le_one
  · have hp5 : (5 : ℕ) ≤ p := by
      have := hp.two_le
      rcases Nat.lt_or_ge p 5 with h | h
      · interval_cases p <;> simp_all [Nat.Prime]
      · exact h
    have hpR : (5 : ℝ) ≤ p := by exact_mod_cast hp5
    have hden : (0 : ℝ) < 1 - 2 / p := by
      rw [sub_pos, div_lt_one hp0]; linarith
    have hnum : (0 : ℝ) ≤
        1 - (#((range p).filter
          (fun n : ℕ => (K * n + c) % p = 0 ∨ (K * n + c) % p = 1)) : ℝ) / p := by
      rw [sub_nonneg, div_le_one hp0]; exact hcard_le01
    exact mul_nonneg hnum (inv_nonneg.mpr hden.le)
  · have hden : (0 : ℝ) < 1 - 1 / p := by
      rw [sub_pos, div_lt_one hp0]
      exact_mod_cast hp.one_lt
    have hnum : (0 : ℝ) ≤
        1 - (#((range p).filter (fun n : ℕ => (K * n + c) % p = 0)) : ℝ) / p := by
      rw [sub_nonneg, div_le_one hp0]; exact hcard_le
    exact mul_nonneg hnum (inv_nonneg.mpr hden.le)

/-- LEAF: the singular product `singularS K c` is nonnegative for every pair of integers `K`, `c`.
Each local factor is a nonnegative quotient: at `p = 2` both the numerator and denominator have
the same sign, at `p ≡ 3 (mod 4)` other than `3` the denominator `1 - 2 / p` is positive, and at
the remaining primes the denominator `1 - 1 / p` is positive. This step separates the sign of the
singular factor from the analytic estimate. -/
theorem leaf_display71_half_singularS_nonnegative (K c : ℤ) :
    0 ≤ singularS K c := by
  unfold singularS
  exact prod_nonneg fun p hp =>
    singularLocal_nonneg K c p (Nat.prime_of_mem_primeFactors hp)

/-- LEAF: the upper half of the singular product comparison. There is an absolute constant
`cU > 0` such that for every admissible pair `J, w`, every amenable shift `0 ≤ b < WW J w` and
every `c₀ ∈ QRes Q (WW J w) b`, the singular product is at most `cU` times
`(W / φ(W))^(3/2) * Q / #QRes`. This isolates the local-factor bookkeeping from the weighted
prime estimate. -/
/-- Reverse Mertens class ratio: the product over `p ≡ 3 (mod 4)` is at most a constant times
the product over the complementary primes in `Sw w`. -/
private theorem mertens_class_ratio_rev : ∃ M : ℝ, 0 < M ∧ ∀ w : ℕ, 4 ≤ w →
    ∏ p ∈ (Sw w).filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ ≤
      M * ∏ p ∈ (Sw w).filter (fun p => ¬ p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ := by
  obtain ⟨B, hB0, HB⟩ := mertens_mod4_bias_proved1122d
  refine ⟨Real.exp (B + 1 / 4), Real.exp_pos _, fun w hw => ?_⟩
  have hSw : Sw w = (Ioc 4 w).filter Nat.Prime := by
    ext p; simp only [Sw, mem_filter, mem_Icc, mem_Ioc]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
  have hbias := HB ((4 : ℕ) : ℝ) (w : ℝ) (by norm_num) (by exact_mod_cast hw)
  rw [Nat.floor_natCast, Nat.floor_natCast, ← hSw] at hbias
  set S := Sw w
  have hS5 : ∀ p ∈ S, p.Prime ∧ 5 ≤ p := fun p hp => Sw_spec w p hp
  have hf1 : S.filter (fun p => ¬ p % 4 = 3) = S.filter (fun p => p % 4 = 1) := by
    refine filter_congr (fun p hp => ?_)
    obtain ⟨hpp, hp5⟩ := hS5 p hp
    have ho := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
    omega
  have hpR : ∀ p ∈ S, (5 : ℝ) ≤ p := fun p hp => by exact_mod_cast (hS5 p hp).2
  have hA3 : ∏ p ∈ S.filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ ≤
      Real.exp (∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / ((p : ℝ) - 1)) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have := hpR p (mem_filter.mp hp).1
      have : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity
    · have := hpR p (mem_filter.mp hp).1
      have e : (1 - 1 / (p : ℝ))⁻¹ = 1 / ((p : ℝ) - 1) + 1 := by
        have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
        have h0 : (p : ℝ) ≠ 0 := by linarith
        field_simp; ring
      rw [e]; exact Real.add_one_le_exp _
  have hA1 : Real.exp (∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 : ℝ) / p) ≤
      ∏ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) (fun p hp => ?_)
    have := hpR p (mem_filter.mp hp).1
    exact exp_le_inv_one_sub (by rw [div_lt_one (by linarith)]; linarith)
  have htel : ∑ p ∈ S.filter (fun p => p % 4 = 3), ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) ≤ 1 / 4 := by
    have hsub : S.filter (fun p => p % 4 = 3) ⊆ Ioc 4 w := by
      intro p hp
      have := (mem_filter.mp hp).1
      rw [hSw] at this
      exact (mem_filter.mp this).1
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => ?_)).trans ?_
    · have : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by have := mem_Ioc.mp hn; omega)
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · rw [telescope_Ioc w hw]
      have : (0 : ℝ) ≤ 1 / w := by positivity
      linarith
  -- one-sided bias gives ∑_{≡1} - ∑_{≡3} ≤ B, so ∑_{≡3} ≤ ∑_{≡1} + B
  have hsum : ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / ((p : ℝ) - 1) ≤
      ∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 : ℝ) / p + (B + 1 / 4) := by
    have e : ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / ((p : ℝ) - 1) =
        ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / p +
          ∑ p ∈ S.filter (fun p => p % 4 = 3), ((1 : ℝ) / ((p : ℝ) - 1) - 1 / p) := by
      rw [← sum_add_distrib]; exact sum_congr rfl (fun p _ => by ring)
    rw [e, hf1]
    have hbias' : ∑ p ∈ S.filter (fun p => p % 4 = 3), (1 : ℝ) / p ≤
        ∑ p ∈ S.filter (fun p => p % 4 = 1), (1 : ℝ) / p + B := by linarith
    linarith
  calc _ ≤ _ := hA3
    _ ≤ Real.exp (∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 : ℝ) / p + (B + 1 / 4)) :=
        Real.exp_le_exp.mpr hsum
    _ = Real.exp (B + 1 / 4) * Real.exp (∑ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 : ℝ) / p) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hA1 (Real.exp_pos _).le

/-- For `p ≥ 5`, `(1 - 2/p)^{-1} ≤ (1 + 5/(3 p^2)) (1 - 1/p)^{-2}`. -/
private theorem gLoc_mod4_le (p : ℕ) (hp5 : (5 : ℝ) ≤ p) (h4 : p % 4 = 3) (hp3 : p ≠ 3) :
    gLoc p ≤ (1 + 5 / (3 * (p : ℝ) ^ 2)) * (1 - 1 / (p : ℝ))⁻¹ ^ 2 := by
  unfold gLoc
  rw [if_pos h4, if_neg hp3]
  have hp0 : (0 : ℝ) < p := by linarith
  have hden : (0 : ℝ) < 1 - 2 / p := by rw [sub_pos, div_lt_one hp0]; linarith
  have hden1 : (0 : ℝ) < 1 - 1 / p := by rw [sub_pos, div_lt_one hp0]; linarith
  have hkey : (1 - 1 / (p : ℝ)) ^ 2 / (1 - 2 / p) ≤ 1 + 5 / (3 * p ^ 2) := by
    have : (1 - 1 / (p : ℝ)) ^ 2 / (1 - 2 / p) = 1 + 1 / (p ^ 2 * (1 - 2 / p)) := by
      have h1 : (p : ℝ) ≠ 0 := by linarith
      have h2 : 1 - 2 / (p : ℝ) ≠ 0 := hden.ne'
      field_simp; ring
    rw [this]
    have hden' : (3 : ℝ) / 5 ≤ 1 - 2 / p := by
      have : (2 : ℝ) / p ≤ 2 / 5 := by
        apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5
      linarith
    have hpos : (0 : ℝ) < p ^ 2 * (1 - 2 / p) := by positivity
    have : 1 / (p ^ 2 * (1 - 2 / p)) ≤ 5 / (3 * p ^ 2) := by
      rw [div_le_div_iff₀ hpos (by positivity)]
      nlinarith
    linarith
  have hinv : (1 - 2 / (p : ℝ))⁻¹ = ((1 - 1 / p) ^ 2 / (1 - 2 / p)) * (1 - 1 / p)⁻¹ ^ 2 := by
    have : (1 - 1 / (p : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hden1.ne'
    field_simp [hden.ne']
  rw [hinv, mul_comm]
  exact mul_le_mul_of_nonneg_right hkey (by positivity)

theorem leaf_display71_half_singular_upper :
    ∃ cU : ℝ, 0 < cU ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
      ∀ Q : ℕ, 1 ≤ Q → ∀ c₀ ∈ QRes Q (WW J w) b,
        singularS ((Q : ℤ) * WW J w) (WW J w * c₀ + b) ≤
          cU * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
            ((Q : ℝ) / #(QRes Q (WW J w) b)) := by
  obtain ⟨M', hM', HM'⟩ := mertens_class_ratio_rev
  set cU : ℝ := 2 * Real.exp (5 / 12) * Real.sqrt M' / (3 : ℝ) ^ ((3 : ℝ) / 2)
  have hcU : 0 < cU := by
    dsimp [cU]; positivity
  refine ⟨cU, hcU, ?_⟩
  intro J w hJ hw b _hb0 _hbW hb Q hQ c₀ hc
  have hwBig1 : (10 : ℝ) ≤ wBig := by
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Real.one_le_rpow (by norm_num) (by positivity))
  have hw4 : 4 ≤ w := by
    have : (4 : ℝ) ≤ w := by linarith
    exact_mod_cast this
  set S := Sw w with hS
  have hS5 : ∀ p ∈ S, 5 ≤ p := fun p hp => (Sw_spec w p hp).2
  have hpR : ∀ p ∈ S, (5 : ℝ) ≤ p := fun p hp => by exact_mod_cast hS5 p hp
  have h3S : 3 ∉ S := fun h => by have := hS5 3 h; omega
  have h2S : 2 ∉ insert 3 S := by
    rw [mem_insert]; rintro (h | h)
    · omega
    · have := hS5 2 h; omega
  set A1 := ∏ p ∈ S.filter (fun p => ¬ p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ with hA1
  set A3 := ∏ p ∈ S.filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ with hA3
  have hhpos : ∀ p ∈ S, 0 < (1 - 1 / (p : ℝ))⁻¹ := fun p hp => by
    have := hpR p hp
    have : 0 < 1 - 1 / (p : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    positivity
  have hA1pos : 0 < A1 := prod_pos (fun p hp => hhpos p (mem_filter.mp hp).1)
  have hA3pos : 0 < A3 := prod_pos (fun p hp => hhpos p (mem_filter.mp hp).1)
  have hratio' : A3 ≤ M' * A1 := HM' w hw4
  have hC : ∏ p ∈ S.filter (fun p => p % 4 = 3), gLoc p ≤
      Real.exp (5 / 12) * A3 ^ 2 := by
    have hfac : ∏ p ∈ S.filter (fun p => p % 4 = 3), gLoc p ≤
        (∏ p ∈ S.filter (fun p => p % 4 = 3), (1 + 5 / (3 * (p : ℝ) ^ 2))) *
          ∏ p ∈ S.filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ ^ 2 := by
      rw [← prod_mul_distrib]
      refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have := hpR p (mem_filter.mp hp).1
        unfold gLoc
        split_ifs <;> positivity
      · obtain ⟨hpS, h4⟩ := mem_filter.mp hp
        exact gLoc_mod4_le p (hpR p hpS) h4 (by have := hS5 p hpS; omega)
    have hpow : ∏ p ∈ S.filter (fun p => p % 4 = 3), (1 - 1 / (p : ℝ))⁻¹ ^ 2 = A3 ^ 2 := by
      rw [hA3, ← prod_pow]
    have hsum : ∑ p ∈ S.filter (fun p => p % 4 = 3), (5 : ℝ) / (3 * p ^ 2) ≤ 5 / 12 := by
      have hsub : S.filter (fun p => p % 4 = 3) ⊆ Ioc 4 w := by
        intro p hp
        have hSw : Sw w = (Ioc 4 w).filter Nat.Prime := by
          ext q; simp only [Sw, mem_filter, mem_Icc, mem_Ioc]
          constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
        have := (mem_filter.mp hp).1
        rw [hSw] at this
        exact (mem_filter.mp this).1
      refine (sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => by positivity)).trans ?_
      have hle : ∀ n ∈ Ioc 4 w, (5 : ℝ) / (3 * n ^ 2) ≤ 5 / (3 * (n * (n - 1))) := by
        intro n hn
        have : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by have := mem_Ioc.mp hn; omega)
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith
      refine (sum_le_sum hle).trans ?_
      have : ∑ n ∈ Ioc 4 w, (5 : ℝ) / (3 * (n * (n - 1))) =
          (5 / 3) * ∑ n ∈ Ioc 4 w, (1 / ((n : ℝ) - 1) - 1 / n) := by
        rw [mul_sum]
        refine sum_congr rfl (fun n hn => ?_)
        have : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by have := mem_Ioc.mp hn; omega)
        have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
        have h0 : (n : ℝ) ≠ 0 := by linarith
        field_simp; ring
      rw [this, telescope_Ioc w hw4]
      have : (0 : ℝ) ≤ 1 / w := by positivity
      nlinarith
    have hexp : ∏ p ∈ S.filter (fun p => p % 4 = 3), (1 + 5 / (3 * (p : ℝ) ^ 2)) ≤
        Real.exp (5 / 12) := by
      refine (prod_le_prod₀ (fun _ _ => by positivity) (fun p _ =>
        Real.add_one_le_exp (5 / (3 * (p : ℝ) ^ 2)))).trans ?_
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr hsum
    calc _ ≤ _ := hfac
      _ = (∏ p ∈ S.filter (fun p => p % 4 = 3), (1 + 5 / (3 * (p : ℝ) ^ 2))) * A3 ^ 2 := by
          rw [hpow]
      _ ≤ Real.exp (5 / 12) * A3 ^ 2 :=
          mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  have hG : ∏ p ∈ insert 2 (insert 3 S), gLoc p ≤ 2 * A1 * Real.exp (5 / 12) * A3 ^ 2 := by
    rw [prod_insert h2S, prod_insert h3S,
      ← prod_filter_mul_prod_filter_not S (fun p => p % 4 = 3)]
    have g2 : gLoc 2 = 2 := by unfold gLoc; norm_num
    have g3 : gLoc 3 = 1 := by unfold gLoc; norm_num
    have gn : ∏ p ∈ S.filter (fun p => ¬ p % 4 = 3), gLoc p = A1 := by
      refine prod_congr rfl (fun p hp => ?_)
      unfold gLoc; rw [if_neg (mem_filter.mp hp).2]
    rw [g2, g3, gn, one_mul]
    have : A1 * ∏ p ∈ S.filter (fun p => p % 4 = 3), gLoc p ≤
        A1 * (Real.exp (5 / 12) * A3 ^ 2) :=
      mul_le_mul_of_nonneg_left hC hA1pos.le
    nlinarith
  have hX : ∏ p ∈ insert 2 (insert 3 S), (1 - 1 / (p : ℝ))⁻¹ = 3 * (A3 * A1) := by
    rw [prod_insert h2S, prod_insert h3S,
      ← prod_filter_mul_prod_filter_not S (fun p => p % 4 = 3), ← hA3, ← hA1]
    have e2 : ((1 : ℝ) - 1 / ((2 : ℕ) : ℝ))⁻¹ = 2 := by norm_num
    have e3 : ((1 : ℝ) - 1 / ((3 : ℕ) : ℝ))⁻¹ = 3 / 2 := by norm_num
    rw [e2, e3]; ring
  have hkey : 2 * A1 * Real.exp (5 / 12) * A3 ^ 2 ≤
      cU * (3 * (A3 * A1)) ^ ((3 : ℝ) / 2) := by
    have hXpos : 0 < 3 * (A3 * A1) := by positivity
    have hratio : (2 * A1 * Real.exp (5 / 12) * A3 ^ 2) /
        ((3 * (A3 * A1)) ^ ((3 : ℝ) / 2)) ≤ cU := by
      have hden : (3 * (A3 * A1)) ^ ((3 : ℝ) / 2) =
          (3 : ℝ) ^ ((3 : ℝ) / 2) * (A1 * A3) ^ ((3 : ℝ) / 2) := by
        rw [show 3 * (A3 * A1) = (3 : ℝ) * (A1 * A3) by ring,
          Real.mul_rpow (by positivity) (by positivity)]
      have hsimp : (2 * A1 * Real.exp (5 / 12) * A3 ^ 2) /
          ((3 : ℝ) ^ ((3 : ℝ) / 2) * (A1 * A3) ^ ((3 : ℝ) / 2)) =
          2 * Real.exp (5 / 12) / (3 : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (A3 / A1) := by
        have hA : 0 < A1 := hA1pos
        have hB : 0 < A3 := hA3pos
        have h1 : (A1 * A3) ^ ((3 : ℝ) / 2) = A1 ^ ((3 : ℝ) / 2) * A3 ^ ((3 : ℝ) / 2) :=
          Real.mul_rpow hA.le hB.le
        have h2 : A1 ^ ((3 : ℝ) / 2) = A1 * Real.sqrt A1 := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hA, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        have h3 : A3 ^ ((3 : ℝ) / 2) = A3 * Real.sqrt A3 := by
          rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hB, Real.rpow_one,
            ← Real.sqrt_eq_rpow]
        have h4 : Real.sqrt (A3 / A1) = Real.sqrt A3 / Real.sqrt A1 :=
          Real.sqrt_div hA.le
        field_simp [h1, h2, h3, h4, hA.ne', hB.ne']
        ring
      rw [hden, hsimp]
      dsimp [cU]
      have hsq : Real.sqrt (A3 / A1) ≤ Real.sqrt M' := by
        apply Real.sqrt_le_sqrt
        exact (div_le_iff₀ hA1pos).mpr (by linarith [hratio'])
      have hcoef : 0 ≤ 2 * Real.exp (5 / 12) / (3 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
      exact mul_le_mul_of_nonneg_left hsq hcoef
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hXpos _)).mp hratio
  rw [singularS_factor hJ hb hQ hc, W_div_totient hJ, WW_primeFactors hJ, hX]
  have hR : 0 ≤ (Q : ℝ) / #(QRes Q (WW J w) b) := by positivity
  calc ((Q : ℝ) / #(QRes Q (WW J w) b)) * ∏ p ∈ insert 2 (insert 3 S), gLoc p
      ≤ ((Q : ℝ) / #(QRes Q (WW J w) b)) * (2 * A1 * Real.exp (5 / 12) * A3 ^ 2) :=
        mul_le_mul_of_nonneg_left hG hR
    _ ≤ ((Q : ℝ) / #(QRes Q (WW J w) b)) * (cU * (3 * (A3 * A1)) ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hkey hR
    _ = cU * (3 * (A3 * A1)) ^ ((3 : ℝ) / 2) * ((Q : ℝ) / #(QRes Q (WW J w) b)) := by ring

/-- LEAF: the normalized form of display (7.1) on the half range `N/3 < n < N/2` for small
`ε ≤ 1`. The singular product is replaced by its main factor
`(W / φ(W))^(3/2) * Q / #QRes`, and the range is required to satisfy `3 Q ≤ N`. This is the
weighted prime lower bound on the half interval in its normalized form, obtained from Theorem 6.5
and Hypothesis 6.4 once the adapted frequencies of Lemma 7.1 are supplied. -/
theorem leaf_display71_half_normalized_display :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ Cc : ℕ, ∃ A : ℕ,
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → (Cc : ℝ) ^ 20 ≤ w →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N₀ : ℕ,
      ∀ χ : ℤ → ℝ, (∀ n, 0 ≤ χ n) →
      ∀ (c : Fin Cc → ℂ) (α : Fin Cc → ℝ), (∀ k, ‖c k‖ ≤ Cc) →
        (∀ n : ℤ, (χ n : ℂ) = ∑ k, c k * eC (α k * n)) →
      ∀ N : ℕ, N₀ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
        (Q : ℝ) ≤ Real.log N ^ (A * (3 * Cc) ^ Cc) →
        Lemma71Adapted α (WW J w) N (A * (3 * Cc) ^ Cc) A Q →
        3 * Q ≤ N →
        ∀ b : ℤ, 0 ≤ b → b < WW J w → Amenable (WW J w) b →
        ∀ t : ℤ, |(t : ℝ)| ≤ 5 * (N : ℝ) / 3 → ∀ c₀ ∈ QRes Q (WW J w) b,
          δ₁ * (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
              ((Q : ℝ) / #(QRes Q (WW J w) b)) *
              (∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n) - ε * N / Q) ≤
            Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
              ∑ n ∈ ((half N).filter (fun n : ℕ => Good (WW J w * (n : ℤ) + b))).filter
                (fun n => n % Q = c₀), χ (t - n) := by
  sorry

/-- LEAF: for each natural exponent `B`, once `N` is large enough, every `Q ≥ 1` satisfying
`Q ≤ (log N)^B` also satisfies the range condition `3 Q ≤ N`. This is the elementary
logarithmic-power estimate needed to supply `3 Q ≤ N` to the normalized display. -/
theorem leaf_display71_half_large_N_quarter (B : ℕ) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ Q : ℕ, 1 ≤ Q →
      (Q : ℝ) ≤ Real.log (N : ℝ) ^ B → 3 * Q ≤ N := by
  obtain ⟨N₂, HE⟩ := eventually_log_rpow_le_sqrt 3 (B : ℝ)
  refine ⟨max N₂ 1, ?_⟩
  intro N hN Q hQ hQle
  have hN2 : N₂ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have e := HE N hN2
  rw [Real.rpow_natCast] at e
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hsq : Real.sqrt N ≤ N := by
    have h1 : 1 ≤ Real.sqrt N := by rw [Real.one_le_sqrt]; exact hNr
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ N by positivity)
    nlinarith
  have h3Q : 3 * (Q : ℝ) ≤ N := by
    have hQ2 : (Q : ℝ) ≤ Real.log N ^ B := hQle
    have : 3 * (Q : ℝ) ≤ 3 * Real.log N ^ B := mul_le_mul_of_nonneg_left hQ2 (by positivity)
    linarith
  exact_mod_cast h3Q

/-- LEAF: on the range `3 Q ≤ N` with `Q ≥ 1`, the right side of display (7.1) is nonnegative
whenever `χ` is pointwise nonnegative: the logarithm is nonnegative and the sum of nonnegative
terms is nonnegative. This is the trivial sign case used when the bracket on the left is at most
zero. -/
theorem leaf_display71_half_right_nonnegative
    (N Q : ℕ) (hQ : 1 ≤ Q) (hQN : 3 * Q ≤ N)
    (W b : ℤ) (c₀ : ℕ) (t : ℤ) (χ : ℤ → ℝ) (hχ : ∀ n, 0 ≤ χ n) :
    0 ≤ Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) *
      ∑ n ∈ ((half N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
        (fun n => n % Q = c₀), χ (t - n) := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h3Q : (0 : ℝ) < 3 * Q := by positivity
  have hx : (1 : ℝ) ≤ (N : ℝ) / (3 * Q) := by
    rw [le_div_iff₀ h3Q]
    exact_mod_cast hQN
  have hlog : 0 ≤ Real.log ((N : ℝ) / (3 * Q)) := Real.log_nonneg hx
  have hpow : 0 ≤ Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg hlog _
  have hsum : 0 ≤
      ∑ n ∈ ((half N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
        (fun n => n % Q = c₀), χ (t - n) :=
    sum_nonneg fun _ _ => hχ _
  exact mul_nonneg hpow hsum

private theorem display71_half_split_B_nonnegative (J w Q : ℕ) (b : ℤ) :
    0 ≤ (((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
      ((Q : ℝ) / #(QRes Q (WW J w) b)) := by
  have hW : 0 < WW J w := WW_pos' J w
  have hWnat : 0 < (WW J w).toNat := by omega
  have hφnat : 0 < Nat.totient (WW J w).toNat := Nat.totient_pos.mpr hWnat
  have hφ : (0 : ℝ) < (Nat.totient (WW J w).toNat : ℝ) := by exact_mod_cast hφnat
  have hWr : (0 : ℝ) < (WW J w : ℝ) := by exact_mod_cast hW
  have hratio : 0 ≤ (WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ) := by positivity
  have hpow : 0 ≤ ((WW J w : ℝ) / (Nat.totient (WW J w).toNat : ℝ)) ^ ((3 : ℝ) / 2) :=
    Real.rpow_nonneg hratio _
  have hQr : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hcard : (0 : ℝ) ≤ (#(QRes Q (WW J w) b) : ℝ) := Nat.cast_nonneg _
  have hq : 0 ≤ (Q : ℝ) / (#(QRes Q (WW J w) b) : ℝ) := div_nonneg hQr hcard
  exact mul_nonneg hpow hq

/-- The assembly: `display71_half` follows from the five leaves. The normalized display gives
the bound with the singular main factor, the upper comparison replaces that factor by the singular
product up to an absolute constant, and the sign leaves dispose of the nonpositive bracket case.
For `ε > 1` the normalized display at `ε = 1` is used, and the range condition `3 Q ≤ N` is
supplied by the logarithmic-power leaf. -/
theorem display71_half_split : Display71On half := by
  obtain ⟨cU, hcUpos, hSU⟩ := leaf_display71_half_singular_upper
  obtain ⟨δ₁, hδ₁pos, hCore⟩ := leaf_display71_half_normalized_display
  have hSnn : ∀ K c : ℤ, 0 ≤ singularS K c := leaf_display71_half_singularS_nonnegative
  have hLarge := leaf_display71_half_large_N_quarter
  have hRnn := leaf_display71_half_right_nonnegative
  refine ⟨δ₁ / (2 * cU), by positivity, ?_⟩
  intro Cc
  obtain ⟨A, hA⟩ := hCore Cc
  refine ⟨A, ?_⟩
  intro J w hJ hw hCw ε hε
  let ε' : ℝ := if ε ≤ 1 then ε else 1
  have hε'pos : 0 < ε' := by
    dsimp [ε']
    split_ifs with h
    · exact hε
    · norm_num
  have hε'le : ε' ≤ 1 := by
    dsimp [ε']
    split_ifs with h
    · exact h
    · exact le_rfl
  have hε_le : ε' ≤ ε := by
    dsimp [ε']
    split_ifs with h
    · exact le_rfl
    · exact le_of_lt (lt_of_not_ge h)
  obtain ⟨N₀, hN₀⟩ := hA J w hJ hw hCw ε' hε'pos hε'le
  obtain ⟨N₁, hN₁⟩ := hLarge (A * (3 * Cc) ^ Cc)
  refine ⟨max N₀ N₁, ?_⟩
  intro χ hχ c α hc hrep N hN Q hQ hQle hAd
  have hN₀le : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN₁le : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hQN : 3 * Q ≤ N := hN₁ N hN₁le Q hQ hQle
  intro b hb0 hbW hamen t ht c₀ hc₀
  have hcore' := hN₀ χ hχ c α hc hrep N hN₀le Q hQ hQle hAd hQN b hb0 hbW hamen t ht c₀ hc₀
  set W : ℤ := WW J w
  set S : ℝ := singularS ((Q : ℤ) * W) (W * c₀ + b)
  set B0 : ℝ := (((W : ℝ) / (Nat.totient W.toNat : ℝ)) ^ ((3 : ℝ) / 2)) *
      ((Q : ℝ) / #(QRes Q W b))
  set As : ℝ := ∑ n ∈ (half N).filter (fun n => n % Q = c₀), χ (t - n)
  set G : ℝ := ∑ n ∈ ((half N).filter (fun n : ℕ => Good (W * (n : ℤ) + b))).filter
      (fun n => n % Q = c₀), χ (t - n)
  set L : ℝ := Real.log ((N : ℝ) / (3 * Q)) ^ ((3 : ℝ) / 2)
  have hBnn : 0 ≤ B0 := display71_half_split_B_nonnegative J w Q b
  have hSU' : S ≤ cU * B0 := by
    simpa [S, B0, W, mul_assoc] using hSU J w hJ hw b hb0 hbW hamen Q hQ c₀ hc₀
  have hRnn' : 0 ≤ L * G := by
    simpa [L, G, W, mul_assoc] using hRnn N Q hQ hQN W b c₀ t χ hχ
  have hcore'' : δ₁ * B0 * (As - ε' * N / Q) ≤ L * G := by
    simpa [B0, As, G, L, W, mul_assoc] using hcore'
  have hcoreε : δ₁ * B0 * (As - ε * N / Q) ≤ L * G := by
    have hNQ : (0 : ℝ) ≤ (N : ℝ) / Q := by positivity
    have hεmul : ε' * ((N : ℝ) / Q) ≤ ε * ((N : ℝ) / Q) :=
      mul_le_mul_of_nonneg_right hε_le hNQ
    have hXle : As - ε * N / Q ≤ As - ε' * N / Q := by
      have h1 : ε * (N : ℝ) / Q = ε * ((N : ℝ) / Q) := by ring
      have h2 : ε' * (N : ℝ) / Q = ε' * ((N : ℝ) / Q) := by ring
      linarith
    have hBδ : 0 ≤ δ₁ * B0 := mul_nonneg hδ₁pos.le hBnn
    calc δ₁ * B0 * (As - ε * N / Q)
        = (δ₁ * B0) * (As - ε * N / Q) := by ring
      _ ≤ (δ₁ * B0) * (As - ε' * N / Q) := mul_le_mul_of_nonneg_left hXle hBδ
      _ = δ₁ * B0 * (As - ε' * N / Q) := by ring
      _ ≤ L * G := hcore''
  change δ₁ / (2 * cU) * S * (As - ε * N / Q) ≤ L * G
  by_cases hX : 0 ≤ As - ε * N / Q
  · have hmulS : S * (As - ε * N / Q) ≤ (cU * B0) * (As - ε * N / Q) :=
      mul_le_mul_of_nonneg_right hSU' hX
    have hδpos : 0 ≤ δ₁ / (2 * cU) := by positivity
    have hstep1 : δ₁ / (2 * cU) * (S * (As - ε * N / Q)) ≤
        δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q)) :=
      mul_le_mul_of_nonneg_left hmulS hδpos
    have hBX : 0 ≤ B0 * (As - ε * N / Q) := mul_nonneg hBnn hX
    have hcomp : δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q)) ≤
        δ₁ * (B0 * (As - ε * N / Q)) := by
      have hcoef : δ₁ / (2 * cU) * cU = δ₁ / 2 := by
        field_simp [hcUpos.ne']
      calc δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q))
          = (δ₁ / (2 * cU) * cU) * (B0 * (As - ε * N / Q)) := by ring
        _ = (δ₁ / 2) * (B0 * (As - ε * N / Q)) := by rw [hcoef]
        _ ≤ δ₁ * (B0 * (As - ε * N / Q)) := by
            exact mul_le_mul_of_nonneg_right (by linarith) hBX
    calc δ₁ / (2 * cU) * S * (As - ε * N / Q)
        = δ₁ / (2 * cU) * (S * (As - ε * N / Q)) := by ring
      _ ≤ δ₁ / (2 * cU) * ((cU * B0) * (As - ε * N / Q)) := hstep1
      _ ≤ δ₁ * (B0 * (As - ε * N / Q)) := hcomp
      _ = δ₁ * B0 * (As - ε * N / Q) := by ring
      _ ≤ L * G := hcoreε
  · have hXneg : As - ε * N / Q ≤ 0 := le_of_not_ge hX
    have hSX : S * (As - ε * N / Q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hSnn _ _) hXneg
    have hδpos : 0 ≤ δ₁ / (2 * cU) := by positivity
    have hLHS : δ₁ / (2 * cU) * (S * (As - ε * N / Q)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hδpos hSX
    have hLHS' : δ₁ / (2 * cU) * S * (As - ε * N / Q) ≤ 0 := by
      calc δ₁ / (2 * cU) * S * (As - ε * N / Q)
          = δ₁ / (2 * cU) * (S * (As - ε * N / Q)) := by ring
        _ ≤ 0 := hLHS
    linarith

end LeanLab.Teravainen2016
