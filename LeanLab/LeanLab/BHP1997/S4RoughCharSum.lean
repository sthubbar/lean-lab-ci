/-
P0069 Baker Harman Pintz 1997, Theorem 2 as printed on page 3 with the mean square
conclusion of page 6. ROUTE BURST fable-20261129 session S4: the rough number input of
Theorem2False512.theorem2_meanSquare_false_of_rough512, by Brun's pure sieve.
This file: hypothesis i of Theorem 2 with u = 0 for the rough sequence a.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S4RoughDefs
import LeanLab.BHP1997.S4RoughBrun
import LeanLab.BHP1997.S4RoughTail
import LeanLab.BHP1997.S4RoughMertens
import LeanLab.BHP1997.S4RoughExpSum

namespace LeanLab.BHP1997.S4Rough
open Classical

/-- Growth threshold for Brun's pure sieve at the level and order of S4RoughDefs: for large
x, log log x exceeds A + 4 and its fifth power times 1800 is below log x. -/
theorem growth_threshold (A : ℝ) : ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
    2 ≤ x ∧ A + 4 ≤ Real.log (Real.log x) ∧
      1800 * Real.log (Real.log x) ^ 5 ≤ Real.exp (Real.log (Real.log x)) := by
  have hll : Filter.Tendsto (fun x : ℝ => Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have h5 : ∀ᶠ l : ℝ in Filter.atTop, 1800 * l ^ 5 ≤ Real.exp l := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 1800 by norm_num))
    filter_upwards [this] with l hl
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos l)] at hl
    linarith
  have hev := (Filter.eventually_ge_atTop (2 : ℝ)).and
    ((hll.eventually (Filter.eventually_ge_atTop (A + 4))).and (hll.eventually h5))
  exact Filter.eventually_atTop.1 hev

/-- The size facts on level x and order x that Brun's pure sieve needs, from the growth
threshold: the Mertens condition on the order, the count of squarefree divisors below
x^(1/100), the tail 2^(-r) below (log x)^(-A), and (log x)^A below x^(1/100). -/
theorem level_order_facts (A : ℝ) (hA : 0 < A) (x : ℝ) (hx2 : 2 ≤ x)
    (hl : A + 4 ≤ Real.log (Real.log x))
    (h5 : 1800 * Real.log (Real.log x) ^ 5 ≤ Real.exp (Real.log (Real.log x))) :
    1 ≤ level x ∧
    2 * Real.exp 1 * (1 + Real.log (level x)) ≤ (order x : ℝ) + 1 ∧
    ((order x : ℝ) + 1) * ((level x : ℝ) + 1) ^ (order x + 1) ≤ x ^ ((1 : ℝ) / 100) ∧
    (1 / 2 : ℝ) ^ (order x) ≤ Real.log x ^ (-A) ∧
    Real.log x ^ A ≤ x ^ ((1 : ℝ) / 100) ∧
    18 ≤ x ^ ((1 : ℝ) / 100) := by
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hexpl : Real.exp (Real.log (Real.log x)) = Real.log x := Real.exp_log hL
  have hx100 : x ^ ((1 : ℝ) / 100) = Real.exp (Real.exp (Real.log (Real.log x)) / 100) := by
    rw [Real.rpow_def_of_pos (by linarith), hexpl]; congr 1; ring
  have hLA : Real.log x ^ A = Real.exp (Real.log (Real.log x) * A) :=
    Real.rpow_def_of_pos hL A
  have hlev_le : (level x : ℝ) ≤ Real.exp (Real.log (Real.log x) ^ 2) := by
    unfold level; exact Nat.floor_le (Real.exp_pos _).le
  have hlev1 : 1 ≤ level x := by
    unfold level; exact Nat.floor_pos.2 (Real.one_le_exp (by positivity))
  have hord_le : (order x : ℝ) ≤ 2 * Real.log (Real.log x) ^ 3 + 3 := by
    unfold order
    have h4 : (0 : ℝ) ≤ Real.log (Real.log x) ^ 3 := by
      have : 0 ≤ Real.log (Real.log x) := by linarith
      positivity
    have := Nat.ceil_lt_add_one h4
    push_cast; linarith
  have hord_ge : 2 * Real.log (Real.log x) ^ 3 + 1 ≤ (order x : ℝ) := by
    unfold order
    have := Nat.le_ceil (Real.log (Real.log x) ^ 3)
    push_cast; linarith
  rw [hx100, hLA]
  generalize Real.log (Real.log x) = l at *
  have hl4 : 4 ≤ l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 ≤ l := by linarith
  have p3 : l ^ 3 ≤ l ^ 5 := pow_le_pow_right₀ hl1 (by norm_num)
  have p2 : l ^ 2 ≤ l ^ 5 := pow_le_pow_right₀ hl1 (by norm_num)
  have p0 : 1 ≤ l ^ 5 := one_le_pow₀ hl1
  have hlev1' : (1 : ℝ) ≤ (level x : ℝ) := by exact_mod_cast hlev1
  have hloglev : Real.log (level x) ≤ l ^ 2 :=
    (Real.log_le_iff_le_exp (by linarith)).2 hlev_le
  have hloglev0 : 0 ≤ Real.log (level x) := Real.log_nonneg hlev1'
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hE : 18 * l ^ 5 ≤ Real.exp l / 100 := by linarith
  refine ⟨hlev1, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 2 * Real.exp 1 * (1 + Real.log (level x)) ≤ 2 * 3 * (1 + l ^ 2) := by
      gcongr
    have h2 : l ^ 3 = l ^ 2 * l := by ring
    have h3 : l ^ 2 * 4 ≤ l ^ 2 * l := mul_le_mul_of_nonneg_left hl4 (sq_nonneg l)
    have h4 : (16 : ℝ) ≤ l ^ 2 := by nlinarith
    linarith
  · have h1 : (level x : ℝ) + 1 ≤ Real.exp (l ^ 2 + 1) := by
      rw [Real.exp_add]
      have : 0 < Real.exp (l ^ 2) := Real.exp_pos _
      have : 1 ≤ Real.exp (l ^ 2) := Real.one_le_exp (by positivity)
      nlinarith
    have h2 : ((level x : ℝ) + 1) ^ (order x + 1) ≤ Real.exp (l ^ 2 + 1) ^ (order x + 1) :=
      pow_le_pow_left₀ (by positivity) h1 _
    have h3 : Real.exp (l ^ 2 + 1) ^ (order x + 1) =
        Real.exp (((order x : ℝ) + 1) * (l ^ 2 + 1)) := by
      rw [← Real.exp_nat_mul]; push_cast; rfl
    have h4 : (order x : ℝ) + 1 ≤ Real.exp (order x : ℝ) := Real.add_one_le_exp _
    have h5' : (0 : ℝ) ≤ (order x : ℝ) := Nat.cast_nonneg _
    calc ((order x : ℝ) + 1) * ((level x : ℝ) + 1) ^ (order x + 1)
        ≤ Real.exp (order x : ℝ) * Real.exp (((order x : ℝ) + 1) * (l ^ 2 + 1)) := by
          rw [← h3]
          exact mul_le_mul h4 h2 (by positivity) (Real.exp_pos _).le
      _ = Real.exp ((order x : ℝ) + ((order x : ℝ) + 1) * (l ^ 2 + 1)) := by
          rw [Real.exp_add]
      _ ≤ Real.exp (Real.exp l / 100) := by
          apply Real.exp_le_exp.2
          have h6 : ((order x : ℝ) + 1) * (l ^ 2 + 1) ≤ (2 * l ^ 3 + 3 + 1) * (l ^ 2 + 1) := by
            gcongr
          have h7 : (2 * l ^ 3 + 3 + 1) * (l ^ 2 + 1) = 2 * l ^ 5 + 2 * l ^ 3 + 4 * l ^ 2 + 4 := by
            ring
          linarith
  · rw [Real.rpow_neg hL.le, hLA, one_div, inv_pow]
    apply inv_anti₀ (Real.exp_pos _)
    have h2 : (2 : ℝ) ^ (order x) = Real.exp ((order x : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    rw [h2]
    apply Real.exp_le_exp.2
    have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h3 : (2 * l ^ 3 + 1) * (1 / 2) ≤ (order x : ℝ) * Real.log 2 :=
      mul_le_mul hord_ge hlog2 (by norm_num) (Nat.cast_nonneg _)
    have h4 : l * A ≤ l * l := mul_le_mul_of_nonneg_left (by linarith) hl0
    have h5' : l * l * 1 ≤ l * l * l := mul_le_mul_of_nonneg_left hl1 (by positivity)
    have h6 : l ^ 3 = l * l * l := by ring
    linarith
  · apply Real.exp_le_exp.2
    have h4 : l * A ≤ l * l := mul_le_mul_of_nonneg_left (by linarith) hl0
    have h6 : l ^ 2 = l * l := by ring
    linarith
  · have := Real.add_one_le_exp (Real.exp l / 100)
    linarith

/-- The number of multiples of d in the interval from A to B is at most the length over d
plus 1. -/
theorem card_multiples_le (A B d : ℕ) (hd : 1 ≤ d) (hAB : A ≤ B) :
    (((Finset.Ioc A B).filter (fun k => d ∣ k)).card : ℝ) ≤
      ((B : ℝ) - A) * ((d : ℝ))⁻¹ + 1 := by
  have hc : ((Finset.Ioc A B).filter (fun k => d ∣ k)).card ≤ B / d - A / d := by
    rw [← Nat.card_Ioc]
    apply Finset.card_le_card_of_injOn (fun k => k / d)
    · intro k hk
      have hk' := Finset.mem_filter.1 (Finset.mem_coe.1 hk)
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hk'.1
      obtain ⟨m, rfl⟩ := hk'.2
      show d * m / d ∈ (Finset.Ioc (A / d) (B / d) : Set ℕ)
      rw [Nat.mul_div_cancel_left m hd, Finset.mem_coe, Finset.mem_Ioc]
      exact ⟨Nat.div_lt_of_lt_mul h1, (Nat.le_div_iff_mul_le hd).2 (by rwa [mul_comm])⟩
    · intro k1 hk1 k2 hk2 h
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hk1)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hk2)).2
      have h' : k1 / d = k2 / d := h
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, h']
  have hdiv : A / d ≤ B / d := Nat.div_le_div_right hAB
  have hc' : (((Finset.Ioc A B).filter (fun k => d ∣ k)).card : ℝ) ≤
      ((B / d : ℕ) : ℝ) - ((A / d : ℕ) : ℝ) := by
    rw [← Nat.cast_sub hdiv]; exact_mod_cast hc
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / d := Nat.cast_div_le
  have h2 : (A : ℝ) / d < ((A / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd0]
    have := Nat.lt_mul_div_succ A hd
    have h3 : (A : ℝ) < (d : ℝ) * (((A / d : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have h3 : ((B : ℝ) - A) * ((d : ℝ))⁻¹ = (B : ℝ) / d - (A : ℝ) / d := by
    rw [div_eq_mul_inv, div_eq_mul_inv]; ring
  linarith

/-- The number of subsets of s with at most r elements is at most (r + 1)(|s| + 1)^r. -/
theorem card_powerset_le (s : Finset ℕ) (r : ℕ) :
    (s.powerset.filter (fun t => t.card ≤ r)).card ≤ (r + 1) * (s.card + 1) ^ r := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (r + 1))
    (fun t ht => by
      have := (Finset.mem_filter.1 (Finset.mem_coe.1 ht)).2
      exact Finset.mem_coe.2 (Finset.mem_range.2 (by omega)))]
  have hb : ∀ j ∈ Finset.range (r + 1),
      ((s.powerset.filter (fun t => t.card ≤ r)).filter (fun t => t.card = j)).card ≤
        (s.card + 1) ^ r := by
    intro j hj
    have hj' : j ≤ r := by have := Finset.mem_range.1 hj; omega
    have hsub : (s.powerset.filter (fun t => t.card ≤ r)).filter (fun t => t.card = j) ⊆
        s.powersetCard j := by
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_powerset] at ht
      exact Finset.mem_powersetCard.2 ⟨ht.1.1, ht.2⟩
    calc _ ≤ (s.powersetCard j).card := Finset.card_le_card hsub
      _ = s.card.choose j := Finset.card_powersetCard _ _
      _ ≤ s.card ^ j := Nat.choose_le_pow _ _
      _ ≤ (s.card + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ _) _
      _ ≤ (s.card + 1) ^ r := Nat.pow_le_pow_right (Nat.succ_pos _) hj'
  have := Finset.sum_le_card_nsmul _ _ _ hb
  simpa using this

/-- Brun's pure sieve for the character twisted exponential sum over the integers of an
interval with no prime factor below z, at truncation order r: the main terms by
expsum_multiples, the remainder by the count of multiples and the Mertens type tail. -/
theorem brun_charsum (z r q : ℕ) (hz : 1 ≤ z) (hq : 1 ≤ q) (δ : ℝ) (hδ : 0 < δ)
    (hqd : (q : ℝ) * (z : ℝ) ^ r * δ ≤ 1 / 18)
    (hr : 2 * Real.exp 1 * (1 + Real.log z) ≤ (r : ℝ) + 1)
    (χ : DirichletCharacter ℂ q) (A B : ℕ) (hAB : A ≤ B) :
    ‖∑ k ∈ Finset.Ioc A B, (if Rough z k then
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (1 / 9 + δ) : ℝ) : ℂ)) *
          χ (k : ZMod q) else 0)‖ ≤
      ((r : ℝ) + 1) * ((z : ℝ) + 1) ^ r * (9 * (q : ℝ) + 1 / (2 * δ)) +
        ((B : ℝ) - A) * (1 / 2 : ℝ) ^ (r + 1) + (z : ℝ) ^ (r + 1) := by
  obtain ⟨s, hs_def⟩ : ∃ s : Finset ℕ, s = (Finset.range z).filter Nat.Prime := ⟨_, rfl⟩
  have hs : ∀ p ∈ s, p.Prime := fun p hp => by
    rw [hs_def] at hp; exact (Finset.mem_filter.1 hp).2
  have hsz : ∀ p ∈ s, p < z := fun p hp => by
    rw [hs_def] at hp; exact Finset.mem_range.1 (Finset.mem_filter.1 hp).1
  have hcard : s.card ≤ z := by
    rw [hs_def]
    calc ((Finset.range z).filter Nat.Prime).card ≤ (Finset.range z).card :=
          Finset.card_filter_le _ _
      _ = z := Finset.card_range z
  have hrough : ∀ k, Rough z k ↔ ∀ p ∈ s, ¬ p ∣ k := by
    intro k; constructor
    · intro h p hp; exact h p (hsz p hp) (hs p hp)
    · intro h p hpz hpp
      exact h p (by rw [hs_def]; exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hpz, hpp⟩)
  obtain ⟨f, hf_def⟩ : ∃ f : ℕ → ℂ, f = fun k : ℕ =>
      Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (1 / 9 + δ) : ℝ) : ℂ)) *
        χ (k : ZMod q) := ⟨_, rfl⟩
  have hf : ∀ k, ‖f k‖ ≤ 1 := by
    intro k
    rw [hf_def]
    simp only [norm_mul]
    have h0 : (2 * Real.pi * Complex.I * (((k : ℝ) * (1 / 9 + δ) : ℝ) : ℂ)).re = 0 := by
      simp
    have h1 : ‖Complex.exp (2 * Real.pi * Complex.I *
        (((k : ℝ) * (1 / 9 + δ) : ℝ) : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, h0, Real.exp_zero]
    rw [h1, one_mul]; exact DirichletCharacter.norm_le_one χ _
  have hsum : ∑ k ∈ Finset.Ioc A B, (if Rough z k then
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) * (1 / 9 + δ) : ℝ) : ℂ)) *
          χ (k : ZMod q) else 0) =
      ∑ k ∈ Finset.Ioc A B, (if ∀ p ∈ s, ¬ p ∣ k then f k else 0) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : Rough z k
    · rw [if_pos h, if_pos ((hrough k).1 h), hf_def]
    · rw [if_neg h, if_neg (fun h' => h ((hrough k).2 h'))]
  rw [hsum]
  have hB := brun_sum s hs (Finset.Ioc A B) f hf r
  have hδ2 : 0 < 2 * δ := by linarith
  have hc0 : 0 ≤ 9 * (q : ℝ) + 1 / (2 * δ) := by positivity
  have hmain : ‖∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
      (-1 : ℂ) ^ t.card * ∑ k ∈ (Finset.Ioc A B).filter (fun k => (∏ p ∈ t, p) ∣ k), f k‖ ≤
      ((r : ℝ) + 1) * ((z : ℝ) + 1) ^ r * (9 * (q : ℝ) + 1 / (2 * δ)) := by
    have hterm : ∀ t ∈ s.powerset.filter (fun t => t.card ≤ r),
        ‖(-1 : ℂ) ^ t.card *
          ∑ k ∈ (Finset.Ioc A B).filter (fun k => (∏ p ∈ t, p) ∣ k), f k‖ ≤
        9 * (q : ℝ) + 1 / (2 * δ) := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
      have hts := Finset.mem_powerset.1 ht1
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      have hd : 1 ≤ ∏ p ∈ t, p := Finset.prod_pos fun p hp => (hs p (hts hp)).pos
      have hdz : ∏ p ∈ t, p ≤ z ^ r :=
        (Finset.prod_le_pow_card t (fun p => p) z (fun p hp => (hsz p (hts hp)).le)).trans
          (Nat.pow_le_pow_right hz ht2)
      have hd' : (1 : ℝ) ≤ ((∏ p ∈ t, p : ℕ) : ℝ) := by exact_mod_cast hd
      have hdz' : ((∏ p ∈ t, p : ℕ) : ℝ) ≤ (z : ℝ) ^ r := by exact_mod_cast hdz
      have hqd' : (q : ℝ) * ((∏ p ∈ t, p : ℕ) : ℝ) * δ ≤ 1 / 18 := by
        refine le_trans ?_ hqd
        gcongr
      have h := expsum_multiples q (∏ p ∈ t, p) hq hd δ hδ hqd' χ A B
      rw [hf_def]
      refine h.trans ?_
      have h2 : 1 / (2 * ((∏ p ∈ t, p : ℕ) : ℝ) * δ) ≤ 1 / (2 * δ) := by
        apply one_div_le_one_div_of_le hδ2
        nlinarith
      linarith
    calc _ ≤ ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r), ‖(-1 : ℂ) ^ t.card *
          ∑ k ∈ (Finset.Ioc A B).filter (fun k => (∏ p ∈ t, p) ∣ k), f k‖ := norm_sum_le _ _
      _ ≤ ∑ _t ∈ s.powerset.filter (fun t => t.card ≤ r), (9 * (q : ℝ) + 1 / (2 * δ)) :=
          Finset.sum_le_sum hterm
      _ = ((s.powerset.filter (fun t => t.card ≤ r)).card : ℝ) *
          (9 * (q : ℝ) + 1 / (2 * δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((r : ℝ) + 1) * ((z : ℝ) + 1) ^ r * (9 * (q : ℝ) + 1 / (2 * δ)) := by
          apply mul_le_mul_of_nonneg_right _ hc0
          have h1 := card_powerset_le s r
          have h2 : (r + 1) * (s.card + 1) ^ r ≤ (r + 1) * (z + 1) ^ r :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          exact_mod_cast h1.trans h2
  have hrem : ∑ t ∈ s.powersetCard (r + 1),
      (((Finset.Ioc A B).filter (fun k => (∏ p ∈ t, p) ∣ k)).card : ℝ) ≤
      ((B : ℝ) - A) * (1 / 2 : ℝ) ^ (r + 1) + (z : ℝ) ^ (r + 1) := by
    have hBA : (0 : ℝ) ≤ (B : ℝ) - A := by
      have : (A : ℝ) ≤ B := by exact_mod_cast hAB
      linarith
    have hstep : ∀ t ∈ s.powersetCard (r + 1),
        (((Finset.Ioc A B).filter (fun k => (∏ p ∈ t, p) ∣ k)).card : ℝ) ≤
          ((B : ℝ) - A) * (∏ p ∈ t, (p : ℝ))⁻¹ + 1 := by
      intro t ht
      have ht' := (Finset.mem_powersetCard.1 ht).1
      have := card_multiples_le A B (∏ p ∈ t, p)
        (Finset.prod_pos fun p hp => (hs p (ht' hp)).pos) hAB
      rwa [Nat.cast_prod] at this
    have h1 := esymm_inv_le s (r + 1)
    have hS0 : 0 ≤ ∑ p ∈ s, (p : ℝ)⁻¹ := Finset.sum_nonneg fun p _ => by positivity
    have hS : ∑ p ∈ s, (p : ℝ)⁻¹ ≤ 1 + Real.log z := by
      rw [hs_def]; exact sum_inv_primes_le z hz
    have h2 := pow_div_factorial_le _ hS0 (r + 1) (by
      push_cast
      exact le_trans (mul_le_mul_of_nonneg_left hS (by positivity)) hr)
    have h3 : ((s.powersetCard (r + 1)).card : ℝ) ≤ (z : ℝ) ^ (r + 1) := by
      rw [Finset.card_powersetCard]
      have : s.card.choose (r + 1) ≤ z ^ (r + 1) :=
        (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hcard _)
      exact_mod_cast this
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) hBA
    calc _ ≤ ∑ t ∈ s.powersetCard (r + 1), (((B : ℝ) - A) * (∏ p ∈ t, (p : ℝ))⁻¹ + 1) :=
          Finset.sum_le_sum hstep
      _ = ((B : ℝ) - A) * ∑ t ∈ s.powersetCard (r + 1), (∏ p ∈ t, (p : ℝ))⁻¹ +
          ((s.powersetCard (r + 1)).card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
            mul_one]
      _ ≤ _ := by linarith
  have htri := norm_add_le
    ((∑ k ∈ Finset.Ioc A B, (if ∀ p ∈ s, ¬ p ∣ k then f k else 0)) -
      ∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
        (-1 : ℂ) ^ t.card * ∑ k ∈ (Finset.Ioc A B).filter (fun k => (∏ p ∈ t, p) ∣ k), f k)
    (∑ t ∈ s.powerset.filter (fun t => t.card ≤ r),
        (-1 : ℂ) ^ t.card * ∑ k ∈ (Finset.Ioc A B).filter (fun k => (∏ p ∈ t, p) ∣ k), f k)
  rw [sub_add_cancel] at htri
  linarith

/-- Counterexample to P0069 Theorem 2 page 3 as printed, hypothesis i with u = 0 for
a = roughSeq: every character twisted prefix sum of a over I is at most C Y (log x)^(-A),
by Brun's pure sieve at level z and order r and the geometric sums of expsum_multiples.
Class HARD. PROVED fable-20261129 S4. -/
theorem roughSeq_hyp_i (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, t ≤ x →
        ‖∑ k ∈ (Finset.Ioc ⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ ⌊x⌋₊).filter
            (fun k : ℕ => (k : ℝ) ≤ t), roughSeq ε x k * χ (k : ZMod q)‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨X, hX⟩ := growth_threshold A
  refine ⟨max X 14, fun x hx q hq hqA χ t _ => ?_⟩
  obtain ⟨hx2, hl, h5⟩ := hX x ((le_max_left _ _).trans hx)
  obtain ⟨hz1, hr, hM, hhalf, hLAu, hu18⟩ := level_order_facts A hA x hx2 hl h5
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hY : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hLA0 : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL _
  have hLAi : Real.log x ^ (-A) = (Real.log x ^ A)⁻¹ := Real.rpow_neg hL.le A
  have hw0 : 0 < (x ^ (11 / 20 + ε)) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hY _
  have hδw : (x ^ (11 / 20 + ε)) ^ (-(1 / 2 : ℝ)) = ((x ^ (11 / 20 + ε)) ^ ((1 : ℝ) / 2))⁻¹ :=
    Real.rpow_neg hY.le _
  have hYw : x ^ (11 / 20 + ε) =
      (x ^ (11 / 20 + ε)) ^ ((1 : ℝ) / 2) * (x ^ (11 / 20 + ε)) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add hY]; norm_num
  have hu3w : (x ^ ((1 : ℝ) / 100)) ^ 3 ≤ (x ^ (11 / 20 + ε)) ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_mul hx0.le]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    push_cast; linarith
  have hYLi0 : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    rw [hLAi]; positivity
  have hC : 14 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      max X 14 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hYLi0
  have hzero : (0 : ℝ) ≤ max X 14 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    refine le_trans ?_ hC
    rw [mul_assoc]; exact mul_nonneg (by norm_num) hYLi0
  have hsumeq : ∀ K : Finset ℕ, ∑ k ∈ K, roughSeq ε x k * χ (k : ZMod q) =
      ∑ k ∈ K, (if Rough (level x) k then
        Complex.exp (2 * Real.pi * Complex.I *
          (((k : ℝ) * (1 / 9 + (x ^ (11 / 20 + ε)) ^ (-(1 / 2 : ℝ))) : ℝ) : ℂ)) *
          χ (k : ZMod q) else 0) := by
    intro K
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [roughSeq, ite_mul, zero_mul]
  by_cases ht0 : 0 ≤ t
  swap
  · have hK : (Finset.Ioc ⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ ⌊x⌋₊).filter
        (fun k : ℕ => (k : ℝ) ≤ t) = ∅ := by
      apply Finset.filter_false_of_mem
      intro k _ hk
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact ht0 (this.trans hk)
    rw [hK, Finset.sum_empty, norm_zero]; exact hzero
  have hK : (Finset.Ioc ⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ ⌊x⌋₊).filter
      (fun k : ℕ => (k : ℝ) ≤ t) =
      Finset.Ioc ⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ (min ⌊x⌋₊ ⌊t⌋₊) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, le_min h2 ((Nat.le_floor_iff ht0).2 h3)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans (min_le_left _ _)⟩,
        (Nat.le_floor_iff ht0).1 (h2.trans (min_le_right _ _))⟩
  rw [hK, hsumeq]
  by_cases hAB : ⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ ≤ min ⌊x⌋₊ ⌊t⌋₊
  swap
  · rw [Finset.Ioc_eq_empty (fun h => hAB h.le), Finset.sum_empty, norm_zero]; exact hzero
  refine le_trans ?_ hC
  -- abbreviations
  have hBA1 : ((min ⌊x⌋₊ ⌊t⌋₊ : ℕ) : ℝ) - (⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤
      2 * x ^ (11 / 20 + ε) + 1 := by
    have h1 : ((min ⌊x⌋₊ ⌊t⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by
      exact_mod_cast min_le_left _ _
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have h3 := Nat.lt_floor_add_one (x - 2 * x ^ (11 / 20 + ε))
    linarith
  have hBA0 : (0 : ℝ) ≤ ((min ⌊x⌋₊ ⌊t⌋₊ : ℕ) : ℝ) - (⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) := by
    have : (⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ ((min ⌊x⌋₊ ⌊t⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast hAB
    linarith
  have hzr1 : (1 : ℝ) ≤ (level x : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (level x : ℝ) := Nat.cast_nonneg _
    linarith
  have ho0 : (0 : ℝ) ≤ (order x : ℝ) := Nat.cast_nonneg _
  have hz0 : (0 : ℝ) ≤ (level x : ℝ) := Nat.cast_nonneg _
  have hpw : ((level x : ℝ) + 1) ^ (order x) ≤ ((level x : ℝ) + 1) ^ (order x + 1) :=
    pow_le_pow_right₀ hzr1 (Nat.le_succ _)
  have hpw0 : (0 : ℝ) ≤ ((level x : ℝ) + 1) ^ (order x) := by positivity
  have hP1 : ((order x : ℝ) + 1) * ((level x : ℝ) + 1) ^ (order x) ≤ x ^ ((1 : ℝ) / 100) :=
    le_trans (mul_le_mul_of_nonneg_left hpw (by linarith)) hM
  have hP2 : (level x : ℝ) ^ (order x + 1) ≤ x ^ ((1 : ℝ) / 100) := by
    have h1 : (level x : ℝ) ^ (order x + 1) ≤ ((level x : ℝ) + 1) ^ (order x + 1) :=
      pow_le_pow_left₀ hz0 (by linarith) _
    have h2 : (0 : ℝ) ≤ ((level x : ℝ) + 1) ^ (order x + 1) := by positivity
    have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (order x : ℝ) + 1 by linarith) h2
    linarith
  have hP3 : (level x : ℝ) ^ (order x) ≤ x ^ ((1 : ℝ) / 100) := by
    have h1 : (level x : ℝ) ^ (order x) ≤ ((level x : ℝ) + 1) ^ (order x) :=
      pow_le_pow_left₀ hz0 (by linarith) _
    have h3 := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (order x : ℝ) + 1 by linarith) hpw0
    linarith
  have hhalf' : (1 / 2 : ℝ) ^ (order x + 1) ≤ (Real.log x ^ A)⁻¹ := by
    rw [← hLAi]
    refine le_trans ?_ hhalf
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ _)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rw [hLAi]
  rw [hLAi] at hYLi0
  have hLAinv : (x ^ ((1 : ℝ) / 100))⁻¹ ≤ (Real.log x ^ A)⁻¹ := inv_anti₀ hLA0 hLAu
  rw [hδw]
  generalize (x ^ (11 / 20 + ε)) ^ ((1 : ℝ) / 2) = w at *
  generalize x ^ ((1 : ℝ) / 100) = u at *
  generalize Real.log x ^ A = LA at *
  generalize (LA)⁻¹ = LAi at *
  have hu0 : 0 < u := by linarith
  have hu2 : u ^ 2 ≤ w := by
    have h1 : u ^ 2 * 1 ≤ u ^ 2 * u := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg u)
    have h2 : u ^ 3 = u ^ 2 * u := by ring
    linarith
  have hw1 : 1 ≤ w := by
    have h1 : 1 * 1 ≤ u * u := mul_le_mul (by linarith) (by linarith) (by norm_num) hu0.le
    have h2 : u ^ 2 = u * u := by ring
    linarith
  have hqd : (q : ℝ) * (level x : ℝ) ^ (order x) * w⁻¹ ≤ 1 / 18 := by
    have h1 : (q : ℝ) * (level x : ℝ) ^ (order x) ≤ u * u :=
      mul_le_mul (hqA.trans hLAu) hP3 (by positivity) hu0.le
    have h2 : (q : ℝ) * (level x : ℝ) ^ (order x) * w⁻¹ ≤ u * u * w⁻¹ :=
      mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hw0.le)
    have h3 : u * u * w⁻¹ ≤ 1 / 18 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hw0]
      have h4 : 18 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu18 (by positivity)
      have h5 : u ^ 3 = u * (u * u) := by ring
      linarith
    linarith
  have hbr := brun_charsum (level x) (order x) q hz1 hq w⁻¹ (inv_pos.2 hw0) hqd hr χ
    ⌊x - 2 * x ^ (11 / 20 + ε)⌋₊ (min ⌊x⌋₊ ⌊t⌋₊) hAB
  refine hbr.trans ?_
  have hdw : 1 / (2 * w⁻¹) = w / 2 := by field_simp
  rw [hdw, hYw]
  have hLAi0 : 0 ≤ LAi := le_trans (inv_nonneg.2 hu0.le) hLAinv
  have hui : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
  have a1 : u ^ 2 * w ≤ w * w := mul_le_mul_of_nonneg_right hu2 hw0.le
  have a2 : w * 1 ≤ w * w := mul_le_mul_of_nonneg_left hw1 hw0.le
  -- term 1
  have t1 : ((order x : ℝ) + 1) * ((level x : ℝ) + 1) ^ (order x) * (9 * (q : ℝ) + w / 2) ≤
      10 * (w * w) * LAi := by
    have h1 : ((order x : ℝ) + 1) * ((level x : ℝ) + 1) ^ (order x) * (9 * (q : ℝ) + w / 2) ≤
        u * (9 * u + w / 2) :=
      mul_le_mul hP1 (by linarith [hqA.trans hLAu]) (by positivity) hu0.le
    have h2 : u * (9 * u + w / 2) = (u * (9 * u + w / 2) * u) * u⁻¹ := by
      rw [mul_assoc _ u, hui, mul_one]
    have h3 : u * (9 * u + w / 2) * u ≤ 10 * (w * w) := by
      have e : u * (9 * u + w / 2) * u = 9 * u ^ 3 + u ^ 2 * w / 2 := by ring
      rw [e]; linarith
    have h4 : (u * (9 * u + w / 2) * u) * u⁻¹ ≤ 10 * (w * w) * u⁻¹ :=
      mul_le_mul_of_nonneg_right h3 (inv_nonneg.2 hu0.le)
    have h5 : 10 * (w * w) * u⁻¹ ≤ 10 * (w * w) * LAi :=
      mul_le_mul_of_nonneg_left hLAinv (by positivity)
    linarith
  have t2 : (((min ⌊x⌋₊ ⌊t⌋₊ : ℕ) : ℝ) - (⌊x - 2 * (w * w)⌋₊ : ℝ)) *
      (1 / 2 : ℝ) ^ (order x + 1) ≤ 3 * (w * w) * LAi := by
    have h1 : (((min ⌊x⌋₊ ⌊t⌋₊ : ℕ) : ℝ) - (⌊x - 2 * (w * w)⌋₊ : ℝ)) *
        (1 / 2 : ℝ) ^ (order x + 1) ≤ (2 * (w * w) + 1) * LAi := by
      rw [hYw] at hBA1 hBA0
      exact mul_le_mul hBA1 hhalf' (by positivity) (by positivity)
    have h2 : (2 * (w * w) + 1) * LAi ≤ 3 * (w * w) * LAi :=
      mul_le_mul_of_nonneg_right (by linarith) hLAi0
    linarith
  have t3 : (level x : ℝ) ^ (order x + 1) ≤ 1 * (w * w) * LAi := by
    have h1 : u = u * u * u⁻¹ := by rw [mul_assoc, hui, mul_one]
    have h2 : u * u * u⁻¹ ≤ 1 * (w * w) * u⁻¹ :=
      mul_le_mul_of_nonneg_right
        (by have e : u * u = u ^ 2 := by ring
            rw [e]; linarith) (inv_nonneg.2 hu0.le)
    have h3 : 1 * (w * w) * u⁻¹ ≤ 1 * (w * w) * LAi :=
      mul_le_mul_of_nonneg_left hLAinv (by positivity)
    linarith
  linarith

end LeanLab.BHP1997.S4Rough
