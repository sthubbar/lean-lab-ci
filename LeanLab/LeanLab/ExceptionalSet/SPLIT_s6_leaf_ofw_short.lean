import LeanLab.ExceptionalSet.SPLIT_feed1122_leaf_arc_energy_offwindow

/-!
Split of `LeanLab.ExceptionalSet.BG2026.Decomp522a.leaf_ofw_short`, the odd frequencies
`0 ≤ n ≤ X` outside the even window, in the off window energy of P0029 Bhowmik and Grimmelt 2026
with the arc model of P0083 Pintz 2026.

The parent leaf names two ingredients, and `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²` separates them:

* `leaf_ofw_short_primes`: a count of `R_Λ(n)` at odd `n`.  One of the two summands of an odd `n`
  is even, so a power of `2`, and `R_Λ(n) ≤ 2 log 2 · log n · log₂ n`; the energy of
  `R_Λ(n) e^{-n/X}` over odd `n ≤ X` is `O(X log⁴ X)`, below `X²`.
* `leaf_ofw_short_model`: Ramanujan sum bookkeeping at odd `n`.  The model coefficient `v_X(n)`
  at odd `n` nearly cancels between `q` and `2q`, since `c_{2q}(n) = -c_q(n)` and
  `φ(2q) = φ(q)` for odd `q` and odd `n`; only the pairs `q ≤ √X < 2q` and the difference of the
  arc widths survive, of energy `≪ X^{5/2 + ε}`.

`leaf_ofw_short_of_leaves` proves the statement of `leaf_ofw_short` from them.

AI wrote this Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort

open Finset Real MeasureTheory AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open LeanLab.ExceptionalSet.BG2026.Supply385

noncomputable section

/-! ### The count of `R_Λ(n)` at odd `n`

For odd `n` every nonzero term `Λ u · Λ (n - u)` has `u` or `n - u` a power of `2`: an even prime
power is a power of `2`, and an odd prime power is odd.  So at most `2 (log₂ n + 1)` terms are
nonzero, each at most `(log n)²`. -/

/-- `Λ m ≠ 0` exhibits `m` as a prime power. -/
private lemma ofw_prime_power {m : ℕ} (h : ArithmeticFunction.vonMangoldt m ≠ 0) :
    ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ m = p ^ k := by
  have hp : IsPrimePow m := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp h
  obtain ⟨p, k, hpp, hk, hpk⟩ := isPrimePow_nat_iff m |>.mp hp
  exact ⟨p, k, hpp, hk, hpk.symm⟩

/-- For odd `n`, a nonzero term of `R_Λ(n)` has a summand a power of `2`. -/
private lemma ofw_pow_two_or_pow_two {n u : ℕ} (hodd : ¬ Even n) (hu : u ≤ n)
    (h : ArithmeticFunction.vonMangoldt u * ArithmeticFunction.vonMangoldt (n - u) ≠ 0) :
    (∃ k, u = 2 ^ k) ∨ (∃ k, n - u = 2 ^ k) := by
  have hu0 : ArithmeticFunction.vonMangoldt u ≠ 0 := left_ne_zero_of_mul h
  have hv0 : ArithmeticFunction.vonMangoldt (n - u) ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨p, k, hp, hk, hpu⟩ := ofw_prime_power hu0
  obtain ⟨q, m, hq, hm, hqv⟩ := ofw_prime_power hv0
  by_cases hp2 : p = 2
  · exact Or.inl ⟨k, by rw [hpu, hp2]⟩
  by_cases hq2 : q = 2
  · exact Or.inr ⟨m, by rw [hqv, hq2]⟩
  exfalso
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hou : Odd u := by rw [hpu]; exact hpo.pow
  have hov : Odd (n - u) := by rw [hqv]; exact hqo.pow
  have hev : Even (u + (n - u)) := hou.add_odd hov
  rw [Nat.add_sub_of_le hu] at hev
  exact hodd hev

/-- The powers of `2` below `n`, counted: at most `log₂ n + 1` of them. -/
private lemma ofw_card_pow_two (n : ℕ) (s : Finset ℕ) (hs : ∀ m ∈ s, m ≤ n)
    (hp : ∀ m ∈ s, ∃ k, m = 2 ^ k) : s.card ≤ Nat.log 2 n + 1 := by
  classical
  have hsub : s ⊆ (Finset.range (Nat.log 2 n + 1)).image (fun k : ℕ => 2 ^ k) := by
    intro m hm
    obtain ⟨k, hk⟩ := hp m hm
    refine Finset.mem_image.mpr ⟨k, ?_, hk.symm⟩
    simp only [Finset.mem_range]
    have h2k : 2 ^ k ≤ n := by rw [← hk]; exact hs m hm
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) h2k)
  calc s.card ≤ ((Finset.range (Nat.log 2 n + 1)).image (fun k : ℕ => 2 ^ k)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.range (Nat.log 2 n + 1)).card := Finset.card_image_le
    _ = Nat.log 2 n + 1 := Finset.card_range _

/-- At odd `n` the number of nonzero terms of `R_Λ(n)` is at most `2 (log₂ n + 1)`. -/
private lemma ofw_card_terms {n : ℕ} (hodd : ¬ Even n) (s : Finset ℕ) (hs : ∀ u ∈ s, u ≤ n)
    (hS : ∀ u ∈ s, ArithmeticFunction.vonMangoldt u * ArithmeticFunction.vonMangoldt (n - u) ≠ 0) :
    s.card ≤ 2 * (Nat.log 2 n + 1) := by
  classical
  set A : Finset ℕ := (Finset.range (n + 1)).filter (fun m : ℕ => ∃ k, m = 2 ^ k) with hA
  set B : Finset ℕ := (Finset.range (n + 1)).filter (fun u : ℕ => ∃ k, n - u = 2 ^ k) with hB
  have hAcard : A.card ≤ Nat.log 2 n + 1 := by
    refine ofw_card_pow_two n A ?_ ?_
    · intro m hm
      rw [hA] at hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      omega
    · intro m hm
      rw [hA] at hm
      exact (Finset.mem_filter.mp hm).2
  have hsub : s ⊆ A ∪ B := by
    intro u hu
    have hu_le : u ≤ n := hs u hu
    rcases ofw_pow_two_or_pow_two hodd hu_le (hS u hu) with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine Finset.mem_union_left _ ?_
      rw [hA]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, hk⟩⟩
    · refine Finset.mem_union_right _ ?_
      rw [hB]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, hk⟩⟩
  have hBA : B.card = A.card := by
    refine Finset.card_bij (fun u _ => n - u) ?_ ?_ ?_
    · intro u hu
      rw [hB] at hu
      simp only [Finset.mem_filter, Finset.mem_range] at hu
      obtain ⟨hun, k, hk⟩ := hu
      rw [hA]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, hk⟩⟩
    · intro a ha b hb hab
      rw [hB] at ha hb
      simp only [Finset.mem_filter, Finset.mem_range] at ha hb
      omega
    · intro m hm
      rw [hA] at hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨hmn, k, hk⟩ := hm
      refine ⟨n - m, ?_, by omega⟩
      rw [hB]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨k, by omega⟩⟩
  calc s.card ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ = A.card + A.card := by rw [hBA]
    _ ≤ 2 * (Nat.log 2 n + 1) := by omega

/-- `R_Λ(n)` is nonnegative. -/
private lemma ofw_RΛ_nonneg (n : ℕ) : 0 ≤ LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg

/-- At odd `n`, `R_Λ(n) ≤ 2 (log₂ n + 1) (log n)²`. -/
private lemma ofw_RΛ_le_odd {n : ℕ} (hodd : ¬ Even n) :
    LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n ≤
      2 * ((Nat.log 2 n : ℝ) + 1) * Real.log n ^ 2 := by
  classical
  have hn1 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h] at hodd; exact absurd (show Even 0 from ⟨0, rfl⟩) hodd
    · exact h
  have hlog0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hL : ∀ m ≤ n, ArithmeticFunction.vonMangoldt m ≤ Real.log n := by
    intro m hm
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0; simpa using hlog0
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hm))
  set S : Finset ℕ := (Finset.range (n + 1)).filter
    (fun u : ℕ => ArithmeticFunction.vonMangoldt u * ArithmeticFunction.vonMangoldt (n - u) ≠ 0)
    with hS
  have hSle : ∀ u ∈ S, u ≤ n := by
    intro u hu
    rw [hS] at hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu
    omega
  have hSne : ∀ u ∈ S,
      ArithmeticFunction.vonMangoldt u * ArithmeticFunction.vonMangoldt (n - u) ≠ 0 := by
    intro u hu
    rw [hS] at hu
    exact (Finset.mem_filter.mp hu).2
  have hterm : ∀ u ∈ S, ArithmeticFunction.vonMangoldt u * ArithmeticFunction.vonMangoldt (n - u)
      ≤ Real.log n ^ 2 := by
    intro u hu
    rw [sq]
    exact mul_le_mul (hL u (hSle u hu)) (hL (n - u) (Nat.sub_le n u))
      ArithmeticFunction.vonMangoldt_nonneg hlog0
  have hsum_eq : LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n =
      ∑ u ∈ S, ArithmeticFunction.vonMangoldt u * ArithmeticFunction.vonMangoldt (n - u) := by
    symm
    rw [hS]
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro u hu hnu
    by_contra hne
    exact hnu (Finset.mem_filter.mpr ⟨hu, hne⟩)
  have hcard := ofw_card_terms hodd S hSle hSne
  have hcardR : ((S.card : ℕ) : ℝ) ≤ 2 * ((Nat.log 2 n : ℝ) + 1) := by
    have h2 : ((S.card : ℕ) : ℝ) ≤ ((2 * (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast hcard
    push_cast at h2
    linarith
  rw [hsum_eq]
  calc ∑ u ∈ S, ArithmeticFunction.vonMangoldt u * ArithmeticFunction.vonMangoldt (n - u)
      ≤ ∑ _u ∈ S, Real.log n ^ 2 := Finset.sum_le_sum hterm
    _ = ((S.card : ℕ) : ℝ) * Real.log n ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * ((Nat.log 2 n : ℝ) + 1) * Real.log n ^ 2 :=
        mul_le_mul_of_nonneg_right hcardR (sq_nonneg _)

/-- LEAF: a count of `R_Λ(n)` at odd `n`.  For odd `n` one of `u`, `n - u` is even, so a power of
`2` when `Λ` is nonzero there, and `R_Λ(n) ≤ 2 log 2 · log n · (log₂ n + 1)`; hence the energy of
`R_Λ(n) e^{-n/X}` over the odd `0 ≤ n ≤ X`, the integers of `[0, X]` outside the even window, is
`O(X log⁴ X)`, at most `C X²`.  This is the count of `R_Λ(n)` at odd `n` the parent leaf names.
EASY: elementary, no zero free input. -/
theorem leaf_ofw_short_primes :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (2 : ℝ) := by
  classical
  refine ⟨10 ^ 7, by norm_num, 16, ?_⟩
  intro X hX
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast (by omega : 2 ≤ X)
  set L : ℝ := Real.log X with hL
  set M : ℕ := Nat.log 2 X with hM
  set c : ℝ := (2 * ((M : ℝ) + 1) * L ^ 2) ^ 2 with hc
  have hL0 : 0 ≤ L := by rw [hL]; exact Real.log_natCast_nonneg X
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  have hpoint : ∀ n : ℤ, (if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
        n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
      (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
          Real.exp (-(n.toNat : ℝ) / X)) ^ 2
      else 0) ≤ c := by
    intro n
    by_cases hP : 0 ≤ n ∧ n ≤ (X : ℤ) ∧
      n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ))
    · rw [if_pos hP]
      obtain ⟨hn0, hnX, hnE⟩ := hP
      have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
      have htX : n.toNat ≤ X := by
        have h2 : ((n.toNat : ℕ) : ℤ) ≤ (X : ℤ) := by rw [hcast]; exact hnX
        exact_mod_cast h2
      have hodd : ¬ Even n.toNat := by
        intro he
        apply hnE
        refine Finset.mem_image.mpr ⟨n.toNat, ?_, hcast⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le htX), he⟩
      have ht1 : 0 < n.toNat := by
        rcases Nat.eq_zero_or_pos n.toNat with h | h
        · rw [h] at hodd; exact absurd (show Even 0 from ⟨0, rfl⟩) hodd
        · exact h
      have htR : (0 : ℝ) < (n.toNat : ℝ) := by exact_mod_cast ht1
      have htle : (n.toNat : ℝ) ≤ (X : ℝ) := by exact_mod_cast htX
      have hb := ofw_RΛ_le_odd hodd
      have hMeq : Nat.log 2 n.toNat ≤ M := by rw [hM]; exact Nat.log_mono_right htX
      have hLeq : Real.log (n.toNat : ℝ) ≤ L := by
        rw [hL]
        exact Real.log_le_log htR htle
      have hlog0 : 0 ≤ Real.log (n.toNat : ℝ) := Real.log_natCast_nonneg n.toNat
      have hs1 : ((Nat.log 2 n.toNat : ℝ) + 1) ≤ ((M : ℝ) + 1) := by
        have h3 : (Nat.log 2 n.toNat : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMeq
        linarith
      have hs2 : Real.log (n.toNat : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hlog0 hLeq 2
      have hbig : 2 * ((Nat.log 2 n.toNat : ℝ) + 1) * Real.log (n.toNat : ℝ) ^ 2 ≤
          2 * ((M : ℝ) + 1) * L ^ 2 := by
        have h3 : (0 : ℝ) ≤ Real.log (n.toNat : ℝ) ^ 2 := sq_nonneg _
        calc 2 * ((Nat.log 2 n.toNat : ℝ) + 1) * Real.log (n.toNat : ℝ) ^ 2
            = 2 * (((Nat.log 2 n.toNat : ℝ) + 1) * Real.log (n.toNat : ℝ) ^ 2) := by ring
          _ ≤ 2 * (((M : ℝ) + 1) * L ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact mul_le_mul hs1 hs2 h3 (by positivity)
          _ = 2 * ((M : ℝ) + 1) * L ^ 2 := by ring
      have hexp : Real.exp (-(n.toNat : ℝ) / X) ≤ 1 := by
        rw [Real.exp_le_one_iff, neg_div]
        exact neg_nonpos.mpr (div_nonneg (le_of_lt htR) (le_of_lt hX0))
      have hexp0 : (0 : ℝ) ≤ Real.exp (-(n.toNat : ℝ) / X) := (Real.exp_pos _).le
      have hR0 := ofw_RΛ_nonneg n.toNat
      have hstep : LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
          Real.exp (-(n.toNat : ℝ) / X) ≤ LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat := by
        calc LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
              Real.exp (-(n.toNat : ℝ) / X)
            ≤ LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat * 1 :=
              mul_le_mul_of_nonneg_left hexp hR0
          _ = LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat := by ring
      have hsq : (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
          Real.exp (-(n.toNat : ℝ) / X)) ^ 2 ≤
          LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hR0 hexp0) hstep 2
      have hfin : LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat ^ 2 ≤ c := by
        rw [hc]
        exact pow_le_pow_left₀ hR0 (le_trans hb hbig) 2
      exact le_trans hsq hfin
    · rw [if_neg hP]
      exact hc0
  have hsupp : ∀ n : ℤ, n ∉ Finset.Icc (0 : ℤ) (X : ℤ) →
      (if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0) = 0 := by
    intro n hn
    rw [if_neg]
    intro hP
    exact hn (Finset.mem_Icc.mpr ⟨hP.1, hP.2.1⟩)
  have hcard : ((Finset.Icc (0 : ℤ) (X : ℤ)).card : ℝ) = (X : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hcast : (((X : ℤ) + 1 - 0).toNat : ℝ) = (X : ℝ) + 1 := by
      have h1 : ((X : ℤ) + 1 - 0) = ((X + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.toNat_natCast]
      push_cast
      ring
    exact hcast
  rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) (X : ℤ)) hsupp]
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hl2pos : 0 < Real.log 2 := by linarith
  have hMle : (M : ℝ) ≤ L / Real.log 2 := by
    rw [hM, hL, le_div_iff₀ hl2pos]
    have h3 : 2 ^ Nat.log 2 X ≤ X := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by exact_mod_cast h3
    have h4 := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 X) h2
    rwa [Real.log_pow] at h4
  have hlog6 : L ^ 6 ≤ 6 ^ 6 * (X : ℝ) := by
    have h1 : Real.log (X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 6) / (1 / 6) :=
      Real.log_le_rpow_div (le_of_lt hX0) (by norm_num)
    have h2 : (X : ℝ) ^ ((1 : ℝ) / 6) / (1 / 6) = 6 * (X : ℝ) ^ ((1 : ℝ) / 6) := by
      field_simp
    have h3 : L ≤ 6 * (X : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [hL, ← h2]; exact h1
    have hbase : ((X : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = (X : ℝ) := by
      have := Real.rpow_inv_natCast_pow (x := (X : ℝ)) (n := 6) (le_of_lt hX0) (by norm_num)
      simpa using this
    have hpow6 : (6 * (X : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 = 6 ^ 6 * (X : ℝ) := by
      rw [mul_pow, hbase]
    have h4 : L ^ 6 ≤ (6 * (X : ℝ) ^ ((1 : ℝ) / 6)) ^ 6 := pow_le_pow_left₀ hL0 h3 6
    rw [hpow6] at h4
    exact h4
  have hM1 : ((M : ℝ) + 1) ≤ 2 * (L / Real.log 2) := by
    have hge1 : 1 ≤ L / Real.log 2 := by
      rw [le_div_iff₀ hl2pos, hL]
      have h5 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hX2
      linarith
    linarith
  have hmid : 2 * ((M : ℝ) + 1) * L ^ 2 ≤ 4 * L ^ 3 / Real.log 2 := by
    have hL2 : (0 : ℝ) ≤ L ^ 2 := sq_nonneg L
    have hstep : 2 * ((M : ℝ) + 1) * L ^ 2 ≤ 2 * (2 * (L / Real.log 2)) * L ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ hL2
      linarith
    have heq : 2 * (2 * (L / Real.log 2)) * L ^ 2 = 4 * L ^ 3 / Real.log 2 := by
      field_simp
      ring
    calc 2 * ((M : ℝ) + 1) * L ^ 2 ≤ 2 * (2 * (L / Real.log 2)) * L ^ 2 := hstep
      _ = 4 * L ^ 3 / Real.log 2 := heq
  have hcle : c ≤ 16 * L ^ 6 / (Real.log 2) ^ 2 := by
    have h2 : (2 * ((M : ℝ) + 1) * L ^ 2) ^ 2 ≤ (4 * L ^ 3 / Real.log 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmid 2
    have h3 : (4 * L ^ 3 / Real.log 2) ^ 2 = 16 * L ^ 6 / (Real.log 2) ^ 2 := by
      field_simp
      ring
    calc c = (2 * ((M : ℝ) + 1) * L ^ 2) ^ 2 := hc
      _ ≤ (4 * L ^ 3 / Real.log 2) ^ 2 := h2
      _ = 16 * L ^ 6 / (Real.log 2) ^ 2 := h3
  have hcub : c ≤ 2000000 * (X : ℝ) := by
    have hps : 0 < (Real.log 2) ^ 2 := by positivity
    have hmul : c * (Real.log 2) ^ 2 ≤ 16 * L ^ 6 := by
      have hm := mul_le_mul_of_nonneg_right hcle (le_of_lt hps)
      rwa [div_mul_cancel₀ _ (ne_of_gt hps)] at hm
    have h2 : 16 * L ^ 6 ≤ 16 * (6 ^ 6 * (X : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog6 (by norm_num)
    have h3 : 16 * (6 ^ 6 * (X : ℝ)) ≤ 2000000 * (X : ℝ) * (Real.log 2) ^ 2 := by
      have hps2 : (0.4761 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith
      nlinarith
    exact le_of_mul_le_mul_right (le_trans hmul (le_trans h2 h3)) hps
  have hrpow : (X : ℝ) ^ (2 : ℝ) = (X : ℝ) ^ 2 := Real.rpow_natCast _ 2
  rw [hrpow]
  calc ∑ n ∈ Finset.Icc (0 : ℤ) (X : ℤ), (if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
        n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
      (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
          Real.exp (-(n.toNat : ℝ) / X)) ^ 2
      else 0)
      ≤ ∑ _n ∈ Finset.Icc (0 : ℤ) (X : ℤ), c := Finset.sum_le_sum fun n _ => hpoint n
    _ = ((Finset.Icc (0 : ℤ) (X : ℤ)).card : ℝ) * c := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((X : ℝ) + 1) * c := by rw [hcard]
    _ ≤ 10 ^ 7 * (X : ℝ) ^ 2 := by
        have hXp1 : (X : ℝ) + 1 ≤ 2 * X := by linarith
        have h4 : ((X : ℝ) + 1) * c ≤ (2 * X) * (2000000 * X) :=
          mul_le_mul hXp1 hcub hc0 (by positivity)
        have h5 : (2 * X) * (2000000 * (X : ℝ)) = 4000000 * (X : ℝ) ^ 2 := by ring
        nlinarith [h4, h5, sq_nonneg (X : ℝ)]


/-! ### The Ramanujan sum at `2m`, and the `q ↔ 2q` pairing of the model weights

For odd `n` the weight `μ(q)² c_q(n)/φ(q)²` at `2m` (`m` odd) is minus its value at `m`, since
`μ(2m) = −μ(m)`, `φ(2m) = φ(m)` and `c_{2m}(n) = −c_m(n)`.  Hence every prefix sum of the weights
collapses onto the odd moduli in the top half of its range — the cancellation the arc model has at
odd frequencies — and the survivor is bounded by the tail of the singular series. -/

/-- `φ(2m) = φ(m)` for odd `m`. -/
private lemma ofw_totient_two_mul {m : ℕ} (hm : Odd m) :
    Nat.totient (2 * m) = Nat.totient m := by
  rw [Nat.totient_mul (Odd.coprime_two_right hm).symm, Nat.totient_two, one_mul]

/-- `q = 2 (q/2)` for even `q`. -/
private lemma ofw_even_eq_two_mul {q : ℕ} (hev : Even q) : q = 2 * (q / 2) := by
  obtain ⟨r, hr⟩ := hev
  have h2 : 2 ∣ q := ⟨r, by rw [hr]; ring⟩
  rw [mul_comm, Nat.div_mul_cancel h2]

/-- `2m/2 = m`. -/
private lemma ofw_two_mul_div_two (m : ℕ) : 2 * m / 2 = m :=
  Nat.mul_div_right m (by norm_num : 0 < 2)

/-- `(2m)/d = 2(m/d)` for `d ∣ m`, `d > 0`. -/
private lemma ofw_two_mul_div {m d : ℕ} (hd : d ∣ m) (hd0 : 0 < d) :
    2 * m / d = 2 * (m / d) := by
  obtain ⟨k, rfl⟩ := hd
  have h1 : d * k / d = k := Nat.mul_div_right k hd0
  rw [h1]
  rw [show 2 * (d * k) = d * (2 * k) by ring]
  exact Nat.mul_div_right (2 * k) hd0

/-- `c_{2m}(n) = −c_m(n)` for odd `m` and odd `n`, from the divisor formula. -/
private lemma ofw_ramanujan_two_mul {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    LeanLab.HeathBrown1985.ramanujan (2 * m) n = - LeanLab.HeathBrown1985.ramanujan m n := by
  have hgcd : Nat.gcd n (2 * m) = Nat.gcd n m := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
      have hodd : Odd (Nat.gcd n (2 * m)) := Odd.of_dvd_nat hn (Nat.gcd_dvd_left _ _)
      exact (Odd.coprime_two_right hodd).dvd_of_dvd_mul_left (Nat.gcd_dvd_right _ _)
    · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        ((Nat.gcd_dvd_right _ _).trans (dvd_mul_left m 2))
  unfold LeanLab.HeathBrown1985.ramanujan
  rw [hgcd, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hd
  have hdvdm : d ∣ m := hdvd.trans (Nat.gcd_dvd_right n m)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm
      exact absurd (show Even 0 from ⟨0, rfl⟩) (Nat.not_even_iff_odd.mpr hm)
    · exact h
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvdm hm0
  have hodd : Odd (m / d) := by
    obtain ⟨k, hk⟩ := hdvdm
    have hq : m / d = k := by
      rw [hk]
      exact Nat.mul_div_right k hd0
    rw [hq]
    exact Odd.of_dvd_nat hm ⟨d, by rw [hk, mul_comm]⟩
  have h1 : 2 * m / d = 2 * (m / d) := ofw_two_mul_div hdvdm hd0
  have h2 : ArithmeticFunction.moebius (2 * (m / d)) = - ArithmeticFunction.moebius (m / d) := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (Odd.coprime_two_right hodd).symm,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    ring
  rw [h1, h2]
  push_cast
  ring

/-- The model weight `μ(q)² c_q(n)/φ(q)²` at `2m` is minus its value at `m`, for odd `m`, `n`. -/
private lemma ofw_weight_two_mul {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    ((ArithmeticFunction.moebius (2 * m) : ℝ) ^ 2 / (Nat.totient (2 * m) : ℝ) ^ 2) *
        LeanLab.HeathBrown1985.ramanujan (2 * m) n
      = - (((ArithmeticFunction.moebius m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2) *
        LeanLab.HeathBrown1985.ramanujan m n) := by
  have hmuZ : ArithmeticFunction.moebius (2 * m) = - ArithmeticFunction.moebius m := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime
        (Odd.coprime_two_right hm).symm,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    ring
  have hmu : (ArithmeticFunction.moebius (2 * m) : ℝ) = -(ArithmeticFunction.moebius m : ℝ) := by
    exact_mod_cast hmuZ
  rw [hmu, ofw_ramanujan_two_mul hm hn, ofw_totient_two_mul hm]
  ring

/-- The weight vanishes at `q` when `q/2` is even: then `4 ∣ q` and `μ(q) = 0`. -/
private lemma ofw_weight_even_zero {n q : ℕ} (hev : Even q) (hnot : ¬ Odd (q / 2)) :
    ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
      LeanLab.HeathBrown1985.ramanujan q n = 0 := by
  have hq : q = 2 * (q / 2) := ofw_even_eq_two_mul hev
  have h4 : 2 * 2 ∣ q := by
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnot
    exact ⟨t, by rw [hq, ht]; ring⟩
  have hnsq : ¬ Squarefree q := by
    rw [Nat.squarefree_iff_prime_squarefree]
    push_neg
    exact ⟨2, Nat.prime_two, h4⟩
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  norm_num

/-- The even part of a prefix sum of weights is minus the paired odd part: the `q ↔ 2q` pairing,
stated for any weight with the two pointwise properties it needs. -/
private lemma ofw_even_sum_eq_neg (W : ℕ → ℝ) (A : ℕ)
    (hzero : ∀ q, 1 ≤ q → Even q → ¬ Odd (q / 2) → W q = 0)
    (hpair : ∀ m, Odd m → W (2 * m) = - W m) :
    ∑ q ∈ (Finset.Icc 1 A).filter (fun q => ¬ Odd q), W q
      = - ∑ m ∈ (Finset.Icc 1 A).filter (fun m => Odd m ∧ 2 * m ≤ A), W m := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.Icc 1 A).filter (fun q => ¬ Odd q)) (p := fun q => Odd (q / 2)) (f := W)
  have hz : ∑ q ∈ ((Finset.Icc 1 A).filter (fun q => ¬ Odd q)).filter
      (fun q => ¬ Odd (q / 2)), W q = 0 := by
    refine Finset.sum_eq_zero fun q hq => ?_
    obtain ⟨hqin, hq2⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqI, hqno⟩ := Finset.mem_filter.mp hqin
    obtain ⟨hq1, -⟩ := Finset.mem_Icc.mp hqI
    exact hzero q hq1 (Nat.not_odd_iff_even.mp hqno) hq2
  have hbij : ∑ q ∈ ((Finset.Icc 1 A).filter (fun q => ¬ Odd q)).filter
      (fun q => Odd (q / 2)), W q
      = ∑ m ∈ (Finset.Icc 1 A).filter (fun m => Odd m ∧ 2 * m ≤ A), W (2 * m) := by
    refine Finset.sum_bij (fun q _ => q / 2) ?_ ?_ ?_ ?_
    · intro q hq
      obtain ⟨hqin, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqI, hqno⟩ := Finset.mem_filter.mp hqin
      obtain ⟨hq1, hqA⟩ := Finset.mem_Icc.mp hqI
      have hqeq : q = 2 * (q / 2) := ofw_even_eq_two_mul (Nat.not_odd_iff_even.mp hqno)
      have hpos : 1 ≤ q / 2 := by
        rcases Nat.eq_zero_or_pos (q / 2) with h | h
        · rw [h, mul_zero] at hqeq
          omega
        · exact h
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, ?_⟩, hq2, ?_⟩
      · exact le_trans (Nat.div_le_self q 2) hqA
      · rw [← hqeq]
        exact hqA
    · intro a ha b hb hab
      obtain ⟨hain, -⟩ := Finset.mem_filter.mp ha
      obtain ⟨-, hano⟩ := Finset.mem_filter.mp hain
      obtain ⟨hbin, -⟩ := Finset.mem_filter.mp hb
      obtain ⟨-, hbno⟩ := Finset.mem_filter.mp hbin
      rw [ofw_even_eq_two_mul (Nat.not_odd_iff_even.mp hano),
        ofw_even_eq_two_mul (Nat.not_odd_iff_even.mp hbno), hab]
    · intro m hm
      obtain ⟨hmI, hmodd, hmA⟩ := Finset.mem_filter.mp hm
      obtain ⟨hm1, -⟩ := Finset.mem_Icc.mp hmI
      have hm0 : 0 < m := by omega
      have h2m : 2 * m / 2 = m := ofw_two_mul_div_two m
      refine ⟨2 * m, ?_, h2m⟩
      have h2m1 : 1 ≤ 2 * m := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨h2m1, hmA⟩, ?_⟩, ?_⟩
      · exact Nat.not_odd_iff_even.mpr ⟨m, by ring⟩
      · rw [h2m]
        exact hmodd
    · intro q hq
      obtain ⟨hqin, -⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hqno⟩ := Finset.mem_filter.mp hqin
      conv_lhs => rw [ofw_even_eq_two_mul (Nat.not_odd_iff_even.mp hqno)]
  rw [← hsplit, hbij, hz, add_zero, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun m hm => hpair m (Finset.mem_filter.mp hm).2.1

/-- **The pairing of the model weights**: for odd `n` every prefix sum of `μ(q)²c_q(n)/φ(q)²`
equals the sum over the odd moduli `m` with `2m` beyond the range. -/
private lemma ofw_paired_prefix {n A : ℕ} (hn : Odd n) :
    ∑ q ∈ Finset.Icc 1 A, ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
        LeanLab.HeathBrown1985.ramanujan q n
      = (∑ m ∈ (Finset.Icc 1 A).filter Odd,
          ((ArithmeticFunction.moebius m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2) *
            LeanLab.HeathBrown1985.ramanujan m n)
        - ∑ m ∈ (Finset.Icc 1 A).filter (fun m => Odd m ∧ 2 * m ≤ A),
          ((ArithmeticFunction.moebius m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2) *
            LeanLab.HeathBrown1985.ramanujan m n := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.Icc 1 A) (p := fun q => Odd q)
    (f := fun q => ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
        LeanLab.HeathBrown1985.ramanujan q n)
  have heven := ofw_even_sum_eq_neg
    (fun q => ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
        LeanLab.HeathBrown1985.ramanujan q n) A
    (fun q _ hqev hqno => ofw_weight_even_zero hqev hqno)
    (fun m hm => ofw_weight_two_mul hm hn)
  rw [← hsplit, heven]
  ring

/-- The paired prefix sum is bounded by the tail of the singular series:
`|Σ_{q ≤ A} μ(q)²c_q(n)/φ(q)²| ≤ 12 τ(n)²/√(A/2)`. -/
private lemma ofw_prefix_weights_le {n A : ℕ} (hn : Odd n) (hn1 : 1 ≤ n) (hA : 1 ≤ A) :
    |∑ q ∈ Finset.Icc 1 A, ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
        LeanLab.HeathBrown1985.ramanujan q n|
      ≤ 12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt ((A : ℝ) / 2) := by
  classical
  set w : ℕ → ℝ := fun q => ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
      LeanLab.HeathBrown1985.ramanujan q n with hw
  set S : Finset ℕ := (Finset.Icc 1 A).filter (fun m => Odd m) with hS
  set T : Finset ℕ := (Finset.Icc 1 A).filter (fun m => Odd m ∧ 2 * m ≤ A) with hT
  have hTS : T ⊆ S := by
    intro m hm
    rw [hT] at hm
    rw [hS]
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2.1⟩
  have hgt : ∀ m ∈ S \ T, ((A : ℝ) / 2) < (m : ℝ) := by
    intro m hm
    obtain ⟨hmS, hmT⟩ := Finset.mem_sdiff.mp hm
    rw [hS] at hmS
    rw [hT] at hmT
    obtain ⟨hmI, hmodd⟩ := Finset.mem_filter.mp hmS
    obtain ⟨-, hmA⟩ := Finset.mem_Icc.mp hmI
    have h2m : A < 2 * m := by
      rcases Nat.lt_or_ge A (2 * m) with h | h
      · exact h
      · exact absurd (Finset.mem_filter.mpr ⟨hmI, hmodd, h⟩) hmT
    have h2mR : (A : ℝ) < 2 * (m : ℝ) := by exact_mod_cast h2m
    linarith
  have htail := LeanLab.ExceptionalSet.PintzAlthofer2026Tail.tail_sum n hn1
    (P := (A : ℝ) / 2) (by positivity) (S \ T) hgt
  have hle : ∑ m ∈ S \ T, |w m|
      ≤ 12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt ((A : ℝ) / 2) := by
    refine (Finset.sum_le_sum fun m hm => ?_).trans htail
    obtain ⟨hmS, -⟩ := Finset.mem_sdiff.mp hm
    rw [hS] at hmS
    obtain ⟨hmI, -⟩ := Finset.mem_filter.mp hmS
    obtain ⟨hm1, -⟩ := Finset.mem_Icc.mp hmI
    have hmpos : 0 < m := by omega
    have hφ : (0 : ℝ) < (Nat.totient m : ℝ) ^ 2 := by
      have h := Nat.totient_pos.2 hmpos
      positivity
    have hmu : (ArithmeticFunction.moebius m : ℝ) ^ 2 ≤ 1 := by
      have h1 : |ArithmeticFunction.moebius m| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
      have h2 : |(ArithmeticFunction.moebius m : ℝ)| ≤ 1 := by exact_mod_cast h1
      rw [← sq_abs (ArithmeticFunction.moebius m : ℝ)]
      nlinarith [abs_nonneg (ArithmeticFunction.moebius m : ℝ)]
    have hnn : (0 : ℝ) ≤ (ArithmeticFunction.moebius m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2 :=
      by positivity
    rw [hw, abs_mul, abs_of_nonneg hnn]
    calc (ArithmeticFunction.moebius m : ℝ) ^ 2 / (Nat.totient m : ℝ) ^ 2 *
          |LeanLab.HeathBrown1985.ramanujan m n|
        ≤ 1 / (Nat.totient m : ℝ) ^ 2 * |LeanLab.HeathBrown1985.ramanujan m n| := by gcongr
      _ = |LeanLab.HeathBrown1985.ramanujan m n| / (Nat.totient m : ℝ) ^ 2 := by ring
  have hprefix : (∑ q ∈ Finset.Icc 1 A, ((ArithmeticFunction.moebius q : ℝ) ^ 2 /
        (Nat.totient q : ℝ) ^ 2) * LeanLab.HeathBrown1985.ramanujan q n)
      = ∑ m ∈ S, w m - ∑ m ∈ T, w m := by
    rw [ofw_paired_prefix (A := A) hn, hS, hT, hw]
  have hdiff : ∑ m ∈ S, w m - ∑ m ∈ T, w m = ∑ m ∈ S \ T, w m := by
    have h := Finset.sum_sdiff (f := w) hTS
    linarith
  rw [hprefix, hdiff]
  exact (Finset.abs_sum_le_sum_abs _ _).trans hle

/-! ### Elementary estimates towards the model bound

The route to `leaf_ofw_short_model` needs only two analytic inputs at the level of a single
frequency: the paired prefix bound `ofw_prefix_weights_le` and a pointwise divisor bound
`τ(m) ≤ C m^δ`.  The divisor bound is elementary — a prime power `p^a` contributes `a + 1 ≤ 2^a`
as soon as `p^(δ/2) ≥ 2`, and the remaining primes are fewer than `⌈2^(2/δ)⌉` in number, each
costing only a constant. -/

/-- `y²/4 ≤ e^y` for `y ≥ 0`, from `1 + y/2 ≤ e^(y/2)`. -/
private lemma ofw_exp_ge_sq_div_four (y : ℝ) (hy : 0 ≤ y) : y ^ 2 / 4 ≤ Real.exp y := by
  have h1 : 1 + y / 2 ≤ Real.exp (y / 2) := by have := Real.add_one_le_exp (y / 2); linarith
  have hnn : (0 : ℝ) ≤ 1 + y / 2 := by linarith
  have h2 : (1 + y / 2) ^ 2 ≤ Real.exp (y / 2) ^ 2 := pow_le_pow_left₀ hnn h1 2
  have h3 : Real.exp (y / 2) ^ 2 = Real.exp y := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  rw [h3] at h2
  nlinarith [hnn]

/-- `a + 1 ≤ 2^a` for every `a : ℕ`. -/
private lemma ofw_nat_add_one_le_two_pow (a : ℕ) : (a : ℝ) + 1 ≤ 2 ^ a := by
  induction a with
  | zero => norm_num
  | succ k ih =>
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    rw [h2]
    push_cast
    linarith

/-- The per-prime bound: `a + 1 ≤ K_t p^(a t)` for `p ≥ 2`, `a ≥ 1`, `t > 0`. -/
private lemma ofw_prime_le_rpow_mul {p a : ℕ} (hp : 2 ≤ p) {t : ℝ} (ht : 0 < t) :
    (a : ℝ) + 1 ≤ (32 / (t ^ 2 * Real.log 2 ^ 2) + 1) * (p : ℝ) ^ ((a : ℝ) * t) := by
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < t ^ 2 * Real.log 2 ^ 2 := by positivity
  have hat : (0 : ℝ) ≤ (a : ℝ) * t := by have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a; positivity
  have hpt : (2 : ℝ) ^ ((a : ℝ) * t) = Real.exp ((a : ℝ) * t * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  have hmul : (2 : ℝ) ^ ((a : ℝ) * t) ≤ (p : ℝ) ^ ((a : ℝ) * t) :=
    Real.rpow_le_rpow (by norm_num) hpR hat
  have hK1 : (1 : ℝ) ≤ 32 / (t ^ 2 * Real.log 2 ^ 2) + 1 := by
    have : (0 : ℝ) < 32 / (t ^ 2 * Real.log 2 ^ 2) := by positivity
    linarith
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one]
    simpa using hK1
  · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast hpos
    have hsq : (a : ℝ) + 1 ≤ 8 * (a : ℝ) ^ 2 := by nlinarith
    have hy : (0 : ℝ) ≤ (a : ℝ) * t * Real.log 2 := by positivity
    have hexp := ofw_exp_ge_sq_div_four ((a : ℝ) * t * Real.log 2) hy
    have hconst : (32 / (t ^ 2 * Real.log 2 ^ 2)) * (((a : ℝ) * t * Real.log 2) ^ 2 / 4)
        = 8 * (a : ℝ) ^ 2 := by
      field_simp
      ring
    calc (a : ℝ) + 1 ≤ 8 * (a : ℝ) ^ 2 := hsq
      _ = (32 / (t ^ 2 * Real.log 2 ^ 2)) * (((a : ℝ) * t * Real.log 2) ^ 2 / 4) := hconst.symm
      _ ≤ (32 / (t ^ 2 * Real.log 2 ^ 2)) * Real.exp ((a : ℝ) * t * Real.log 2) := by
          have hpos32 : (0 : ℝ) < 32 / (t ^ 2 * Real.log 2 ^ 2) := by positivity
          exact mul_le_mul_of_nonneg_left hexp (le_of_lt hpos32)
      _ ≤ (32 / (t ^ 2 * Real.log 2 ^ 2) + 1) * (p : ℝ) ^ ((a : ℝ) * t) := by
          have hpge : Real.exp ((a : ℝ) * t * Real.log 2) ≤ (p : ℝ) ^ ((a : ℝ) * t) := by
            rw [← hpt]; exact hmul
          have hpos32 : (0 : ℝ) < 32 / (t ^ 2 * Real.log 2 ^ 2) := by positivity
          have hexp2 : (0 : ℝ) < Real.exp ((a : ℝ) * t * Real.log 2) := Real.exp_pos _
          have hpat1 : (1 : ℝ) ≤ (p : ℝ) ^ ((a : ℝ) * t) := le_trans (by
            rw [← hpt]
            exact one_le_rpow (by norm_num) hat) hpge
          nlinarith [mul_le_mul_of_nonneg_left hpge (le_of_lt hpos32)]

/-- `∏ f p ^ x = (∏ f p) ^ x` for nonnegative `f`. -/
private lemma ofw_prod_rpow (s : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p ∈ s, 0 ≤ f p) (x : ℝ) :
    ∏ p ∈ s, f p ^ x = (∏ p ∈ s, f p) ^ x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun p hp => hf p (Finset.mem_insert_of_mem hp)),
      ih (fun p hp => hf p (Finset.mem_insert_of_mem hp))]

/-- A pointwise divisor bound: `τ(m) ≤ C m^δ`, with `C` explicit in `δ`. -/
private lemma ofw_card_divisors_le_rpow {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) :
    ((m.divisors.card : ℕ) : ℝ) ≤
      (32 / ((δ / 2) ^ 2 * Real.log 2 ^ 2) + 1) ^ (Nat.ceil ((2 : ℝ) ^ (2 / δ)) + 1) *
        (m : ℝ) ^ δ := by
  classical
  set t : ℝ := δ / 2 with ht_def
  have ht : 0 < t := by rw [ht_def]; linarith
  set K : ℝ := 32 / (t ^ 2 * Real.log 2 ^ 2) + 1 with hK_def
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hK_def]
    have h : (0 : ℝ) < 32 / (t ^ 2 * Real.log 2 ^ 2) := by positivity
    linarith
  set B : ℕ := Nat.ceil ((2 : ℝ) ^ (2 / δ)) + 1 with hB_def
  have hBpos : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hm0 : m ≠ 0 := by omega
  have hBt : (2 : ℝ) ≤ (B : ℝ) ^ t := by
    have hBge : (2 : ℝ) ^ (2 / δ) ≤ (B : ℝ) := by
      have h1 : (2 : ℝ) ^ (2 / δ) ≤ ((Nat.ceil ((2 : ℝ) ^ (2 / δ)) : ℕ) : ℝ) := Nat.le_ceil _
      have h2 : ((Nat.ceil ((2 : ℝ) ^ (2 / δ)) : ℕ) : ℝ) ≤ (B : ℝ) := by
        rw [hB_def]; push_cast; linarith
      linarith
    have hone : (2 / δ) * t = 1 := by rw [ht_def]; field_simp
    have h2t : ((2 : ℝ) ^ (2 / δ)) ^ t = 2 := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hone, Real.rpow_one]
    calc (2 : ℝ) = ((2 : ℝ) ^ (2 / δ)) ^ t := h2t.symm
      _ ≤ (B : ℝ) ^ t := Real.rpow_le_rpow (by positivity) hBge ht.le
  have hper : ∀ p ∈ m.primeFactors,
      ((m.factorization p : ℝ) + 1) ≤ K * (p : ℝ) ^ ((m.factorization p : ℝ) * t) := by
    intro p hp
    exact ofw_prime_le_rpow_mul (Nat.prime_of_mem_primeFactors hp).two_le ht
  have hbig : ∀ p ∈ m.primeFactors, B ≤ p →
      ((m.factorization p : ℝ) + 1) ≤ (p : ℝ) ^ ((m.factorization p : ℝ) * t) := by
    intro p hp hBp
    have hpp : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    have hBp' : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast hBp
    have h2pt : (2 : ℝ) ≤ (p : ℝ) ^ t := le_trans hBt (Real.rpow_le_rpow hBpos hBp' ht.le)
    have h2a : (2 : ℝ) ^ m.factorization p ≤ ((p : ℝ) ^ t) ^ m.factorization p :=
      pow_le_pow_left₀ (by norm_num) h2pt _
    have hstep : ((p : ℝ) ^ t) ^ m.factorization p =
        (p : ℝ) ^ ((m.factorization p : ℝ) * t) := by
      rw [← Real.rpow_natCast ((p : ℝ) ^ t) (m.factorization p),
        ← Real.rpow_mul hpp, mul_comm t ((m.factorization p : ℝ))]
    calc ((m.factorization p : ℝ) + 1) ≤ (2 : ℝ) ^ m.factorization p := ofw_nat_add_one_le_two_pow _
      _ ≤ ((p : ℝ) ^ t) ^ m.factorization p := h2a
      _ = (p : ℝ) ^ ((m.factorization p : ℝ) * t) := hstep
  rw [Nat.card_divisors hm0, Nat.cast_prod]
  have hcast : ∀ p : ℕ, ((m.factorization p + 1 : ℕ) : ℝ) = (m.factorization p : ℝ) + 1 := by
    intro p; push_cast; ring
  simp only [hcast]
  set S : Finset ℕ := m.primeFactors with hS_def
  set s₁ : Finset ℕ := S.filter (fun p => p < B) with hs₁
  set s₂ : Finset ℕ := S.filter (fun p => ¬ p < B) with hs₂
  have hsplit : (∏ p ∈ s₁, ((m.factorization p : ℝ) + 1)) *
      (∏ p ∈ s₂, ((m.factorization p : ℝ) + 1)) = ∏ p ∈ S, ((m.factorization p : ℝ) + 1) := by
    rw [hs₁, hs₂]
    exact Finset.prod_filter_mul_prod_filter_not (s := S) (p := fun p => p < B)
      (f := fun p => ((m.factorization p : ℝ) + 1))
  have h1le : (∏ p ∈ s₁, ((m.factorization p : ℝ) + 1)) ≤
      K ^ s₁.card * ∏ p ∈ s₁, (p : ℝ) ^ ((m.factorization p : ℝ) * t) := by
    calc (∏ p ∈ s₁, ((m.factorization p : ℝ) + 1))
        ≤ ∏ p ∈ s₁, K * (p : ℝ) ^ ((m.factorization p : ℝ) * t) :=
          Finset.prod_le_prod₀ (fun p _ => by positivity)
            (fun p hp => hper p (by rw [hs₁] at hp; exact (Finset.mem_filter.mp hp).1))
      _ = K ^ s₁.card * ∏ p ∈ s₁, (p : ℝ) ^ ((m.factorization p : ℝ) * t) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have h2le : (∏ p ∈ s₂, ((m.factorization p : ℝ) + 1)) ≤
      ∏ p ∈ s₂, (p : ℝ) ^ ((m.factorization p : ℝ) * t) := by
    refine Finset.prod_le_prod₀ (fun p _ => by positivity) (fun p hp => ?_)
    rw [hs₂] at hp
    obtain ⟨hpS, hpB⟩ := Finset.mem_filter.mp hp
    exact hbig p hpS (by omega)
  have hcard : (s₁.card : ℝ) ≤ (B : ℝ) := by
    have h : s₁.card ≤ B := by
      have hsub : s₁ ⊆ Finset.range B := by
        intro p hp
        rw [hs₁] at hp
        rw [Finset.mem_range]
        exact (Finset.mem_filter.mp hp).2
      calc s₁.card ≤ (Finset.range B).card := Finset.card_le_card hsub
        _ = B := Finset.card_range B
    exact_mod_cast h
  have hKpow : K ^ s₁.card ≤ K ^ B := by
    refine pow_le_pow_right₀ hK1 ?_
    have h : s₁.card ≤ B := by
      have hsub : s₁ ⊆ Finset.range B := by
        intro p hp
        rw [hs₁] at hp
        rw [Finset.mem_range]
        exact (Finset.mem_filter.mp hp).2
      calc s₁.card ≤ (Finset.range B).card := Finset.card_le_card hsub
        _ = B := Finset.card_range B
    exact h
  have hprod : ∏ p ∈ S, (p : ℝ) ^ ((m.factorization p : ℝ) * t) = (m : ℝ) ^ t := by
    have h1 : ∀ p : ℕ, (p : ℝ) ^ ((m.factorization p : ℝ) * t) =
        ((p : ℝ) ^ m.factorization p) ^ t := by
      intro p
      rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    calc ∏ p ∈ S, (p : ℝ) ^ ((m.factorization p : ℝ) * t)
        = ∏ p ∈ S, ((p : ℝ) ^ m.factorization p) ^ t :=
          Finset.prod_congr rfl fun p _ => h1 p
      _ = (∏ p ∈ S, (p : ℝ) ^ m.factorization p) ^ t :=
          ofw_prod_rpow S (fun p => (p : ℝ) ^ m.factorization p) (fun p _ => by positivity) t
      _ = (m : ℝ) ^ t := by
          have h2 : (∏ p ∈ S, (p : ℝ) ^ m.factorization p) = (m : ℝ) := by
            have h4 : (∏ p ∈ S, (p : ℝ) ^ m.factorization p) =
                ((∏ p ∈ S, p ^ m.factorization p : ℕ) : ℝ) := by
              rw [Nat.cast_prod]
              exact (Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]).symm
            have h5 : (∏ p ∈ S, p ^ m.factorization p : ℕ) = m := by
              rw [hS_def]
              exact (Nat.prod_primeFactors_pow_factorization hm0).symm
            rw [h4, h5]
          rw [h2]
  have hmt : (m : ℝ) ^ t ≤ (m : ℝ) ^ δ := by
    refine Real.rpow_le_rpow_of_exponent_le ?_ ?_
    · exact_mod_cast hm
    · rw [ht_def]; linarith
  have hS_eq : (∏ p ∈ S, ((m.factorization p : ℝ) + 1)) =
      (∏ p ∈ s₁, ((m.factorization p : ℝ) + 1)) *
        (∏ p ∈ s₂, ((m.factorization p : ℝ) + 1)) := hsplit.symm
  rw [hS_eq]
  have hmn : (0 : ℝ) ≤ (m : ℝ) ^ t := by positivity
  have hSprod_nn : (0 : ℝ) ≤ ∏ p ∈ S, (p : ℝ) ^ ((m.factorization p : ℝ) * t) := by positivity
  calc (∏ p ∈ s₁, ((m.factorization p : ℝ) + 1)) * (∏ p ∈ s₂, ((m.factorization p : ℝ) + 1))
      ≤ (K ^ s₁.card * ∏ p ∈ s₁, (p : ℝ) ^ ((m.factorization p : ℝ) * t)) *
          (∏ p ∈ s₂, (p : ℝ) ^ ((m.factorization p : ℝ) * t)) := by
        refine mul_le_mul h1le h2le (by positivity) ?_
        exact mul_nonneg (pow_nonneg (by linarith) _) (by positivity)
    _ = K ^ s₁.card * ∏ p ∈ S, (p : ℝ) ^ ((m.factorization p : ℝ) * t) := by
        have hpp : (∏ p ∈ s₁, (p : ℝ) ^ ((m.factorization p : ℝ) * t)) *
            (∏ p ∈ s₂, (p : ℝ) ^ ((m.factorization p : ℝ) * t)) =
            ∏ p ∈ S, (p : ℝ) ^ ((m.factorization p : ℝ) * t) := by
          rw [hs₁, hs₂]
          exact Finset.prod_filter_mul_prod_filter_not (s := S) (p := fun p => p < B)
            (f := fun p => (p : ℝ) ^ ((m.factorization p : ℝ) * t))
        rw [mul_assoc, hpp]
    _ = K ^ s₁.card * (m : ℝ) ^ t := by rw [hprod]
    _ ≤ K ^ B * (m : ℝ) ^ δ := by
        refine mul_le_mul hKpow hmt ?_ ?_
        · positivity
        · exact pow_nonneg (by linarith) _

/-- The paired prefix bound in the complex form used by the model, with the divisor bound
`τ(n) ≤ K n^δ` in place of `τ(n)²`. -/
private lemma ofw_prefix_bS_le {n A : ℕ} (hodd : Odd n) (hn1 : 1 ≤ n) (hA : 1 ≤ A)
    {δ Kd : ℝ} (hδ : 0 < δ) (hKd0 : 0 ≤ Kd)
    (hKd : ∀ m : ℕ, 1 ≤ m → ((m.divisors.card : ℕ) : ℝ) ≤ Kd * (m : ℝ) ^ δ) :
    ‖∑ q ∈ Finset.Icc 1 A, ((LeanLab.Routes.R5060.bS n q : ℝ) : ℂ)‖ ≤
      24 * Kd ^ 2 * (n : ℝ) ^ (2 * δ) / Real.sqrt A := by
  classical
  have hcast : ∑ q ∈ Finset.Icc 1 A, ((LeanLab.Routes.R5060.bS n q : ℝ) : ℂ)
      = ((∑ q ∈ Finset.Icc 1 A, LeanLab.Routes.R5060.bS n q : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
  have hsum_eq : (∑ q ∈ Finset.Icc 1 A, LeanLab.Routes.R5060.bS n q)
      = ∑ q ∈ Finset.Icc 1 A,
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          LeanLab.HeathBrown1985.ramanujan q n := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [LeanLab.Routes.R5060.bS_apply (Finset.mem_Icc.mp hq).1 n]
    ring
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, hsum_eq]
  have htau : ((n.divisors.card : ℕ) : ℝ) ≤ Kd * (n : ℝ) ^ δ := hKd n hn1
  have htau0 : (0 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ (n : ℝ) ^ δ := by positivity
  have hsq : ((n.divisors.card : ℕ) : ℝ) ^ 2 ≤ Kd ^ 2 * (n : ℝ) ^ (2 * δ) := by
    have h2 := pow_le_pow_left₀ htau0 htau 2
    have hrw : (Kd * (n : ℝ) ^ δ) ^ 2 = Kd ^ 2 * (n : ℝ) ^ (2 * δ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ δ) 2,
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 2
      ring
    rwa [hrw] at h2
  have hmain := ofw_prefix_weights_le (n := n) (A := A) hodd hn1 hA
  have hfac : 12 * ((n.divisors.card : ℕ) : ℝ) ^ 2 / Real.sqrt ((A : ℝ) / 2)
      ≤ 12 * (Kd ^ 2 * (n : ℝ) ^ (2 * δ)) / Real.sqrt ((A : ℝ) / 2) := by
    have hpos : (0 : ℝ) < Real.sqrt ((A : ℝ) / 2) := by
      apply Real.sqrt_pos.mpr
      have : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
      positivity
    gcongr
  refine hmain.trans (hfac.trans ?_)
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hsqrA : 0 < Real.sqrt (A : ℝ) := Real.sqrt_pos.mpr hA0
  have hhalf : Real.sqrt (A : ℝ) / 2 ≤ Real.sqrt ((A : ℝ) / 2) := by
    have he : Real.sqrt ((A : ℝ) / 4) = Real.sqrt (A : ℝ) / 2 := by
      rw [Real.sqrt_div hA0.le]
      norm_num
    rw [← he]
    exact Real.sqrt_le_sqrt (by linarith)
  calc 12 * (Kd ^ 2 * (n : ℝ) ^ (2 * δ)) / Real.sqrt ((A : ℝ) / 2)
      ≤ 12 * (Kd ^ 2 * (n : ℝ) ^ (2 * δ)) / (Real.sqrt (A : ℝ) / 2) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) hhalf
    _ = 24 * Kd ^ 2 * (n : ℝ) ^ (2 * δ) / Real.sqrt (A : ℝ) := by
        field_simp
        ring

/-- `‖prof X β‖ = 1/((1/X)² + (2πβ)²)`. -/
private lemma ofw_norm_prof_eq {X : ℝ} (hX : 0 < X) (β : ℝ) :
    ‖prof X β‖ = 1 / ((1 / X) ^ 2 + (2 * π * β) ^ 2) := by
  unfold prof
  rw [norm_div, norm_one, norm_pow]
  have hsq : ‖(((1 / X : ℝ) : ℂ) - ((2 * π * β : ℝ) : ℂ) * Complex.I)‖ ^ 2
      = (1 / X) ^ 2 + (2 * π * β) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  rw [hsq]

/-- `‖prof X ·‖` is even. -/
private lemma ofw_norm_prof_neg {X : ℝ} (hX : 0 < X) (β : ℝ) :
    ‖prof X (-β)‖ = ‖prof X β‖ := by
  rw [ofw_norm_prof_eq hX, ofw_norm_prof_eq hX]
  ring_nf

/-- The profile is bounded by the inverse square of `2πβ`. -/
private lemma ofw_norm_prof_le_inv_sq {X : ℝ} (hX : 0 < X) {β : ℝ} (hβ : β ≠ 0) :
    ‖prof X β‖ ≤ (4 * π ^ 2)⁻¹ * (β ^ 2)⁻¹ := by
  rw [ofw_norm_prof_eq hX]
  have h1 : (0 : ℝ) < (1 / X) ^ 2 + (2 * π * β) ^ 2 := by positivity
  have h4 : (4 * π ^ 2)⁻¹ * (β ^ 2)⁻¹ * ((2 * π * β) ^ 2) = 1 := by
    field_simp
    ring
  have hpos : (0 : ℝ) ≤ (4 * π ^ 2)⁻¹ * (β ^ 2)⁻¹ := by positivity
  have h2 : (1 : ℝ) ≤ (4 * π ^ 2)⁻¹ * (β ^ 2)⁻¹ *
      ((1 / X) ^ 2 + (2 * π * β) ^ 2) := by
    have hexp : (4 * π ^ 2)⁻¹ * (β ^ 2)⁻¹ * ((1 / X) ^ 2 + (2 * π * β) ^ 2)
        = (4 * π ^ 2)⁻¹ * (β ^ 2)⁻¹ * ((2 * π * β) ^ 2)
          + (4 * π ^ 2)⁻¹ * (β ^ 2)⁻¹ * (1 / X) ^ 2 := by ring
    rw [hexp, h4]
    have : (0 : ℝ) ≤ (4 * π ^ 2)⁻¹ * (β ^ 2)⁻¹ * (1 / X) ^ 2 := by positivity
    linarith
  rw [div_le_iff₀ h1]
  exact h2

/-- The paired prefix bound with the divisor factor left as `τ(n)²`: for odd `n` the prefix sum of
the model weights is at most `12 τ(n)²/√(A/2)`. -/
private lemma ofw_prefix_le_sq {n A : ℕ} (hodd : Odd n) (hn1 : 1 ≤ n) (hA : 1 ≤ A) :
    |∑ q ∈ Finset.Icc 1 A, LeanLab.Routes.R5060.bS n q|
      ≤ 12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt ((A : ℝ) / 2) := by
  have hsum_eq : (∑ q ∈ Finset.Icc 1 A, LeanLab.Routes.R5060.bS n q)
      = ∑ q ∈ Finset.Icc 1 A,
        ((ArithmeticFunction.moebius q : ℝ) ^ 2 / (Nat.totient q : ℝ) ^ 2) *
          LeanLab.HeathBrown1985.ramanujan q n := by
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [LeanLab.Routes.R5060.bS_apply (Finset.mem_Icc.mp hq).1 n]
    ring
  rw [hsum_eq]
  exact ofw_prefix_weights_le hodd hn1 hA

/-- Odd analogue of `model_coefficient_error`: at an odd frequency the truncation error of the arc
model is at most `Σ_q |bS n q| qX/(2π²P)` plus `n e^{-n/X} · 12 τ(n)²/√(P/2)`, where the second
term is the paired prefix bound at the cutoff `P` rather than the tail of the singular series. -/
private lemma ofw_coefficient_error_odd (n P : ℕ) (X : ℝ) (hn : 1 ≤ n) (hodd : Odd n)
    (hP : 1 ≤ P) (hX : 0 < X) (h2P : 2 * (P : ℝ) ≤ X) :
    ‖fourierCoeff (Vfun X P P) (n : ℤ)‖ ≤
      (∑ q ∈ Finset.Icc 1 P, |LeanLab.Routes.R5060.bS n q| *
        ((q : ℝ) * X / (2 * Real.pi ^ 2 * P))) +
      ((n : ℝ) * Real.exp (-(n : ℝ) / X)) *
        (12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt ((P : ℝ) / 2)) := by
  have hPr : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let w : ℕ → ℂ := fun q => ((LeanLab.Routes.R5060.bS n q : ℝ) : ℂ)
  let A : ℝ := (n : ℝ) * Real.exp (-(n : ℝ) / X)
  have hA : 0 ≤ A := by positivity
  have hnorm_w : ∀ q : ℕ, ‖w q‖ = |LeanLab.Routes.R5060.bS n q| := fun q => by
    simp only [w, Complex.norm_real, Real.norm_eq_abs]
  have hS : (∑ q ∈ Finset.Icc 1 P, w q)
      = ((∑ q ∈ Finset.Icc 1 P, LeanLab.Routes.R5060.bS n q : ℝ) : ℂ) := by
    simp only [w, Complex.ofReal_sum]
  have hSabs : ‖(∑ q ∈ Finset.Icc 1 P, w q)‖
      = |∑ q ∈ Finset.Icc 1 P, LeanLab.Routes.R5060.bS n q| := by
    rw [hS, Complex.norm_real, Real.norm_eq_abs]
  have htail : ‖(A : ℂ) * (∑ q ∈ Finset.Icc 1 P, w q)‖ ≤
      A * (12 * (n.divisors.card : ℝ) ^ 2 / Real.sqrt ((P : ℝ) / 2)) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA, hSabs]
    exact mul_le_mul_of_nonneg_left (ofw_prefix_le_sq hodd hn hP) hA
  rw [LeanLab.ExceptionalSet.PintzAlthofer2026Model.fourierCoeff_Vfun hX hPr.le h2P]
  have hb := LeanLab.ExceptionalSet.PintzAlthofer2026Beta.vTrunc_approx hX hPr hnr P w
  have hnorm : (∑ q ∈ Finset.Icc 1 P, ‖w q‖ * ((q : ℝ) * X / (2 * Real.pi ^ 2 * P)))
      = ∑ q ∈ Finset.Icc 1 P, |LeanLab.Routes.R5060.bS n q| *
          ((q : ℝ) * X / (2 * Real.pi ^ 2 * P)) :=
    Finset.sum_congr rfl fun q _ => by rw [hnorm_w q]
  rw [hnorm] at hb
  have htri : ‖LeanLab.ExceptionalSet.PintzAlthofer2026Beta.vTrunc X P P w n‖
      ≤ ‖LeanLab.ExceptionalSet.PintzAlthofer2026Beta.vTrunc X P P w n
            - (A : ℂ) * ∑ q ∈ Finset.Icc 1 P, w q‖
        + ‖(A : ℂ) * ∑ q ∈ Finset.Icc 1 P, w q‖ := by
    have h := norm_add_le
      (LeanLab.ExceptionalSet.PintzAlthofer2026Beta.vTrunc X P P w n
        - (A : ℂ) * ∑ q ∈ Finset.Icc 1 P, w q)
      ((A : ℂ) * ∑ q ∈ Finset.Icc 1 P, w q)
    simpa using h
  linarith [htri, hb, htail]

/-- The odd-frequency model coefficients are uniformly `O(X^(3/4+η))`: the divisor square and the
logarithm square are absorbed by `X^(η/2)` each, exactly as in the even case. -/
private lemma ofw_coefficient_growth_odd (η : ℝ) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ X n : ℕ, 4 ≤ X → 1 ≤ n → Odd n → n ≤ X →
      ‖fourierCoeff (Vfun (X : ℝ) (Nat.sqrt X) (Nat.sqrt X)) (n : ℤ)‖ ≤
        K * (X : ℝ) ^ (3/4 + η) := by
  obtain ⟨C, hC, h415⟩ := LeanLab.ExceptionalSet.PintzAlthofer2026Sum415.sum415
  obtain ⟨D, hD, hd⟩ :=
    LeanLab.ExceptionalSet.BG2026.Decomp522a.divisor_square_power (η/2) (by positivity)
  let L : ℝ := 1 + 1 / Real.log 2
  let G : ℝ := (1 + 2 / (η/2))^2
  let H : ℝ := 2*C*Real.exp 1*L + 24*Real.sqrt 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H*D*G, by positivity, ?_⟩
  intro X n hX hn hodd hnX
  let P := Nat.sqrt X
  obtain ⟨hp, hpX, h2p, hfour⟩ := LeanLab.ExceptionalSet.BG2026.Decomp522a.sqrt_cutoff_bounds X hX
  have hp1 : 1 ≤ P := by dsimp [P]; omega
  have hp0 : (0:ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hX0 : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX1 : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hlogX : 0 ≤ Real.log (X:ℝ) := Real.log_nonneg hX1
  have hlogP : 0 ≤ Real.log (P:ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlPX : Real.log (P:ℝ) ≤ Real.log (X:ℝ) :=
    Real.log_le_log hp0 (by exact_mod_cast hpX)
  let T : ℝ := (n.divisors.card:ℝ)^2
  let M : ℝ := (1+Real.log (X:ℝ))^2
  let R : ℝ := (X:ℝ)^(3/4:ℝ)
  have hT0 : 0 ≤ T := by dsimp [T]; positivity
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hM : 1 ≤ M := by dsimp [M]; nlinarith [sq_nonneg (Real.log (X:ℝ))]
  have hlogs : (1+Real.log (P:ℝ)/Real.log 2)*(1+Real.log (P:ℝ)) ≤ L*M := by
    have hl : 1+Real.log (P:ℝ)/Real.log 2 ≤ L*(1+Real.log (X:ℝ)) := by
      have hm := mul_le_mul_of_nonneg_right hlPX (inv_nonneg.mpr hlog2.le)
      dsimp [L]
      simp only [div_eq_mul_inv, one_mul]
      nlinarith [inv_nonneg.mpr hlog2.le]
    calc _ ≤ (L*(1+Real.log (X:ℝ)))*(1+Real.log (X:ℝ)) :=
        mul_le_mul hl (by linarith) (by linarith) (by positivity)
      _ = _ := by dsimp [M]; ring
  have hsum : (∑ q ∈ Icc 1 P, (q:ℝ)*|LeanLab.Routes.R5060.bS n q|) ≤ C*Real.exp 1*L*T*M := by
    calc _ ≤ ∑ q ∈ Icc 1 P,
          (q:ℝ)*|LeanLab.HeathBrown1985.ramanujan q n| /(Nat.totient q:ℝ)^2 := by
            apply Finset.sum_le_sum
            intro q hq
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (LeanLab.ExceptionalSet.PintzAlthofer2026Coef.abs_bS_le n q (Finset.mem_Icc.mp hq).1)
              (Nat.cast_nonneg _)
      _ ≤ C*(Real.exp 1*(1+Real.log P/Real.log 2))*T*(1+Real.log P) := h415 n P hn
      _ = (C*Real.exp 1*T)*((1+Real.log P/Real.log 2)*(1+Real.log P)) := by ring
      _ ≤ (C*Real.exp 1*T)*(L*M) := mul_le_mul_of_nonneg_left hlogs (by positivity)
      _ = _ := by ring
  obtain ⟨hquot, hsquot⟩ :=
    LeanLab.ExceptionalSet.BG2026.Decomp522a.sqrt_cutoff_quotients X hX
  have hden : (X:ℝ)/(2*Real.pi^2*P) ≤ 2*R := by
    have hpi : (1:ℝ) ≤ 2*Real.pi^2 := by nlinarith [Real.pi_gt_three]
    have hpden : (P:ℝ) ≤ 2*Real.pi^2*P := by
      simpa using mul_le_mul_of_nonneg_right hpi hp0.le
    exact (div_le_div_of_nonneg_left hX0.le hp0 hpden).trans hquot
  have hbeta : (∑ q ∈ Icc 1 P, |LeanLab.Routes.R5060.bS n q| *
        ((q:ℝ)*X/(2*Real.pi^2*P))) ≤ (2*R)*(C*Real.exp 1*L*T*M) := by
    calc _ = ((X:ℝ)/(2*Real.pi^2*P)) * ∑ q ∈ Icc 1 P, (q:ℝ)*|LeanLab.Routes.R5060.bS n q| := by
          rw [mul_sum]
          apply Finset.sum_congr rfl
          intro q hq
          ring
      _ ≤ _ := mul_le_mul hden hsum (by positivity) (by positivity)
  have hA : (n:ℝ)*Real.exp (-(n:ℝ)/X) ≤ X := by
    have he : Real.exp (-(n:ℝ)/X) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) hX0.le)
    have hm := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) n)
    have hnXr : (n:ℝ) ≤ X := by exact_mod_cast hnX
    nlinarith
  -- the extra `√2` from `√(P/2)`
  have hsP : Real.sqrt ((P:ℝ)/2) = Real.sqrt (P:ℝ) / Real.sqrt 2 := by
    rw [Real.sqrt_div hp0.le]
  have hsPpos : 0 < Real.sqrt ((P:ℝ)/2) := Real.sqrt_pos.mpr (by positivity)
  have hquot2 : (X:ℝ)/Real.sqrt ((P:ℝ)/2) ≤ 2*Real.sqrt 2*R := by
    have h2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hPpos : (0:ℝ) < Real.sqrt (P:ℝ) := Real.sqrt_pos.mpr hp0
    have heq : (X:ℝ)/Real.sqrt ((P:ℝ)/2) = (X:ℝ)/Real.sqrt (P:ℝ)*Real.sqrt 2 := by
      rw [hsP]
      field_simp
    rw [heq]
    calc (X:ℝ)/Real.sqrt (P:ℝ)*Real.sqrt 2 ≤ (2*R)*Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right hsquot (le_of_lt h2)
      _ = 2*Real.sqrt 2*R := by ring
  have htail : ((n:ℝ)*Real.exp (-(n:ℝ)/X)) * (12*T/Real.sqrt ((P:ℝ)/2))
      ≤ 24*Real.sqrt 2*T*M*R := by
    calc _ ≤ (X:ℝ) * (12*T/Real.sqrt ((P:ℝ)/2)) :=
          mul_le_mul_of_nonneg_right hA (by positivity)
      _ = 12*T*((X:ℝ)/Real.sqrt ((P:ℝ)/2)) := by ring
      _ ≤ 12*T*(2*Real.sqrt 2*R) := mul_le_mul_of_nonneg_left hquot2 (by positivity)
      _ ≤ 24*Real.sqrt 2*T*M*R := by
          have hm := mul_le_mul_of_nonneg_left hM
            (show 0 ≤ 12*T*(2*Real.sqrt 2*R) by positivity)
          nlinarith
  have hb := ofw_coefficient_error_odd n P X hn hodd hp1 hX0 (by exact_mod_cast h2p)
  have hbase : ‖fourierCoeff (Vfun X P P) (n:ℤ)‖ ≤ H*T*M*R := by
    have hh := add_le_add hbeta htail
    exact hb.trans (hh.trans_eq (by dsimp [H]; ring))
  have hdX : T ≤ D*(X:ℝ)^(η/2) := hd n X hn hnX
  have hlX : M ≤ G*(X:ℝ)^(η/2) :=
    LeanLab.ExceptionalSet.BG2026.Decomp522a.log_square_power (η/2) (by positivity) hX1
  calc ‖fourierCoeff (Vfun X P P) (n:ℤ)‖ ≤ H*T*M*R := hbase
    _ ≤ H*(D*(X:ℝ)^(η/2))*(G*(X:ℝ)^(η/2))*R := by gcongr
    _ = _ := by
      have he : (X:ℝ)^(η/2)*(X:ℝ)^(η/2)*(X:ℝ)^(3/4:ℝ) = (X:ℝ)^(3/4+η) := by
        rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]
        congr 1
        ring
      dsimp [R]
      calc _ = (H*D*G)*((X:ℝ)^(η/2)*(X:ℝ)^(η/2)*(X:ℝ)^(3/4:ℝ)) := by ring
        _ = _ := by rw [he]

/-- LEAF: the arc model at odd frequencies.  For odd `n ≤ X` the model coefficient is
`v_X(n) = Σ_{q ≤ √X} μ(q)² c_q(n)/φ(q)² ∫_{|β| ≤ √X/(qX)} e(-nβ)(X⁻¹ − 2πiβ)⁻² dβ`; for odd `q` the
terms `q` and `2q` have `c_{2q}(n) = -c_q(n)` and `φ(2q) = φ(q)`, so they cancel up to the
difference of the cut integrals at widths `1/(q√X)` and `1/(2q√X)`, of size `O(q√X)`, and the
unpaired odd `q ∈ (√X/2, √X]` contribute `n e^{-n/X} Σ μ(q)² c_q(n)/φ(q)²`.  The energy over the
odd `0 ≤ n ≤ X` is `≪ X^{5/2 + ε}`.  This is the Ramanujan sum bookkeeping at odd `n` the parent
leaf names.  MEDIUM: Ramanujan sum mean squares over `n ≤ X` and the cut arc integrals. -/
theorem leaf_ofw_short_model (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 + ε) := by
  classical
  obtain ⟨K, hK, hk⟩ := ofw_coefficient_growth_odd (ε / 2) (by positivity)
  refine ⟨2 * K ^ 2 + 1, by positivity, 4, ?_⟩
  intro X hX
  set ev : Finset ℤ := ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) with hev
  have hsupp : ∀ n : ℤ, n ∉ Finset.Icc (0 : ℤ) (X : ℤ) →
      (if 0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ ev then
        ‖fourierCoeff (Vfun (X : ℝ) (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0) = 0 := by
    intro n hn
    rw [if_neg]
    intro h
    exact hn (Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩)
  rw [tsum_eq_sum (s := Finset.Icc (0 : ℤ) (X : ℤ)) hsupp]
  have hterm : ∀ n ∈ Finset.Icc (0 : ℤ) (X : ℤ),
      (if 0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ ev then
        ‖fourierCoeff (Vfun (X : ℝ) (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
        ≤ K ^ 2 * (X : ℝ) ^ (3 / 2 + ε) := by
    intro n hn
    by_cases hP : 0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ ev
    · rw [if_pos hP]
      obtain ⟨hn0, hnX, hnE⟩ := hP
      have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
      have hnXt : n.toNat ≤ X := by
        have h2 : ((n.toNat : ℕ) : ℤ) ≤ (X : ℤ) := by rw [hcast]; exact hnX
        exact_mod_cast h2
      have hne : ¬ Even n.toNat := by
        intro he
        apply hnE
        refine Finset.mem_image.mpr ⟨n.toNat, ?_, hcast⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hnXt), he⟩
      have hodd : Odd n.toNat := Nat.not_even_iff_odd.mp hne
      have hn1 : 1 ≤ n.toNat := by
        rcases Nat.eq_zero_or_pos n.toNat with h | h
        · rw [h] at hodd
          exact absurd (show Even 0 from ⟨0, rfl⟩) (Nat.not_even_iff_odd.mpr hodd)
        · exact h
      have hk' := hk X n.toNat hX hn1 hodd hnXt
      have hidx : ‖fourierCoeff (Vfun (X : ℝ) (Nat.sqrt X) (Nat.sqrt X)) n‖
          = ‖fourierCoeff (Vfun (X : ℝ) (Nat.sqrt X) (Nat.sqrt X)) ((n.toNat : ℕ) : ℤ)‖ := by
        rw [hcast]
      rw [hidx]
      have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
      calc ‖fourierCoeff (Vfun (X : ℝ) (Nat.sqrt X) (Nat.sqrt X)) ((n.toNat : ℕ) : ℤ)‖ ^ 2
          ≤ (K * (X : ℝ) ^ (3 / 4 + ε / 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hk' 2
        _ = K ^ 2 * (X : ℝ) ^ (3 / 2 + ε) := by
            rw [mul_pow, ← Real.rpow_mul_natCast hX0.le]
            congr 2
            push_cast
            ring
    · rw [if_neg hP]
      have : (0 : ℝ) ≤ K ^ 2 * (X : ℝ) ^ (3 / 2 + ε) := by positivity
      exact this
  have hcard : ((Finset.Icc (0 : ℤ) (X : ℤ)).card : ℝ) = (X : ℝ) + 1 := by
    rw [Int.card_Icc]
    have hcast : (((X : ℤ) + 1 - 0).toNat : ℝ) = (X : ℝ) + 1 := by
      have h1 : ((X : ℤ) + 1 - 0) = ((X + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [h1, Int.toNat_natCast]
      push_cast
      ring
    exact hcast
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (by omega : 1 ≤ X)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  calc ∑ n ∈ Finset.Icc (0 : ℤ) (X : ℤ),
        (if 0 ≤ n ∧ n ≤ (X : ℤ) ∧ n ∉ ev then
          ‖fourierCoeff (Vfun (X : ℝ) (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
      ≤ ∑ _n ∈ Finset.Icc (0 : ℤ) (X : ℤ), K ^ 2 * (X : ℝ) ^ (3 / 2 + ε) :=
        Finset.sum_le_sum hterm
    _ = ((Finset.Icc (0 : ℤ) (X : ℤ)).card : ℝ) * (K ^ 2 * (X : ℝ) ^ (3 / 2 + ε)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((X : ℝ) + 1) * (K ^ 2 * (X : ℝ) ^ (3 / 2 + ε)) := by rw [hcard]
    _ ≤ (2 * K ^ 2 + 1) * (X : ℝ) ^ (5 / 2 + ε) := by
        have hXp1 : (X : ℝ) + 1 ≤ 2 * X := by linarith
        have hKK : (0 : ℝ) ≤ K ^ 2 := by positivity
        have hmid : ((X : ℝ) + 1) * (K ^ 2 * (X : ℝ) ^ (3 / 2 + ε))
            ≤ (2 * X) * (K ^ 2 * (X : ℝ) ^ (3 / 2 + ε)) := by
          refine mul_le_mul_of_nonneg_right hXp1 (by positivity)
        have hpow : X * (X : ℝ) ^ (3 / 2 + ε) = (X : ℝ) ^ (5 / 2 + ε) := by
          calc X * (X : ℝ) ^ (3 / 2 + ε) = (X : ℝ) ^ (1 : ℝ) * (X : ℝ) ^ (3 / 2 + ε) := by
                rw [Real.rpow_one]
            _ = (X : ℝ) ^ ((1 : ℝ) + (3 / 2 + ε)) := (Real.rpow_add hX0 _ _).symm
            _ = (X : ℝ) ^ (5 / 2 + ε) := by
                congr 1
                ring
        calc ((X : ℝ) + 1) * (K ^ 2 * (X : ℝ) ^ (3 / 2 + ε))
            ≤ (2 * X) * (K ^ 2 * (X : ℝ) ^ (3 / 2 + ε)) := hmid
          _ = 2 * K ^ 2 * (X * (X : ℝ) ^ (3 / 2 + ε)) := by ring
          _ = 2 * K ^ 2 * (X : ℝ) ^ (5 / 2 + ε) := by rw [hpow]
          _ ≤ (2 * K ^ 2 + 1) * (X : ℝ) ^ (5 / 2 + ε) := by
              have hpos : (0 : ℝ) ≤ (X : ℝ) ^ (5 / 2 + ε) :=
                Real.rpow_nonneg (Nat.cast_nonneg X) _
              nlinarith

/-- `‖a - b‖² ≤ 2‖a - c‖² + 2‖c - b‖²`, summed over the indices with `P n`. -/
private lemma tsum_sq_split (P : ℤ → Prop) [DecidablePred P] (a b c : ℤ → ℂ)
    (h1 : Summable (fun n => if P n then ‖a n - c n‖ ^ 2 else 0))
    (h2 : Summable (fun n => if P n then ‖c n - b n‖ ^ 2 else 0)) :
    (∑' n, if P n then ‖a n - b n‖ ^ 2 else 0) ≤
      2 * (∑' n, if P n then ‖a n - c n‖ ^ 2 else 0) +
        2 * (∑' n, if P n then ‖c n - b n‖ ^ 2 else 0) := by
  have hpt : ∀ n, (if P n then ‖a n - b n‖ ^ 2 else 0) ≤
      2 * (if P n then ‖a n - c n‖ ^ 2 else 0) + 2 * (if P n then ‖c n - b n‖ ^ 2 else 0) := by
    intro n
    split_ifs
    · have htri : ‖a n - b n‖ ≤ ‖a n - c n‖ + ‖c n - b n‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h0 : 0 ≤ ‖a n - b n‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖a n - c n‖ - ‖c n - b n‖), norm_nonneg (a n - c n),
        norm_nonneg (c n - b n)]
    · simp
  have hs : Summable (fun n => 2 * (if P n then ‖a n - c n‖ ^ 2 else 0) +
      2 * (if P n then ‖c n - b n‖ ^ 2 else 0)) := (h1.mul_left 2).add (h2.mul_left 2)
  have hl : Summable (fun n => if P n then ‖a n - b n‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hpt hs
  calc _ ≤ ∑' n, (2 * (if P n then ‖a n - c n‖ ^ 2 else 0) +
        2 * (if P n then ‖c n - b n‖ ^ 2 else 0)) := hl.tsum_le_tsum hpt hs
    _ = _ := by rw [(h1.mul_left 2).tsum_add (h2.mul_left 2), tsum_mul_left, tsum_mul_left]

/-- A family supported on a finite set of integers is summable. -/
private lemma summable_of_support_Icc (f : ℤ → ℝ) (lo hi : ℤ)
    (hf : ∀ n, ¬ (lo ≤ n ∧ n ≤ hi) → f n = 0) : Summable f :=
  summable_of_ne_finset_zero (s := Finset.Icc lo hi) (fun n hn => hf n (by
    simpa [Finset.mem_Icc] using hn))

/-- Assembly: the statement of `leaf_ofw_short` from the two short leaves. -/
theorem leaf_ofw_short_of_leaves (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε)
    (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖((LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ) -
          fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  classical
  obtain ⟨C1, hC1, X1, h1⟩ := leaf_ofw_short_primes
  obtain ⟨C2, hC2, X2, h2⟩ := leaf_ofw_short_model ε hε
  refine ⟨2 * C1 + 2 * C2, by positivity, X1 + X2 + 1, ?_⟩
  intro X hX
  have hXpos : 0 < X := by omega
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hXpos
  let P : ℤ → Prop := fun n => 0 ≤ n ∧ n ≤ (X : ℤ) ∧
    n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ))
  let a : ℤ → ℂ := fun n => ((LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
      Real.exp (-(n.toNat : ℝ) / X) : ℝ) : ℂ)
  let b : ℤ → ℂ := fun n => fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n
  let c : ℤ → ℂ := fun _ => 0
  have hsupp : ∀ (g : ℤ → ℝ) (n : ℤ), ¬ ((0 : ℤ) ≤ n ∧ n ≤ (X : ℤ)) →
      (if P n then g n else 0) = 0 := by
    intro g n hn
    exact if_neg (fun h => hn ⟨h.1, h.2.1⟩)
  have hs1 : Summable (fun n => if P n then ‖a n - c n‖ ^ 2 else 0) :=
    summable_of_support_Icc _ _ _ (hsupp _)
  have hs2 : Summable (fun n => if P n then ‖c n - b n‖ ^ 2 else 0) :=
    summable_of_support_Icc _ _ _ (hsupp _)
  have hmain := tsum_sq_split P a b c hs1 hs2
  have hac : (∑' n, if P n then ‖a n - c n‖ ^ 2 else 0) =
      ∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        (LeanLab.ExceptionalSet.PintzAlthofer2026.RΛ n.toNat *
            Real.exp (-(n.toNat : ℝ) / X)) ^ 2
        else 0 := by
    refine tsum_congr fun n => ?_
    by_cases hn : P n
    · rw [if_pos hn, if_pos hn]
      simp only [a, c, sub_zero]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · rw [if_neg hn, if_neg hn]
  have hcb : (∑' n, if P n then ‖c n - b n‖ ^ 2 else 0) =
      ∑' n : ℤ, if 0 ≤ n ∧ n ≤ (X : ℤ) ∧
          n ∉ ((range (X + 1)).filter Even).image (fun k : ℕ => (k : ℤ)) then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
        else 0 := by
    refine tsum_congr fun n => ?_
    by_cases hn : P n
    · rw [if_pos hn, if_pos hn]
      simp only [b, c, zero_sub, norm_neg]
    · rw [if_neg hn, if_neg hn]
  have e1 := h1 X (by omega)
  have e2 := h2 X (by omega)
  rw [← hac] at e1
  rw [← hcb] at e2
  have hpow1 : (X : ℝ) ^ (2 : ℝ) ≤ (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hpow2 : (X : ℝ) ^ (5 / 2 + ε) ≤ (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  calc _ ≤ 2 * (∑' n, if P n then ‖a n - c n‖ ^ 2 else 0) +
        2 * (∑' n, if P n then ‖c n - b n‖ ^ 2 else 0) := hmain
    _ ≤ 2 * (C1 * (X : ℝ) ^ (2 : ℝ)) + 2 * (C2 * (X : ℝ) ^ (5 / 2 + ε)) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 (by norm_num))
          (mul_le_mul_of_nonneg_left e2 (by norm_num))
    _ ≤ (2 * C1 + 2 * C2) * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
        nlinarith [mul_le_mul_of_nonneg_left hpow1 hC1, mul_le_mul_of_nonneg_left hpow2 hC2]

end

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwShort
