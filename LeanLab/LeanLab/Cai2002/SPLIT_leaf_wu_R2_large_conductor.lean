/-
Split of the leaf `leaf_wu_R2_large_conductor` of Cai2002/Split118WuR2.lean.

The large-conductor range is cut into dyadic conductor blocks (Q', 2 Q'] and the block
estimate is separated into the two size regimes of the coefficient length L, together
with the elementary lower bound on Euler's totient that converts 1 / phi(f) into a
factor 1 / Q' on each block. The summation over the dyadic blocks is proved explicitly.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma splitL_pps_wuEm_congr {g g' : ℕ → ℝ} {L : ℕ} (hgg : ∀ l ∈ Icc 1 L, g l = g' l)
    (m : ℕ) {f : ℕ} (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    wuEm g L m χ z h = wuEm g' L m χ z h := by
  unfold wuEm
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [hgg l (Finset.mem_filter.mp hl).1]

private lemma splitL_pps_norm_cut {S : Finset ℕ} {u p q : ℕ → ℂ}
    (h : ∀ l ∈ S, u l = p l + q l) :
    ‖∑ l ∈ S, u l‖ ≤ ‖∑ l ∈ S, p l‖ + ‖∑ l ∈ S, q l‖ := by
  have hsum : ∑ l ∈ S, u l = ∑ l ∈ S, p l + ∑ l ∈ S, q l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l hl => h l hl)
  rw [hsum]
  exact norm_add_le _ _

open Classical in
private lemma splitL_pps_norm_blocks (LL J : ℕ) (m : ℕ)
    (hJ : ∀ l : ℕ, l ≤ LL → Nat.log 2 l < J) (c : ℕ → ℂ) :
    ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime m), c l‖ ≤
      ∑ j ∈ range J, ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime m ∧ Nat.log 2 l = j), c l‖ := by
  have hmaps : ∀ l ∈ (Icc 1 LL).filter (fun l => l.Coprime m), Nat.log 2 l ∈ range J := by
    intro l hl
    rw [Finset.mem_filter, Finset.mem_Icc] at hl
    rw [Finset.mem_range]
    exact hJ l hl.1.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.filter_filter]

open Classical in
private lemma splitL_pps_inner_cut {f : ℕ} (χ : DirichletCharacter ℂ f) (z hh : ℝ) (l : ℕ) :
    ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) =
      ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
          (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
        ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
            (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
  classical
  have hsplit : ∀ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
      ((if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0) +
        (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) =
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
    intro n hn
    by_cases hp : n.Prime
    · rw [if_pos hp, if_neg (not_not.mpr hp), add_zero]
    · rw [if_neg hp, if_pos hp, zero_add]
  calc ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
      = ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
          ((if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0) + (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) :=
        Finset.sum_congr rfl (fun n hn => (hsplit n hn).symm)
    _ = (∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
          (if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) +
        (∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
          (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) := Finset.sum_add_distrib
    _ = ∑ n ∈ ((range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh)).filter
            (fun n => n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
        ∑ n ∈ ((range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh)).filter
            (fun n => ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
    _ = ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
            (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
        ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
            (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
        rw [Finset.filter_filter, Finset.filter_filter]


open Classical in
private theorem splitL_pps_prime_cut
    (θ ε : ℝ) (x : ℝ) (g : ℕ → ℝ)
    (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
    (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ) (Q' : ℝ) (j : ℕ) :
    ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                  n.Prime),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
              (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
            (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                  ¬ n.Prime),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun f _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun χ _ => ?_)
  apply splitL_pps_norm_cut
  intro l hl
  have hcut := splitL_pps_inner_cut χ (Z f χ) (H f χ) l
  simp only [and_assoc] at hcut
  rw [hcut, mul_add]

private theorem splitL_pps_removal_l_count :
    ∀ x : ℝ, 2 ≤ x → ∀ L : ℕ, (L : ℝ) ≤ x → ∀ z h : ℝ, x / 2 < z → 0 ≤ h → ∀ n : ℕ,
      (((Icc 1 L).filter (fun l =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℝ) ≤ 2 * h * L / x + 1 := by
  intro x hx L hLx z h hz hh n
  classical
  set A : Finset ℕ := (Icc 1 L).filter (fun l =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hA
  change (A.card : ℝ) ≤ 2 * h * L / x + 1
  have hxpos : 0 < x := by linarith
  by_cases hA0 : A = ∅
  · rw [hA0]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  · have hne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
    have hmem : ∀ l ∈ A, 1 ≤ l ∧ l ≤ L ∧
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h := by
      intro l hl
      rw [hA, Finset.mem_filter, Finset.mem_Icc] at hl
      exact ⟨hl.1.1, hl.1.2, hl.2.1, hl.2.2⟩
    obtain ⟨l0, hl0⟩ := hne
    have hne : A.Nonempty := ⟨l0, hl0⟩
    have hl0p := hmem l0 hl0
    have hzpos : 0 < z := by linarith
    have hLpos_nat : 0 < L := by omega
    have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hLpos_nat
    have hhpos : 0 < h := by linarith [hl0p.2.2.1, hl0p.2.2.2]
    have hnpos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with hn0 | hnpos
      · subst hn0
        simp at hl0p
        linarith
      · exact hnpos
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
    have hl0_le_L : (l0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hl0p.2.1
    have hl0n : ((l0 * n : ℕ) : ℝ) = (l0 : ℝ) * (n : ℝ) := by
      push_cast; ring
    have hx2Ln : x < 2 * (L : ℝ) * (n : ℝ) := by
      have hle : (l0 : ℝ) * (n : ℝ) ≤ (L : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hl0_le_L hnR.le
      rw [hl0n] at hl0p
      linarith [hl0p.2.2.1, hle]
    have hspacing : ∀ l₁ ∈ A, ∀ l₂ ∈ A, l₁ < l₂ →
        ((l₂ : ℝ) - (l₁ : ℝ)) * (n : ℝ) < h := by
      intro l₁ hl₁ l₂ hl₂ hlt
      have h1 := hmem l₁ hl₁
      have h2 := hmem l₂ hl₂
      have hcast : ((l₂ : ℝ) - (l₁ : ℝ)) * (n : ℝ) =
          ((l₂ * n : ℕ) : ℝ) - ((l₁ * n : ℕ) : ℝ) := by
        push_cast; ring
      rw [hcast]
      linarith [h1.2.2.1, h2.2.2.2]
    set a := A.min' hne
    set b := A.max' hne
    have ha_mem : a ∈ A := Finset.min'_mem A hne
    have hb_mem : b ∈ A := Finset.max'_mem A hne
    have hab : a ≤ b := Finset.min'_le_max' A hne
    have hsub : A ⊆ Finset.Icc a b := by
      intro l hl
      rw [Finset.mem_Icc]
      exact ⟨Finset.min'_le A l hl, Finset.le_max' A l hl⟩
    have hcard_le : (A.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := by
      have hcard_nat : A.card ≤ (Finset.Icc a b).card :=
        Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard_nat
      have hba1 : a ≤ b + 1 := by omega
      have hcast : ((b + 1 - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by
        rw [Nat.cast_sub hba1, Nat.cast_add, Nat.cast_one]
        ring
      rw [← hcast]
      exact_mod_cast hcard_nat
    have hspan : ((b : ℝ) - (a : ℝ)) * (n : ℝ) < h := by
      rcases lt_or_eq_of_le hab with hlt | heq
      · exact hspacing a ha_mem b hb_mem hlt
      · have hba0 : (b : ℝ) - (a : ℝ) = 0 := by rw [heq]; ring
        rw [hba0, zero_mul]
        exact hhpos
    have hba_lt : (b : ℝ) - (a : ℝ) < h / (n : ℝ) := by
      rw [lt_div_iff₀ hnR]
      exact hspan
    have hinv : 1 / (n : ℝ) ≤ 2 * (L : ℝ) / x := by
      rw [div_le_div_iff₀ hnR hxpos]
      nlinarith [hx2Ln]
    have hmul : h / (n : ℝ) ≤ 2 * h * (L : ℝ) / x := by
      calc h / (n : ℝ) = h * (1 / (n : ℝ)) := by ring
        _ ≤ h * (2 * (L : ℝ) / x) := mul_le_mul_of_nonneg_left hinv hh
        _ = 2 * h * (L : ℝ) / x := by ring
    calc (A.card : ℝ) ≤ (b : ℝ) - (a : ℝ) + 1 := hcard_le
      _ ≤ h / (n : ℝ) + 1 := by linarith
      _ ≤ 2 * h * (L : ℝ) / x + 1 := by linarith

/- Wu 1993 page 119, relation 3.5, the prime powers: for m at least 1 and every N, the sum
over n at most N with (n, m) > 1 of Lambda(n) is at most omega(m) log (N + 1). Lambda(n) > 0
with (n, m) > 1 means n = p^k with p | m, and every such n at most N divides
M = the product over p | m of p^(log_p N), so the sum is at most the sum of Lambda over the

divisors of M, log M, at most omega(m) log (N + 1). Class EASY. -/
private theorem splitL_pps_removal_prime_power_sum :
    ∀ m N : ℕ, 1 ≤ m →
      ∑ n ∈ (range (N + 1)).filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n ≤
        (m.primeFactors.card : ℝ) * Real.log (N + 1) := by
  intro m N hm
  classical
  set S : Finset ℕ := (range (N + 1)).filter (fun n => ¬ n.Coprime m) with hS
  set M : ℕ := ∏ p ∈ m.primeFactors, p ^ Nat.log p (N + 1) with hM
  have hmne : m ≠ 0 := by omega
  have hMne : M ≠ 0 := by
    rw [hM]
    exact Finset.prod_ne_zero_iff.mpr (fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hfilter : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S.filter (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_filter_of_ne (s := S)
      (f := fun n => ArithmeticFunction.vonMangoldt n) (p := fun n => IsPrimePow n) ?_
    intro n _ hnz
    exact ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnz
  have hsub : S.filter (fun n => IsPrimePow n) ⊆ M.divisors := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnS, hnP⟩ := hn
    rw [hS, Finset.mem_filter] at hnS
    obtain ⟨hnrange, hnnotcop⟩ := hnS
    rw [Finset.mem_range] at hnrange
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hnP
    have hnotcop' : ¬ Nat.Coprime p m := by
      intro hc
      apply hnnotcop
      rw [Nat.coprime_pow_left_iff hk]
      exact hc
    have hpm : p ∣ m := by
      by_contra hndvd
      exact hnotcop' ((hp.coprime_iff_not_dvd).mpr hndvd)
    have hp_mem : p ∈ m.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hp, hpm, hmne⟩
    have hklog : k ≤ Nat.log p (N + 1) :=
      Nat.le_log_of_pow_le hp.one_lt (by omega : p ^ k ≤ N + 1)
    have hdvd : p ^ k ∣ M := by
      refine (pow_dvd_pow p hklog).trans ?_
      rw [hM]
      exact Finset.dvd_prod_of_mem (fun q => q ^ Nat.log q (N + 1)) hp_mem
    rw [Nat.mem_divisors]
    exact ⟨hdvd, hMne⟩
  have hsum_le : ∑ n ∈ S.filter (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n ≤
      Real.log (M : ℝ) := by
    calc ∑ n ∈ S.filter (fun n => IsPrimePow n), ArithmeticFunction.vonMangoldt n
        ≤ ∑ n ∈ M.divisors, ArithmeticFunction.vonMangoldt n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = Real.log (M : ℝ) := ArithmeticFunction.vonMangoldt_sum
  have hlogM : Real.log (M : ℝ) =
      ∑ p ∈ m.primeFactors, (Nat.log p (N + 1) : ℝ) * Real.log (p : ℝ) := by
    have hcast : (M : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) ^ Nat.log p (N + 1)) := by
      rw [hM, Nat.cast_prod]
      refine Finset.prod_congr rfl (fun p hp => ?_)
      simp only [Nat.cast_pow]
    rw [hcast, Real.log_prod]
    · refine Finset.sum_congr rfl (fun p hp => ?_)
      exact Real.log_pow (p : ℝ) (Nat.log p (N + 1))
    · intro p hp
      exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
  have hlogM_bound : Real.log (M : ℝ) ≤
      (m.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 1) := by
    rw [hlogM]
    calc ∑ p ∈ m.primeFactors, (Nat.log p (N + 1) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ m.primeFactors, Real.log ((N : ℝ) + 1) := by
          refine Finset.sum_le_sum (fun p hp => ?_)
          have hpprime := Nat.prime_of_mem_primeFactors hp
          have hpow_le_nat : p ^ Nat.log p (N + 1) ≤ N + 1 :=
            Nat.pow_log_le_self p (by omega : N + 1 ≠ 0)
          have hpow_le : ((p : ℝ) ^ Nat.log p (N + 1)) ≤ ((N : ℝ) + 1) := by
            exact_mod_cast hpow_le_nat
          have hppos : 0 < (p : ℝ) := by exact_mod_cast hpprime.pos
          have hle := Real.log_le_log (pow_pos hppos _) hpow_le
          simpa only [Real.log_pow] using hle
      _ = (m.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfilter]
  exact hsum_le.trans hlogM_bound


/-- Wu 1993 page 119, the removal count behind relation 3.5, assembled from the two helpers
above by `wu_removal_count_of_parts` of Split118WuR2RemovalCount.lean. -/
private theorem splitL_pps_removal_count_aux :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ m L : ℕ, 1 ≤ m → (m : ℝ) ≤ x → (L : ℝ) ≤ x →
      ∀ z h : ℝ, x / 2 < z → z ≤ x → 0 ≤ h → h ≤ x →
        ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n ≤ C * Real.log x ^ 3 * (h * L / x + 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c3 : ℝ := 1 + Real.log 3 / Real.log 2 with hc3
  have hc3pos : 0 < c3 := by have := Real.log_pos (show (1 : ℝ) < 3 by norm_num); positivity
  refine ⟨2 * c3 / Real.log 2 ^ 2, by positivity, ?_⟩
  intro x hx m L hm hmx hLx z h hz1 hz2 hh0 hhx
  have hxpos : 0 < x := by linarith
  have hLx2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hLpos : 0 < Real.log x := lt_of_lt_of_le hlog2 hLx2
  set N : ℕ := ⌊z + h⌋₊ with hN
  set W : ℕ → Finset ℕ := fun l => (range (N + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hW
  set P : ℕ → ℕ → Prop := fun l n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h
    with hP
  set S := (range (N + 1)).filter (fun n => ¬ n.Coprime m) with hS
  -- swap the sums
  have hswap : ∑ l ∈ Icc 1 L, ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m),
        ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n *
        (((Icc 1 L).filter (fun l => P l n)).card : ℝ) := by
    have e1 : ∀ l, ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m),
        ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ S, if P l n then ArithmeticFunction.vonMangoldt n else 0 := by
      intro l
      rw [hW, hS, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      by_cases h1 : P l n <;> by_cases h2 : n.Coprime m <;> simp_all [hP]
    simp_rw [e1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hcnt : ∀ n, (((Icc 1 L).filter (fun l => P l n)).card : ℝ) ≤ 2 * h * L / x + 1 :=
    fun n => splitL_pps_removal_l_count x hx L hLx z h hz1 hh0 n
  have hsum := splitL_pps_removal_prime_power_sum m N hm
  -- omega(m) at most log x / log 2
  have homega : (m.primeFactors.card : ℝ) ≤ Real.log x / Real.log 2 := by
    have h2 : 2 ^ m.primeFactors.card ≤ m := by
      calc 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p := Finset.pow_card_le_prod _ _ _
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
        _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)
    have h2r : (2 : ℝ) ^ m.primeFactors.card ≤ x :=
      (by exact_mod_cast h2 : ((2 : ℝ) ^ m.primeFactors.card) ≤ m).trans hmx
    have := Real.log_le_log (by positivity) h2r
    rw [Real.log_pow] at this
    rw [le_div_iff₀ hlog2]; exact this
  -- log (N + 1) at most c3 log x
  have hN1 : Real.log ((N : ℝ) + 1) ≤ c3 * Real.log x := by
    have hNle : (N : ℝ) ≤ z + h := Nat.floor_le (by linarith)
    have h3x : (N : ℝ) + 1 ≤ 3 * x := by linarith
    have hNpos : (0 : ℝ) < N + 1 := by positivity
    calc Real.log ((N : ℝ) + 1) ≤ Real.log (3 * x) := Real.log_le_log hNpos h3x
      _ = Real.log 3 + Real.log x := Real.log_mul (by norm_num) hxpos.ne'
      _ ≤ c3 * Real.log x := by
          rw [hc3]
          have : Real.log 3 ≤ Real.log 3 / Real.log 2 * Real.log x := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
            exact mul_le_mul_of_nonneg_left hLx2 (Real.log_nonneg (by norm_num))
          nlinarith
  have hΛS : 0 ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n :=
    Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hfac : 0 ≤ 2 * h * L / x + 1 := by positivity
  rw [hswap]
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * (((Icc 1 L).filter (fun l => P l n)).card : ℝ)
      ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n * (2 * h * L / x + 1) :=
        Finset.sum_le_sum (fun n _ =>
          mul_le_mul_of_nonneg_left (hcnt n) ArithmeticFunction.vonMangoldt_nonneg)
    _ = (∑ n ∈ S, ArithmeticFunction.vonMangoldt n) * (2 * h * L / x + 1) := by
        rw [Finset.sum_mul]
    _ ≤ ((m.primeFactors.card : ℝ) * Real.log (N + 1)) * (2 * h * L / x + 1) :=
        mul_le_mul_of_nonneg_right hsum hfac
    _ ≤ (Real.log x / Real.log 2 * (c3 * Real.log x)) * (2 * (h * L / x + 1)) := by
        have hlogN1 : 0 ≤ Real.log ((N : ℝ) + 1) :=
          Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
        have hA : (m.primeFactors.card : ℝ) * Real.log ((N : ℝ) + 1) ≤
            Real.log x / Real.log 2 * (c3 * Real.log x) :=
          mul_le_mul homega hN1 hlogN1 (by positivity)
        have hB : 2 * h * L / x + 1 ≤ 2 * (h * L / x + 1) := by
          have : 0 ≤ h * L / x := by positivity
          have e : 2 * h * L / x = 2 * (h * L / x) := by ring
          linarith
        exact mul_le_mul hA hB hfac (by positivity)
    _ = 2 * c3 / Real.log 2 ^ 2 * (Real.log 2 * Real.log x ^ 2) * (h * L / x + 1) := by
        field_simp
    _ ≤ 2 * c3 / Real.log 2 ^ 2 * Real.log x ^ 3 * (h * L / x + 1) := by
        have hk : 0 ≤ 2 * c3 / Real.log 2 ^ 2 := by positivity
        have hq : 0 ≤ h * L / x + 1 := by positivity
        have : Real.log 2 * Real.log x ^ 2 ≤ Real.log x ^ 3 := by
          rw [pow_succ]; nlinarith [sq_nonneg (Real.log x)]
        nlinarith [mul_le_mul_of_nonneg_left this hk]

/-- The number of characters mod f in a filter is at most phi(f), as `wu_prim_card_le` of
Split118WuR2Small.lean. -/
private theorem splitL_pps_char_card_le (f : ℕ) (hf : 1 ≤ f) (P : DirichletCharacter ℂ f → Prop)
    [DecidablePred P] :
    (((univ : Finset (DirichletCharacter ℂ f)).filter P).card : ℝ) ≤ f.totient := by
  have : NeZero f := ⟨by omega⟩
  have h1 := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ f)) P
  have h2 : (univ : Finset (DirichletCharacter ℂ f)).card = f.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
  exact_mod_cast h2 ▸ h1

/-- Wu 1993 page 119, relation 3.5 pointwise: |E_m(z, h, chi)| is at most |E'_m(z, h, chi)|,
the sum without (n, m) = 1, plus the sum over l at most L and n with (n, m) > 1 of Lambda(n). -/
private theorem splitL_pps_removal_pointwise (g : ℕ → ℝ) (hg : ∀ n, |g n| ≤ 1) (L m : ℕ) {f : ℕ}
    (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    ‖wuEm g L m χ z h‖ ≤
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
        ∑ l ∈ Icc 1 L, ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
              (fun n => ¬ n.Coprime m),
            ArithmeticFunction.vonMangoldt n := by
  set W : ℕ → Finset ℕ := fun l => (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with hW
  set a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with ha
  set T := (Icc 1 L).filter (fun l => l.Coprime m) with hT
  have hE : wuEm g L m χ z h = ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (W l).filter (fun n => n.Coprime m), a n := by
    unfold wuEm
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hW, Finset.filter_filter]
    simp only [and_assoc]
    rfl
  have hsplit : ∀ l, ∑ n ∈ W l, a n = ∑ n ∈ (W l).filter (fun n => n.Coprime m), a n +
      ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n :=
    fun l => (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  set R := ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n
  have hE' : ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ W l, a n = wuEm g L m χ z h + R := by
    rw [hE, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hsplit l, mul_add]
  have hR : ‖R‖ ≤ ∑ l ∈ Icc 1 L, ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m),
      ArithmeticFunction.vonMangoldt n := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset (fun l => l.Coprime m) (Icc 1 L)) ?_).trans' ?_
    · intro l _ _
      exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    · refine Finset.sum_le_sum (fun l _ => ?_)
      rw [norm_mul, norm_mul]
      have hgl : ‖(g l : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hg l
      have hχl : ‖χ (l : ZMod f)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
      have hin : ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ ≤
          ∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), ArithmeticFunction.vonMangoldt n := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
        rw [ha, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg
          (DirichletCharacter.norm_le_one χ _)
      have h0 : 0 ≤ ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ := norm_nonneg _
      calc ‖(g l : ℂ)‖ * ‖χ (l : ZMod f)‖ * ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖
          ≤ 1 * 1 * ‖∑ n ∈ (W l).filter (fun n => ¬ n.Coprime m), a n‖ := by
            gcongr
        _ ≤ _ := by rw [one_mul, one_mul]; exact hin
  have : wuEm g L m χ z h = ∑ l ∈ T, (g l : ℂ) * χ (l : ZMod f) * ∑ n ∈ W l, a n - R := by
    rw [hE']; ring
  rw [this]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl hR)
open Classical in
/- Wu 1993 page 119, case I, the removal of (n, m) = 1 by relation 3.5: for each l the
n sum over z < l n at most z + h with (n, m) = 1 differs from the sum without that restriction
only on prime powers n = p^k with p | m, and for each such p^k there are at most h / p^k + 1
values of l with z < l p^k at most z + h; since p^k > z / L at least x / (2L), the total over the
block of conductors Q' < f at most 2Q' and the primitive chi mod f is
O(Q'^2 log^3 x (y L / x + 1)), which is O(Q' y L^(-A-5)) as Q' L is at most x^(1 - delta) for
theta at most 4/5 + 4 epsilon/5 and epsilon at most 1/100. Holds for every B > 0. Class MEDIUM. -/
private theorem splitL_pps_coprime_removal_small :
    ∀ θ ε A : ℝ, 0 < ε → ε ≤ 1 / 100 → 3 / 5 + ε ≤ θ → θ ≤ 4 / 5 + 4 * ε / 5 → θ ≤ 1 → 0 < A →
      ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hε1 hθ hθc hθ1 hA B hB
  obtain ⟨C, hC, HC⟩ := splitL_pps_removal_count_aux
  have hlo := (isLittleO_log_rpow_rpow_atTop (A + 8) (show (0 : ℝ) < 1 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 / (8 * C) by positivity)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨1, one_pos, max x1 (Real.exp 1), ?_⟩
  intro x hx g hg M H Z hMHZ Q' hQ'1 hQQ
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hx1' : 1 ≤ x := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx2 : 2 ≤ x := by have := Real.add_one_le_exp (1 : ℝ); have := Real.exp_one_gt_d9; linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hLB : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB.le
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  have hLLle : (LL : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hLLx : (LL : ℝ) ≤ x := hLLle.trans (by
    calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
      _ = x := Real.rpow_one x)
  have hQx : Q' ≤ x ^ (θ - 1 / 2) := hQQ.trans (div_le_self (Real.rpow_nonneg hxpos.le _) hLB)
  set Blk := (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)) with hBlk
  set Prim : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive) with hPrim
  set D : ℝ := C * Real.log x ^ 3 * (x ^ θ * LL / x + 1) with hD
  -- the count for each pair
  have hcount : ∀ f ∈ Blk, ∀ χ ∈ Prim f,
      ∑ l ∈ Icc 1 LL, ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ)).filter
              (fun n => ¬ n.Coprime (M f χ)),
            ArithmeticFunction.vonMangoldt n ≤ D := by
    intro f _ χ _
    obtain ⟨hM1, hMQ, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    have hMx : (M f χ : ℝ) ≤ x := hMQ.trans
      ((div_le_self (Real.rpow_nonneg hxpos.le _) hLB).trans
        (by calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
              _ = x := Real.rpow_one x))
    have hHx : H f χ ≤ x := hHy.trans (by
      calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1' hθ1
        _ = x := Real.rpow_one x)
    refine (HC x hx2 (M f χ) LL hM1 hMx hLLx (Z f χ) (H f χ) hZ1 hZ2 hH0 hHx).trans ?_
    rw [hD]
    have : H f χ * LL / x ≤ x ^ θ * LL / x := by
      gcongr
    have h3 : 0 ≤ C * Real.log x ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h3
  -- the number of pairs is at most 4 Q'^2
  have hpairs : ∑ f ∈ Blk, ((Prim f).card : ℝ) ≤ 4 * Q' ^ 2 := by
    have hsub : Blk ⊆ Icc 1 ⌊2 * Q'⌋₊ := by
      intro f hf
      rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
      rw [Finset.mem_Icc]
      exact ⟨by omega, hf.1.2⟩
    have hcard : (Blk.card : ℝ) ≤ 2 * Q' := by
      refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by linarith)
    calc ∑ f ∈ Blk, ((Prim f).card : ℝ) ≤ ∑ f ∈ Blk, 2 * Q' := by
          refine Finset.sum_le_sum (fun f hf => ?_)
          rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
          refine (splitL_pps_char_card_le f (by omega) _).trans ?_
          have hf2 : (f : ℝ) ≤ 2 * Q' := (Nat.le_floor_iff (by linarith)).1 hf.1.2
          exact (Nat.cast_le.mpr (Nat.totient_le f)).trans hf2
      _ = Blk.card * (2 * Q') := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * Q' * (2 * Q') := mul_le_mul_of_nonneg_right hcard (by linarith)
      _ = 4 * Q' ^ 2 := by ring
  -- the pointwise removal summed
  have hsum : ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖wuEm g LL (M f χ) χ (Z f χ) (H f χ)‖ ≤
      ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
      ∑ f ∈ Blk, ((Prim f).card : ℝ) * D := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun f hf => ?_)
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun χ hχ => ?_)
    exact (splitL_pps_removal_pointwise g hg LL (M f χ) χ (Z f χ) (H f χ)).trans
      (add_le_add le_rfl (hcount f hf χ hχ))
  -- the error is at most Q' x^theta / log x ^ (A + 5)
  have hD0 : 0 ≤ D := by positivity
  have hQLL : Q' * LL ≤ x ^ ((9 : ℝ) / 10) := by
    calc Q' * LL ≤ x ^ (θ - 1 / 2) * x ^ ((5 * θ - 3) / 2 - ε) :=
          mul_le_mul hQx hLLle (Nat.cast_nonneg _) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ ((θ - 1 / 2) + ((5 * θ - 3) / 2 - ε)) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ ((9 : ℝ) / 10) := Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have hsplit10 : x ^ ((9 : ℝ) / 10) = x * x ^ (-(1 : ℝ) / 10) := by
    rw [← Real.rpow_one_add' hxpos.le (by norm_num)]; norm_num
  have hpos10 : 0 < x ^ ((1 : ℝ) / 10) := Real.rpow_pos_of_pos hxpos _
  have hinv10 : x ^ (-(1 : ℝ) / 10) = 1 / x ^ ((1 : ℝ) / 10) := by
    rw [show -(1 : ℝ) / 10 = -((1 : ℝ) / 10) by ring, Real.rpow_neg hxpos.le]
    exact (one_div _).symm
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos _
  have hQ'x : Q' ≤ x ^ θ * x ^ (-(1 : ℝ) / 10) := by
    refine hQx.trans ?_
    rw [← Real.rpow_add hxpos]
    exact Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have hkey : Q' * (x ^ θ * LL / x + 1) ≤ 2 * x ^ θ * x ^ (-(1 : ℝ) / 10) := by
    have h1 : Q' * (x ^ θ * LL / x) ≤ x ^ θ * x ^ (-(1 : ℝ) / 10) := by
      rw [show Q' * (x ^ θ * LL / x) = x ^ θ * (Q' * LL) / x by ring]
      rw [div_le_iff₀ hxpos]
      calc x ^ θ * (Q' * LL) ≤ x ^ θ * x ^ ((9 : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left hQLL hxθ.le
        _ = x ^ θ * x ^ (-(1 : ℝ) / 10) * x := by rw [hsplit10]; ring
    nlinarith
  have hlog : Real.log x ^ (A + 8) ≤ 1 / (8 * C) * x ^ ((1 : ℝ) / 10) := by
    have := hx1 x ((le_max_left _ _).trans hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg hpos10.le] at this
    exact this
  have hpow : Real.log x ^ (A + 8) = Real.log x ^ 3 * Real.log x ^ (A + 5) := by
    rw [show A + 8 = ((3 : ℕ) : ℝ) + (A + 5) by push_cast; ring, Real.rpow_add hLpos,
      Real.rpow_natCast]
  have hP5 : 0 < Real.log x ^ (A + 5) := Real.rpow_pos_of_pos hLpos _
  have herr : ∑ f ∈ Blk, ((Prim f).card : ℝ) * D ≤ 1 * Q' * x ^ θ / log x ^ (A + 5) := by
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hpairs hD0).trans ?_
    rw [hD, one_mul, le_div_iff₀ hP5]
    have hQ0 : 0 ≤ Q' := by linarith
    calc 4 * Q' ^ 2 * (C * Real.log x ^ 3 * (x ^ θ * LL / x + 1)) * Real.log x ^ (A + 5)
        = 4 * C * Q' * (Q' * (x ^ θ * LL / x + 1)) * (Real.log x ^ 3 * Real.log x ^ (A + 5)) := by
          ring
      _ ≤ 4 * C * Q' * (2 * x ^ θ * x ^ (-(1 : ℝ) / 10)) *
            (1 / (8 * C) * x ^ ((1 : ℝ) / 10)) := by
          rw [← hpow]
          gcongr
      _ = Q' * x ^ θ * (x ^ (-(1 : ℝ) / 10) * x ^ ((1 : ℝ) / 10)) := by
          field_simp
          norm_num
      _ = Q' * x ^ θ := by
          rw [hinv10, one_div, inv_mul_cancel₀ hpos10.ne', mul_one]
  exact hsum.trans (add_le_add le_rfl herr)


/-- Reduction of both dyadic block leaves to the hybrid L1 bound of Wu 1993 pages 119
to 128. If, over every dyadic conductor block with 1 at most Q' at most
x ^ (theta - 1 / 2), the sum over conductors f in (Q', 2 Q'] and primitive characters
chi mod f of the norms of the E_m sums is at most C * Q' ^ 2 * x ^ (theta / 2) times a
fixed power of log x, then the leaf conclusion holds with B = C' + A + 5, r = 1 and
K = C. The exponent algebra only uses theta at most 1, which gives
Q' * log x ^ (C' + A + 5) at most x ^ (theta / 2). Class EASY. -/
private theorem splitL_leaf_block_of_hybrid :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      (∃ C : ℝ, 0 < C ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          C * Q' ^ 2 * x ^ (θ / 2) * Real.log x ^ C') →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ hθ1 hA hkey
  obtain ⟨C, hC, C', hC', x1, hx1⟩ := hkey
  refine ⟨C' + A + 5, by positivity, 1, one_pos, C, hC, max x1 (Real.exp 2), ?_⟩
  intro x hx g hg M H Z hMHZ Q' hQ'1 hQ'2
  have hx1' : x1 ≤ x := le_trans (le_max_left _ _) hx
  have hxe : Real.exp 2 ≤ x := le_trans (le_max_right _ _) hx
  have he12 : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  have h2x : (2 : ℝ) ≤ x := by have := Real.exp_one_gt_d9; linarith
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) h2x
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (he12.trans hxe)
  have hLpos : 0 < Real.log x := by linarith
  have hLB : 1 ≤ Real.log x ^ (C' + A + 5) := Real.one_le_rpow hL1 (by positivity)
  have hLBC : 0 < Real.log x ^ (C' + A + 5) := Real.rpow_pos_of_pos hLpos _
  have hP5 : 0 < Real.log x ^ (A + 5) := Real.rpow_pos_of_pos hLpos _
  have hcon : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨hm1, hm2, hh1, hh2, hz1, hz2⟩ := hMHZ f χ
    exact ⟨hm1, hm2.trans (div_le_self (Real.rpow_nonneg hxpos.le _) hLB), hh1, hh2, hz1, hz2⟩
  have hQ'1' : (1 : ℝ) ≤ Q' := by
    rw [Real.rpow_one] at hQ'1
    linarith
  have hQweak : Q' ≤ x ^ (θ - 1 / 2) := hQ'2.trans (div_le_self (Real.rpow_nonneg hxpos.le _) hLB)
  have hsum := hx1 x hx1' g hg M H Z hcon Q' hQ'1' hQweak
  have hQlog : Q' * Real.log x ^ (C' + A + 5) ≤ x ^ (θ - 1 / 2) := by
    have h1 : Q' * Real.log x ^ (C' + A + 5) ≤
        (x ^ (θ - 1 / 2) / Real.log x ^ (C' + A + 5)) * Real.log x ^ (C' + A + 5) :=
      mul_le_mul_of_nonneg_right hQ'2 (Real.rpow_nonneg hLpos.le _)
    rwa [div_mul_cancel₀ hLBC.ne'] at h1
  have hhalf : θ - 1 / 2 ≤ θ / 2 := by linarith
  have hkey2 : Q' * Real.log x ^ (C' + A + 5) ≤ x ^ (θ / 2) :=
    hQlog.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hhalf)
  have hreassoc : Real.log x ^ C' * Real.log x ^ (A + 5) = Real.log x ^ (C' + A + 5) := by
    rw [← Real.rpow_add hLpos]
  have hstep : C * Q' ^ 2 * x ^ (θ / 2) * Real.log x ^ C' * Real.log x ^ (A + 5)
      ≤ C * Q' * x ^ θ := by
    rw [hreassoc, pow_two]
    calc C * (Q' * Q') * x ^ (θ / 2) * Real.log x ^ (C' + A + 5)
        = C * Q' * x ^ (θ / 2) * (Q' * Real.log x ^ (C' + A + 5)) := by ring
      _ ≤ C * Q' * x ^ (θ / 2) * x ^ (θ / 2) :=
            mul_le_mul_of_nonneg_left hkey2 (by positivity)
      _ = C * Q' * x ^ θ := by
            have hexp : (θ / 2 + θ / 2 : ℝ) = θ := by ring
            rw [← Real.rpow_add hxpos, hexp]
  refine le_trans hsum ?_
  rw [le_div_iff₀ hP5]
  exact hstep

open Classical in
/-- LEAF: dyadic block estimate for large conductors in case I, where
(5 * theta - 3) / 2 - epsilon is at most 1 / 2 + epsilon. For every Q' with
log x ^ r at most Q' at most x ^ (theta - 1 / 2) / log x ^ B, the sum over
conductors f in (Q', 2 Q'] and primitive characters chi mod f of the norms of
the E_m sums is at most K * Q' * x ^ theta / log x ^ (A + 5). The parameters
m, h and z may depend on f and chi. This is one dyadic block, strictly weaker
than the full large-conductor sum. -/
theorem leaf_wu_R2_large_conductor_pps_block :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ hθ1 hA hcase
  -- All elementary glue is proved in splitL_leaf_block_of_hybrid. The remaining goal is
  -- the hybrid L1 bound of Wu 1993 pages 119 to 128, relations 3.7 to 3.17, the
  -- Perelli, Pintz and Salerno case. See PROGRESS.md, BLOCKED 2026-12-18.
  refine splitL_leaf_block_of_hybrid θ ε A hε hθ hθ1 hA ?_
  sorry

open Classical in
/-- LEAF: dyadic block estimate for large conductors in case II, where
1 / 2 + epsilon is strictly below (5 * theta - 3) / 2 - epsilon. The same
quantitative bound as in case I holds on every dyadic block (Q', 2 Q'] with
log x ^ r at most Q' at most x ^ (theta - 1 / 2) / log x ^ B, with m, h and z
allowed to depend on f and chi. This is again one dyadic block, strictly
weaker than the full large-conductor sum. -/
theorem leaf_wu_R2_large_conductor_ricci_block :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 1 / 2 + ε < (5 * θ - 3) / 2 - ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ hθ1 hA hcase
  -- All elementary glue is proved in splitL_leaf_block_of_hybrid. The remaining goal is
  -- the hybrid L1 bound of Wu 1993 pages 119 to 128, relations 3.7 to 3.17, the
  -- Ricci case. See PROGRESS.md, BLOCKED 2026-12-18.
  refine splitL_leaf_block_of_hybrid θ ε A hε hθ hθ1 hA ?_
  sorry

private theorem splitL_tot_prod_primes_lower (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    1 / ((S.card : ℝ) + 1) ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have ha : a.Prime := hS a (mem_insert_self _ _)
    have ih' := ih hs
    have hsub : s ⊆ Ico 2 a := fun x hx => mem_Ico.mpr ⟨(hs x hx).two_le, hlt x hx⟩
    have hcard : s.card ≤ a - 2 := by
      have := card_le_card hsub
      simpa using this
    have ha2 : 2 ≤ a := ha.two_le
    have hk : (s.card : ℝ) + 2 ≤ a := by
      have : s.card + 2 ≤ a := by omega
      exact_mod_cast this
    rw [prod_insert has, card_insert_of_notMem has]
    push_cast
    set k : ℝ := (s.card : ℝ) with hkdef
    have hk0 : 0 ≤ k := by positivity
    have haR : (0 : ℝ) < a := by linarith
    have h1 : 1 - (a : ℝ)⁻¹ ≥ 1 - ((k + 2))⁻¹ := by
      have : ((a : ℝ))⁻¹ ≤ (k + 2)⁻¹ := inv_anti₀ (by linarith) hk
      linarith
    have h2 : 1 - ((k + 2))⁻¹ = (k + 1) / (k + 2) := by field_simp; ring
    have hP : 0 ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
      apply prod_nonneg
      intro p hp
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    calc 1 / (k + 1 + 1) = (k + 1) / (k + 2) * (1 / (k + 1)) := by field_simp; ring
      _ ≤ (1 - (a : ℝ)⁻¹) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
        apply mul_le_mul (by linarith) ih' (by positivity)
          (by linarith [h1, h2, show 0 ≤ (k + 1) / (k + 2) by positivity])

private theorem splitL_tot_totient_ge_div (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / ((n.primeFactors.card : ℝ) + 1) ≤ (n.totient : ℝ) := by
  have h := Nat.totient_eq_mul_prod_factors n
  have h' : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) h
    push_cast at this
    exact this
  rw [h']
  have := splitL_tot_prod_primes_lower n.primeFactors
    (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hn' : (0 : ℝ) ≤ n := by positivity
  calc (n : ℝ) / ((n.primeFactors.card : ℝ) + 1) = n * (1 / ((n.primeFactors.card : ℝ) + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hn'

private theorem splitL_tot_two_pow_card_le (n : ℕ) (hn : 0 < n) : 2 ^ n.primeFactors.card ≤ n := by
  calc 2 ^ n.primeFactors.card = ∏ p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- LEAF: elementary lower bound for Euler's totient, phi(f) at least
f / log(f) ^ 3 for every sufficiently large f, with an absolute positive
constant. This is the standard estimate used to pass from 1 / phi(f) to a
factor 1 / Q' on a dyadic conductor block. -/
theorem leaf_wu_R2_large_conductor_totient_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ f0 : ℕ, ∀ f : ℕ, f0 ≤ f → c * f / Real.log f ^ 3 ≤ (f.totient : ℝ) := by
  refine ⟨1, one_pos, 8, fun f hf => ?_⟩
  have hf0 : 0 < f := by omega
  have hfR : (8 : ℝ) ≤ f := by exact_mod_cast hf
  have hL : 2 ≤ Real.log f := by
    have h8 : Real.log 8 ≤ Real.log f := Real.log_le_log (by norm_num) hfR
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_gt_d9
    linarith
  have hlog2 := Real.log_two_gt_d9
  have hcard : (f.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log f := by
    have h := splitL_tot_two_pow_card_le f hf0
    have h' : ((2 : ℝ) ^ f.primeFactors.card) ≤ f := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rwa [Real.log_pow] at this
  have hc2 : (f.primeFactors.card : ℝ) ≤ 2 * Real.log f := by
    nlinarith [Nat.cast_nonneg (α := ℝ) f.primeFactors.card]
  have hpos : 0 < (f.primeFactors.card : ℝ) + 1 := by positivity
  have hL3 : (f.primeFactors.card : ℝ) + 1 ≤ Real.log f ^ 3 := by
    nlinarith [sq_nonneg (Real.log f)]
  refine le_trans ?_ (splitL_tot_totient_ge_div f hf0)
  rw [one_mul]
  apply div_le_div_of_nonneg_left (by positivity) hpos hL3

open Classical in
/-- Combine the two dyadic block leaves by splitting on the size of
(5 * theta - 3) / 2 - epsilon against 1 / 2 + epsilon. -/
private theorem splitL_dyadic_of_cases :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ hθ1 hA
  by_cases hc : (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε
  · exact leaf_wu_R2_large_conductor_pps_block θ ε A hε hθ hθ1 hA hc
  · exact leaf_wu_R2_large_conductor_ricci_block θ ε A hε hθ hθ1 hA (not_le.mp hc)

private theorem splitL_sum_biUnion_le_aux {ι α : Type*} [DecidableEq α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (T : ι → Finset α) (s : Finset ι) :
    ∑ a ∈ s.biUnion T, w a ≤ ∑ j ∈ s, ∑ a ∈ T j, w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    have h1 := Finset.sum_union_inter (s₁ := T j) (s₂ := s.biUnion T) (f := w)
    have h2 : 0 ≤ ∑ a ∈ T j ∩ s.biUnion T, w a := Finset.sum_nonneg (fun a _ => hw a)
    linarith

private theorem splitL_cover_aux (F Qm : ℝ) (hF : 1 ≤ F) (J : ℕ) (hJ : ∀ j : ℕ, F * 2 ^ j < Qm → j < J)
    (w : ℕ → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ f ∈ (Icc 2 ⌊Qm⌋₊).filter (fun (f : ℕ) => F < (f : ℝ)), w f ≤
      ∑ j ∈ (range J).filter (fun j : ℕ => F * 2 ^ j ≤ Qm),
        ∑ f ∈ (Icc 2 ⌊2 * (F * 2 ^ j)⌋₊).filter (fun (f : ℕ) => F * 2 ^ j < (f : ℝ)), w f := by
  classical
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hw a))
    (splitL_sum_biUnion_le_aux w hw _ _)
  intro f hf
  simp only [Finset.mem_filter, Finset.mem_Icc] at hf
  obtain ⟨⟨hf2, hfQ⟩, hFf⟩ := hf
  have hfQ' : (f : ℝ) ≤ Qm := by
    have hQ0 : 0 ≤ Qm := by
      by_contra h
      push Not at h
      rw [Nat.floor_of_nonpos h.le] at hfQ
      omega
    exact (Nat.le_floor_iff hQ0).1 hfQ
  have hex : ∃ j : ℕ, (f : ℝ) ≤ F * 2 ^ j := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((f : ℝ) / F) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have hF0 : 0 < F := by linarith
    rw [div_lt_iff₀ hF0] at hn
    linarith
  classical
  let j0 := Nat.find hex
  have hj0 : (f : ℝ) ≤ F * 2 ^ j0 := Nat.find_spec hex
  have hj0pos : j0 ≠ 0 := by
    intro h
    have : (f : ℝ) ≤ F * 2 ^ j0 := hj0
    rw [h] at this
    simp at this
    linarith
  obtain ⟨j, hj⟩ : ∃ j, j0 = j + 1 := ⟨j0 - 1, by omega⟩
  have hjmin : ¬ (f : ℝ) ≤ F * 2 ^ j := Nat.find_min hex (by omega)
  push Not at hjmin
  have hjQ : F * 2 ^ j < Qm := lt_of_lt_of_le hjmin hfQ'
  rw [Finset.mem_biUnion]
  refine ⟨j, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hJ j hjQ, hjQ.le⟩
  · rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hf2, ?_⟩, hjmin⟩
    apply Nat.le_floor
    have : (f : ℝ) ≤ F * 2 ^ (j + 1) := by rw [hj] at hj0; exact hj0
    rw [pow_succ] at this
    linarith

open Classical in
theorem leaf_wu_R2_large_conductor_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => log x ^ r < (f : ℝ)),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * x ^ θ / log x ^ (A + 1) := by
  intro θ ε A hε hθ1 hθ2 hA
  obtain ⟨B, hB, r, hr, K1, hK1, x1, hx1⟩ := splitL_dyadic_of_cases θ ε A hε hθ1 hθ2 hA
  obtain ⟨c, hc, f0, hf0⟩ := leaf_wu_R2_large_conductor_totient_lower
  refine ⟨B, hB, r, hr, 3 * K1 / c + 1, by positivity,
    max (max x1 4) (Real.exp (max 2 ((max (f0 : ℝ) 1) ^ (1 / r)))), ?_⟩
  intro x hx g hg M H Z hMHZ
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx4 : 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (max 2 ((max (f0 : ℝ) 1) ^ (1 / r))) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hLge : max 2 ((max (f0 : ℝ) 1) ^ (1 / r)) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).2 hxe
  have hL2 : 2 ≤ Real.log x := le_trans (le_max_left _ _) hLge
  have hLr : max (f0 : ℝ) 1 ≤ Real.log x ^ r := by
    calc max (f0 : ℝ) 1 = ((max (f0 : ℝ) 1) ^ (1 / r)) ^ r := by
          rw [← Real.rpow_mul (by positivity)]
          rw [one_div, inv_mul_cancel₀ hr.ne', Real.rpow_one]
      _ ≤ Real.log x ^ r :=
          Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hLge) hr.le
  have hf0F : (f0 : ℝ) ≤ Real.log x ^ r := le_trans (le_max_left _ _) hLr
  have hF1 : 1 ≤ Real.log x ^ r := le_trans (le_max_right _ _) hLr
  have hLpos : 0 < Real.log x := by linarith
  have hLB1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow (by linarith) hB.le
  set L := Real.log x with hL
  set F := L ^ r with hFdef
  set Qm := x ^ (θ - 1 / 2) / L ^ B with hQm
  set y := x ^ θ with hy
  -- size of Qm
  have hsq : ∃ s : ℝ, 0 ≤ s ∧ s * s = x ∧ 2 ≤ s ∧ x ^ (θ - 1 / 2) ≤ s := by
    refine ⟨x ^ (1 / 2 : ℝ), by positivity, ?_, ?_, ?_⟩
    · rw [← Real.rpow_add hx0]; norm_num
    · have h0 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
      have h1 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
        rw [← Real.rpow_add hx0]; norm_num
      by_contra h
      push Not at h
      nlinarith
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  obtain ⟨s, hs0, hss, hs2, hxs⟩ := hsq
  have hQm_nonneg : 0 ≤ Qm := by positivity
  have hQms : Qm ≤ s := by
    refine le_trans ?_ hxs
    rw [hQm]
    exact div_le_self (by positivity) hLB1
  have hQm_x : 2 * Qm ≤ x := by nlinarith
  have he_nonneg : ∀ f : ℕ, 0 ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
      (fun χ => χ.IsPrimitive),
      ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ :=
    fun f => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  set e : ℕ → ℝ := fun f => ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
      (fun χ => χ.IsPrimitive),
      ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ with he
  have he0 : ∀ f, 0 ≤ e f := he_nonneg
  -- number of blocks
  set J : ℕ := ⌈Real.logb 2 x⌉₊ with hJdef
  have hJ : ∀ j : ℕ, F * 2 ^ j < Qm → j < J := by
    intro j hj
    have h2j : (2 : ℝ) ^ j < x := by
      have h1 : (2 : ℝ) ^ j ≤ F * 2 ^ j := le_mul_of_one_le_left (by positivity) hF1
      linarith
    rw [hJdef, Nat.lt_ceil, Real.lt_logb_iff_rpow_lt (by norm_num) hx0, Real.rpow_natCast]
    exact h2j
  have hJle : (J : ℝ) ≤ 3 * L := by
    have h1 : (J : ℝ) < Real.logb 2 x + 1 := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by linarith))
    have h2 : Real.logb 2 x = L / Real.log 2 := rfl
    have h3 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h4 : L / Real.log 2 ≤ 2 * L := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  -- block bound
  have hL5 : L ^ (A + 5) = L ^ (A + 2) * L ^ 3 := by
    rw [show A + 5 = (A + 2) + 3 by ring, Real.rpow_add hLpos]
    norm_num
  have hL2' : L ^ (A + 2) = L ^ (A + 1) * L := by
    rw [show A + 2 = (A + 1) + 1 by ring, Real.rpow_add hLpos, Real.rpow_one]
  have hLA2 : 0 < L ^ (A + 2) := Real.rpow_pos_of_pos hLpos _
  have hLA1 : 0 < L ^ (A + 1) := Real.rpow_pos_of_pos hLpos _
  have hblock : ∀ j ∈ (range J).filter (fun j : ℕ => F * 2 ^ j ≤ Qm),
      ∑ f ∈ (Icc 2 ⌊2 * (F * 2 ^ j)⌋₊).filter (fun (f : ℕ) => F * 2 ^ j < (f : ℝ)),
        1 / (f.totient : ℝ) * e f ≤ K1 * y / (c * L ^ (A + 2)) := by
    intro j hj
    have hjQ : F * 2 ^ j ≤ Qm := (Finset.mem_filter.1 hj).2
    have hQF : F ≤ F * 2 ^ j := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
    set Q := F * 2 ^ j with hQdef
    have hQ1 : 1 ≤ Q := le_trans hF1 hQF
    have hQpos : 0 < Q := by linarith
    have hdy := hx1 x hx1' g hg M H Z hMHZ Q (le_trans (le_refl _) hQF) hjQ
    have hpt : ∀ f ∈ (Icc 2 ⌊2 * Q⌋₊).filter (fun (f : ℕ) => Q < (f : ℝ)),
        1 / (f.totient : ℝ) * e f ≤ L ^ 3 / (c * Q) * e f := by
      intro f hf
      rw [Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨⟨hf2, hfQ⟩, hQf⟩ := hf
      have hfle : (f : ℝ) ≤ 2 * Q := (Nat.le_floor_iff (by positivity)).1 hfQ
      have hf2' : (2 : ℝ) ≤ f := by exact_mod_cast hf2
      have hfx : (f : ℝ) ≤ x := by linarith
      have hf0' : f0 ≤ f := by
        have : (f0 : ℝ) ≤ f := by linarith
        exact_mod_cast this
      have hlogf : Real.log f ≤ L := Real.log_le_log (by linarith) hfx
      have hlogpos : 0 < Real.log f := Real.log_pos (by linarith)
      have htot := hf0 f hf0'
      have h1 : c * f / L ^ 3 ≤ c * f / Real.log f ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hlogpos.le hlogf 3)
      have h2 : c * Q / L ^ 3 ≤ c * f / L ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hQf.le hc.le
      have h3 : c * Q / L ^ 3 ≤ (f.totient : ℝ) := by linarith
      have h4 : 0 < c * Q / L ^ 3 := by positivity
      have h5 : 1 / (f.totient : ℝ) ≤ L ^ 3 / (c * Q) := by
        have := one_div_le_one_div_of_le h4 h3
        rwa [one_div_div] at this
      exact mul_le_mul_of_nonneg_right h5 (he0 f)
    calc ∑ f ∈ (Icc 2 ⌊2 * Q⌋₊).filter (fun (f : ℕ) => Q < (f : ℝ)), 1 / (f.totient : ℝ) * e f
        ≤ ∑ f ∈ (Icc 2 ⌊2 * Q⌋₊).filter (fun (f : ℕ) => Q < (f : ℝ)), L ^ 3 / (c * Q) * e f :=
          Finset.sum_le_sum hpt
      _ = L ^ 3 / (c * Q) * ∑ f ∈ (Icc 2 ⌊2 * Q⌋₊).filter (fun (f : ℕ) => Q < (f : ℝ)), e f := by
          rw [Finset.mul_sum]
      _ ≤ L ^ 3 / (c * Q) * (K1 * Q * y / L ^ (A + 5)) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K1 * y / (c * L ^ (A + 2)) := by
          rw [hL5]
          field_simp
  have hcover := splitL_cover_aux F Qm hF1 J hJ (fun f => 1 / (f.totient : ℝ) * e f)
    (fun f => mul_nonneg (by positivity) (he0 f))
  refine le_trans hcover ?_
  have hsum : ∑ j ∈ (range J).filter (fun j : ℕ => F * 2 ^ j ≤ Qm),
      ∑ f ∈ (Icc 2 ⌊2 * (F * 2 ^ j)⌋₊).filter (fun (f : ℕ) => F * 2 ^ j < (f : ℝ)),
        1 / (f.totient : ℝ) * e f ≤ (J : ℝ) * (K1 * y / (c * L ^ (A + 2))) := by
    refine le_trans (Finset.sum_le_sum hblock) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((range J).filter (fun j : ℕ => F * 2 ^ j ≤ Qm)).card : ℝ) ≤ J := by
      have := Finset.card_filter_le (range J) (fun j : ℕ => F * 2 ^ j ≤ Qm)
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hy0 : 0 ≤ y := by positivity
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  refine le_trans hsum ?_
  have hfin : (J : ℝ) * (K1 * y / (c * L ^ (A + 2))) ≤ 3 * L * (K1 * y / (c * L ^ (A + 2))) :=
    mul_le_mul_of_nonneg_right hJle (by positivity)
  refine le_trans hfin ?_
  have heq : 3 * L * (K1 * y / (c * L ^ (A + 2))) = (3 * K1 / c) * (y / L ^ (A + 1)) := by
    rw [hL2']
    field_simp
  rw [heq]
  have hy1 : 0 ≤ y / L ^ (A + 1) := by positivity
  calc (3 * K1 / c) * (y / L ^ (A + 1)) ≤ (3 * K1 / c) * (y / L ^ (A + 1)) + y / L ^ (A + 1) :=
        le_add_of_nonneg_right hy1
    _ = (3 * K1 / c + 1) * y / L ^ (A + 1) := by ring

end LeanLab.Cai2002
