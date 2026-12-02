import Mathlib

/-!
Pintz, https://arxiv.org/abs/1804.05561v1, pages 20 and 21.
The local factor of the classical singular series is the normalized count of
unit pairs of the given sum. This gives a finite comparison for the base term.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset
open scoped Classical

noncomputable section

/-- The count of pairs of units with given sum, used in the local comparison. -/
def residuePairCount758 (q : ℕ) [NeZero q] (n : ℕ) : ℝ := by
  classical
  exact ∑ x : ZMod q, if IsUnit x ∧ IsUnit ((n : ZMod q) - x) then 1 else 0

/-- The Chinese remainder theorem factors the unit pair count. -/
theorem residuePairCount_mul758 {a b : ℕ} [NeZero a] [NeZero b] [NeZero (a * b)]
    (hcop : a.Coprime b) (n : ℕ) :
    residuePairCount758 (a * b) n = residuePairCount758 a n * residuePairCount758 b n := by
  classical
  let e := ZMod.chineseRemainder hcop
  let f (x : ZMod a) : ℝ := if IsUnit x ∧ IsUnit ((n : ZMod a) - x) then 1 else 0
  let g (x : ZMod b) : ℝ := if IsUnit x ∧ IsUnit ((n : ZMod b) - x) then 1 else 0
  have hmap (x : ZMod (a * b)) : IsUnit (e x) ↔ IsUnit x :=
    ⟨fun h => by
        have hm := h.map e.symm.toRingHom
        change IsUnit (e.symm (e x)) at hm
        rwa [RingEquiv.symm_apply_apply] at hm,
      fun h => h.map e.toRingHom⟩
  unfold residuePairCount758
  change _ = (∑ x, f x) * ∑ y, g y
  calc
    _ = ∑ z : ZMod a × ZMod b, f z.1 * g z.2 := by
      refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
      have hx : IsUnit x ↔ IsUnit (e x).1 ∧ IsUnit (e x).2 :=
        (hmap x).symm.trans Prod.isUnit_iff
      have hy : IsUnit ((n : ZMod (a * b)) - x) ↔
          IsUnit ((n : ZMod a) - (e x).1) ∧ IsUnit ((n : ZMod b) - (e x).2) := by
        rw [← hmap, map_sub, map_natCast, Prod.isUnit_iff]
        rfl
      change (if IsUnit x ∧ IsUnit ((n : ZMod (a * b)) - x) then (1 : ℝ) else 0) =
        f (e x).1 * g (e x).2
      simp only [f, g, hx, hy]
      split_ifs <;> simp_all
    _ = _ := by rw [Fintype.sum_prod_type, sum_mul_sum]

/-- A prime modulus forbids zero and the target residue. -/
theorem residuePairCount_prime758 {p : ℕ} (hp : p.Prime) [NeZero p] (n : ℕ) :
    residuePairCount758 p n = (p : ℝ) - if p ∣ n then 1 else 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hs : ((univ : Finset (ZMod p)).filter
        (fun x => IsUnit x ∧ IsUnit ((n : ZMod p) - x))) =
      ((univ : Finset (ZMod p)).erase 0).erase (n : ZMod p) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_erase, isUnit_iff_ne_zero, sub_ne_zero]
    tauto
  unfold residuePairCount758
  rw [← sum_filter, hs, sum_const, nsmul_eq_mul, mul_one]
  by_cases hn : p ∣ n
  · have hzero := (ZMod.natCast_eq_zero_iff n p).mpr hn
    rw [hzero, erase_idem, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      ite_eq_left hn, Nat.cast_sub hp.pos]
    norm_num
  · have hzero := not_congr (ZMod.natCast_eq_zero_iff n p) |>.mpr hn
    have hm : (n : ZMod p) ∈ (univ : Finset (ZMod p)).erase 0 := mem_erase.mpr ⟨hzero, mem_univ _⟩
    rw [card_erase_of_mem hm, card_erase_of_mem (mem_univ _), card_univ, ZMod.card,
      ite_eq_right hn, Nat.cast_sub (by have := hp.two_le; omega : 1 ≤ p - 1), Nat.cast_sub hp.pos]
    norm_num
    ring

/-- Each admissible pair at a prime has exactly one lift for every choice of the
first residue above it. The sum determines the second residue. -/
theorem residuePairCount_prime_pow758 {p : ℕ} (hp : p.Prime) (k n : ℕ)
    [NeZero p] [NeZero (p ^ (k + 1))] :
    residuePairCount758 (p ^ (k + 1)) n = (p : ℝ) ^ k * residuePairCount758 p n := by
  classical
  let d := p ^ (k + 1)
  let red := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  have hunit (x : ZMod d) : IsUnit x ↔ IsUnit (red x) := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos k),
      map_natCast, isUnit_iff_ne_zero]
    exact (not_congr (ZMod.natCast_eq_zero_iff x.val p)).symm
  let e : Fin (p ^ k) × Fin p ≃ ZMod d :=
    finProdFinEquiv.trans ((finCongr (pow_succ p k).symm).trans (ZMod.finEquiv d).toEquiv)
  have hred (z : Fin (p ^ k) × Fin p) : red (e z) = ZMod.finEquiv p z.2 := by
    have cast_eq {m : ℕ} [NeZero m] (t : Fin m) (hm : 0 < m) : ZMod.finEquiv m t = (t.val : ZMod m) := by
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv m t)]
      congr 1
      cases m with
      | zero => exact (Nat.not_lt_zero _ hm).elim
      | succ m => rfl
    have hd : 0 < d := pow_pos hp.pos _
    change red (ZMod.finEquiv d _) = _
    rw [cast_eq _ hd, cast_eq _ hp.pos, map_natCast]
    simp [finProdFinEquiv_apply_val]
  have hf (z : Fin (p ^ k) × Fin p) :
      (if IsUnit (e z) ∧ IsUnit ((n : ZMod d) - e z) then (1 : ℝ) else 0) =
        if IsUnit (ZMod.finEquiv p z.2) ∧ IsUnit ((n : ZMod p) - ZMod.finEquiv p z.2)
          then 1 else 0 := by
    simp only [hunit (e z), hunit ((n : ZMod d) - e z), map_sub, map_natCast, hred]
  change (∑ x : ZMod d, if IsUnit x ∧ IsUnit ((n : ZMod d) - x) then (1 : ℝ) else 0) = _
  let f (t : ZMod p) : ℝ := if IsUnit t ∧ IsUnit ((n : ZMod p) - t) then 1 else 0
  have hf' : (∑ y : Fin p, f (ZMod.finEquiv p y)) = residuePairCount758 p n :=
    Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
      (fun y => f (ZMod.finEquiv p y)) f fun _ => rfl
  calc
    _ = ∑ z : Fin (p ^ k) × Fin p,
        if IsUnit (ZMod.finEquiv p z.2) ∧ IsUnit ((n : ZMod p) - ZMod.finEquiv p z.2)
        then (1 : ℝ) else 0 := by
      symm
      exact Fintype.sum_equiv e _ _ fun z => (hf z).symm
    _ = _ := by
      change (∑ z : Fin (p ^ k) × Fin p, f (ZMod.finEquiv p z.2)) = _
      rw [Fintype.sum_prod_type]
      simp_rw [hf']
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

/-- The classical local factors in Pintz page 21, displays 7.16 through 7.18
form the totient normalized count of two units with fixed sum at any modulus. -/
theorem pintz_residue_density758 (q n : ℕ) [NeZero q] :
    (q : ℝ) * (∑ x : ZMod q, if IsUnit x ∧ IsUnit ((n : ZMod q) - x) then (1 : ℝ) else 0) /
        (q.totient : ℝ) ^ 2 =
      ∏ p ∈ q.primeFactors,
        if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
  classical
  let localFactor (p : ℕ) : ℝ :=
    if p ∣ n then (p : ℝ) / ((p : ℝ) - 1) else 1 - 1 / ((p : ℝ) - 1) ^ 2
  have claim : ∀ q : ℕ, ∀ [NeZero q],
      (q : ℝ) * residuePairCount758 q n / (q.totient : ℝ) ^ 2 =
        ∏ p ∈ q.primeFactors, localFactor p := by
    intro q
    induction q using Nat.recOnPosPrimePosCoprime with
    | zero =>
      intro h
      exact (h.out rfl).elim
    | one =>
      intro _
      have hunit (x : ZMod 1) : IsUnit x := by
        rw [Subsingleton.elim x 1]
        exact isUnit_one
      have hc : residuePairCount758 1 n = 1 := by
        unfold residuePairCount758
        simp only [hunit, and_self, ite_true, sum_const, card_univ, ZMod.card, one_smul]
      simp [hc]
    | prime_pow p k hp hk =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      intro _
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [residuePairCount_prime_pow758 hp, residuePairCount_prime758 hp,
        Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) hp,
        prod_singleton, Nat.totient_prime_pow_succ hp, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub hp.pos, Nat.cast_one, pow_succ]
      have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hp0 : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ hpR.ne'
      have hp1 : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (Nat.cast_ne_one.mpr hp.ne_one)
      dsimp only [localFactor]
      push_cast
      split_ifs
      · field_simp
      · field_simp
        ring
    | coprime a b ha hb hab ih₁ ih₂ =>
      intro _
      have : NeZero a := ⟨by omega⟩
      have : NeZero b := ⟨by omega⟩
      rw [residuePairCount_mul758 hab, Nat.totient_mul hab, hab.primeFactors_mul,
        Finset.prod_union hab.disjoint_primeFactors, ← ih₁, ← ih₂]
      push_cast
      ring
  exact claim q

end

end LeanLab.LPZ2007
