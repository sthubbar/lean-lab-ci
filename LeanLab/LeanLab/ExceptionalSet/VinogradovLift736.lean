import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-!
The separated-residue part of the power-sum count used for Vinogradov's mean value theorem.
Karacuba 1971, page 243, Lemma 1, and the lab's congruence route to its recurrence.
https://www.mathnet.ru/eng/tm3044
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task736

open Finset

/-- First-order binomial expansion in a ring with a square-zero increment. -/
private theorem pow_succ_add_of_sq_zero {R : Type*} [CommRing R]
    (x y : R) (hy : y ^ 2 = 0) (j : ℕ) :
    (x + y) ^ (j + 1) = x ^ (j + 1) + (j + 1 : ℕ) * x ^ j * y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (x + y), ih, pow_succ x (j + 1), pow_succ x j]
    push_cast
    linear_combination ((j : R) + 1) * x ^ j * hy

/-- In distinct residue classes, a lift of fixed power sums by one prime power is unique. -/
theorem power_sum_lift_unique {p n k : ℕ} (hp : p.Prime) (hn : n < p) (hk : 1 ≤ k)
    (a u v : Fin n → ℤ) (ha : Function.Injective (fun j => (a j : ZMod p)))
    (he : ∀ i : Fin n, ((p ^ (k + 1) : ℕ) : ℤ) ∣
      (∑ j : Fin n, (a j + (p : ℤ) ^ k * u j) ^ (i.val + 1)) -
      (∑ j : Fin n, (a j + (p : ℤ) ^ k * v j) ^ (i.val + 1))) :
    ∀ j : Fin n, (u j : ZMod p) = v j := by
  let _ : Fact p.Prime := ⟨hp⟩
  let P := (p : ℤ) ^ k
  let Q := p ^ (k + 1)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hP0 : P ≠ 0 := pow_ne_zero _ hp0
  have hQ : (Q : ℤ) = P * (p : ℤ) := by simp [Q, P, pow_succ]
  have hP2 : (P : ZMod Q) ^ 2 = 0 := by
    rw [← Int.cast_pow, ZMod.intCast_zmod_eq_zero_iff_dvd, hQ]
    change (p : ℤ) ^ k * (p : ℤ) ∣ ((p : ℤ) ^ k) ^ 2
    rw [← pow_succ, ← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hstep (b : ℤ) : ((P : ZMod Q) * (b : ZMod Q)) ^ 2 = 0 := by
    rw [mul_pow, hP2, zero_mul]
  have hdiv (i : Fin n) : (p : ℤ) ∣
      ∑ j : Fin n, (i.val + 1 : ℕ) * a j ^ i.val * (u j - v j) := by
    let S : ℤ := ∑ j : Fin n, (i.val + 1 : ℕ) * a j ^ i.val * (u j - v j)
    have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mpr (he i)
    have hz : ((P * S : ℤ) : ZMod Q) = 0 := by
      dsimp [S]
      push_cast
      rw [Finset.mul_sum]
      calc
        _ = ∑ j : Fin n,
            ((a j : ZMod Q) + (P : ZMod Q) * (u j : ZMod Q)) ^ (i.val + 1) -
            ∑ j : Fin n,
              ((a j : ZMod Q) + (P : ZMod Q) * (v j : ZMod Q)) ^ (i.val + 1) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [pow_succ_add_of_sq_zero _ _ (hstep (u j)),
            pow_succ_add_of_sq_zero _ _ (hstep (v j))]
          push_cast
          ring
        _ = 0 := by simpa only [Int.cast_sub, Int.cast_sum, Int.cast_pow,
          Int.cast_add, Int.cast_mul, Int.cast_natCast, P] using hm
    obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ Q).mp hz
    change (p : ℤ) ∣ S
    refine ⟨z, mul_left_cancel₀ hP0 ?_⟩
    simpa only [hQ, mul_assoc] using hz
  let w : Fin n → ZMod p := fun j => (u j : ZMod p) - (v j : ZMod p)
  have hw (i : Fin n) : (∑ j : Fin n, w j * (a j : ZMod p) ^ i.val) = 0 := by
    have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hdiv i)
    push_cast at hcast
    have hcoeff : (((i.val + 1 : ℕ) : ZMod p)) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.natCast_eq_zero_iff (i.val + 1) p).mp hz
      have hi : i.val < n := i.isLt
      have hle := Nat.le_of_dvd (by omega : 0 < i.val + 1) hdvd
      omega
    apply (mul_eq_zero.mp (show (((i.val + 1 : ℕ) : ZMod p)) *
      (∑ j : Fin n, w j * (a j : ZMod p) ^ i.val) = 0 by
        rw [Finset.mul_sum]
        refine Eq.trans ?_ hcast
        apply Finset.sum_congr rfl
        intro j _
        dsimp [w]
        push_cast
        ring)).resolve_left hcoeff
  have h0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero ha hw
  intro j
  exact sub_eq_zero.mp (congrFun h0 j)

/-- Newton identities for residue tuples with length below the characteristic. -/
private theorem zmod_esymm_eq {p n : ℕ} [Fact p.Prime] (hn : n < p) (u v : Fin n → ZMod p)
    (h : ∀ j : Fin n, ∑ i : Fin n, u i ^ ((j : ℕ) + 1) = ∑ i : Fin n, v i ^ ((j : ℕ) + 1))
    (k : ℕ) (hk : k ≤ n) :
    MvPolynomial.aeval u (MvPolynomial.esymm (Fin n) (ZMod p) k)
      = MvPolynomial.aeval v (MvPolynomial.esymm (Fin n) (ZMod p) k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · have hu := congrArg (MvPolynomial.aeval u) (MvPolynomial.mul_esymm_eq_sum (Fin n) (ZMod p) k)
      have hv := congrArg (MvPolynomial.aeval v) (MvPolynomial.mul_esymm_eq_sum (Fin n) (ZMod p) k)
      simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] at hu hv
      have hk0 : (k : ZMod p) ≠ 0 := by
        intro hz
        exact (not_le_of_gt (lt_of_le_of_lt hk hn))
          (Nat.le_of_dvd hpos ((ZMod.natCast_eq_zero_iff k p).mp hz))
      apply mul_left_cancel₀ hk0
      rw [hu, hv]
      congr 1
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha
      rw [ih a.1 ha.2 (by omega)]
      congr 1
      have hb : a.2 - 1 < n := by omega
      have h1 := h ⟨a.2 - 1, hb⟩
      have e : a.2 - 1 + 1 = a.2 := by omega
      dsimp only at h1
      simp only [e] at h1
      simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
      exact h1

/-- For distinct residues, the first n power sums determine the tuple up to a permutation. -/
theorem power_sums_mod_prime_perm {p n : ℕ} (hp : p.Prime) (hn : n < p)
    (u v : Fin n → ZMod p) (hu : Function.Injective u)
    (h : ∀ i : Fin n, (∑ j : Fin n, u j ^ (i.val + 1)) =
      ∑ j : Fin n, v j ^ (i.val + 1)) :
    ∃ e : Equiv.Perm (Fin n), ∀ j, u j = v (e j) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have he : ∀ k ≤ n, (Multiset.map u Finset.univ.val).esymm k
      = (Multiset.map v Finset.univ.val).esymm k := by
    intro k hk
    rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) (ZMod p) k u,
      ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) (ZMod p) k v]
    exact zmod_esymm_eq hn u v h k hk
  have hprod : ((Multiset.map u Finset.univ.val).map fun t => Polynomial.X - Polynomial.C t).prod
      = ((Multiset.map v Finset.univ.val).map fun t => Polynomial.X - Polynomial.C t).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (by have := Finset.mem_range.mp hj; omega)]
  have hpoly : ∏ j : Fin n, (Polynomial.X - Polynomial.C (u j))
      = ∏ j : Fin n, (Polynomial.X - Polynomial.C (v j)) := by
    rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod]
    simpa only [Multiset.map_map, Function.comp_def] using hprod
  have hmember (i : Fin n) : ∃ j : Fin n, u i = v j := by
    have heval := congrArg (Polynomial.eval (u i)) hpoly
    simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at heval
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)] at heval
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp heval.symm
    exact ⟨j, sub_eq_zero.mp hj⟩
  choose g hg using hmember
  have hgi : Function.Injective g := fun i j h => hu (by rw [hg i, hg j, h])
  exact ⟨Equiv.ofBijective g ⟨hgi, Finite.injective_iff_surjective.mp hgi⟩, hg⟩

/-- Two nonsingular tuples with the same residues and power sums agree at every common prime power. -/
theorem power_sums_congruence_unique {p n : ℕ} (hp : p.Prime) (hn : n < p)
    (u v : Fin n → ℤ) (hv : Function.Injective (fun j => (v j : ZMod p)))
    (hbase : ∀ j : Fin n, (p : ℤ) ∣ u j - v j) :
    ∀ k : ℕ, 1 ≤ k →
      (∀ i : Fin n, ((p ^ k : ℕ) : ℤ) ∣
        (∑ j : Fin n, u j ^ (i.val + 1)) - (∑ j : Fin n, v j ^ (i.val + 1))) →
      ∀ j : Fin n, ((p ^ k : ℕ) : ℤ) ∣ u j - v j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _ j
    simpa using hbase j
  | succ k hk ih =>
    intro hsum
    have hkDiv : ((p ^ k : ℕ) : ℤ) ∣ ((p ^ (k + 1) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (Nat.le_succ k))
    have hres := ih (fun i => hkDiv.trans (hsum i))
    have hres' (j : Fin n) : ∃ b : ℤ, u j - v j = (p : ℤ) ^ k * b := by
      obtain ⟨b, hb⟩ := hres j
      exact ⟨b, by simpa only [Nat.cast_pow] using hb⟩
    choose w hw using hres'
    have hu (j : Fin n) : v j + (p : ℤ) ^ k * w j = u j := by
      rw [← hw j]
      ring
    have h := power_sum_lift_unique hp hn hk v w (fun _ => 0) hv (fun i => by
      simpa only [hu, mul_zero, add_zero] using hsum i)
    intro j
    have hd : (p : ℤ) ∣ w j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by simpa using h j)
    obtain ⟨z, hz⟩ := hd
    refine ⟨z, ?_⟩
    rw [hw j, hz, Nat.cast_pow, pow_succ, mul_assoc]

/-- Distinct residues and common prime-power sums determine a tuple up to permutation modulo that power. -/
theorem power_sums_mod_prime_pow_perm {p n k : ℕ} (hp : p.Prime) (hn : n < p) (hk : 1 ≤ k)
    (u v : Fin n → ℤ) (hu : Function.Injective (fun j => (u j : ZMod p)))
    (hsum : ∀ i : Fin n, ((p ^ k : ℕ) : ℤ) ∣
      (∑ j : Fin n, u j ^ (i.val + 1)) - (∑ j : Fin n, v j ^ (i.val + 1))) :
    ∃ e : Equiv.Perm (Fin n), ∀ j : Fin n, ((p ^ k : ℕ) : ℤ) ∣ u j - v (e j) := by
  have hpDiv : (p : ℤ) ∣ ((p ^ k : ℕ) : ℤ) := by
    have h := Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hk)
    simpa only [pow_one] using h
  have hbase (i : Fin n) :
      (∑ j : Fin n, (u j : ZMod p) ^ (i.val + 1)) =
        ∑ j : Fin n, (v j : ZMod p) ^ (i.val + 1) := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (hpDiv.trans (hsum i))
    push_cast at h
    exact sub_eq_zero.mp h
  obtain ⟨e, he⟩ := power_sums_mod_prime_perm hp hn _ _ hu hbase
  refine ⟨e, power_sums_congruence_unique hp hn u (v ∘ e) ?_ ?_ k hk ?_⟩
  · intro j l h
    apply hu
    exact (he j).trans (h.trans (he l).symm)
  · intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr (he j)
  · intro i
    have hperm :
        (∑ j : Fin n, (v (e j)) ^ (i.val + 1)) = ∑ j : Fin n, v j ^ (i.val + 1) :=
      Equiv.sum_comp e (fun j => v j ^ (i.val + 1))
    simpa only [Function.comp_apply, hperm] using hsum i

/-- At most n factorial distinct-residue tuples have prescribed power sums modulo a common prime power. -/
theorem card_distinct_power_sums_congruence {p n k : ℕ} (hp : p.Prime) (hn : n < p) (hk : 1 ≤ k)
    (s : Finset (Fin n → Fin (p ^ k)))
    (hsep : ∀ u ∈ s, Function.Injective (fun j => ((u j).val : ZMod p)))
    (hsum : ∀ u ∈ s, ∀ v ∈ s, ∀ i : Fin n, ((p ^ k : ℕ) : ℤ) ∣
      (∑ j : Fin n, ((u j).val : ℤ) ^ (i.val + 1)) -
        (∑ j : Fin n, ((v j).val : ℤ) ^ (i.val + 1))) :
    s.card ≤ n.factorial := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
  · simp
  let f : Equiv.Perm (Fin n) → (Fin n → Fin (p ^ k)) := fun e => v ∘ e
  have hs : s ⊆ univ.image f := by
    intro u hu
    have hu' : Function.Injective (fun j => (((u j).val : ℤ) : ZMod p)) := by
      simpa only [Int.cast_natCast] using hsep u hu
    obtain ⟨e, he⟩ := power_sums_mod_prime_pow_perm hp hn hk
      (fun j => ((u j).val : ℤ)) (fun j => ((v j).val : ℤ)) hu' (hsum u hu v hv)
    refine mem_image.mpr ⟨e, mem_univ _, funext fun j => ?_⟩
    apply Fin.ext
    have hz := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (p ^ k)).mpr (he j)
    push_cast at hz
    have hval := congrArg ZMod.val hz
    simpa only [f, Function.comp_apply, ZMod.val_natCast,
      Nat.mod_eq_of_lt (v (e j)).isLt, Nat.mod_eq_of_lt (u j).isLt] using hval
  calc
    s.card ≤ (univ.image f).card := card_le_card hs
    _ ≤ (univ : Finset (Equiv.Perm (Fin n))).card := card_image_le
    _ = n.factorial := by simp [Fintype.card_perm]

/-- Choose a prime for the residue partition and bound each progression quotient. -/
theorem mean_value_prime_partition {n P : ℕ} (hn : 1 ≤ n)
    (hP : (20 * (n : ℝ)) ^ n ≤ (P : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧
      (P : ℝ) ^ (1 / (n : ℝ)) ≤ p ∧ (p : ℝ) ≤ 2 * (P : ℝ) ^ (1 / (n : ℝ)) ∧
      ∀ x : ℕ, x ≤ P → x / p ≤ ⌊(P : ℝ) ^ (1 - 1 / (n : ℝ))⌋₊ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP0 : (0 : ℝ) < P := (pow_pos (by positivity) _).trans_le hP
  let y := (P : ℝ) ^ (1 / (n : ℝ))
  have hy : 20 * (n : ℝ) ≤ y := by
    calc
      _ = ((20 * (n : ℝ)) ^ n) ^ (1 / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hn0.ne', Real.rpow_one]
      _ ≤ y := Real.rpow_le_rpow (by positivity) hP (by positivity)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfloor : 0 < ⌊y⌋₊ := Nat.floor_pos.mpr (by linarith)
  obtain ⟨p, hp, hpLower, hpUpper⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊y⌋₊ hfloor.ne'
  have hyP : y ≤ (p : ℝ) := by
    have h := Nat.lt_floor_add_one y
    have hp' : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast hpLower
    exact (show y < ((⌊y⌋₊ + 1 : ℕ) : ℝ) by exact_mod_cast h).le.trans hp'
  have hPBound : (p : ℝ) ≤ 2 * y := by
    exact (show (p : ℝ) ≤ 2 * (⌊y⌋₊ : ℝ) by exact_mod_cast hpUpper).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by norm_num))
  have hnp : n < p := by
    exact_mod_cast (show (n : ℝ) < p by linarith)
  refine ⟨p, hp, hnp, hyP, hPBound, fun x hx => ?_⟩
  apply Nat.le_floor
  have hPquot : (P : ℝ) / y = (P : ℝ) ^ (1 - 1 / (n : ℝ)) := by
    dsimp [y]
    rw [Real.rpow_sub hP0, Real.rpow_one]
  calc
    ((x / p : ℕ) : ℝ) ≤ (x : ℝ) / p := Nat.cast_div_le
    _ ≤ (P : ℝ) / p := div_le_div_of_nonneg_right (by exact_mod_cast hx) (by positivity)
    _ ≤ (P : ℝ) / y := div_le_div_of_nonneg_left hP0.le (by positivity) hyP
    _ = _ := hPquot

#print axioms zmod_esymm_eq

#print axioms pow_succ_add_of_sq_zero

end LeanLab.ExceptionalSet.Task736
