/-
FALSE. The leaf `leaf_c2_c3_third_term_supplied` of
`SPLIT_leaf_c2_c3_schedule_with_integrals` is refuted, conditional on its own cited
hypothesis `Thm4.Theorem4Paper`.

The statement is the same as `leaf_c2_c3_third_term_residual` of
`SPLIT_leaf_c2_c3_selected`, refuted in `FALSE_leaf_c2_c3_third_term_residual`;
the proof below is that refutation under this leaf's name.

The third leaf leaves `D6` and `z6` completely free. Taking `D6` true and `z6 = 0`,
the discarded depth-six sum at `x = k = 2^(6q)` is the number of ordered 7-tuples of
divisors of `k` with product `k`. This is at least `(q + 1)^6` by the explicit
injection `(b1, ..., b6) |-> (2^(6q - sum b), 2^b1, ..., 2^b6)`. Meanwhile every
piece of depth at most six has raw value at `k` at most `(q + 1)^j` for its depth
`j`, and odd depths are at most five, hence at most `(6q + 1)^5`. Since the sign of
an even-depth piece is positive and of an odd-depth piece negative, the total
negative mass of a supplied family of `J` pieces can absorb at most
`J * (6q + 1)^5`, which is smaller than `(q + 1)^6` for `q > J * 7^5`. The
statement of the leaf is not changed and this file does not use its proof.

Two theorems are stated. The core theorem is unconditional and uses no
hypothesis. The negation of the leaf needs an inhabitant of the leaf's own
hypothesis `Thm4.Theorem4Paper`; the lab proof of it used there rests on an open
sorry, so the negation of the leaf lists `sorryAx` in `#print axioms` while the
core theorem lists none.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_leaf_c2_c3_schedule_with_integrals
import LeanLab.BHP1997.DecompC165b

namespace LeanLab.BHP1997.P02Buchstab.Task915

open Classical Filter
open Decomp132 Decomp312c DecompC165b MinorantDefs1208 Regions1209
open LeanLab.BHP1997.Task308
open scoped BigOperators

private lemma roughIndicator_zero_q7211m228x (n : ℕ) : roughIndicator n 0 = 1 := by
  unfold roughIndicator
  simp

private lemma siftedWeight_mem_q7211m228x (n z : ℕ) :
    0 ≤ siftedWeight n z ∧ siftedWeight n z ≤ 1 := by
  unfold siftedWeight
  split_ifs <;> norm_num

private lemma piece_raw_nonneg_q7211m228x (j : ℕ)
    (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ)
    (x : ℝ) (k : ℕ) :
    0 ≤ piece j R z (fun _ n t => siftedWeight n ⌈t⌉₊) x k := by
  unfold piece
  apply Finset.sum_nonneg
  intro n hn
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun i _ => (siftedWeight_mem_q7211m228x _ _).1)
  · exact (siftedWeight_mem_q7211m228x _ _).1

private lemma piece_raw_le_pow_card_q7211m228x (j : ℕ)
    (R : ℝ → (Fin (j + 1) → ℕ) → Prop)
    (z : ℝ → (Fin (j + 1) → ℕ) → Fin (j + 1) → ℝ)
    (x : ℝ) {k : ℕ} (hk : k ≠ 0) :
    piece j R z (fun _ n t => siftedWeight n ⌈t⌉₊) x k ≤
      (((k.divisors.card : ℕ)) : ℝ) ^ j := by
  classical
  let S := (Fintype.piFinset fun _ : Fin (j + 1) => k.divisors).filter
    (fun n : Fin (j + 1) → ℕ => ∏ i, n i = k ∧ R x n)
  have hSmem : ∀ n ∈ S, ∀ i, n i ∈ k.divisors := by
    intro n hn i
    exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hn).1) i
  have hprod : ∀ n ∈ S, ∏ i, n i = k := by
    intro n hn
    exact (Finset.mem_filter.mp hn).2.1
  have hterm : ∀ n ∈ S,
      (∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i.castSucc⌉₊) *
        siftedWeight (n (Fin.last j)) ⌈z x n (Fin.last j)⌉₊ ≤ 1 := by
    intro n hn
    have h1 : (∏ i : Fin j, siftedWeight (n i.castSucc) ⌈z x n i.castSucc⌉₊) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => (siftedWeight_mem_q7211m228x _ _).1)
        (fun i _ => (siftedWeight_mem_q7211m228x _ _).2)
    have h2 : siftedWeight (n (Fin.last j)) ⌈z x n (Fin.last j)⌉₊ ≤ 1 :=
      (siftedWeight_mem_q7211m228x _ _).2
    have h0 : 0 ≤ siftedWeight (n (Fin.last j)) ⌈z x n (Fin.last j)⌉₊ :=
      (siftedWeight_mem_q7211m228x _ _).1
    calc
      _ ≤ 1 * 1 := mul_le_mul h1 h2 h0 zero_le_one
      _ = 1 := one_mul 1
  have hsum_le : piece j R z (fun _ n t => siftedWeight n ⌈t⌉₊) x k ≤ (S.card : ℝ) := by
    unfold piece
    change (∑ n ∈ S, _) ≤ (S.card : ℝ)
    calc
      _ ≤ ∑ _n ∈ S, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (S.card : ℝ) := by simp
  have hcard : S.card ≤ (k.divisors.card) ^ j := by
    let T := Fintype.piFinset fun _ : Fin j => k.divisors
    let g : (Fin (j + 1) → ℕ) → (Fin j → ℕ) := fun n i => n i.castSucc
    have hmap : Set.MapsTo g (S : Set (Fin (j + 1) → ℕ)) (T : Set (Fin j → ℕ)) := by
      intro n hn
      change g n ∈ T
      rw [Fintype.mem_piFinset]
      intro i
      exact hSmem n hn i.castSucc
    have hinj : Set.InjOn g (S : Set (Fin (j + 1) → ℕ)) := by
      intro n hn n' hn' hg
      funext i
      cases i using Fin.lastCases with
      | cast i => exact congrFun hg i
      | last =>
        have hpartial : (∏ i : Fin j, n i.castSucc) =
            (∏ i : Fin j, n' i.castSucc) := by
          apply Finset.prod_congr rfl
          intro i _
          exact congrFun hg i
        have hp0 : 0 < ∏ i : Fin j, n i.castSucc := by
          apply Finset.prod_pos
          intro i _
          exact Nat.pos_of_mem_divisors (hSmem n hn i.castSucc)
        have hnp := hprod n hn
        have hnp' := hprod n' hn'
        rw [Fin.prod_univ_castSucc] at hnp
        rw [Fin.prod_univ_castSucc] at hnp'
        rw [← hpartial] at hnp'
        exact Nat.mul_left_cancel hp0 (hnp.trans hnp'.symm)
    have hcardT : T.card = (k.divisors.card) ^ j :=
      Fintype.card_piFinset_const k.divisors j
    calc
      S.card ≤ T.card := Finset.card_le_card_of_injOn g hmap hinj
      _ = (k.divisors.card) ^ j := hcardT
  exact hsum_le.trans (by exact_mod_cast hcard)

private lemma card_divisors_two_pow_q7211m228x (r : ℕ) :
    (2 ^ r).divisors.card = r + 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two]
  simp

private lemma card_tuples_two_pow_six_ge_q7211m228x (q : ℕ) :
    (q + 1) ^ 6 ≤
      ((Fintype.piFinset fun _ : Fin 7 => (2 ^ (6 * q)).divisors).filter
        (fun n : Fin 7 → ℕ => ∏ i, n i = 2 ^ (6 * q))).card := by
  classical
  let k : ℕ := 2 ^ (6 * q)
  let S := (Fintype.piFinset fun _ : Fin 7 => k.divisors).filter
    (fun n : Fin 7 → ℕ => ∏ i, n i = k)
  let e : (Fin 6 → Fin (q + 1)) → Fin 7 → ℕ := fun b =>
    Fin.cons (6 * q - ∑ j : Fin 6, (b j : ℕ)) (fun j : Fin 6 => (b j : ℕ))
  let f : (Fin 6 → Fin (q + 1)) → (Fin 7 → ℕ) := fun b i => 2 ^ (e b i)
  have hsum_le : ∀ b : Fin 6 → Fin (q + 1),
      ∑ j : Fin 6, (b j : ℕ) ≤ 6 * q := by
    intro b
    calc
      ∑ j : Fin 6, (b j : ℕ) ≤ ∑ _j : Fin 6, q := by
        apply Finset.sum_le_sum
        intro j _
        have hlt := (b j).isLt
        omega
      _ = 6 * q := by simp
  have he_le : ∀ (b : Fin 6 → Fin (q + 1)) (i : Fin 7), e b i ≤ 6 * q := by
    intro b i
    cases i using Fin.cases with
    | zero => simp [e]
    | succ j =>
      have hlt := (b j).isLt
      have hq0 : q ≤ 6 * q := by omega
      simp [e]
      omega
  have he_sum : ∀ b : Fin 6 → Fin (q + 1), ∑ i : Fin 7, e b i = 6 * q := by
    intro b
    rw [Fin.sum_univ_succ]
    have h := hsum_le b
    simp [e, Nat.sub_add_cancel h]
  have hfS : ∀ b : Fin 6 → Fin (q + 1), f b ∈ S := by
    intro b
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro i
      rw [Nat.mem_divisors_prime_pow Nat.prime_two]
      exact ⟨e b i, he_le b i, rfl⟩
    · have hp : (∏ i : Fin 7, f b i) = 2 ^ (∑ i : Fin 7, e b i) := by
        calc
          (∏ i : Fin 7, f b i) =
              ∏ i ∈ (Finset.univ : Finset (Fin 7)), 2 ^ e b i := by simp [f]
          _ = 2 ^ ∑ i ∈ (Finset.univ : Finset (Fin 7)), e b i :=
              Finset.prod_pow_eq_pow_sum _ _ _
          _ = 2 ^ (∑ i : Fin 7, e b i) := by simp
      rw [hp, he_sum b]
  have hf_inj : Function.Injective f := by
    intro b b' hbb
    funext j
    apply Fin.ext
    have hpow : e b (Fin.succ j) = e b' (Fin.succ j) :=
      (Nat.pow_right_injective Nat.prime_two.two_le) (congrFun hbb (Fin.succ j))
    simpa [e] using hpow
  have hsub : (Finset.univ.image f) ⊆ S := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨b, _, rfl⟩ := hn
    exact hfS b
  have hcardimg : (Finset.univ.image f).card = (q + 1) ^ 6 := by
    rw [Finset.card_image_of_injective _ hf_inj]
    simp
  have hle := Finset.card_le_card hsub
  rw [hcardimg] at hle
  simpa [S, k] using hle

private lemma buchstabSum_six_true_zero_q7211m228x (x : ℝ) (k : ℕ) :
    buchstabSum 6 (fun _ : Fin 6 → ℝ => True)
        (fun _ _ => (0 : ℝ)) x k =
      (((Fintype.piFinset fun _ : Fin 7 => k.divisors).filter
        (fun n : Fin 7 → ℕ => ∏ i, n i = k)).card : ℝ) := by
  classical
  unfold buchstabSum
  simp [roughIndicator_zero_q7211m228x, show (-1 : ℝ) ^ 6 = 1 by norm_num]

private lemma lowerC3_two_pow_eq_zero_q7211m228x (x : ℝ) (r : ℕ) :
    lowerC3 x (2 ^ r) = 0 := by
  unfold lowerC3
  apply Finset.sum_eq_zero
  intro p hp
  have hp' := Finset.mem_filter.mp hp
  have hpprime : p.Prime := Nat.prime_of_mem_primesBelow hp'.1
  have hpdvd : p ∣ 2 ^ r := hp'.2.2
  have hp2 : p = 2 := by
    have h2 : p ∣ 2 := hpprime.dvd_of_dvd_pow hpdvd
    exact (Nat.prime_dvd_prime_iff_eq hpprime Nat.prime_two).mp h2
  apply Finset.sum_eq_zero
  intro q hq
  subst p
  have hempty : (2 : ℕ).primesBelow = ∅ := Nat.primesBelow_two
  simp [hempty] at hq

/-- The unconditional core of the refutation. The third term minus the
discarded depth six sum, with `D6` true and `z6` zero, is not supplied at
level one. No hypothesis enters this theorem. -/
theorem not_leaf_c2_c3_third_term_supplied_core_q7211m228x :
    ¬ Supplied 1 (fun x k => lowerC3 x k -
      buchstabSum 6 (fun _ : Fin 6 → ℝ => True) (fun _ _ => (0 : ℝ)) x k) := by
  intro hSupp
  obtain ⟨J, P, hgood, heq⟩ := hSupp
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp heq
  let q : ℕ := max (J * 7 ^ 5 + 1) (Nat.ceil X)
  let k : ℕ := 2 ^ (6 * q)
  have hq_ge : J * 7 ^ 5 < q := by
    dsimp [q]
    omega
  have hq_pos : 1 ≤ q := by
    dsimp [q]
    have : 0 < J * 7 ^ 5 + 1 := by positivity
    omega
  have hkX : X ≤ (k : ℝ) := by
    have hqceil : Nat.ceil X ≤ q := le_max_right _ _
    have hXle : X ≤ (Nat.ceil X : ℝ) := Nat.le_ceil X
    have hqle : (Nat.ceil X : ℝ) ≤ (q : ℝ) := by exact_mod_cast hqceil
    have hlt : q < k := by
      have h1 : q < 2 ^ q := Nat.lt_two_pow_self
      have h2 : 2 ^ q ≤ 2 ^ (6 * q) := by
        apply pow_le_pow_right₀ (show (1 : ℕ) ≤ 2 by norm_num)
        omega
      exact lt_of_lt_of_le h1 h2
    have hqk : (q : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.le_of_lt hlt
    linarith
  have hk_pos_nat : 0 < k := by
    dsimp [k]
    positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hmem : k ∈ Finset.Ioc ⌊(k : ℝ) - referenceWidth (k : ℝ)⌋₊ ⌊(k : ℝ)⌋₊ := by
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · have hk3_nat : 3 ≤ k := by
        dsimp [k]
        have hq6 : 6 ≤ 6 * q := by omega
        have hpow : (2 : ℕ) ^ 6 ≤ 2 ^ (6 * q) := by
          apply pow_le_pow_right₀ (show (1 : ℕ) ≤ 2 by norm_num)
          exact hq6
        norm_num at hpow
        omega
      have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3_nat
      have hW : 0 < referenceWidth (k : ℝ) := referenceWidth_pos hk_pos
      have hquarter := Decomp528a.referenceWidth_lt_quarter hk3
      have hnonneg : 0 ≤ (k : ℝ) - referenceWidth (k : ℝ) := by linarith
      have hfloor := Nat.floor_le hnonneg
      have hlt2 : ((⌊(k : ℝ) - referenceWidth (k : ℝ)⌋₊ : ℕ) : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast hlt2
    · simp
  have heval := hX (k : ℝ) hkX k hmem
  dsimp only at heval
  have hC3 : lowerC3 (k : ℝ) k = 0 := by
    simpa [k] using lowerC3_two_pow_eq_zero_q7211m228x (k : ℝ) (6 * q)
  have hbsum_eq : buchstabSum 6 (fun _ : Fin 6 → ℝ => True)
        (fun _ _ => (0 : ℝ)) (k : ℝ) k =
      (((Fintype.piFinset fun _ : Fin 7 => k.divisors).filter
        (fun n : Fin 7 → ℕ => ∏ i, n i = k)).card : ℝ) :=
    buchstabSum_six_true_zero_q7211m228x (k : ℝ) k
  have hcard_ge := card_tuples_two_pow_six_ge_q7211m228x q
  have hbsum_ge : (((q + 1) ^ 6 : ℕ) : ℝ) ≤
      buchstabSum 6 (fun _ : Fin 6 → ℝ => True)
        (fun _ _ => (0 : ℝ)) (k : ℝ) k := by
    rw [hbsum_eq]
    exact_mod_cast hcard_ge
  have hcard_nat : k.divisors.card = 6 * q + 1 := by
    simpa [k] using card_divisors_two_pow_q7211m228x (6 * q)
  have hraw_nonneg : ∀ i : Fin J, 0 ≤ (P i).raw (k : ℝ) k := by
    intro i
    simpa [Piece.raw] using
      piece_raw_nonneg_q7211m228x (P i).j (P i).R (P i).z (k : ℝ) k
  have hraw_odd : ∀ i : Fin J, Odd (P i).j →
      (P i).raw (k : ℝ) k ≤ ((6 * q + 1 : ℕ) : ℝ) ^ 5 := by
    intro i hi
    have hj6 : (P i).j ≤ 6 := (hgood i).1
    obtain ⟨m, hm⟩ := hi
    have hj5 : (P i).j ≤ 5 := by omega
    have hbase : (P i).raw (k : ℝ) k ≤
        (((k.divisors.card : ℕ)) : ℝ) ^ (P i).j := by
      simpa [Piece.raw] using
        piece_raw_le_pow_card_q7211m228x (P i).j (P i).R (P i).z (k : ℝ)
          (ne_of_gt hk_pos_nat)
    have hstep : (((k.divisors.card : ℕ)) : ℝ) ^ (P i).j ≤
        (((6 * q + 1 : ℕ)) : ℝ) ^ 5 := by
      rw [hcard_nat]
      apply pow_le_pow_right₀
      · have hpos : 1 ≤ 6 * q + 1 := by omega
        exact_mod_cast hpos
      · exact hj5
    exact hbase.trans hstep
  have hpt : ∀ i : Fin J,
      - ((-1 : ℝ) ^ (P i).j * (P i).raw (k : ℝ) k) ≤
        ((6 * q + 1 : ℕ) : ℝ) ^ 5 := by
    intro i
    by_cases heven : Even (P i).j
    · rw [heven.neg_one_pow, one_mul]
      have hnon := hraw_nonneg i
      have hM : (0 : ℝ) ≤ ((6 * q + 1 : ℕ) : ℝ) ^ 5 := by positivity
      linarith
    · have hodd : Odd (P i).j := Nat.not_even_iff_odd.mp heven
      rw [hodd.neg_one_pow]
      rw [neg_one_mul, neg_neg]
      exact hraw_odd i hodd
  have hsum_bound :
      ∑ i : Fin J, - ((-1 : ℝ) ^ (P i).j * (P i).raw (k : ℝ) k) ≤
        (J : ℝ) * ((6 * q + 1 : ℕ) : ℝ) ^ 5 := by
    calc
      _ ≤ ∑ _i : Fin J, ((6 * q + 1 : ℕ) : ℝ) ^ 5 :=
        Finset.sum_le_sum (fun i _ => hpt i)
      _ = (J : ℝ) * ((6 * q + 1 : ℕ) : ℝ) ^ 5 := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have heq2 : - (∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw (k : ℝ) k) =
      buchstabSum 6 (fun _ : Fin 6 → ℝ => True)
        (fun _ _ => (0 : ℝ)) (k : ℝ) k := by
    rw [hC3] at heval
    linarith
  have hmain : (((q + 1) ^ 6 : ℕ) : ℝ) ≤
      (J : ℝ) * ((6 * q + 1 : ℕ) : ℝ) ^ 5 := by
    calc
      (((q + 1) ^ 6 : ℕ) : ℝ) ≤
          buchstabSum 6 (fun _ : Fin 6 → ℝ => True)
            (fun _ _ => (0 : ℝ)) (k : ℝ) k := hbsum_ge
      _ = - (∑ i : Fin J, (-1 : ℝ) ^ (P i).j * (P i).raw (k : ℝ) k) := heq2.symm
      _ = ∑ i : Fin J, - ((-1 : ℝ) ^ (P i).j * (P i).raw (k : ℝ) k) := by
        rw [Finset.sum_neg_distrib]
      _ ≤ (J : ℝ) * ((6 * q + 1 : ℕ) : ℝ) ^ 5 := hsum_bound
  have hJ_bound : (J : ℝ) * ((6 * q + 1 : ℕ) : ℝ) ^ 5 <
      (((q + 1) ^ 6 : ℕ) : ℝ) := by
    have h1 : ((6 * q + 1 : ℕ) : ℝ) ≤ ((7 * q : ℕ) : ℝ) := by
      exact_mod_cast (show 6 * q + 1 ≤ 7 * q by omega)
    have h2 : ((6 * q + 1 : ℕ) : ℝ) ^ 5 ≤ ((7 * q : ℕ) : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) h1 5
    have h3 : ((7 * q : ℕ) : ℝ) = 7 * (q : ℝ) := by push_cast; ring
    have h2' : ((6 * q + 1 : ℕ) : ℝ) ^ 5 ≤ (7 : ℝ) ^ 5 * (q : ℝ) ^ 5 := by
      calc
        _ ≤ ((7 * q : ℕ) : ℝ) ^ 5 := h2
        _ = (7 * (q : ℝ)) ^ 5 := by rw [h3]
        _ = (7 : ℝ) ^ 5 * (q : ℝ) ^ 5 := by ring
    have hqJ : (J : ℝ) * (7 : ℝ) ^ 5 < (q : ℝ) := by
      have hcast : (((J * 7 ^ 5 : ℕ)) : ℝ) < (q : ℝ) := by exact_mod_cast hq_ge
      have hnorm : (((J * 7 ^ 5 : ℕ)) : ℝ) = (J : ℝ) * (7 : ℝ) ^ 5 := by
        push_cast
        ring
      rwa [hnorm] at hcast
    have hqposR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hq5pos : 0 < (q : ℝ) ^ 5 := by positivity
    have h6 : (J : ℝ) * (7 : ℝ) ^ 5 * (q : ℝ) ^ 5 < (q : ℝ) ^ 6 := by
      calc
        (J : ℝ) * (7 : ℝ) ^ 5 * (q : ℝ) ^ 5 =
            ((J : ℝ) * (7 : ℝ) ^ 5) * (q : ℝ) ^ 5 := by ring
        _ < (q : ℝ) * (q : ℝ) ^ 5 :=
            mul_lt_mul_of_pos_right hqJ hq5pos
        _ = (q : ℝ) ^ 6 := by ring
    have hqplus : (q : ℝ) < (((q + 1 : ℕ)) : ℝ) := by
      have : q < q + 1 := by omega
      exact_mod_cast this
    have h6' : (q : ℝ) ^ 6 < (((q + 1) ^ 6 : ℕ) : ℝ) := by
      have hcast : (((q + 1 : ℕ)) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
      have hlt := pow_lt_pow_left₀ (a := (q : ℝ)) (b := (((q + 1 : ℕ)) : ℝ))
        hqplus (by positivity) (show (6 : ℕ) ≠ 0 by norm_num)
      rw [hcast] at hlt
      push_cast
      exact hlt
    calc
      (J : ℝ) * ((6 * q + 1 : ℕ) : ℝ) ^ 5
          ≤ (J : ℝ) * ((7 : ℝ) ^ 5 * (q : ℝ) ^ 5) :=
            mul_le_mul_of_nonneg_left h2' (Nat.cast_nonneg J)
      _ = (J : ℝ) * (7 : ℝ) ^ 5 * (q : ℝ) ^ 5 := by ring
      _ < (q : ℝ) ^ 6 := h6
      _ < (((q + 1) ^ 6 : ℕ) : ℝ) := h6'
  exact not_lt_of_ge hmain hJ_bound

/-- The leaf as stated is refuted, conditional on its own cited hypothesis
`Thm4.Theorem4Paper`. The lab proof of that hypothesis named below rests on an
open sorry, so this theorem inherits `sorryAx` while the core theorem above
does not. -/
theorem not_leaf_c2_c3_third_term_supplied :
    ¬ (type_of% @leaf_c2_c3_third_term_supplied) := by
  intro H
  refine not_leaf_c2_c3_third_term_supplied_core_q7211m228x ?_
  exact H (LeanLab.BHP1997.DecompC165b.section3_mean_values) one_pos
    (D6 := fun _ => True) (z6 := fun _ _ => (0 : ℝ))

end LeanLab.BHP1997.P02Buchstab.Task915
