/-
P0069 Baker Harman Pintz 1997, page 49 Lemma 34 and page 51, "We may decompose once more":
display 5.2 of page 43, full sum over J, for the three prime sieve family
`Σ_{p1 p2 p3 n4 = m} ψ(n4, Z^c1)` of the lab decomposition. CLOUD S5, burst fable-20261129,
step m1-lemma34, second file, stacked on Fable1129M1Lemma34.lean.

Here the lab range is `p1 p2 p3 ≤ Z^(1/2 + θ2/4 - 2ε)` with `Z = 4Y`, a constant factor above
the range `n ≤ Y^(1/2 + θ2/4 - 2ε)` of Lemma 34. This file states ONE LEAF,
`leaf_lemma34_range_shift`, for the window between the two ranges, and PROVES
`full52_kept_D_three_sieve` from it and `Fable1129M1Lemma34.lemma34_baseZ`.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129M1Lemma34

namespace LeanLab.BHP1997.Fable1129M1Lemma34Three
open Classical Complex Decomp132 DecompC165b DecompC165d LowerShortC165 DQLeaf518Split
open Lower52Add1124 Fable1129M1Kept Fable1129M1Lemma34
open scoped BigOperators
open MeasureTheory

/-- LEAF: P0069 page 49, Lemma 34, for the terms with `n` in the window
`Y^(1/2 + θ2/4 - 2ε) < n ≤ Z^(1/2 + θ2/4 - 2ε)`, `Z = 4Y`, sieve bound `Z^c1`. Class HARD.
Conclusion 5.2 of page 43, principal character, full sum. The window is a constant factor
wide; the proof of Lemma 34 uses the range of n only through Lemma 30, whose condition 5.5 on
page 44 is the order bound `N ≪ Y^(1/2 + θ2/4 - ε)`, and the iteration bound of page 50.
`(a_n)` satisfies 3.1 as in `upD52_lemma34_52`. CONDITIONAL on the cited Theorem 4 and
Lemma 9. -/
theorem leaf_lemma34_range_shift (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) < (n : ℝ) ∧
          (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n)
          (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) :
    Full52Paper ε c := by
  sorry

/-- P0069 page 49, Lemma 34 in the lab normalization: sieve bound `Z^c1` and range
`n ≤ Z^(1/2 + θ2/4 - 2ε)`, `Z = 4Y`. PROVED from `Fable1129M1Lemma34.lemma34_baseZ` and
`leaf_lemma34_range_shift`. CONDITIONAL ON the two LEAFs `leaf_lemma34_base_shift`,
`leaf_lemma34_range_shift` and the open leaves of `upD52_lemma34_52`. -/
theorem lemma34_baseZ_wide (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (b : ℝ → ℕ → ℝ)
    (hb : ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ k ∈ rightInterval ε x,
      b x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * upperRough (k / n)
          (scaleZ ε x ^ ((1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - ε))) :
    Full52Paper ε b := by
  have h1 := lemma34_baseZ h4 h9 hε hε8 a ha _ ⟨0, fun _ _ _ _ => rfl⟩
  have h2 := leaf_lemma34_range_shift h4 h9 hε hε8 a ha _ (fun _ _ => rfl)
  refine full52_congr (full52_add h1 h2) ?_
  obtain ⟨X, hX⟩ := hb
  refine ⟨max X 1, fun x hx k hk => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hYZ : (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) ≤
      scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε) := by
    unfold scaleZ shortY
    exact Real.rpow_le_rpow hY0 (by linarith) (by norm_num; linarith)
  rw [hX x (le_trans (le_max_left _ _) hx) k hk]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h1 : (n : ℝ) ≤
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
  · have h2 := h1.trans hYZ
    rw [if_pos h1, if_pos h2, if_neg (by rintro ⟨h, -⟩; exact absurd h (not_lt.mpr h1)),
      add_zero]
  · by_cases h2 : (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
    · rw [if_neg h1, if_pos h2, if_pos ⟨not_le.mp h1, h2⟩, zero_add]
    · rw [if_neg h1, if_neg h2, if_neg (by rintro ⟨-, h⟩; exact h2 h), add_zero]

/-- Page 51, "We may decompose once more": the coefficient `a_n` of Lemma 34 for the three
prime sum, the number of ways to write `n = p1 p2 p3` with primes `p3 < p2 < p1` and
`(β1, β2, β3)` in a region `P`. -/
noncomputable def tripleCount (P : ℝ → ℝ → ℝ → Prop) (ε x : ℝ) (n : ℕ) : ℝ :=
  ∑ p1 ∈ n.divisors, ∑ p2 ∈ n.divisors, ∑ p3 ∈ n.divisors,
    if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 = n ∧
        P (expo ε x p1) (expo ε x p2) (expo ε x p3)
    then 1 else 0

/-- 3.1 on page 9 for `tripleCount`: it is at most `τ(n)^3`. -/
theorem tripleCount_abs_le (P : ℝ → ℝ → ℝ → Prop) (ε x : ℝ) (n : ℕ) :
    |tripleCount P ε x n| ≤ 1 * ((n.divisors.card : ℕ) : ℝ) ^ (3 : ℝ) := by
  unfold tripleCount
  have h3 : ∀ p1 p2 : ℕ, |∑ p3 ∈ n.divisors,
      (if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 = n ∧
        P (expo ε x p1) (expo ε x p2) (expo ε x p3) then (1 : ℝ) else 0)| ≤
      (n.divisors.card : ℝ) := by
    intro p1 p2
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ p3 ∈ n.divisors, |(if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧
        p1 * p2 * p3 = n ∧ P (expo ε x p1) (expo ε x p2) (expo ε x p3)
        then (1 : ℝ) else 0)| ≤ 1 := by
      intro p3 _
      split_ifs <;> simp
    simpa using Finset.sum_le_sum this
  have h2 : ∀ p1 : ℕ, |∑ p2 ∈ n.divisors, ∑ p3 ∈ n.divisors,
      (if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 = n ∧
        P (expo ε x p1) (expo ε x p2) (expo ε x p3) then (1 : ℝ) else 0)| ≤
      (n.divisors.card : ℝ) * (n.divisors.card : ℝ) := by
    intro p1
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun p2 _ => h3 p1 p2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun p1 _ => h2 p1).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, one_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  exact le_of_eq (by ring)

/-- A sum over the divisors of `n` extends to the divisors of a multiple `m` when the summand
vanishes off the divisors of `n`. Bookkeeping for the reindexing on page 51. -/
theorem sum_divisors_ext {m n : ℕ} (hm : m ≠ 0) (hnm : n ∣ m) (F : ℕ → ℝ)
    (hF : ∀ p, ¬ p ∣ n → F p = 0) : ∑ p ∈ n.divisors, F p = ∑ p ∈ m.divisors, F p := by
  have hn0 : n ≠ 0 := fun h => hm (by simpa [h] using hnm)
  exact Finset.sum_subset (Nat.divisors_subset_of_dvd hm hnm)
    (fun p _ hp => hF p (fun h => hp (Nat.mem_divisors.mpr ⟨h, hn0⟩)))

/-- Page 51, the reindexing `p1 p2 p3 n4 = m` as `n n4 = m` with `n = p1 p2 p3`: the three
prime sieve sum is the Lemma 34 convolution of `tripleCount` with `ψ(., w)`. -/
theorem threeSieve_eq_convolution (P : ℝ → ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) (hm : m ≠ 0) :
    threeSieve P ε x m = ∑ n ∈ m.divisors, tripleCount P ε x n *
      upperRough (m / n) (scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)) := by
  set w := scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε) with hw
  have hext : ∀ n ∈ m.divisors, tripleCount P ε x n =
      ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 = n ∧
          P (expo ε x p1) (expo ε x p2) (expo ε x p3)
        then (1 : ℝ) else 0 := by
    intro n hn
    have hnm : n ∣ m := Nat.dvd_of_mem_divisors hn
    unfold tripleCount
    rw [sum_divisors_ext hm hnm _ (fun p1 hp1 => Finset.sum_eq_zero fun p2 _ =>
      Finset.sum_eq_zero fun p3 _ => if_neg (by
        rintro ⟨-, -, -, -, -, h, -⟩
        exact hp1 ⟨p2 * p3, by rw [← h]; ring⟩))]
    refine Finset.sum_congr rfl fun p1 _ => ?_
    rw [sum_divisors_ext hm hnm _ (fun p2 hp2 =>
      Finset.sum_eq_zero fun p3 _ => if_neg (by
        rintro ⟨-, -, -, -, -, h, -⟩
        exact hp2 ⟨p1 * p3, by rw [← h]; ring⟩))]
    refine Finset.sum_congr rfl fun p2 _ => ?_
    exact sum_divisors_ext hm hnm _ (fun p3 hp3 => if_neg (by
        rintro ⟨-, -, -, -, -, h, -⟩
        exact hp3 ⟨p1 * p2, by rw [← h]; ring⟩))
  rw [Finset.sum_congr rfl fun n hn => by rw [hext n hn]]
  simp_rw [Finset.sum_mul]
  symm
  refine Finset.sum_comm.trans ?_
  unfold threeSieve
  refine Finset.sum_congr rfl fun p1 _ => ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun p2 _ => ?_
  refine Finset.sum_comm.trans ?_
  refine Finset.sum_congr rfl fun p3 _ => ?_
  rw [← hw]
  by_cases hd : p1 * p2 * p3 ∣ m
  · rw [Finset.sum_eq_single_of_mem (p1 * p2 * p3) (Nat.mem_divisors.mpr ⟨hd, hm⟩)]
    · by_cases hc : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧
          P (expo ε x p1) (expo ε x p2) (expo ε x p3)
      · obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
        rw [if_pos ⟨c1, c2, c3, c4, c5, rfl, c6⟩, if_pos ⟨c1, c2, c3, c4, c5, hd, c6⟩, one_mul]
      · rw [if_neg (by rintro ⟨c1, c2, c3, c4, c5, -, c6⟩; exact hc ⟨c1, c2, c3, c4, c5, c6⟩),
          if_neg (by rintro ⟨c1, c2, c3, c4, c5, -, c6⟩; exact hc ⟨c1, c2, c3, c4, c5, c6⟩),
          zero_mul]
    · intro n _ hne
      rw [if_neg (by rintro ⟨-, -, -, -, -, h, -⟩; exact hne h.symm), zero_mul]
  · rw [if_neg (by rintro ⟨-, -, -, -, -, h, -⟩; exact hd h)]
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [if_neg (by rintro ⟨-, -, -, -, -, h, -⟩; exact hd (h ▸ Nat.dvd_of_mem_divisors hn)),
      zero_mul]

/-- Page 51, "We may decompose once more if p1 p2 p3 ≤ Y^(1/2 + θ2/4 - 2ε)", in the lab's base
Z: `tripleCount` over that region vanishes outside `n ≤ Z^(1/2 + θ2/4 - 2ε)`, for `x ≥ 1`. -/
theorem tripleCount_eq_zero {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : 1 ≤ x)
    (Q : ℝ → ℝ → Prop) (n : ℕ)
    (hn : ¬ (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)) :
    tripleCount (fun a b c => Q a b ∧ (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧
      a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε x n = 0 := by
  have hZ1 : 1 < scaleZ ε x := by
    unfold scaleZ shortY
    have : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
    linarith
  have hZ0 : 0 < scaleZ ε x := by linarith
  have hLZ0 : 0 < Real.log (scaleZ ε x) := Real.log_pos hZ1
  unfold tripleCount
  refine Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun p2 _ =>
    Finset.sum_eq_zero fun p3 _ => ?_
  rw [if_neg]
  rintro ⟨hp1, hp2, hp3, -, -, hprod, -, -, hsum⟩
  apply hn
  have hp1r : (0 : ℝ) < p1 := by exact_mod_cast hp1.pos
  have hp2r : (0 : ℝ) < p2 := by exact_mod_cast hp2.pos
  have hp3r : (0 : ℝ) < p3 := by exact_mod_cast hp3.pos
  have hnr : (n : ℝ) = (p1 : ℝ) * (p2 : ℝ) * (p3 : ℝ) := by rw [← hprod]; push_cast; ring
  have e1 : Real.log p1 = expo ε x p1 * Real.log (scaleZ ε x) := by
    unfold expo; rw [div_mul_cancel₀ _ hLZ0.ne']
  have e2 : Real.log p2 = expo ε x p2 * Real.log (scaleZ ε x) := by
    unfold expo; rw [div_mul_cancel₀ _ hLZ0.ne']
  have e3 : Real.log p3 = expo ε x p3 * Real.log (scaleZ ε x) := by
    unfold expo; rw [div_mul_cancel₀ _ hLZ0.ne']
  rw [hnr, ← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hZ0 _),
    Real.log_rpow hZ0, Real.log_mul (by positivity) hp3r.ne',
    Real.log_mul hp1r.ne' hp2r.ne', e1, e2, e3]
  have := mul_le_mul_of_nonneg_right hsum hLZ0.le
  linarith

/-- P0069 page 51, the second decomposition of the D part of display 5.15, with page 49
Lemma 34 for `a_n` the number of `n = p1 p2 p3`: display 5.2, full sum, for
`Σ ψ(m/(p1 p2 p3), Z^c1)` over D with `β1 + β2 + β3 ≤ 1/2 + θ2/4 - 2ε`. The full sum form of
`Fable1129M1Kept.leaf_kept_D_three_sieve`. PROVED from `lemma34_baseZ_wide`; CONDITIONAL ON
`leaf_lemma34_base_shift`, `leaf_lemma34_range_shift` and the open leaves of
`upD52_lemma34_52`. -/
theorem full52_kept_D_three_sieve (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    Full52Paper ε (threeSieve (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) := by
  have key := fun (x : ℝ) (hx : 1 ≤ x) (n : ℕ) hn =>
    tripleCount_eq_zero hε hx (fun a b => pairBase ε a b ∧ regionD ε a b) n hn
  simp only [and_assoc] at key
  refine lemma34_baseZ_wide h4 h9 hε hε8
    (tripleCount (fun a b c => pairBase ε a b ∧ regionD ε a b ∧
      (1+7*(2*(1/16-1/10^5)))/15-ε ≤ c ∧ a+b+c ≤ 1/2+(2*(1/16-1/10^5))/4-2*ε) ε) (B := 3)
    ⟨1, fun x n => tripleCount_abs_le _ ε x n⟩ _ ⟨1, fun x hx k hk => ?_⟩
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Ioc.mp hk).1
    omega
  rw [threeSieve_eq_convolution _ ε x k hk0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hQ : (n : ℝ) ≤ scaleZ ε x ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)
  · rw [if_pos hQ]
  · rw [if_neg hQ, key x hx n hQ, zero_mul]

/-- Page 51: a three prime sieve sum is at most the cube of the number of prime factors
of m. -/
theorem threeSieve_abs_le (P : ℝ → ℝ → ℝ → Prop) (ε x : ℝ) (m : ℕ) (hm : m ≠ 0) :
    |threeSieve P ε x m| ≤ (m.primeFactors.card : ℝ) ^ 3 := by
  unfold threeSieve
  set w := scaleZ ε x ^ ((1+7*(2*(1/16-1/10^5)))/15-ε)
  set S := ∑ p ∈ m.divisors, if p ∈ m.primeFactors then (1 : ℝ) else 0 with hS
  have hI : S ≤ (m.primeFactors.card : ℝ) := by
    rw [hS, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right
  have hI0 : (0 : ℝ) ≤ S := Finset.sum_nonneg fun p _ => by split_ifs <;> simp
  have hterm : ∀ p1 p2 p3 : ℕ,
      |(if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          P (expo ε x p1) (expo ε x p2) (expo ε x p3)
        then upperRough (m / (p1 * p2 * p3)) w else 0)| ≤
      (if p1 ∈ m.primeFactors then (1 : ℝ) else 0) *
        ((if p2 ∈ m.primeFactors then (1 : ℝ) else 0) *
          (if p3 ∈ m.primeFactors then (1 : ℝ) else 0)) := by
    intro p1 p2 p3
    by_cases hc : p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
        P (expo ε x p1) (expo ε x p2) (expo ε x p3)
    · have hp1 := hc.1
      have hp2 := hc.2.1
      have hp3 := hc.2.2.1
      have hd := hc.2.2.2.2.2.1
      rw [if_pos hc,
        if_pos (Nat.mem_primeFactors.mpr ⟨hp1, (Dvd.intro (p2 * p3) (by ring)).trans hd, hm⟩),
        if_pos (Nat.mem_primeFactors.mpr ⟨hp2, (Dvd.intro (p1 * p3) (by ring)).trans hd, hm⟩),
        if_pos (Nat.mem_primeFactors.mpr ⟨hp3, (Dvd.intro_left (p1 * p2) rfl).trans hd, hm⟩)]
      unfold upperRough
      split_ifs <;> simp
    · rw [if_neg hc]
      split_ifs <;> simp
  have hsum : (∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
      (if p1 ∈ m.primeFactors then (1 : ℝ) else 0) *
        ((if p2 ∈ m.primeFactors then (1 : ℝ) else 0) *
          (if p3 ∈ m.primeFactors then (1 : ℝ) else 0))) = S * (S * S) := by
    simp_rw [← Finset.mul_sum]
    have h2 : (∑ i ∈ m.divisors, (if i ∈ m.primeFactors then (1 : ℝ) else 0) * S) = S * S :=
      (Finset.sum_mul m.divisors (fun i => if i ∈ m.primeFactors then (1 : ℝ) else 0) S).symm
    rw [← hS, h2]
    exact (Finset.sum_mul m.divisors (fun i => if i ∈ m.primeFactors then (1 : ℝ) else 0)
      (S * S)).symm
  calc |∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
        if p1.Prime ∧ p2.Prime ∧ p3.Prime ∧ p2 < p1 ∧ p3 < p2 ∧ p1 * p2 * p3 ∣ m ∧
          P (expo ε x p1) (expo ε x p2) (expo ε x p3)
        then upperRough (m / (p1 * p2 * p3)) w else 0|
      ≤ ∑ p1 ∈ m.divisors, ∑ p2 ∈ m.divisors, ∑ p3 ∈ m.divisors,
          (if p1 ∈ m.primeFactors then (1 : ℝ) else 0) *
            ((if p2 ∈ m.primeFactors then (1 : ℝ) else 0) *
              (if p3 ∈ m.primeFactors then (1 : ℝ) else 0)) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p1 _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p2 _ =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p3 _ =>
              hterm p1 p2 p3)))
    _ = S ^ 3 := by rw [hsum]; ring
    _ ≤ (m.primeFactors.card : ℝ) ^ 3 := pow_le_pow_left₀ hI0 hI 3

/-- Page 43, the size condition of Lemma 29 for a three prime sieve sum of page 51, in the
shape `|b(m)| ≤ C L^B` on J for large x, with `B = 3`. -/
theorem threeSieve_logBounded (P : ℝ → ℝ → ℝ → Prop) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ m ∈ rightInterval ε x,
      |threeSieve P ε x m| ≤ C * Real.log x ^ (3 : ℝ) := by
  refine ⟨27, fun x hx m hm => ?_⟩
  have hm0 : m ≠ 0 := by
    have := (Finset.mem_Ioc.mp hm).1
    omega
  have hc := card_primeFactors_le_three_log hε hε8 (by linarith : (3 : ℝ) ≤ x) hm
  have hcard : (0 : ℝ) ≤ (m.primeFactors.card : ℝ) := Nat.cast_nonneg _
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine (threeSieve_abs_le P ε x m hm0).trans ((pow_le_pow_left₀ hcard hc 3).trans ?_)
  exact le_of_eq (by ring)

end LeanLab.BHP1997.Fable1129M1Lemma34Three
