/-
Split of the LEAF `upD52_leaf_gs_pair_big` of Prep1122UpD52SmallStep.lean, the pair part of
the second Buchstab step with Y^eps <= p1 p2, pages 47 to 50 of the source notes. The target is
the integrated bound 5.2; the proof on main reduces it to the well spaced sum bound on one
interval of length Y / (q Q) by `upD52_gbig_of_wellspaced`. That reduction is kept in the
assembly theorem, and the well spaced estimate is split by the sign of the t interval into two
LEAFs, one for the positive range and one for the negative range.

No new definition, no existing statement changed. The target file is not edited since this file
imports it.
-/
import LeanLab.BHP1997.Prep1122UpD52SmallStep
import LeanLab.BHP1997.PrimeSample905

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: the well spaced mean square bound for the pair coefficient `c` of
`upD52_leaf_gs_pair_big` on a positive interval [a, b] of length at most
x^(11/20 + eps) / (q * sieveQ eps x) inside [exp(log^(1/3) x), x^(11/20 + eps)]. This is the
one interval estimate from the remarks before Lemma 33 for the double prime polynomial over
p1 p2 with Y^eps <= p1 p2. Class HARD. -/
theorem upD52_spb_wellspaced_pos (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            ¬ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
          ∑ p2 ∈ (k / n / p).primeFactors.filter (fun p2 : ℕ =>
              (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ)) ∧
              (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ)),
            upperRough (k / n / p / p2) (p2 : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      (Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the well spaced mean square bound for the pair coefficient `c` of
`upD52_leaf_gs_pair_big` on a negative interval [a, b] of length at most
x^(11/20 + eps) / (q * sieveQ eps x) inside [-x^(11/20 + eps), -exp(log^(1/3) x)]. This is the
negative half of the one interval estimate from the remarks before Lemma 33.
CONDITIONAL on upD52_spb_wellspaced_pos, Theorem 4 and Lemma 9. -/
theorem upD52_spb_wellspaced_neg (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            ¬ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
          ∑ p2 ∈ (k / n / p).primeFactors.filter (fun p2 : ℕ =>
              (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ)) ∧
              (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ)),
            upperRough (k / n / p / p2) (p2 : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨C, hC⟩ := upD52_spb_wellspaced_pos h4 h9 hε hε8 a ha c hc A hA
  refine ⟨C, ?_⟩
  intro x hx q hq1 hqQ u v huv hlen hrange S hS hsep
  let S' := S.image fun t : ℝ => -t
  let g (t : ℝ) := ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) /
    (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hS' : ∀ t ∈ S', -v ≤ t ∧ t ≤ -u := by
    intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨neg_le_neg (hS b hb).2, neg_le_neg (hS b hb).1⟩
  have hsep' : ∀ t ∈ S', ∀ t' ∈ S', t ≠ t' → 1 ≤ |t - t'| := by
    intro t ht t' ht' hne
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp ht'
    have hne' : b ≠ b' := fun h => hne (congrArg Neg.neg h)
    rw [neg_sub_neg]
    exact hsep b' hb' b hb hne'.symm
  have hB := hC x hx q hq1 hqQ (-v) (-u) (neg_le_neg huv) (by linarith)
    ⟨by linarith [hrange.2], by linarith [hrange.1]⟩ S' hS' hsep'
  have hg (t : ℝ) : g (-t) = g t := by
    have hnorm := LowerSupply795.Recut888.norm_dirichlet_sum_neg_eq_star
      (c x) (rightInterval ε x) (1 : DirichletCharacter ℂ q) t
    simp only [star_one, Thm4.half] at hnorm
    simp only [g, hnorm]
  have he : ∑ t ∈ S', g t = ∑ t ∈ S, g t := by
    dsimp only [S']
    rw [Finset.sum_image (fun a _ b _ hab => neg_injective hab)]
    exact Finset.sum_congr rfl (fun t _ => hg t)
  change (∑ t ∈ S', g t) ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) at hB
  exact he ▸ hB


/-- The full well spaced bound for the pair coefficient `c`, obtained by choosing the positive
or the negative LEAF according to which range the interval [u, v] lies in. -/
theorem upD52_spb_wellspaced (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            ¬ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
          ∑ p2 ∈ (k / n / p).primeFactors.filter (fun p2 : ℕ =>
              (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ)) ∧
              (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ)),
            upperRough (k / n / p / p2) (p2 : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  rcases upD52_spb_wellspaced_pos h4 h9 hε hε8 a ha c hc A hA with ⟨C1, hC1⟩
  rcases upD52_spb_wellspaced_neg h4 h9 hε hε8 a ha c hc A hA with ⟨C2, hC2⟩
  refine ⟨max (max C1 C2) 1, fun x hx q hq1 hqQ u v huv hlen hrange S hS hsep => ?_⟩
  have hx12 : max C1 C2 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hC1x : C1 ≤ x := le_trans (le_max_left _ _) hx12
  have hC2x : C2 ≤ x := le_trans (le_max_right _ _) hx12
  have hX0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hL0 : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx1) _
  have hle1 : C1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      max (max C1 C2) 1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    apply mul_le_mul_of_nonneg_right _ hL0
    apply mul_le_mul_of_nonneg_right _ hX0
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hle2 : C2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
      max (max C1 C2) 1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    apply mul_le_mul_of_nonneg_right _ hL0
    apply mul_le_mul_of_nonneg_right _ hX0
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  rcases hrange with hpos | hneg
  · exact (hC1 x hC1x q hq1 hqQ u v huv hlen hpos S hS hsep).trans hle1
  · exact (hC2 x hC2x q hq1 hqQ u v huv hlen hneg S hS hsep).trans hle2

/-- Page 50 pair part of the second Buchstab step, exact statement of
`upD52_leaf_gs_pair_big`, PROVED from the two well spaced LEAFs through
`upD52_gbig_of_wellspaced`. -/
theorem upD52_leaf_gs_pair_big_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℝ)
    (hc : ∀ x k, c x k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            ¬ (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)),
          ∑ p2 ∈ (k / n / p).primeFactors.filter (fun p2 : ℕ =>
              (Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p2 : ℝ) ∧ (p2 : ℝ) < (p : ℝ)) ∧
              (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) * (p2 : ℝ)),
            upperRough (k / n / p / p2) (p2 : ℝ)) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      (∫ t in (-x ^ (11 / 20 + ε))..(-Real.exp (Real.log x ^ (1 / 3 : ℝ))),
          ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
        (∫ t in (Real.exp (Real.log x ^ (1 / 3 : ℝ)))..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x, (c x m : ℂ) *
              (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A) := by
  exact upD52_gbig_of_wellspaced c
    (upD52_spb_wellspaced h4 h9 hε hε8 a ha c hc)

end LeanLab.BHP1997.DecompC165d

