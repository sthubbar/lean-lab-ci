/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeCofactorDyadic628
import LeanLab.KumchevLiu2007.SPLIT_lemma34_case3_core

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Real Complex MeasureTheory Task556a Eq33RouteD
open scoped BigOperators ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- P0088 page 12 Case 3. The two squarefree factors are the prefix e and
the remaining factor f. The prefix ends before the threshold V, which the
next prime reaches. The other restrictions retain the dyadic divisor block. -/
noncomputable def cofactorPrefixPair (z D V : ℝ) (e f : ℕ) : ℂ :=
  if (Squarefree e ∧ Squarefree f ∧ (∀ r : ℕ, r.Prime → r ∣ e * f → (r : ℝ) < z) ∧
      (∀ r s : ℕ, r.Prime → s.Prime → r ∣ e → s ∣ f → s < r) ∧
      D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧ (e : ℝ) < V ∧
      ∃ r : ℕ, r.Prime ∧ r ∣ f ∧ V ≤ (e : ℝ) * r)
  then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ)
  else 0

/-- P0088 page 12 Case 3. The factorized coefficient with the prefix e
restricted to one dyadic block. The prime from display 52 stays outside
the prefix and its remaining factor. -/
noncomputable def cofactorPrefixWeight (z Z M D V R : ℝ) (n : ℕ) : ℂ :=
  ∑ p ∈ cofactorPrimes z Z M n,
    ∑ e ∈ (n / p).divisors.filter (fun e : ℕ => R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R),
      ∑ f ∈ ((n / p) / e).divisors, cofactorPrefixPair z D V e f

/-- P0088 page 12 Case 3. A nonzero coefficient forces the prefix to lie
between V divided by z and V. -/
theorem cofactorPrefixPair_range {z D V : ℝ} {e f : ℕ}
    (h : cofactorPrefixPair z D V e f ≠ 0) :
    V ≤ (e : ℝ) * z ∧ (e : ℝ) < V := by
  unfold cofactorPrefixPair at h
  split at h
  next hs =>
    obtain ⟨r, hr, hrf, hcross⟩ := hs.2.2.2.2.2.2.2
    have hrz := hs.2.2.1 r hr (hrf.trans (dvd_mul_left f e))
    exact ⟨hcross.trans (mul_le_mul_of_nonneg_left hrz.le (Nat.cast_nonneg _)),
      hs.2.2.2.2.2.2.1⟩
  next => exact (h rfl).elim

/-- P0088 page 12 Case 3. Expand the large divisor block using the
squarefree prefix factorization, then group the prefix by dyadic size. -/
theorem cofactorMoebiusWeight_eq_prefix (z Z M D V : ℝ) (J n : ℕ)
    (hV : 1 < V) (hVD : V ≤ D) (hn : n < 2 ^ J) :
    cofactorMoebiusWeight z Z M D n =
      ∑ j ∈ Finset.range J, cofactorPrefixWeight z Z M D V ((2 : ℝ) ^ j) n := by
  simp only [cofactorMoebiusWeight, cofactorPrefixWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hmem := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
  have hp' := hmem.2.1
  have hn0 : 0 < n := by
    have hp2 := hp'.two_le
    have hp_le := Finset.mem_range.mp hmem.1
    omega
  have hk : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn0 hmem.2.2.2.2) hp'.pos
  have eq :
      ((n / p).divisors.filter (fun d : ℕ => Squarefree d ∧
          ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < z)).filter
        (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D) =
      (((n / p).divisors.filter (fun d : ℕ =>
          ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < z)).filter
        (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D)).filter Squarefree := by
    ext d
    simp only [Finset.mem_filter]
    tauto
  have hsf :
      (∑ d ∈ ((n / p).divisors.filter (fun d : ℕ =>
          ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < z)).filter
        (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
      ∑ d ∈ ((n / p).divisors.filter (fun d : ℕ => Squarefree d ∧
          ∀ r : ℕ, r.Prime → r ∣ d → (r : ℝ) < z)).filter
        (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    rw [eq]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro d hd hnot
    have h := ArithmeticFunction.moebius_eq_zero_of_not_squarefree
      (fun hsf => hnot (Finset.mem_filter.mpr ⟨hd, hsf⟩))
    simp [h]
  rw [hsf, Eq33RouteD.Case3Core1122.moebius_block_case3_factor z V D hV hVD (n / p) hk.ne']
  exact dyadic_partition _ J _ fun e he =>
    let hed := Nat.dvd_of_mem_divisors he
    ⟨(Nat.pos_of_dvd_of_pos hed hk).ne',
      lt_of_le_of_lt ((Nat.le_of_dvd hk hed).trans (Nat.div_le_self _ _)) hn⟩

/-- P0088 page 12 Case 3. A prefix block below the lower threshold or
above the upper threshold contributes zero. -/
theorem cofactorPrefixWeight_eq_zero {z Z M D V P R : ℝ}
    (hz : 0 < z) (hP : P * z ≤ V) (hgap : 2 * R ≤ P ∨ V ≤ R) (n : ℕ) :
    cofactorPrefixWeight z Z M D V R n = 0 := by
  unfold cofactorPrefixWeight
  apply Finset.sum_eq_zero
  intro p _
  apply Finset.sum_eq_zero
  intro e he
  have heR := (Finset.mem_filter.mp he).2
  apply Finset.sum_eq_zero
  intro f _
  by_contra h
  have hr := cofactorPrefixPair_range h
  rcases hgap with hlow | hupper
  · have helow : (e : ℝ) < P := heR.2.trans_le hlow
    exact (not_lt_of_ge (hP.trans hr.1)) (mul_lt_mul_of_pos_right helow hz)
  · exact (not_lt_of_ge (hupper.trans heR.1)) hr.2

end LeanLab.KumchevLiu2007.BlockSplit628
