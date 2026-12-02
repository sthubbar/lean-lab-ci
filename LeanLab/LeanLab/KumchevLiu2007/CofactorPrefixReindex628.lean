/-
Kumchev and Liu 2007, arXiv 0801.0130.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.PrimeCofactorCase3628
import LeanLab.KumchevLiu2007.CofactorEnergyRank628

namespace LeanLab.KumchevLiu2007.BlockSplit628

open scoped BigOperators ArithmeticFunction
attribute [local instance] Classical.propDecidable

/-- P0088 page 15 display 52. The prime block is a filter of the divisors
of a positive integer. -/
theorem cofactorPrimes_eq_divisors (z Z M : ℝ) (n : ℕ) (hn : n ≠ 0) :
    cofactorPrimes z Z M n =
      n.divisors.filter (fun p : ℕ => p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z ∧
        M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M) := by
  ext p
  simp only [cofactorPrimes, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨_, h1, h2, h3, h4⟩, h5, h6⟩
    exact ⟨⟨h4, hn⟩, h1, h2, h3, h5, h6⟩
  · rintro ⟨⟨h4, _⟩, h1, h2, h3, h5, h6⟩
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h4), h1, h2, h3, h4⟩, h5, h6⟩

/-- P0088 page 12 Case 3. The divisor factors can be swapped when two
factors are summed over the divisors of one positive integer. -/
theorem cofactor_divisors_swap (n : ℕ) (F : ℕ → ℕ → ℂ) :
    (∑ p ∈ n.divisors, ∑ e ∈ (n / p).divisors, F p e) =
      ∑ e ∈ n.divisors, ∑ p ∈ (n / e).divisors, F p e := by
  have swap (p e : ℕ) :
      p ∈ n.divisors ∧ e ∈ (n / p).divisors → e ∈ n.divisors ∧ p ∈ (n / e).divisors := by
    rintro ⟨hp, he⟩
    obtain ⟨hpn, hn⟩ := Nat.mem_divisors.mp hp
    have hep := Nat.dvd_of_mem_divisors he
    have hen := hep.trans (Nat.div_dvd_of_dvd hpn)
    have hepos := Nat.pos_of_dvd_of_pos hen (Nat.pos_of_ne_zero hn)
    refine ⟨Nat.mem_divisors.mpr ⟨hen, hn⟩, Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
    · rw [Nat.dvd_div_iff_mul_dvd hen, mul_comm, ← Nat.dvd_div_iff_mul_dvd hpn]
      exact hep
    · exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hen) hepos).ne'
  rw [Finset.sum_comm' (s' := fun e => (n / e).divisors) (t' := n.divisors)]
  intro e p
  exact ⟨fun h => (swap e p h).symm, fun h => swap p e h.symm⟩

/-- P0088 page 12 Case 3. Move the prime from display 52 into the second
coefficient. For n equal to e times k, that coefficient counts primes
dividing k over f. -/
theorem cofactorPrefixWeight_reindex (z Z M D V R : ℝ) (n : ℕ) (hn : 0 < n) :
    cofactorPrefixWeight z Z M D V R n =
      cofactorPairWeight R (fun e k f =>
        cofactorPrefixPair z D V e f * ((cofactorPrimes z Z M (k / f)).card : ℂ)) n := by
  let P (p : ℕ) : Prop := p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z ∧
    M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M
  let Q (e : ℕ) : Prop := R ≤ (e : ℝ) ∧ (e : ℝ) < 2 * R
  let G : ℕ → ℕ → ℂ := cofactorPrefixPair z D V
  unfold cofactorPrefixWeight cofactorPairWeight
  rw [cofactorPrimes_eq_divisors z Z M n hn.ne']
  calc
    _ = ∑ p ∈ n.divisors, ∑ e ∈ (n / p).divisors,
        if P p ∧ Q e then ∑ f ∈ ((n / p) / e).divisors, G e f else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : P p
      · simp only [show p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z ∧
            M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M from hp, ite_true, hp, true_and]
        exact Finset.sum_filter _ _
      · simp only [show ¬ (p.Prime ∧ z ≤ (p : ℝ) ∧ (p : ℝ) < Z ∧
            M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M) from hp, ite_false, hp, false_and,
          Finset.sum_const_zero]
    _ = ∑ e ∈ n.divisors, ∑ p ∈ (n / e).divisors,
        if P p ∧ Q e then ∑ f ∈ ((n / p) / e).divisors, G e f else 0 :=
      cofactor_divisors_swap n _
    _ = ∑ e ∈ n.divisors.filter Q, ∑ p ∈ (n / e).divisors,
        if P p then ∑ f ∈ ((n / e) / p).divisors, G e f else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      change (∑ p ∈ (n / e).divisors, if P p ∧ Q e then
        ∑ f ∈ ((n / p) / e).divisors, G e f else 0) =
          if Q e then ∑ p ∈ (n / e).divisors,
            if P p then ∑ f ∈ ((n / e) / p).divisors, G e f else 0 else 0
      by_cases he : Q e
      · simp only [he, and_true, ite_true, Nat.div_div_eq_div_mul]
        simp only [mul_comm e]
      · simp [he]
    _ = ∑ e ∈ n.divisors.filter Q, ∑ f ∈ (n / e).divisors,
        ∑ p ∈ ((n / e) / f).divisors, if P p then G e f else 0 := by
      refine Finset.sum_congr rfl fun e _ => ?_
      calc
        _ = ∑ p ∈ (n / e).divisors, ∑ f ∈ ((n / e) / p).divisors,
            if P p then G e f else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases hp : P p <;> simp [hp]
        _ = _ := cofactor_divisors_swap (n / e) _
    _ = _ := by
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f hf => ?_
      have hfN := Nat.mem_divisors.mp hf
      have hf0 := Nat.pos_of_dvd_of_pos hfN.1 (Nat.pos_of_ne_zero hfN.2)
      have hq := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hfN.2) hfN.1) hf0
      dsimp only
      rw [cofactorPrimes_eq_divisors z Z M _ hq.ne', ← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- P0088 page 12 Case 3. A bounded coefficient on f and the prime
divisor count give a second coefficient bounded by the square of tau. -/
theorem cofactor_second_coefficient_bound (z Z M : ℝ) (k : ℕ) (w : ℕ → ℂ)
    (hw : ∀ f, ‖w f‖ ≤ 1) :
    ‖∑ f ∈ k.divisors, w f * ((cofactorPrimes z Z M (k / f)).card : ℂ)‖ ≤
      (k.divisors.card : ℝ) ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ f ∈ k.divisors, (k.divisors.card : ℝ) := by
      apply Finset.sum_le_sum
      intro f hf
      obtain ⟨hfk, hk⟩ := Nat.mem_divisors.mp hf
      have hk0 : 0 < k := Nat.pos_of_ne_zero hk
      have hf0 := Nat.pos_of_dvd_of_pos hfk hk0
      have hq := Nat.div_pos (Nat.le_of_dvd hk0 hfk) hf0
      have hsub : cofactorPrimes z Z M (k / f) ⊆ k.divisors := by
        rw [cofactorPrimes_eq_divisors _ _ _ _ hq.ne']
        exact (Finset.filter_subset _ _).trans
          (Nat.divisors_subset_of_dvd hk (Nat.div_dvd_of_dvd hfk))
      rw [norm_mul, Complex.norm_natCast]
      calc
        _ ≤ 1 * ((cofactorPrimes z Z M (k / f)).card : ℝ) :=
          mul_le_mul_of_nonneg_right (hw f) (by positivity)
        _ ≤ _ := by
          rw [one_mul]
          exact_mod_cast Finset.card_le_card hsub
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, pow_two]

end LeanLab.KumchevLiu2007.BlockSplit628
