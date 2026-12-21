/- AI wrote this Lean code. Bordignon and Starichkova, journal Theorem 3 and
   Corollary 1, p. 1214, and Section 5.5, p. 1241. Goldbach is open. -/
import LeanLab.BS2022GRH.ChenThresholdGRH

namespace LeanLab.BS2022GRH

open Finset Real ChenThresholdGRH

/-- Journal Theorem 3, p. 1214. Section 5.5 includes the contribution of one.
The printed singular series is half the lab value `UNfull`. -/
def JournalTheorem3 : Prop :=
  GRH → ∀ n : ℕ, Even n → exp (exp 14) < (n : ℝ) →
    4e-3 * (UNfull n / 2) * (n : ℝ) / log (n : ℝ) ^ 2 < LeanLab.ChenExplicit.chenCount n

/-- The printed normalization in journal Theorem 3, p. 1214. -/
theorem journal_singular_series_eq (n : ℕ) :
    UNfull n / 2 = exp (-eulerMascheroniConstant) * LeanLab.ChenExplicit.twinC * UN n := by
  rw [UNfull_eq]
  ring

/-- The domain of journal Theorem 3 contains an even integer. -/
theorem journal_theorem3_range_nonempty :
    ∃ n : ℕ, Even n ∧ exp (exp 14) < (n : ℝ) := by
  refine ⟨2 * ⌈exp (exp 14)⌉₊, even_two_mul _, ?_⟩
  push_cast
  linarith [Nat.le_ceil (exp (exp 14)), exp_pos (exp 14)]

/-- The factors counted in Section 5.5 are one, a prime, or a product of two primes. -/
private theorem one_or_p2_of_atMostTwo {m : ℕ} (h : Nat.IsAtMostAlmostPrime 2 m) :
    m = 1 ∨ U7153.IsP2 m := by
  have hlen : m.primeFactorsList.length ≤ 2 := by
    simpa only [← ArithmeticFunction.cardFactors_apply] using h.2
  generalize hL : m.primeFactorsList = l at hlen
  have hprod : l.prod = m := hL ▸ Nat.prod_primeFactorsList h.1
  have hp (p : ℕ) (hm : p ∈ l) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (hL.symm ▸ hm)
  rcases l with _ | ⟨a, l⟩
  · left
    simpa using hprod.symm
  · right
    rcases l with _ | ⟨b, l⟩
    · left
      have ha := hp a (by simp)
      rwa [show m = a by simpa using hprod.symm]
    · rcases l with _ | ⟨c, l⟩
      · exact Or.inr ⟨a, b, hp a (by simp), hp b (by simp), by simpa using hprod.symm⟩
      · simp only [List.length_cons] at hlen
        omega

/-- The exact comparison of the two representation counts in Section 5.5. -/
theorem journal_section55_count (n : ℕ) :
    (LeanLab.ChenExplicit.chenCount n : ℝ) - √(n : ℝ) - 1 ≤ pi2' n := by
  classical
  let S := (range n).filter (fun p => p.Prime ∧ Nat.IsAtMostAlmostPrime 2 (n - p))
  let T := (range n).filter (fun p => p.Prime ∧ U7153.IsP2 (n - p) ∧ Squarefree (n - p))
  let U := S \ T
  have hsub : S ⊆ T ∪ U := by
    intro p hp
    by_cases hpT : p ∈ T
    · exact mem_union_left U hpT
    · exact mem_union_right T (mem_sdiff.mpr ⟨hp, hpT⟩)
  have hsplit : S.card ≤ T.card + U.card :=
    (card_le_card hsub).trans (card_union_le T U)
  have hsquare (p : ℕ) (hp : p ∈ U) : p < n ∧ ∃ q : ℕ, 0 < q ∧ n - p = q * q := by
    obtain ⟨hpS, hpT⟩ := mem_sdiff.mp hp
    obtain ⟨hpn, hprime, hp2⟩ := mem_filter.mp hpS
    refine ⟨mem_range.mp hpn, ?_⟩
    rcases one_or_p2_of_atMostTwo hp2 with hone | hp2
    · exact ⟨1, by decide, by simpa using hone⟩
    · have hns : ¬ Squarefree (n - p) := fun hs =>
        hpT (mem_filter.mpr ⟨hpn, hprime, hp2, hs⟩)
      obtain ⟨q, hq, heq⟩ := sq_of_P2_not_sqfree hp2 hns
      exact ⟨q, hq.pos, heq⟩
  have hremoved : U.card ≤ Nat.sqrt n := by
    calc
      _ ≤ (Icc 1 (Nat.sqrt n)).card := by
        apply card_le_card_of_injOn (fun p => Nat.sqrt (n - p))
        · intro p hp
          obtain ⟨_, q, hq, heq⟩ := hsquare p hp
          simp only [coe_Icc, Set.mem_Icc, heq, Nat.sqrt_eq]
          exact ⟨hq, Nat.le_sqrt.2 (heq ▸ Nat.sub_le n p)⟩
        · intro p hp r hr hpr
          obtain ⟨hpn, q, _, hq⟩ := hsquare p hp
          obtain ⟨hrn, v, _, hv⟩ := hsquare r hr
          simp only [hq, hv, Nat.sqrt_eq] at hpr
          subst v
          omega
      _ = _ := by simp
  have hcount : LeanLab.ChenExplicit.chenCount n ≤ pi2' n + Nat.sqrt n :=
    hsplit.trans (Nat.add_le_add_left hremoved _)
  have hreal : (LeanLab.ChenExplicit.chenCount n : ℝ) ≤ pi2' n + (Nat.sqrt n : ℝ) := by
    exact_mod_cast hcount
  linarith [Real.nat_sqrt_le_real_sqrt (a := n)]

/-- Corollary 1, conditional on the journal's quantitative Theorem 3. -/
theorem corollaryOneJ_of_journal_theorem3 (h : JournalTheorem3) : CorollaryOneJ := by
  intro hG n hev hn
  have hnpos : (0 : ℝ) < n := (exp_pos _).trans hn
  have hL14 : exp 14 < log (n : ℝ) := (lt_log_iff_exp_lt hnpos).2 hn
  have hL : exp 13.375 ≤ log (n : ℝ) := (exp_le_exp.mpr (by norm_num)).trans hL14.le
  have hE := error_13375 hnpos hL
  have hN : (0 : ℝ) ≤ (n : ℝ) / log (n : ℝ) ^ 2 := by positivity
  have hU := two_fifths_le_UNfull n
  have hcoef : (7.2e-5 : ℝ) ≤ 4e-3 * (UNfull n / 2) := by linarith
  have hterm : (7.2e-5 : ℝ) * ((n : ℝ) / log (n : ℝ) ^ 2) < LeanLab.ChenExplicit.chenCount n := by
    calc
      _ ≤ (4e-3 * (UNfull n / 2)) * ((n : ℝ) / log (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcoef hN
      _ < _ := by rw [← mul_div_assoc]; exact h hG n hev hn
  have hn78 : 0 ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by positivity
  have hn13 : 0 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hs := sqrt_nonneg (n : ℝ)
  have hsec := journal_section55_count n
  have hpos : (0 : ℝ) < pi2' n := by linarith
  exact rep_of_pi2' (by exact_mod_cast hpos)

end LeanLab.BS2022GRH

#print axioms LeanLab.BS2022GRH.journal_singular_series_eq
#print axioms LeanLab.BS2022GRH.journal_theorem3_range_nonempty
#print axioms LeanLab.BS2022GRH.journal_section55_count
#print axioms LeanLab.BS2022GRH.corollaryOneJ_of_journal_theorem3
