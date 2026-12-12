/-
P0069 pages 41 and 42. Divisor count for the discarded depth five pieces.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.T131DiscardedSplit1208

namespace LeanLab.BHP1997.Task795

open Classical
open MinorantDefs1208 Task308
open scoped BigOperators

/-- P0069 pages 41 and 42, display 4.25 and Lemma 28.
The ordered prime prefix of a discarded depth five tuple is fixed by its product.
Its remaining factor is then fixed by k. -/
theorem discarded_c5_divisor_bound : type_of% @T131DiscardedSplit1208.leaf_discarded_c5_divisor_bound := by
  intro D hD x k
  let z (n : Fin 6 → ℕ) (i : Fin 6) : ℝ :=
    if i = Fin.last 5 then (n 4 : ℝ) else (n i : ℝ)
  let α (n : Fin 6 → ℕ) (i : Fin 5) := Real.log (n i.castSucc : ℝ) / Real.log x
  let T := (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
    (fun n => (∏ i, n i) = k ∧ D (α n))
  let ψ (n : Fin 6 → ℕ) (i : Fin 6) := roughIndicator (n i) ⌈z n i⌉₊
  let U := T.filter (fun n => ∀ i : Fin 5, ψ n i.castSucc = 1)
  change |buchstabSum 5 D z x k| ≤ _
  have hsum : buchstabSum 5 D z x k = ∑ n ∈ U, (-1 : ℝ) ^ 5 * ∏ i, ψ n i := by
    unfold buchstabSum U
    conv_rhs => rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases h : ∀ i : Fin 5, ψ n i.castSucc = 1
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      obtain ⟨i, hi⟩ := not_forall.mp h
      have hzero : ψ n i.castSucc = 0 := by
        dsimp only [ψ, roughIndicator] at hi ⊢
        split_ifs at hi ⊢ <;> simp_all
      rw [Finset.prod_eq_zero (Finset.mem_univ i.castSucc) hzero, mul_zero]
  have hfacts (n : Fin 6 → ℕ) (hn : n ∈ U) :
      (∀ i, n i ∈ k.divisors) ∧ (∏ i, n i) = k ∧
      (∀ i : Fin 5, (n i.castSucc).Prime) ∧ Monotone (fun i : Fin 5 => n i.castSucc) := by
    have hh := Finset.mem_filter.mp hn
    have hh' := Finset.mem_filter.mp hh.1
    have hdiv (i : Fin 6) : n i ∈ k.divisors := Fintype.mem_piFinset.mp hh'.1 i
    have hpos (i : Fin 6) : 0 < n i := Nat.pos_of_mem_divisors (hdiv i)
    have hregion := hD (α n) hh'.2.2
    change α n 0 ≤ α n 1 ∧ α n 1 ≤ α n 2 ∧ α n 2 ≤ α n 3 ∧
      α n 3 ≤ α n 4 ∧ α n 4 ≤ 1 - ∑ i, α n i ∧ 1 - ∑ i, α n i < 0.18 ∧
      0.46 ≤ α n 0 + α n 1 + α n 2 ∧ α n 0 + α n 1 + α n 2 ≤ 0.5 at hregion
    obtain ⟨h01, h12, h23, h34, h4, hupper, hlower, _⟩ := hregion
    have hm : Monotone (α n) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h23
      · exact h34
    have hα (i : Fin 5) : 0 < α n i := by
      have hlow : 0 < α n 0 := by linarith only [h12, h23, h34, h4, hupper, hlower]
      exact hlow.trans_le (hm (Fin.zero_le _))
    have hlog (i : Fin 6) : 0 ≤ Real.log (n i : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hpos i)
    have hx : 0 < Real.log x := by
      rcases div_pos_iff.mp (hα 0) with hpos' | hneg
      · exact hpos'.2
      · exact False.elim (not_lt_of_ge (hlog _) hneg.1)
    refine ⟨hdiv, hh'.2.1, ?_, ?_⟩
    · intro i
      have hnot : n i.castSucc ≠ 1 := by
        intro he
        have h := hα i
        simp [α, he] at h
      have htwo : 2 ≤ n i.castSucc := by have := hpos i.castSucc; omega
      have hψ := hh.2 i
      have hne : i.castSucc ≠ Fin.last 5 := Fin.castSucc_ne_last i
      have hz : z n i.castSucc = (n i.castSucc : ℝ) := ite_eq_right hne
      change roughIndicator (n i.castSucc) ⌈z n i.castSucc⌉₊ = 1 at hψ
      rw [hz, Nat.ceil_natCast] at hψ
      have hfac : n i.castSucc ≤ (n i.castSucc).minFac := by
        by_contra h
        simp [roughIndicator, hnot, h] at hψ
      exact Nat.prime_def_minFac.mpr ⟨htwo, le_antisymm (Nat.minFac_le (hpos _)) hfac⟩
    · intro i j hij
      have halpha := hm hij
      have hlog_le := (div_le_div_iff_of_pos_right hx).mp halpha
      exact_mod_cast (Real.log_le_log_iff (by exact_mod_cast hpos i.castSucc)
        (by exact_mod_cast hpos j.castSucc)).mp hlog_le
  let prod (n : Fin 6 → ℕ) := ∏ i : Fin 5, n i.castSucc
  have hprod (n : Fin 6 → ℕ) (hn : n ∈ U) : prod n * n (Fin.last 5) = k :=
    (Fin.prod_univ_castSucc n).symm.trans (hfacts n hn).2.1
  have hprefix (n : Fin 6 → ℕ) (hn : n ∈ U) :
      List.ofFn (fun i : Fin 5 => n i.castSucc) = (prod n).primeFactorsList := by
    apply List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr (hfacts n hn).2.2.2)
      (Nat.primeFactorsList_sorted _)
    apply Nat.primeFactorsList_unique List.prod_ofFn
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact (hfacts n hn).2.2.1 i
  have hcard : U.card ≤ k.divisors.card := by
    apply Finset.card_le_card_of_injOn prod
    · intro n hn
      have hk : k ≠ 0 := (Nat.mem_divisors.mp ((hfacts n hn).1 0)).2
      exact Nat.mem_divisors.mpr ⟨⟨n (Fin.last 5), (hprod n hn).symm⟩, hk⟩
    · intro n hn m hm he
      have he' : (fun i : Fin 5 => n i.castSucc) = fun i : Fin 5 => m i.castSucc :=
        List.ofFn_injective (by rw [hprefix n hn, he, hprefix m hm])
      have hp : 0 < prod n := Finset.prod_pos fun i _ => Nat.pos_of_mem_divisors ((hfacts n hn).1 i.castSucc)
      have hlast : n (Fin.last 5) = m (Fin.last 5) :=
        Nat.eq_of_mul_eq_mul_left hp (by rw [hprod n hn, he, hprod m hm])
      funext i
      exact Fin.lastCases hlast (fun j => congrFun he' j) i
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ U, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n _
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Finset.abs_prod]
      apply Finset.prod_le_one₀
      · intro i _
        exact abs_nonneg _
      · intro i _
        exact (abs_of_nonneg (roughIndicator_mem _ _).1).trans_le (roughIndicator_mem _ _).2
    _ = (U.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast hcard


/-- P0069 page 42, arithmetic of two estimates for the discarded integral.
The global denominator estimate exceeds the repaired target. The two region
budget lies below it if the volume and denominator estimates are available. -/
theorem discarded_c5_arithmetic_budgets :
    (2 / 25 : ℝ) ^ 5 / (120 * 720) / (1 / 10 * (9 / 50) ^ 5) > 2 / 10 ^ 6 ∧
      (2 / 25 : ℝ) ^ 5 / (120 * 720) /
          ((9 / 50) ^ 4 * (9 / 500 + (2 / 25) / 6 * (1 / 100))) +
        (1 / 50 : ℝ) ^ 5 / (120 * 720) / (1 / 10 * (9 / 50) ^ 5) < 2 / 10 ^ 6 := by
  norm_num

end LeanLab.BHP1997.Task795
