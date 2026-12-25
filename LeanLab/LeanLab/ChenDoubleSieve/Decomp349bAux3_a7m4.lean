import LeanLab.ChenDoubleSieve.Decomp349bAux2_a7m4

/-!
Auxiliary identity for the switched finite upper bound of `Decomp349b`.
The five abbreviations reproduce the target definitions so the proof body from
the in-tree split `Decomp349bSplitFinite` applies verbatim.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349
open Task275 Task348
open Wu04Functional (IsLinearSieve IsBuchstab)

set_option maxHeartbeats 1000000 in
lemma sw349_principal_bad_le_a7m4 :
    ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ} {i : Fin 12},
      4096 ≤ N → D ≤ N → i ∈ ({6, 7, 9} : Finset (Fin 12)) →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ q ∈ switchedPairsAux_a7m4 N i,
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      ≤ C * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 3 := by
  classical
  obtain ⟨C0, hC0, htot⟩ := sw349_totient_restricted_a7m4
  refine ⟨100 * C0, by linarith [hC0], ?_⟩
  intro N D i hN hDN hi
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
  have hlogD_le : Real.log (D : ℝ) ≤ Real.log (N : ℝ) := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h
      rw [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg hN1
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hDN)
  have hlogD0 : 0 ≤ Real.log (D : ℝ) := by
    rcases Nat.eq_zero_or_pos D with h | h
    · subst h; simp
    · exact Real.log_nonneg (by exact_mod_cast h)
  set P := switchedPairsAux_a7m4 N i with hP
  -- drop the coprimality filter on d
  have hdrop : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ q ∈ P,
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      ≤ ∑ d ∈ Finset.Icc 1 D,
        (1 / (d.totient : ℝ)) *
          ∑ q ∈ P,
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd; exact (Finset.mem_filter.mp hd).1
    · intro d _ _
      exact mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
        (Finset.sum_nonneg (fun q _ => Nat.cast_nonneg _))
  refine hdrop.trans ?_
  -- swap the d and q sums
  have hswap : (∑ d ∈ Finset.Icc 1 D,
        (1 / (d.totient : ℝ)) *
          ∑ q ∈ P,
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      = ∑ q ∈ P, ∑ d ∈ Finset.Icc 1 D,
        (1 / (d.totient : ℝ)) *
          (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ) := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  have hq_bound : ∀ q ∈ P,
      (∑ d ∈ Finset.Icc 1 D,
        (1 / (d.totient : ℝ)) *
          (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      ≤ C0 * (1 + Real.log (D : ℝ)) *
          ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
              (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) +
            ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
              (1 : ℝ) / ((m : ℝ) - 1)) := by
    intro q hq
    obtain ⟨hq1P, hq2P, -, -, hlt, -, hκ1, -, -, -, -, -⟩ :=
      sw349_pair_props_a7m4 hN2 hi hq
    set T : Finset ℕ := (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime with hT
    set Bad : ℕ → ℝ := fun d =>
      (((T.filter (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ) with hBad
    have hBadq : ∀ d : ℕ, Bad d ≤
        (T.card : ℝ) * ((if q.1 ∣ d then (1 : ℝ) else 0) +
          (if q.2 ∣ d then (1 : ℝ) else 0)) +
        ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0) := by
      intro d
      by_cases h1 : q.1 ∣ d
      · have hcard : Bad d ≤ (T.card : ℝ) := by
          simp only [hBad]
          exact_mod_cast Finset.card_filter_le (T) (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)
        have hif : (1 : ℝ) ≤ (if q.1 ∣ d then (1 : ℝ) else 0) +
            (if q.2 ∣ d then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        have hT0 : 0 ≤ (T.card : ℝ) := by positivity
        have hS0 : 0 ≤ ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0) := by positivity
        nlinarith
      · by_cases h2 : q.2 ∣ d
        · have hcard : Bad d ≤ (T.card : ℝ) := by
            simp only [hBad]
            exact_mod_cast Finset.card_filter_le (T) (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)
          have hif : (1 : ℝ) ≤ (if q.1 ∣ d then (1 : ℝ) else 0) +
              (if q.2 ∣ d then (1 : ℝ) else 0) := by
            split_ifs <;> norm_num
          have hT0 : 0 ≤ (T.card : ℝ) := by positivity
          have hS0 : 0 ≤ ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0) := by positivity
          nlinarith
        · have hsub : T.filter (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d) ⊆
              T.filter (fun m => m ∣ d) := by
            intro m hm
            rw [Finset.mem_filter] at hm ⊢
            obtain ⟨hmT, hnc⟩ := hm
            have hmP : m.Prime := (Finset.mem_filter.mp hmT).2
            have hcop12 : Nat.Coprime (q.1 * q.2) d := by
              rw [Nat.coprime_mul_iff_left]
              exact ⟨(hq1P.coprime_iff_not_dvd).mpr h1,
                (hq2P.coprime_iff_not_dvd).mpr h2⟩
            have hnc' : ¬ Nat.Coprime ((q.1 * q.2) * m) d := by
              rwa [show (q.1 * q.2) * m = q.1 * q.2 * m by ring]
            rw [Nat.coprime_mul_iff_left] at hnc'
            have hnm : ¬ Nat.Coprime m d := fun h => hnc' ⟨hcop12, h⟩
            have hmd : m ∣ d := by
              by_contra hmd
              exact hnm ((hmP.coprime_iff_not_dvd).mpr hmd)
            exact ⟨hmT, hmd⟩
          have hcard : Bad d ≤ ((T.filter (fun m => m ∣ d)).card : ℝ) := by
            simp only [hBad]
            exact_mod_cast Finset.card_le_card hsub
          have hsum : (((T.filter (fun m => m ∣ d)).card : ℕ) : ℝ) =
              ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0) := by
            simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
              Nat.cast_zero]
          have hz1 : (if q.1 ∣ d then (1 : ℝ) else 0) = 0 := by simp [h1]
          have hz2 : (if q.2 ∣ d then (1 : ℝ) else 0) = 0 := by simp [h2]
          rw [hz1, hz2]
          linarith
    set Sr : ℕ → ℝ := fun r => ∑ d ∈ Finset.Icc 1 D,
      (1 / (d.totient : ℝ)) * (if r ∣ d then (1 : ℝ) else 0) with hSrdef
    have hSr : ∀ r : ℕ, 1 ≤ r →
        Sr r ≤ C0 * (1 + Real.log (D : ℝ)) / (r.totient : ℝ) := by
      intro r hr
      have h1 : Sr r = ∑ d ∈ (Finset.Icc 1 D).filter (fun d => r ∣ d),
          (1 / (d.totient : ℝ)) := by
        rw [hSrdef, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro d _
        by_cases h : r ∣ d <;> simp [h]
      rw [h1]
      exact htot D r hr
    have hlast : (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
          ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0)) = ∑ m ∈ T, Sr m := by
      simp only [hSrdef]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    have hfirst : ∀ r : ℕ,
        (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
          ((T.card : ℝ) * (if r ∣ d then (1 : ℝ) else 0))) =
          (T.card : ℝ) * Sr r := by
      intro r
      rw [hSrdef, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    have hlin : (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
          ((T.card : ℝ) * ((if q.1 ∣ d then (1 : ℝ) else 0) +
              (if q.2 ∣ d then (1 : ℝ) else 0)) +
            ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0))) =
        (T.card : ℝ) * Sr q.1 + (T.card : ℝ) * Sr q.2 + ∑ m ∈ T, Sr m := by
      calc (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
            ((T.card : ℝ) * ((if q.1 ∣ d then (1 : ℝ) else 0) +
                (if q.2 ∣ d then (1 : ℝ) else 0)) +
              ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0)))
          = (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
                ((T.card : ℝ) * (if q.1 ∣ d then (1 : ℝ) else 0))) +
              (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
                ((T.card : ℝ) * (if q.2 ∣ d then (1 : ℝ) else 0))) +
              (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
                ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0)) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro d _
              ring
        _ = (T.card : ℝ) * Sr q.1 + (T.card : ℝ) * Sr q.2 + ∑ m ∈ T, Sr m := by
              rw [hfirst q.1, hfirst q.2, hlast]
    have htotq1 : (q.1.totient : ℝ) = (q.1 : ℝ) - 1 := by
      rw [Nat.totient_prime hq1P, Nat.cast_sub hq1P.one_lt.le]
      norm_num
    have htotq2 : (q.2.totient : ℝ) = (q.2 : ℝ) - 1 := by
      rw [Nat.totient_prime hq2P, Nat.cast_sub hq2P.one_lt.le]
      norm_num
    calc (∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) * Bad d)
        ≤ ∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) *
            ((T.card : ℝ) * ((if q.1 ∣ d then (1 : ℝ) else 0) +
              (if q.2 ∣ d then (1 : ℝ) else 0)) +
            ∑ m ∈ T, (if m ∣ d then (1 : ℝ) else 0)) := by
            apply Finset.sum_le_sum
            intro d _
            exact mul_le_mul_of_nonneg_left (hBadq d)
              (div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ = (T.card : ℝ) * Sr q.1 + (T.card : ℝ) * Sr q.2 + ∑ m ∈ T, Sr m := hlin
      _ ≤ (T.card : ℝ) * (C0 * (1 + Real.log (D : ℝ)) / (q.1.totient : ℝ)) +
            (T.card : ℝ) * (C0 * (1 + Real.log (D : ℝ)) / (q.2.totient : ℝ)) +
            ∑ m ∈ T, C0 * (1 + Real.log (D : ℝ)) / (m.totient : ℝ) := by
          apply add_le_add
          · apply add_le_add
            · exact mul_le_mul_of_nonneg_left
                (hSr q.1 (by have := hq1P.two_le; omega)) (Nat.cast_nonneg _)
            · exact mul_le_mul_of_nonneg_left
                (hSr q.2 (by have := hq2P.two_le; omega)) (Nat.cast_nonneg _)
          · apply Finset.sum_le_sum
            intro m hm
            have hmP : m.Prime := (Finset.mem_filter.mp hm).2
            exact hSr m (by exact_mod_cast hmP.one_lt.le)
      _ = C0 * (1 + Real.log (D : ℝ)) *
            ((T.card : ℝ) * (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) +
              ∑ m ∈ T, (1 : ℝ) / ((m : ℝ) - 1)) := by
          rw [htotq1, htotq2]
          have hsumtot : (∑ m ∈ T, C0 * (1 + Real.log (D : ℝ)) / (m.totient : ℝ)) =
              C0 * (1 + Real.log (D : ℝ)) * ∑ m ∈ T, (1 : ℝ) / ((m : ℝ) - 1) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro m hm
            have hmP : m.Prime := (Finset.mem_filter.mp hm).2
            have hmt : (m.totient : ℝ) = (m : ℝ) - 1 := by
              rw [Nat.totient_prime hmP, Nat.cast_sub hmP.one_lt.le]
              norm_num
            rw [hmt, one_div, div_eq_mul_inv]
          rw [hsumtot]
          ring
  -- sum over q
  have hq_sum : (∑ q ∈ P, ∑ d ∈ Finset.Icc 1 D,
        (1 / (d.totient : ℝ)) *
          (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
            (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      ≤ C0 * (1 + Real.log (D : ℝ)) *
          ((∑ q ∈ P, (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
              (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1))) +
            ∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
              (1 : ℝ) / ((m : ℝ) - 1)) := by
    calc (∑ q ∈ P, ∑ d ∈ Finset.Icc 1 D,
          (1 / (d.totient : ℝ)) *
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
        ≤ ∑ q ∈ P, C0 * (1 + Real.log (D : ℝ)) *
            ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
                (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) +
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                (1 : ℝ) / ((m : ℝ) - 1)) := Finset.sum_le_sum hq_bound
      _ = C0 * (1 + Real.log (D : ℝ)) *
            ((∑ q ∈ P, (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
                (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1))) +
              ∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                (1 : ℝ) / ((m : ℝ) - 1)) := by
          rw [← Finset.mul_sum, ← Finset.sum_add_distrib]
  refine hq_sum.trans ?_
  -- bound the two sums over q
  have hcardTq : ∀ q ∈ P,
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) ≤
        2 * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
    intro q hq
    have hXb := sw349_pair_X_bounds_a7m4 hN hi hq
    dsimp only at hXb
    have hXreal : (1 : ℝ) ≤ (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
      have hge1 : 1 ≤ N / (q.1 * q.2) := hXb.2.2.2
      have h1 : (1 : ℝ) ≤ ((N / (q.1 * q.2) : ℕ) : ℝ) := by exact_mod_cast hge1
      have hdiv := Nat.cast_div_le (α := ℝ) (m := N) (n := q.1 * q.2)
      rw [Nat.cast_mul] at hdiv
      exact le_trans h1 hdiv
    have hcardnat : ((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card ≤
        N / (q.1 * q.2) + 1 := by
      simpa using Finset.card_filter_le (Finset.range (N / (q.1 * q.2) + 1)) Nat.Prime
    have hcard : (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) ≤
        ((N / (q.1 * q.2) + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcardnat
    have hdiv := Nat.cast_div_le (α := ℝ) (m := N) (n := q.1 * q.2)
    have hpos_r : (0 : ℝ) < ((q.1 * q.2 : ℕ) : ℝ) := by
      have hq1 := (sw349_pair_props_a7m4 hN2 hi hq).1
      have hq2 := (sw349_pair_props_a7m4 hN2 hi hq).2.1
      exact_mod_cast (Nat.mul_pos (by have := hq1.two_le; omega)
        (by have := hq2.two_le; omega))
    push_cast at hdiv ⊢
    have h2 : ((N / (q.1 * q.2) : ℕ) : ℝ) ≤ (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
      simpa using hdiv
    have h3 : (2 : ℝ) * ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) =
        2 * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by ring
    calc ((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℕ) : ℝ)
        ≤ ((N / (q.1 * q.2) + 1 : ℕ) : ℝ) := hcard
      _ = ((N / (q.1 * q.2) : ℕ) : ℝ) + 1 := by push_cast <;> ring
      _ ≤ (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) + 1 := by linarith
      _ ≤ (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) + (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
          linarith
      _ = 2 * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by ring
  have hS1 : (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
          (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)))
      ≤ 32 * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hterm : ∀ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
          (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) ≤
        4 * (N : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) +
          4 * (N : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2)) := by
      intro q hq
      have hcard := hcardTq q hq
      have hq1 := (sw349_pair_props_a7m4 hN2 hi hq).1
      have hq2 := (sw349_pair_props_a7m4 hN2 hi hq).2.1
      have hq1r : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hq1.two_le
      have hq2r : (2 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hq2.two_le
      have h1 : 1 / ((q.1 : ℝ) - 1) ≤ 2 / (q.1 : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have h2 : 1 / ((q.2 : ℝ) - 1) ≤ 2 / (q.2 : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have hsumle : 1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1) ≤
          2 / (q.1 : ℝ) + 2 / (q.2 : ℝ) := by linarith
      have hc0 : 0 ≤ 1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1) := by
        have h1 : 0 ≤ 1 / ((q.1 : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        have h2 : 0 ≤ 1 / ((q.2 : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        linarith
      have hb0 : 0 ≤ 2 * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by positivity
      have hmul := mul_le_mul hcard hsumle hc0 hb0
      have hring : (2 * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) *
          (2 / (q.1 : ℝ) + 2 / (q.2 : ℝ)) =
          4 * (N : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) +
            4 * (N : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2)) := by
        have hq1n : (q.1 : ℝ) ≠ 0 := by linarith
        have hq2n : (q.2 : ℝ) ≠ 0 := by linarith
        field_simp <;> ring
      exact le_trans hmul (le_of_eq hring)
    calc (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
            (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)))
        ≤ ∑ q ∈ P, (4 * (N : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) +
            4 * (N : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2))) :=
          Finset.sum_le_sum hterm
      _ = 4 * (N : ℝ) * (∑ q ∈ P, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ))) +
            4 * (N : ℝ) * (∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * ((q.2 : ℝ) ^ 2))) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · apply Finset.sum_congr rfl
            intro q _
            rw [one_div, div_eq_mul_inv]
          · apply Finset.sum_congr rfl
            intro q _
            rw [one_div, div_eq_mul_inv]
      _ ≤ 4 * (N : ℝ) * (4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2) +
            4 * (N : ℝ) * (4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2) := by
          have hp := sw349_pair_recip_bounds_a7m4 hN hi
          have hN0 : 0 ≤ 4 * (N : ℝ) := by positivity
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hp.1 hN0
          · exact mul_le_mul_of_nonneg_left hp.2 hN0
      _ = 32 * (N : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2 := by ring
      _ ≤ 32 * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + Real.log (N : ℝ)) := by
          have hpowle : (N : ℝ) / (N : ℝ) ^ kappa2 ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by
            have h1 : (N : ℝ) / (N : ℝ) ^ kappa2 = (N : ℝ) ^ (1 - kappa2 : ℝ) := by
              have hone : (N : ℝ) ^ (1 - kappa2 : ℝ) =
                  (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-kappa2) := by
                rw [← Real.rpow_add hNpos]
                congr 1
              rw [hone, Real.rpow_one, Real.rpow_neg hNpos.le, div_eq_mul_inv]
            rw [h1]
            apply Real.rpow_le_rpow_of_exponent_le hN1
            norm_num [kappa2]
          have hlog0 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
          calc 32 * (N : ℝ) * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa2
              = 32 * ((N : ℝ) / (N : ℝ) ^ kappa2) * (1 + Real.log (N : ℝ)) := by ring
            _ ≤ 32 * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + Real.log (N : ℝ)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                apply mul_le_mul_of_nonneg_left hpowle (by norm_num)
  have hS2 : (∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
        (1 : ℝ) / ((m : ℝ) - 1))
      ≤ 8 * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + Real.log (N : ℝ)) := by
    have hinner : ∀ q ∈ P,
        (∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
          (1 : ℝ) / ((m : ℝ) - 1)) ≤ 2 * (1 + Real.log (N : ℝ)) := by
      intro q hq
      have hsub : (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime ⊆
          (Finset.range (N + 1)).filter Nat.Prime := by
        intro m hm
        rw [Finset.mem_filter] at hm ⊢
        obtain ⟨hmR, hmP⟩ := hm
        have hle : m ≤ N := by
          have h1 : m ≤ N / (q.1 * q.2) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hmR)
          have h2 : N / (q.1 * q.2) ≤ N := Nat.div_le_self _ _
          omega
        exact ⟨Finset.mem_range.mpr (by omega), hmP⟩
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
        (sw349_prime_recip_shift_le_a7m4 N)
      intro m hm _
      have hmP : m.Prime := (Finset.mem_filter.mp hm).2
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmP.two_le
      exact div_nonneg zero_le_one (by linarith)
    calc (∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
          (1 : ℝ) / ((m : ℝ) - 1))
        ≤ ∑ q ∈ P, 2 * (1 + Real.log (N : ℝ)) := Finset.sum_le_sum hinner
      _ = (P.card : ℝ) * (2 * (1 + Real.log (N : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (N : ℝ) ^ (5 / 6 : ℝ)) * (2 * (1 + Real.log (N : ℝ))) := by
          apply mul_le_mul_of_nonneg_right (sw349_card_switchedPairs_le_a7m4 hN hi)
          positivity
      _ = 8 * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + Real.log (N : ℝ)) := by ring
  have hstepfinal : C0 * (1 + Real.log (D : ℝ)) *
      ((∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
          (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1))) +
        ∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
          (1 : ℝ) / ((m : ℝ) - 1))
      ≤ 100 * C0 * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 3 := by
    have hlogle : 1 + Real.log (D : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
    have hsumle : ((∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
          (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1))) +
        ∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
          (1 : ℝ) / ((m : ℝ) - 1))
        ≤ (32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ)) := by
      linarith [hS1, hS2]
    set E1 : ℝ := ∑ q ∈ P,
      (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) *
        (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) with hE1
    set E2 : ℝ := ∑ q ∈ P,
      ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
        (1 : ℝ) / ((m : ℝ) - 1) with hE2
    have hE0 : 0 ≤ E1 + E2 := by
      rw [hE1, hE2]
      apply add_nonneg
      · apply Finset.sum_nonneg
        intro q hq
        have hq1 := (sw349_pair_props_a7m4 hN2 hi hq).1
        have hq2 := (sw349_pair_props_a7m4 hN2 hi hq).2.1
        have hq1r : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hq1.two_le
        have hq2r : (2 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hq2.two_le
        have hcard0 : 0 ≤
            (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ) := by
          positivity
        have h1 : 0 ≤ 1 / ((q.1 : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        have h2 : 0 ≤ 1 / ((q.2 : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
        exact mul_nonneg hcard0 (add_nonneg h1 h2)
      · apply Finset.sum_nonneg
        intro q hq
        apply Finset.sum_nonneg
        intro m hm
        have hmP : m.Prime := (Finset.mem_filter.mp hm).2
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmP.two_le
        exact div_nonneg zero_le_one (by linarith)
    have hleft : C0 * (1 + Real.log (D : ℝ)) ≤ C0 * (1 + Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hlogle hC0.le
    have hstep1 : C0 * (1 + Real.log (D : ℝ)) * (E1 + E2) ≤
        C0 * (1 + Real.log (N : ℝ)) *
          ((32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ))) := by
      have hSle : E1 + E2 ≤
          (32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ)) := by
        simpa [hE1, hE2] using hsumle
      calc C0 * (1 + Real.log (D : ℝ)) * (E1 + E2)
          ≤ C0 * (1 + Real.log (N : ℝ)) * (E1 + E2) :=
            mul_le_mul_of_nonneg_right hleft hE0
        _ ≤ C0 * (1 + Real.log (N : ℝ)) *
            ((32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
              (1 + Real.log (N : ℝ))) := by
            apply mul_le_mul_of_nonneg_left hSle (by positivity)
    refine hstep1.trans ?_
    have hA0 : (0 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := by positivity
    have hB0 : (0 : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := by positivity
    have hL1 : 1 ≤ 1 + Real.log (N : ℝ) := by linarith
    have hL0 : 0 ≤ 1 + Real.log (N : ℝ) := by linarith
    have h1 : C0 * (1 + Real.log (N : ℝ)) *
          ((32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ))) =
        C0 * (32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 2 := by ring
    rw [h1]
    have h2 : 32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ) ≤
        100 * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) *
          (1 + Real.log (N : ℝ)) := by
      nlinarith [hA0, hB0, hL1, mul_nonneg hA0 hL0, mul_nonneg hB0 hL0]
    calc C0 * (32 * (N : ℝ) ^ (9 / 10 : ℝ) + 8 * (N : ℝ) ^ (5 / 6 : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 2
        ≤ C0 * (100 * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ))) * (1 + Real.log (N : ℝ)) ^ 2 := by
            apply mul_le_mul_of_nonneg_right
            · exact mul_le_mul_of_nonneg_left h2 hC0.le
            · positivity
      _ = 100 * C0 * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 3 := by ring
  exact hstepfinal

/-! ### Auxiliary estimates for the primitive-character bound -/

lemma sw349_log_ge_four_a7m4 {N : ℕ} (hN : 4096 ≤ N) :
    (4 : ℝ) ≤ Real.log (N : ℝ) := by
  have hle : Real.log (4096 : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have h4096 : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
    rw [show (4096 : ℝ) = (2 : ℝ) ^ (12 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h2 := Real.log_two_gt_d9
  rw [h4096] at hle
  linarith

lemma sw349_log_pow_exp_decay_a7m4 {d : ℝ} (hd : 0 < d) (k : ℕ) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x →
      (Real.log x) ^ k * Real.exp (-d * Real.sqrt (Real.log x)) ≤ 1 := by
  have ht : Tendsto (fun u : ℝ => u ^ (2 * k : ℝ) * Real.exp (-d * u))
      Filter.atTop (nhds 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 * k : ℝ) d hd
  have hev : ∀ᶠ u : ℝ in Filter.atTop,
      u ^ (2 * k : ℝ) * Real.exp (-d * u) < 1 :=
    ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp hev
  set M : ℝ := max T0 0 with hM
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMT : T0 ≤ M := le_max_left _ _
  refine ⟨Real.exp (M ^ 2), Real.one_le_exp (by positivity), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (Real.one_le_exp (by positivity)) hx
  have hlog_eq : M ^ 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (M ^ 2)) hx
    rwa [Real.log_exp] at h
  have hlog0 : 0 ≤ Real.log x := by
    have : 0 ≤ M ^ 2 := sq_nonneg M
    linarith
  set u : ℝ := Real.sqrt (Real.log x) with hu
  have hu2 : u ^ 2 = Real.log x := Real.sq_sqrt hlog0
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have huM : M ≤ u := by
    rw [hu, Real.le_sqrt (by positivity) hlog0]
    exact hlog_eq
  have huT : T0 ≤ u := le_trans hMT huM
  have hpow : (Real.log x) ^ k = u ^ (2 * k : ℝ) := by
    have h1 : (Real.log x) ^ k = (u ^ 2) ^ k := by rw [hu2]
    have h2 : (u ^ 2) ^ k = u ^ (2 * k : ℕ) := (pow_mul u 2 k).symm
    have hexp : (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) := by push_cast <;> ring
    rw [h1, h2, hexp, Real.rpow_natCast]
  rw [hpow]
  exact (hT0 u huT).le

lemma sw349_pair_recip_sum_le_a7m4 {N : ℕ} (hN : 4096 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) :
    (∑ q ∈ switchedPairsAux_a7m4 N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) ≤
      (1 + Real.log (N : ℝ)) ^ 2 := by
  have hN2 : 2 ≤ N := by omega
  have hsubset : switchedPairsAux_a7m4 N i ⊆ Finset.Icc 1 N ×ˢ Finset.Icc 1 N := by
    intro q hq
    obtain ⟨hq1P, hq2P, -, -, -, -, -, -, -, -, -, hprodN⟩ :=
      sw349_pair_props_a7m4 hN2 hi hq
    have hq1le : q.1 ≤ N :=
      le_trans (Nat.le_mul_of_pos_right q.1 (by have := hq2P.two_le; omega)) hprodN
    have hq2le : q.2 ≤ N :=
      le_trans (Nat.le_mul_of_pos_left q.2 (by have := hq1P.two_le; omega)) hprodN
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hq1P.one_lt.le, hq1le⟩,
       Finset.mem_Icc.mpr ⟨hq2P.one_lt.le, hq2le⟩⟩
  have hprod : (∑ q ∈ switchedPairsAux_a7m4 N i, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) ≤
      (∑ x ∈ Finset.Icc 1 N, (1 : ℝ) / (x : ℝ)) *
        (∑ y ∈ Finset.Icc 1 N, (1 : ℝ) / (y : ℝ)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun q _ _ => by positivity)) ?_
    rw [Finset.sum_product]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro x hx
    apply Finset.sum_le_sum
    intro y hy
    simp only [Prod.fst, Prod.snd]
    have hx0 : (x : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hx).1
      exact_mod_cast (show x ≠ 0 by omega)
    have hy0 : (y : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.mp hy).1
      exact_mod_cast (show y ≠ 0 by omega)
    have heq : (1 : ℝ) / ((x : ℝ) * (y : ℝ)) =
        (1 : ℝ) / (x : ℝ) * (1 / (y : ℝ)) := by
      field_simp
    exact le_of_eq heq
  refine hprod.trans ?_
  have h := sw349_harmonic_le_a7m4 N
  have h0 : 0 ≤ ∑ x ∈ Finset.Icc 1 N, (1 : ℝ) / (x : ℝ) := by positivity
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  calc (∑ x ∈ Finset.Icc 1 N, (1 : ℝ) / (x : ℝ)) *
        (∑ y ∈ Finset.Icc 1 N, (1 : ℝ) / (y : ℝ))
      ≤ (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) :=
        mul_le_mul h h h0 (by linarith [Real.log_nonneg hN1r])
    _ = (1 + Real.log (N : ℝ)) ^ 2 := by ring

lemma sw349_dvd_sum_shift_a7m4 {D p : ℕ} (hp : 1 ≤ p)
    (F : ℕ → ℝ) (hF : ∀ e, 0 ≤ F e) :
    (∑ d ∈ Finset.Icc 1 D,
        if p ∣ d then (1 / (d.totient : ℝ)) * F (d / p) else 0)
      ≤ (1 / (p.totient : ℝ)) *
          ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * F e := by
  classical
  set S := (Finset.Icc 1 D).filter (fun d => p ∣ d) with hS
  have hleft : (∑ d ∈ Finset.Icc 1 D,
        if p ∣ d then (1 / (d.totient : ℝ)) * F (d / p) else 0) =
      ∑ d ∈ S, (1 / (d.totient : ℝ)) * F (d / p) := by
    rw [hS, Finset.sum_filter]
  rw [hleft]
  have hp0 : 0 < p := by omega
  have hpdvd : ∀ d ∈ S, p ∣ d := fun d hd => (Finset.mem_filter.mp hd).2
  have hinj : Set.InjOn (fun d : ℕ => d / p) (S : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    have h1 : p ∣ d1 := hpdvd d1 hd1
    have h2 : p ∣ d2 := hpdvd d2 hd2
    change d1 / p = d2 / p at heq
    calc d1 = p * (d1 / p) := (Nat.mul_div_cancel' h1).symm
      _ = p * (d2 / p) := by rw [heq]
      _ = d2 := Nat.mul_div_cancel' h2
  have hsub : S.image (fun d => d / p) ⊆ Finset.Icc 1 D := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨d, hd, rfl⟩ := he
    have hdI := Finset.mem_filter.mp hd
    have hd1D := Finset.mem_Icc.mp hdI.1
    have hpd := hdI.2
    have hple : p ≤ d := Nat.le_of_dvd (by omega) hpd
    exact Finset.mem_Icc.mpr ⟨(Nat.one_le_div_iff hp0).mpr hple,
      le_trans (Nat.div_le_self d p) hd1D.2⟩
  have hcomp : ∀ d ∈ S, (1 / (d.totient : ℝ)) * F (d / p) ≤
      (1 / (p.totient : ℝ)) * (1 / ((d / p).totient : ℝ)) * F (d / p) := by
    intro d hd
    have hpd : p ∣ d := hpdvd d hd
    have hdpos : 0 < d := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
      omega
    have he1 : 1 ≤ d / p := (Nat.one_le_div_iff hp0).mpr (Nat.le_of_dvd hdpos hpd)
    have hd_eq : p * (d / p) = d := Nat.mul_div_cancel' hpd
    have hsup : ((p.totient * (d / p).totient : ℕ) : ℝ) ≤ (d.totient : ℝ) := by
      have h := Nat.totient_super_multiplicative p (d / p)
      rw [hd_eq] at h
      exact_mod_cast h
    have hφp : (0 : ℝ) < (p.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 hp0
    have hφe : (0 : ℝ) < ((d / p).totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 (by omega)
    have hφd : (0 : ℝ) < (d.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.2 hdpos
    have hle : 1 / (d.totient : ℝ) ≤ 1 / ((p.totient : ℝ) * ((d / p).totient : ℝ)) := by
      apply one_div_le_one_div_of_le (mul_pos hφp hφe)
      exact_mod_cast hsup
    have hF0 : 0 ≤ F (d / p) := hF _
    have hmul := mul_le_mul_of_nonneg_right hle hF0
    have hrew : 1 / ((p.totient : ℝ) * ((d / p).totient : ℝ)) =
        (1 / (p.totient : ℝ)) * (1 / ((d / p).totient : ℝ)) := by
      field_simp
    rw [hrew] at hmul
    simpa [mul_assoc] using hmul
  have himgsum : (∑ e ∈ S.image (fun d => d / p),
        (1 / (p.totient : ℝ)) * (1 / (e.totient : ℝ)) * F e) =
      ∑ d ∈ S, (1 / (p.totient : ℝ)) * (1 / ((d / p).totient : ℝ)) * F (d / p) :=
    Finset.sum_image hinj
  calc (∑ d ∈ S, (1 / (d.totient : ℝ)) * F (d / p))
      ≤ ∑ d ∈ S, (1 / (p.totient : ℝ)) * (1 / ((d / p).totient : ℝ)) * F (d / p) :=
        Finset.sum_le_sum hcomp
    _ = ∑ e ∈ S.image (fun d => d / p),
          (1 / (p.totient : ℝ)) * (1 / (e.totient : ℝ)) * F e := himgsum.symm
    _ ≤ ∑ e ∈ Finset.Icc 1 D,
          (1 / (p.totient : ℝ)) * (1 / (e.totient : ℝ)) * F e := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro e _ _
        exact mul_nonneg
          (mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
            (div_nonneg zero_le_one (Nat.cast_nonneg _))) (hF e)
    _ = (1 / (p.totient : ℝ)) *
          ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * F e := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring

lemma sw349_sum_Ioc_prime_a7m4 {N r : ℕ} (hr : 0 < r) (f : ℕ → ℂ) :
    (∑ m ∈ Finset.Ioc 0 N, if m.Prime ∧ r * m ≤ N then f m else 0) =
      ∑ m ∈ (Finset.range (N / r + 1)).filter Nat.Prime, f m := by
  have hset : (Finset.Ioc 0 N).filter (fun m => m.Prime ∧ r * m ≤ N) =
      (Finset.range (N / r + 1)).filter Nat.Prime := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range]
    constructor
    · rintro ⟨⟨hm0, hmN⟩, hmP, hle⟩
      have hm : m ≤ N / r := (Nat.le_div_iff_mul_le hr).mpr (by rwa [mul_comm m r])
      exact ⟨by omega, hmP⟩
    · rintro ⟨hmR, hmP⟩
      have hm : m ≤ N / r := by omega
      have hle : r * m ≤ N := by
        have h' := (Nat.le_div_iff_mul_le hr).mp hm
        simpa [mul_comm] using h'
      have hmN : m ≤ N := le_trans hm (Nat.div_le_self N r)
      exact ⟨⟨by have := hmP.two_le; omega, hmN⟩, hmP, hle⟩
  calc (∑ m ∈ Finset.Ioc 0 N, if m.Prime ∧ r * m ≤ N then f m else 0)
      = ∑ m ∈ (Finset.Ioc 0 N).filter (fun m => m.Prime ∧ r * m ≤ N), f m := by
        rw [Finset.sum_filter]
    _ = ∑ m ∈ (Finset.range (N / r + 1)).filter Nat.Prime, f m := by rw [hset]

lemma sw349_U_aggregate_a7m4 {N : ℕ} (hN : 4096 ≤ N) {i : Fin 12}
    (hi : i ∈ ({6, 7, 9} : Finset (Fin 12))) (e : ℕ)
    (p : Σ d : ℕ, DirichletCharacter ℂ d) :
    (∑ q ∈ switchedPairsAux_a7m4 N i,
      if Nat.Coprime (q.1 * q.2) e then
        p.2 ((q.1 * q.2 : ℕ) : ZMod p.1) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
      else 0)
      = ∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
          if r * m ≤ N then
            (if Nat.Coprime r e then
              (if r ∈ (switchedPairsAux_a7m4 N i).image (fun q : ℕ × ℕ => q.1 * q.2)
                then (1 : ℂ) else 0) else 0) *
            (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
            p.2 (((r * m : ℕ)) : ZMod p.1)
          else 0 := by
  classical
  have hN2 : 2 ≤ N := by omega
  set P := switchedPairsAux_a7m4 N i with hP
  set prod : ℕ × ℕ → ℕ := fun q => q.1 * q.2 with hprod
  have hinj : Set.InjOn prod (P : Set (ℕ × ℕ)) := by
    intro q hq q' hq' heq
    rcases sw349_pair_props_a7m4 hN2 hi (hq : q ∈ switchedPairsAux_a7m4 N i) with
      ⟨hq1P, hq2P, -, -, hlt, -⟩
    rcases sw349_pair_props_a7m4 hN2 hi (hq' : q' ∈ switchedPairsAux_a7m4 N i) with
      ⟨hq'1P, hq'2P, -, -, hlt', -⟩
    have h := sw349_mul_prime_unique_a7m4 hq1P hq2P hq'1P hq'2P hlt hlt' heq
    exact Prod.ext h.1 h.2
  set S : Finset ℕ := P.image prod with hS
  set Fpre : ℕ → ℂ := fun r =>
    if Nat.Coprime r e then
      p.2 ((r : ℕ) : ZMod p.1) *
        ∑ m ∈ (Finset.range (N / r + 1)).filter Nat.Prime,
          if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
    else 0 with hFpre
  have hL : (∑ q ∈ P,
      if Nat.Coprime (q.1 * q.2) e then
        p.2 ((q.1 * q.2 : ℕ) : ZMod p.1) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
      else 0) = ∑ r ∈ S, Fpre r := by
    rw [hS, Finset.sum_image hinj]
  have hsubS : S ⊆ Finset.Ioc 1 N := by
    intro r hr
    rw [hS, Finset.mem_image] at hr
    obtain ⟨q, hq, rfl⟩ := hr
    rcases sw349_pair_props_a7m4 hN2 hi (hq : q ∈ switchedPairsAux_a7m4 N i) with
      ⟨hq1P, hq2P, -, -, -, -, -, -, -, -, -, hprodle⟩
    have hgt1 : 1 < q.1 * q.2 := by
      have h4 : 2 * 2 ≤ q.1 * q.2 := Nat.mul_le_mul hq1P.two_le hq2P.two_le
      omega
    exact Finset.mem_Ioc.mpr ⟨hgt1, hprodle⟩
  set G : ℕ → ℂ := fun r =>
    ∑ m ∈ Finset.Ioc 0 N,
      if r * m ≤ N then
        (if Nat.Coprime r e then
          (if r ∈ S then (1 : ℂ) else 0) else 0) *
        (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
        p.2 (((r * m : ℕ)) : ZMod p.1)
      else 0 with hG
  have hR1 : (∑ r ∈ Finset.Ioc 1 N, G r) = ∑ r ∈ S, G r := by
    symm
    apply Finset.sum_subset hsubS
    intro r hrI hrS
    rw [hG]
    beta_reduce
    apply Finset.sum_eq_zero
    intro m _
    have hrnot : r ∉ S := hrS
    simp [hrnot]
  have hRG : ∀ r ∈ S, G r = Fpre r := by
    intro r hrS
    have hrI : r ∈ Finset.Ioc 1 N := hsubS hrS
    have hrpos : 0 < r := by
      have := (Finset.mem_Ioc.mp hrI).1
      omega
    rw [hG, hFpre]
    beta_reduce
    by_cases hrc : Nat.Coprime r e
    ·
      have hpm : ∀ m : ℕ, p.2 (((r * m : ℕ)) : ZMod p.1) =
          p.2 ((r : ℕ) : ZMod p.1) * p.2 ((m : ℕ) : ZMod p.1) := by
        intro m
        rw [← map_mul]
        congr 1
        push_cast <;> ring
      have hinner : (∑ m ∈ Finset.Ioc 0 N,
          if r * m ≤ N then
            (if Nat.Coprime r e then (if r ∈ S then (1 : ℂ) else 0) else 0) *
            (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
            p.2 (((r * m : ℕ)) : ZMod p.1)
          else 0) =
          p.2 ((r : ℕ) : ZMod p.1) *
            ∑ m ∈ Finset.Ioc 0 N,
              if m.Prime ∧ r * m ≤ N then
                (if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0)
              else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        have hS1 : (if r ∈ S then (1 : ℂ) else 0) = 1 := if_pos hrS
        by_cases hcut : r * m ≤ N
        · rw [if_pos hcut, if_pos hrc, hS1, one_mul, hpm m]
          by_cases hmp : m.Prime
          · by_cases hmc : Nat.Coprime m e
            · rw [if_pos ⟨hmp, hmc⟩, if_pos ⟨hmp, hcut⟩, if_pos hmc]
              ring
            · rw [if_neg (fun h => hmc h.2), if_pos ⟨hmp, hcut⟩, if_neg hmc]
              ring
          · rw [if_neg (fun h => hmp h.1), if_neg (fun h => hmp h.1)]
            ring
        · rw [if_neg hcut, if_neg (fun h => hcut h.2)]
          ring
      rw [hinner, sw349_sum_Ioc_prime_a7m4 hrpos
        (fun m => if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0)]
      rw [if_pos hrc]
    · rw [if_neg hrc, if_neg hrc]
      apply Finset.sum_eq_zero
      intro m _
      simp [hrc]
  have hR2 : (∑ r ∈ Finset.Ioc 1 N, G r) = ∑ r ∈ S, Fpre r := by
    rw [hR1]
    exact Finset.sum_congr rfl hRG
  have hRHS : (∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
        if r * m ≤ N then
          (if Nat.Coprime r e then
            (if r ∈ S then (1 : ℂ) else 0) else 0) *
          (if m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0) *
          p.2 (((r * m : ℕ)) : ZMod p.1)
        else 0) = ∑ r ∈ Finset.Ioc 1 N, G r := by
    apply Finset.sum_congr rfl
    intro r _
    rw [hG]
  rw [hL, ← hR2, ← hRHS]

lemma sw349_card_primeFactors_le_log_a7m4 (N : ℕ) (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 := by
  have h2 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have hle : ∏ p ∈ N.primeFactors, p ≤ N :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have hR : (2 : ℝ) ^ N.primeFactors.card ≤ N := by exact_mod_cast h2.trans hle
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  have := Real.log_le_log (by positivity) hR
  rwa [Real.log_pow] at this

lemma sw349_log40_le_sqrt_a7m4 :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x →
      (Real.log x) ^ 40 ≤ Real.sqrt x := by
  have hlo : (fun x : ℝ => Real.log x ^ (40 : ℝ)) =o[Filter.atTop]
      fun x : ℝ => x ^ (1 / 2 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (s := (1 / 2 : ℝ)) 40 (by norm_num)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (hlo.bound (by norm_num : (0 : ℝ) < 1))
  refine ⟨max X0 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X0 ≤ x := le_trans (le_max_left _ _) hx
  have h := hX0 x hxX
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hpow0 : 0 ≤ (Real.log x) ^ (40 : ℝ) := Real.rpow_nonneg hlog0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow0,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _), one_mul] at h
  rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  rwa [Real.sqrt_eq_rpow]

lemma sw349_log16_le_rpow_a7m4 :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x →
      (Real.log x) ^ 16 ≤ x ^ (1 / 6 : ℝ) := by
  have hlo : (fun x : ℝ => Real.log x ^ (16 : ℝ)) =o[Filter.atTop]
      fun x : ℝ => x ^ (1 / 6 : ℝ) :=
    isLittleO_log_rpow_rpow_atTop (s := (1 / 6 : ℝ)) 16 (by norm_num)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (hlo.bound (by norm_num : (0 : ℝ) < 1))
  refine ⟨max X0 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X0 ≤ x := le_trans (le_max_left _ _) hx
  have h := hX0 x hxX
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hpow0 : 0 ≤ (Real.log x) ^ (16 : ℝ) := Real.rpow_nonneg hlog0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow0,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _), one_mul] at h
  rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
  exact h

set_option maxHeartbeats 12000000 in
lemma sw349_nonprincipal_le_a7m4 :
    ∃ C : ℝ, 0 < C ∧ ∃ N1 : ℕ, ∀ {N D : ℕ} {i : Fin 12},
      N1 ≤ N → 4096 ≤ N → 2 ≤ D → D ≤ N →
      ((D : ℝ) ^ 2 ≤ 4 * (N : ℝ)) →
      ((D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (20 : ℝ)) →
      i ∈ ({6, 7, 9} : Finset (Fin 12)) →
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
              (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ switchedPairsAux_a7m4 N i, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
      ≤ C * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
  classical
  obtain ⟨Cb, hCb, hbil⟩ := sw349_bilinear_prim_le_a7m4
  obtain ⟨c0, hc0, K0, Npi, hpi⟩ := sw349_piChi_le_a7m4
  obtain ⟨Ctot, hCtot, hsumtot⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  obtain ⟨Xlog, hXlog1, hXlog⟩ := sw349_log40_le_sqrt_a7m4
  obtain ⟨Xpow, hXpow1, hXpow⟩ := sw349_log16_le_rpow_a7m4
  obtain ⟨Xdec, hXdec1, hXdec⟩ := sw349_log_pow_exp_decay_a7m4 (d := c0 / 2) (by positivity) 17
  obtain ⟨Xpi, hXpi⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually
      (Filter.eventually_ge_atTop Npi))
  set Kp : ℝ := max K0 0 with hKp
  set Ctp : ℝ := max Ctot 0 with hCtp
  set Cbp : ℝ := max Cb 0 with hCbp
  set Cfin : ℝ := 10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 with hCfin
  have hKp0 : 0 ≤ Kp := le_max_right _ _
  have hCtp0 : 0 ≤ Ctp := le_max_right _ _
  have hCbp0 : 0 ≤ Cbp := le_max_right _ _
  have hKpK : K0 ≤ Kp := le_max_left _ _
  have hCtpC : Ctot ≤ Ctp := le_max_left _ _
  have hCbpC : Cb ≤ Cbp := le_max_left _ _
  have hCfinpos : 0 < Cfin := by rw [hCfin]; positivity
  let N1 : ℕ := max (max (max (Nat.ceil (max Xlog 1)) (Nat.ceil (max Xpow 1)))
      (max (Nat.ceil Xdec) (Nat.ceil (max Xpi 1)))) 4096
  refine ⟨2 * Cfin, by linarith [hCfinpos], N1, ?_⟩
  intro N D i hN1 hN4096 hD2 hDN hD2N hDle hi
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hD1 : 1 ≤ D := by omega
  have hlogN4 : (4 : ℝ) ≤ Real.log (N : ℝ) := sw349_log_ge_four_a7m4 hN4096
  set L : ℝ := Real.log (N : ℝ) with hL
  have hL4 : (4 : ℝ) ≤ L := hlogN4
  have hLpos : (0 : ℝ) < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogD_le : Real.log (D : ℝ) ≤ L := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
    apply Real.log_le_log hDpos
    exact_mod_cast hDN
  have hlogD0 : 0 ≤ Real.log (D : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast hD1
  -- thresholds hold
  have hN1' : max (max (max (Nat.ceil (max Xlog 1)) (Nat.ceil (max Xpow 1)))
      (max (Nat.ceil Xdec) (Nat.ceil (max Xpi 1)))) 4096 ≤ N := hN1
  simp only [max_le_iff] at hN1'
  obtain ⟨⟨⟨hNA1, hNA2⟩, ⟨hNA3, hNA4⟩⟩, -⟩ := hN1'
  have hNgeXlog : max Xlog 1 ≤ (N : ℝ) := by
    have hceil : Nat.ceil (max Xlog 1) ≤ N := hNA1
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hNgeXlog' : Xlog ≤ (N : ℝ) := le_trans (le_max_left _ _) hNgeXlog
  have hlog40 : L ^ 40 ≤ Real.sqrt (N : ℝ) := by
    have := hXlog (N : ℝ) hNgeXlog'
    simpa [hL] using this
  have hNgeXpow : max Xpow 1 ≤ (N : ℝ) := by
    have hceil : Nat.ceil (max Xpow 1) ≤ N := hNA2
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hlog16 : L ^ 16 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
    have := hXpow (N : ℝ) (le_trans (le_max_left _ _) hNgeXpow)
    simpa [hL] using this
  have hNgeXdec : Xdec ≤ (N : ℝ) := by
    have hceil : Nat.ceil Xdec ≤ N := hNA3
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hNgeXpi : max Xpi 1 ≤ (N : ℝ) := by
    have hceil : Nat.ceil (max Xpi 1) ≤ N := hNA4
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
  have hdec17 : L ^ 17 * Real.exp (-(c0 / 2) * Real.sqrt L) ≤ 1 := by
    have := hXdec (N : ℝ) hNgeXdec
    simpa [hL] using this
  have hNpi_le : Npi ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
    hXpi (N : ℝ) (le_trans (le_max_left _ _) hNgeXpi)
  set P : Finset (ℕ × ℕ) := switchedPairsAux_a7m4 N i with hPdef
  set U0 : ℝ := L ^ 9 / 262144 with hU0def
  have hU0_ge1 : (1 : ℝ) ≤ U0 := by
    rw [hU0def]
    have h4pow : (4 : ℝ) ^ 9 = 262144 := by norm_num
    have hL9 : (4 : ℝ) ^ 9 ≤ L ^ 9 := pow_le_pow_left₀ (by norm_num) hL4 9
    have hL9' : (262144 : ℝ) ≤ L ^ 9 := by rwa [h4pow] at hL9
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 262144)]
    linarith
  have hU0_nonneg : 0 ≤ U0 := by linarith
  set U : ℕ → (Σ d : ℕ, DirichletCharacter ℂ d) → ℂ := fun e p =>
    ∑ q ∈ P,
      if Nat.Coprime (q.1 * q.2) e then
        p.2 ((q.1 * q.2 : ℕ) : ZMod p.1) *
          ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0
      else 0 with hUdef
  have hreduce :
      (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
              (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
      ≤ ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
          (1 / (p.1.totient : ℝ)) *
            ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * ‖U e p‖ := by
    have hstep1 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          (1 / (d.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
                (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
        ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
            (1 / (d.totient : ℝ)) *
              ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                  (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
                ‖U (d / p.1) p‖ := by
      apply Finset.sum_le_sum
      intro d hd
      have hdI := Finset.mem_filter.mp hd
      have hdIcc := Finset.mem_Icc.mp hdI.1
      have hcop : d.Coprime N := hdI.2
      have hd1 : 1 ≤ d := hdIcc.1
      haveI : NeZero d := ⟨by omega⟩
      apply mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (Nat.cast_nonneg _))
      have hpt : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
          ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖ =
            ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖ := by
        intro χ hχ
        have hp0 : χ.conductor ≠ 0 := χ.conductor_ne_zero
        have hfac : (∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) =
            χ ((N : ZMod d)⁻¹) *
              ∑ q ∈ P, ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d) := by
          rw [Finset.mul_sum]
        have hNinv_norm : ‖χ ((N : ZMod d)⁻¹)‖ = 1 := by
          have hNu : IsUnit (N : ZMod d) := (ZMod.isUnit_iff_coprime N d).2 hcop.symm
          have hNinvu : IsUnit ((N : ZMod d)⁻¹) := by
            obtain ⟨u, hu⟩ := hNu
            refine ⟨u⁻¹, ?_⟩
            rw [← hu]
            simp
          have h := χ.unit_norm_eq_one hNinvu.unit
          rwa [hNinvu.unit_spec] at h
        have hsum_eq : (∑ q ∈ P,
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)) =
            U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩ := by
          simp only [hUdef]
          apply Finset.sum_congr rfl
          intro q _
          exact sw349_char_sum_eq_prim_sum_a7m4 χ q
        rw [hfac, hsum_eq, norm_mul, hNinv_norm, one_mul]
      have hFnn : ∀ p : Σ d : ℕ, DirichletCharacter ℂ d, 0 ≤ ‖U (d / p.1) p‖ :=
        fun p => norm_nonneg _
      have hreg := LeanLab.PNTPort.BV.sum_erase_le_primSigma (q := d) (Q := D)
        hdIcc.2 (fun p : Σ d : ℕ, DirichletCharacter ℂ d => ‖U (d / p.1) p‖) hFnn
      have hsum_eq : (∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b))
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
          = ∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b))
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖ := by
        letI : DecidableEq (DirichletCharacter ℂ d) := fun a b => Classical.propDecidable (a = b)
        apply Finset.sum_congr rfl
        intro χ hχ
        exact hpt χ (Finset.mem_erase.mp hχ).1
      have hreg' : (∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b))
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖)
          ≤ ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
              (fun p => 2 ≤ p.1 ∧ p.1 ∣ d), ‖U (d / p.1) p‖ := by
        refine (sw349_sum_erase_univ_congr_inst_a7m4 (1 : DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b)) _
            (fun χ : DirichletCharacter ℂ d =>
              ‖U (d / χ.conductor) ⟨χ.conductor, χ.primitiveCharacter⟩‖)).trans_le hreg
      exact hsum_eq.trans_le hreg'
    refine hstep1.trans ?_
    have hstep2 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          (1 / (d.totient : ℝ)) *
            ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
              ‖U (d / p.1) p‖)
        ≤ ∑ d ∈ Finset.Icc 1 D,
            ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
              if p.1 ∣ d then (1 / (d.totient : ℝ)) * ‖U (d / p.1) p‖ else 0 := by
      have hle1 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
            (1 / (d.totient : ℝ)) *
              ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                  (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
                ‖U (d / p.1) p‖)
          ≤ ∑ d ∈ Finset.Icc 1 D,
              (1 / (d.totient : ℝ)) *
                ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
                    (fun p => 2 ≤ p.1 ∧ p.1 ∣ d),
                  ‖U (d / p.1) p‖ := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ => mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))
            (Finset.sum_nonneg (fun p _ => norm_nonneg _)))
      refine hle1.trans ?_
      · apply Finset.sum_le_sum
        intro d hd
        have hset : (LeanLab.PNTPort.BV.primSigma D).filter
            (fun p : Σ d : ℕ, DirichletCharacter ℂ d => 2 ≤ p.1 ∧ p.1 ∣ d) =
            ((LeanLab.PNTPort.BV.primSigma D).filter
              (fun p : Σ d : ℕ, DirichletCharacter ℂ d => 2 ≤ p.1)).filter
              (fun p => p.1 ∣ d) := by
          ext p
          simp only [Finset.mem_filter, and_assoc]
        rw [Finset.mul_sum, hset, Finset.sum_filter]
    refine hstep2.trans ?_
    have hswap : (∑ d ∈ Finset.Icc 1 D,
          ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
            if p.1 ∣ d then (1 / (d.totient : ℝ)) * ‖U (d / p.1) p‖ else 0)
        = ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1),
            ∑ d ∈ Finset.Icc 1 D,
              if p.1 ∣ d then (1 / (d.totient : ℝ)) * ‖U (d / p.1) p‖ else 0 :=
      Finset.sum_comm
    rw [hswap]
    apply Finset.sum_le_sum
    intro p hp
    have hp2 : 2 ≤ p.1 := (Finset.mem_filter.mp hp).2
    have hp1 : 1 ≤ p.1 := by omega
    have hsh := sw349_dvd_sum_shift_a7m4 (D := D) (p := p.1) hp1 (fun e => ‖U e p‖)
      (fun e => norm_nonneg _)
    exact hsh
  refine hreduce.trans ?_
  set PA : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    (LeanLab.PNTPort.BV.primSigma D).filter (fun p => 2 ≤ p.1) with hPA
  set Pbig : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    PA.filter (fun p => U0 < (p.1 : ℝ)) with hPbig
  set Psmall : Finset (Σ d : ℕ, DirichletCharacter ℂ d) :=
    PA.filter (fun p => ¬ U0 < (p.1 : ℝ)) with hPsmall
  have hswapE : (∑ p ∈ PA,
        (1 / (p.1.totient : ℝ)) *
          ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * ‖U e p‖)
      = ∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) *
            ∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖ := by
    calc (∑ p ∈ PA,
          (1 / (p.1.totient : ℝ)) *
            ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * ‖U e p‖)
        = ∑ p ∈ PA, ∑ e ∈ Finset.Icc 1 D,
            (1 / (p.1.totient : ℝ)) * ((1 / (e.totient : ℝ)) * ‖U e p‖) := by
            apply Finset.sum_congr rfl
            intro p _
            rw [Finset.mul_sum]
        _ = ∑ e ∈ Finset.Icc 1 D, ∑ p ∈ PA,
              (1 / (p.1.totient : ℝ)) * ((1 / (e.totient : ℝ)) * ‖U e p‖) :=
            Finset.sum_comm
        _ = ∑ e ∈ Finset.Icc 1 D,
              (1 / (e.totient : ℝ)) *
                ∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖ := by
            apply Finset.sum_congr rfl
            intro e _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro p _
            ring
  rw [hswapE]
  have hsplitE : ∀ e : ℕ,
      (∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖) =
        (∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖) +
          (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖) := by
    intro e
    have h := Finset.sum_filter_add_sum_filter_not PA
      (fun p : Σ d : ℕ, DirichletCharacter ℂ d => U0 < (p.1 : ℝ))
      (fun p => (1 / (p.1.totient : ℝ)) * ‖U e p‖)
    simpa [hPbig, hPsmall] using h.symm
  have hsum_split : (∑ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ PA, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      = (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖) +
        (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖) := by
    simp_rw [hsplitE]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [mul_add]
  rw [hsum_split]
  -- the large moduli, p above U0
  have hPbig_eq : Pbig = (LeanLab.PNTPort.BV.primSigma D).filter
      (fun p => U0 < (p.1 : ℝ)) := by
    ext p
    simp only [hPbig, hPA, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, h2⟩, hgt⟩; exact ⟨hp, hgt⟩
    · rintro ⟨hp, hgt⟩
      have h1r : (1 : ℝ) < (p.1 : ℝ) := lt_of_le_of_lt hU0_ge1 hgt
      have h1 : 1 < p.1 := by exact_mod_cast h1r
      exact ⟨⟨hp, by omega⟩, hgt⟩
  have hLarge_core :
      (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      ≤ Ctot * (1 + L) * Cb * L ^ 3 *
          ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by
    have hinner_e : ∀ e : ℕ,
        (∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
        ≤ Cb * L ^ 3 *
            ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by
      intro e
      let Ae : ℕ → ℂ := fun r =>
        if Nat.Coprime r e then
          (if r ∈ P.image (fun q : ℕ × ℕ => q.1 * q.2) then (1 : ℂ) else 0)
        else 0
      let Be : ℕ → ℂ := fun m =>
        if m ≤ N ∧ m.Prime ∧ Nat.Coprime m e then (1 : ℂ) else 0
      have hA1 : ∀ r : ℕ, ‖Ae r‖ ≤ 1 := by
        intro r; dsimp only [Ae]; split_ifs <;> simp
      have hB1 : ∀ m : ℕ, ‖Be m‖ ≤ 1 := by
        intro m; dsimp only [Be]; split_ifs <;> simp
      have hAsup : ∀ r : ℕ, Ae r ≠ 0 →
          (N : ℝ) ^ (199 / 500 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) < (N : ℝ) ^ (2 / 3 : ℝ) := by
        intro r hr
        dsimp only [Ae] at hr
        by_cases hc : Nat.Coprime r e
        · rw [if_pos hc] at hr
          have hrS : r ∈ P.image (fun q : ℕ × ℕ => q.1 * q.2) := by
            by_contra h
            rw [if_neg h] at hr
            exact hr rfl
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hrS
          rcases sw349_pair_props_a7m4 hN2 hi (hq : q ∈ switchedPairsAux_a7m4 N i) with
            ⟨hq1P, hq2P, hc1, hc2, hlt, hsqrt, hκ1, hκ2, hcube, hprod_lt, hprod_ge, hprod_le⟩
          exact ⟨hprod_ge, hprod_lt⟩
        · rw [if_neg hc] at hr
          exact (hr rfl).elim
      have hBsup : ∀ m : ℕ, Be m ≠ 0 → 1 ≤ m ∧ m ≤ N := by
        intro m hm
        dsimp only [Be] at hm
        by_cases h : m ≤ N ∧ m.Prime ∧ Nat.Coprime m e
        · exact ⟨le_trans (by norm_num : (1 : ℕ) ≤ 2) h.2.1.two_le, h.1⟩
        · rw [if_neg h] at hm
          exact (hm rfl).elim
      have hbe := hbil (N := N) (D := D) (U := U0) (Bexp := 20)
        (A := Ae) (B := Be) hN4096 hD1 hD2N hU0_ge1
        (by norm_num : (0 : ℝ) < 20) hDle hA1 hB1 hAsup hBsup
      have hUeq : ∀ p : Σ d : ℕ, DirichletCharacter ℂ d,
          ‖U e p‖ = ‖∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
            if r * m ≤ N then Ae r * Be m * p.2 ((r * m : ℕ) : ZMod p.1) else 0‖ := by
        intro p
        simp only [hUdef, hPdef]
        rw [sw349_U_aggregate_a7m4 hN4096 hi e p]
        congr 1
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro m hm
        have hmle : m ≤ N := (Finset.mem_Ioc.mp hm).2
        dsimp only [Ae, Be]
        simp only [hPdef, hmle, true_and]
      rw [hPbig_eq]
      calc (∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
              (fun p => U0 < (p.1 : ℝ)),
            (1 / (p.1.totient : ℝ)) * ‖U e p‖)
          = ∑ p ∈ (LeanLab.PNTPort.BV.primSigma D).filter
              (fun p => U0 < (p.1 : ℝ)),
              (1 / (p.1.totient : ℝ)) *
                ‖∑ r ∈ Finset.Ioc 1 N, ∑ m ∈ Finset.Ioc 0 N,
                  if r * m ≤ N then Ae r * Be m * p.2 ((r * m : ℕ) : ZMod p.1) else 0‖ := by
              apply Finset.sum_congr rfl
              intro p _
              rw [hUeq p]
        _ ≤ Cb * L ^ 3 *
              ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by
              simpa [hL] using hbe
    calc (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
        ≤ ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) *
            (Cb * L ^ 3 *
              ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)) := by
            apply Finset.sum_le_sum
            intro e _
            exact mul_le_mul_of_nonneg_left (hinner_e e)
              (div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ = (∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ))) *
            (Cb * L ^ 3 *
              ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)) := by
            rw [Finset.sum_mul]
      _ ≤ (Ctot * (1 + L)) *
            (Cb * L ^ 3 *
              ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have hle := hsumtot D
            have hlogD_le' : 1 + Real.log (D : ℝ) ≤ 1 + L := by linarith
            exact le_trans hle (mul_le_mul_of_nonneg_left hlogD_le' hCtot.le)
      _ = Ctot * (1 + L) * Cb * L ^ 3 *
            ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by ring
  have hLarge : (∑ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ Pbig, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      ≤ Cfin * (N : ℝ) / L ^ 5 := by
    refine hLarge_core.trans ?_
    have hCfac : Ctot * (1 + L) * Cb * L ^ 3 ≤ 2 * Ctp * Cbp * L ^ 4 := by
      have h1 : Ctot ≤ Ctp := hCtpC
      have h2 : Cb ≤ Cbp := hCbpC
      have h3 : 1 + L ≤ 2 * L := by linarith
      calc Ctot * (1 + L) * Cb * L ^ 3 ≤ Ctp * (2 * L) * Cbp * L ^ 3 := by
            apply mul_le_mul
            · apply mul_le_mul
              · apply mul_le_mul h1 h3 (by linarith) hCtp0
              · exact h2
              · exact hCb.le
              · positivity
            · exact le_rfl
            · positivity
            · positivity
        _ = 2 * Ctp * Cbp * L ^ 4 := by ring
    have hNpow : (N : ℝ) ^ (5 / 6 : ℝ) = (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) := by
      rw [eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne']
      rw [← Real.rpow_add hNpos]
      norm_num
    have hterm2 : L ^ 4 * (N : ℝ) ^ (5 / 6 : ℝ) ≤ (N : ℝ) / L ^ 5 := by
      have hstep : L ^ 4 / (N : ℝ) ^ (1 / 6 : ℝ) ≤ 1 / L ^ 5 := by
        calc L ^ 4 / (N : ℝ) ^ (1 / 6 : ℝ) ≤ L ^ 4 / L ^ 16 := by
              apply div_le_div_of_nonneg_left (by positivity) (by positivity) hlog16
          _ = 1 / L ^ 12 := by
              field_simp <;> ring
          _ ≤ 1 / L ^ 5 := by
              apply one_div_le_one_div_of_le (by positivity)
              exact pow_le_pow_right₀ hL1 (by norm_num : 5 ≤ 12)
      calc L ^ 4 * (N : ℝ) ^ (5 / 6 : ℝ)
          = (N : ℝ) * (L ^ 4 / (N : ℝ) ^ (1 / 6 : ℝ)) := by
              rw [hNpow]
              field_simp
          _ ≤ (N : ℝ) * (1 / L ^ 5) := by
              apply mul_le_mul_of_nonneg_left hstep hNpos.le
          _ = (N : ℝ) / L ^ 5 := by ring
    have hterm3 : L ^ 4 * ((N : ℝ) / L ^ 20) ≤ (N : ℝ) / L ^ 5 := by
      have h1 : L ^ 4 * ((N : ℝ) / L ^ 20) = (N : ℝ) / L ^ 16 := by
        field_simp <;> ring
      rw [h1]
      apply div_le_div_of_nonneg_left hNpos.le (by positivity)
      exact pow_le_pow_right₀ hL1 (by norm_num : 5 ≤ 16)
    have hBbase_le : ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) ≤
        262146 * ((N : ℝ) / L ^ 9) := by
      have e1 : (N : ℝ) / U0 = 262144 * ((N : ℝ) / L ^ 9) := by
        rw [hU0def]
        field_simp <;> ring
      have e2 : (N : ℝ) ^ (5 / 6 : ℝ) ≤ (N : ℝ) / L ^ 9 := by
        rw [hNpow]
        have hL9 : L ^ 9 ≤ (N : ℝ) ^ (1 / 6 : ℝ) := by
          have h1 : L ^ 9 ≤ L ^ 16 := pow_le_pow_right₀ hL1 (by norm_num : 9 ≤ 16)
          exact le_trans h1 hlog16
        exact div_le_div_of_nonneg_left hNpos.le (by positivity) hL9
      have e3 : (N : ℝ) / L ^ 20 ≤ (N : ℝ) / L ^ 9 := by
        apply div_le_div_of_nonneg_left hNpos.le (by positivity)
        exact pow_le_pow_right₀ hL1 (by norm_num : 9 ≤ 20)
      calc (N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20
          = 262144 * ((N : ℝ) / L ^ 9) + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20 := by
              rw [e1]
        _ ≤ 262144 * ((N : ℝ) / L ^ 9) + (N : ℝ) / L ^ 9 + (N : ℝ) / L ^ 9 := by
              linarith [e2, e3]
        _ = 262146 * ((N : ℝ) / L ^ 9) := by ring
    have hS1 : 1 ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCtp0, hCbp0]
    have hSnon : 0 ≤ Kp + Ctp + Cbp + 1 := by linarith [hS1]
    have hCtpS : Ctp ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCbp0]
    have hCbpS : Cbp ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCtp0]
    have hconst : 2 * Ctp * Cbp * 262146 ≤ Cfin := by
      rw [hCfin]
      have hS2 : 1 ≤ (Kp + Ctp + Cbp + 1) ^ 2 := one_le_pow₀ hS1
      have hS24 : (Kp + Ctp + Cbp + 1) ^ 2 ≤ (Kp + Ctp + Cbp + 1) ^ 4 :=
        pow_le_pow_right₀ hS1 (by norm_num : 2 ≤ 4)
      have hprod : Ctp * Cbp ≤ (Kp + Ctp + Cbp + 1) ^ 2 := by
        simpa [pow_two] using mul_le_mul hCtpS hCbpS hCbp0 hSnon
      have h1 : 2 * Ctp * Cbp * 262146 ≤ 524292 * (Kp + Ctp + Cbp + 1) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 524292)
        calc 2 * Ctp * Cbp * 262146 = 524292 * (Ctp * Cbp) := by ring
          _ ≤ 524292 * (Kp + Ctp + Cbp + 1) ^ 2 := h
      have h2 : 524292 * (Kp + Ctp + Cbp + 1) ^ 2 ≤
          10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 := by
        have hS4non : 0 ≤ (Kp + Ctp + Cbp + 1) ^ 4 := by positivity
        have hm1 := mul_le_mul_of_nonneg_left hS24 (by norm_num : (0 : ℝ) ≤ 524292)
        have hm2 := mul_le_mul_of_nonneg_right
          (by norm_num : (524292 : ℝ) ≤ 10 ^ 12) hS4non
        linarith only [hm1, hm2]
      linarith only [h1, h2]
    calc Ctot * (1 + L) * Cb * L ^ 3 *
          ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)
        ≤ (2 * Ctp * Cbp * L ^ 4) *
            ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20) := by
            apply mul_le_mul_of_nonneg_right hCfac (by positivity)
      _ = 2 * Ctp * Cbp * (L ^ 4 *
            ((N : ℝ) / U0 + (N : ℝ) ^ (5 / 6 : ℝ) + (N : ℝ) / L ^ 20)) := by ring
      _ ≤ 2 * Ctp * Cbp * (L ^ 4 * (262146 * ((N : ℝ) / L ^ 9))) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hBbase_le (by positivity)
      _ = (2 * Ctp * Cbp * 262146) * ((N : ℝ) / L ^ 5) := by
            field_simp <;> ring
      _ ≤ Cfin * ((N : ℝ) / L ^ 5) := by
            apply mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = Cfin * (N : ℝ) / L ^ 5 := by ring
  -- the small moduli, p at most U0
  set Bsmall : ℝ := Kp * (N : ℝ) * (1 + L) ^ 2 *
      Real.exp (-(c0 / 2) * Real.sqrt L) +
      4 * (N : ℝ) ^ (5 / 6 : ℝ) * (L / Real.log 2) with hBsmalldef
  have hN14_ge2 : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hpow : ((4096 : ℝ)) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN4096) (by norm_num)
    have h4096 : ((4096 : ℝ)) ^ (1 / 4 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by
      rw [show (4096 : ℝ) = ((2 : ℝ) ^ (12 : ℕ)) by norm_num,
        ← Real.rpow_natCast (2 : ℝ) 12, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_num
    rw [h4096] at hpow
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h8] at hpow
    linarith
  have hsmallpoint : ∀ p ∈ Psmall, ∀ e : ℕ, 1 ≤ e → e ≤ N →
      ‖U e p‖ ≤ Bsmall := by
    intro p hpP e he1 heN
    have hpP' := Finset.mem_filter.mp hpP
    have hpA : p ∈ PA := hpP'.1
    have hpnot : ¬ U0 < (p.1 : ℝ) := hpP'.2
    have hpU : (p.1 : ℝ) ≤ U0 := le_of_not_gt hpnot
    have hpA' := Finset.mem_filter.mp hpA
    have hpIn : p ∈ LeanLab.PNTPort.BV.primSigma D := hpA'.1
    have hp2 : 2 ≤ p.1 := hpA'.2
    have hp1 : 1 ≤ p.1 := by omega
    haveI : NeZero p.1 := ⟨by omega⟩
    have hpPrim : p.2.IsPrimitive := by
      unfold LeanLab.PNTPort.BV.primSigma at hpIn
      have hmem := (Finset.mem_sigma.mp hpIn).2
      exact (Finset.mem_filter.mp hmem).2
    have hpne1 : p.2 ≠ 1 := by
      intro h1
      have hcond : p.2.conductor = p.1 := (DirichletCharacter.isPrimitive_def p.2).mp hpPrim
      have hc1 : p.2.conductor = 1 := by rw [h1, DirichletCharacter.conductor_one]
      omega
    have hq_bound : ∀ q ∈ P,
        ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ ≤
          Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
              Real.exp (-(c0 / 2) * Real.sqrt L) +
            (e.primeFactors.card : ℝ) := by
      intro q hq
      set r : ℕ := q.1 * q.2 with hr
      have hrpos : 0 < r := by
        rcases sw349_pair_props_a7m4 hN2 hi (hq : q ∈ switchedPairsAux_a7m4 N i) with
          ⟨hq1P, hq2P, -⟩
        rw [hr]
        exact Nat.mul_pos (by have := hq1P.two_le; omega)
          (by have := hq2P.two_le; omega)
      set Xr : ℝ := (N : ℝ) / ((r : ℕ) : ℝ) with hXr
      have hfloor : ⌊Xr⌋₊ = N / r := by
        rw [hXr]
        exact Nat.floor_div_eq_div N r
      have hXb := sw349_pair_X_bounds_a7m4 hN4096 hi hq
      dsimp only at hXb
      have hXge : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Xr := by
        have h1 : ((N / (q.1 * q.2) : ℕ) : ℝ) ≤ Xr := by
          rw [hXr, hr]
          exact Nat.cast_div_le
        exact le_trans hXb.1 h1
      have hX2 : 2 ≤ Xr := le_trans hN14_ge2 hXge
      have hXpi : Npi ≤ Xr := le_trans hNpi_le hXge
      have hLhalf : L / 4 ≤ Real.log Xr := by
        have hpos : (0 : ℝ) < (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hNpos _
        have hlog := Real.log_le_log hpos hXge
        rw [Real.log_rpow hNpos (1 / 4 : ℝ)] at hlog
        have : (1 / 4 : ℝ) * L = L / 4 := by ring
        linarith
      have hlog_pow : (p.1 : ℝ) ≤ Real.log Xr ^ (9 : ℝ) := by
        have hpow9 : (L / 4) ^ 9 ≤ (Real.log Xr) ^ 9 := by
          apply pow_le_pow_left₀ (by positivity)
          exact hLhalf
        have hUeq : (L / 4) ^ 9 = U0 := by
          rw [hU0def, div_pow]
          norm_num
        have hle : (p.1 : ℝ) ≤ (L / 4) ^ 9 := by
          rw [hUeq]
          exact hpU
        rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact le_trans hle hpow9
      set Tq : Finset ℕ := (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime
        with hTq
      set Fq : ℂ := ∑ m ∈ Tq, p.2 ((m : ℕ) : ZMod p.1) with hFq
      have hFq_eq_pi : Fq =
          ∑ n ∈ (Finset.range (⌊Xr⌋₊ + 1)).filter Nat.Prime,
            p.2 (n : ZMod p.1) := by
        rw [hFq, hTq, hfloor]
      have hpiq := hpi Xr hXpi p.1 hp1 p.2 hpne1 hlog_pow
      have hpiq' : ‖Fq‖ ≤ Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) := by
        have h1 : ‖Fq‖ ≤ K0 * Xr * Real.exp (-c0 * Real.sqrt (Real.log Xr)) := by
          rw [hFq_eq_pi]
          exact hpiq
        have hsqrt_le : Real.sqrt (L / 4) ≤ Real.sqrt (Real.log Xr) :=
          Real.sqrt_le_sqrt hLhalf
        have hsqrt_eq : Real.sqrt (L / 4) = Real.sqrt L / 2 := by
          rw [show L / 4 = L * (1 / 4) by ring, Real.sqrt_mul hLpos.le]
          norm_num <;> ring
        have hsqrt_half : Real.sqrt L / 2 ≤ Real.sqrt (Real.log Xr) := by
          rwa [← hsqrt_eq]
        have hexp_le : Real.exp (-c0 * Real.sqrt (Real.log Xr)) ≤
            Real.exp (-(c0 / 2) * Real.sqrt L) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left hsqrt_half hc0.le
          linarith
        have hXr0 : 0 ≤ Xr := le_trans (by norm_num : (0:ℝ) ≤ 2) hX2
        have he0 : 0 ≤ Real.exp (-c0 * Real.sqrt (Real.log Xr)) := Real.exp_pos _ |>.le
        have hKle : K0 * Xr * Real.exp (-c0 * Real.sqrt (Real.log Xr)) ≤
            Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) := by
          have hK := hKpK
          have hprod0 : 0 ≤ Xr * Real.exp (-c0 * Real.sqrt (Real.log Xr)) := mul_nonneg hXr0 he0
          have h1 := mul_le_mul_of_nonneg_right hK hXr0
          have h2 := mul_le_mul_of_nonneg_right h1 he0
          have h3 := mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hKp0 hXr0)
          nlinarith [h2, h3]
        exact le_trans h1 hKle
      -- split off the primes dividing e
      have hsplit_sum : (∑ m ∈ Tq,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0) =
          Fq - ∑ m ∈ Tq, (if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0) := by
        rw [hFq, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro m _
        by_cases hc : Nat.Coprime m e <;> simp [hc]
      have hbadnorm : ‖∑ m ∈ Tq, (if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0)‖ ≤
          (e.primeFactors.card : ℝ) := by
        refine (norm_sum_le _ _).trans ?_
        calc (∑ m ∈ Tq, ‖if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖)
            ≤ ∑ m ∈ Tq, (if ¬ Nat.Coprime m e then (1 : ℝ) else 0) := by
              apply Finset.sum_le_sum
              intro m _
              by_cases hc : ¬ Nat.Coprime m e
              · rw [if_pos hc, if_pos hc]
                exact DirichletCharacter.norm_le_one p.2 _
              · rw [if_neg hc, if_neg hc]; simp
          _ = ((Tq.filter (fun m => ¬ Nat.Coprime m e)).card : ℝ) := by
              simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
                Nat.cast_zero]
          _ ≤ (e.primeFactors.card : ℝ) := by
              have hsub : Tq.filter (fun m => ¬ Nat.Coprime m e) ⊆ e.primeFactors := by
                intro m hm
                rw [Finset.mem_filter] at hm
                have hmP : m.Prime := (Finset.mem_filter.mp hm.1).2
                have hnc : ¬ Nat.Coprime m e := hm.2
                have hmd : m ∣ e := by
                  by_contra h
                  exact hnc ((Nat.Prime.coprime_iff_not_dvd hmP).mpr h)
                exact Nat.mem_primeFactors.mpr ⟨hmP, hmd, by omega⟩
              exact_mod_cast Finset.card_le_card hsub
      have hinner_le : ‖∑ m ∈ Tq, if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ ≤
          Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ) := by
        rw [hsplit_sum]
        have htri := norm_sub_le Fq
          (∑ m ∈ Tq, (if ¬ Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0))
        exact htri.trans (add_le_add hpiq' hbadnorm)
      -- convert to the weighted bound with Xr = N / r
      calc ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖
          = ‖∑ m ∈ Tq, if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ := by
              rw [hTq]
        _ ≤ Kp * Xr * Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ) := hinner_le
        _ = Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
              Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ) := by rw [hXr, hr]
    -- sum over the pairs and use the pi bound and the divisor count
    have hU_le : ‖U e p‖ ≤
        ∑ q ∈ P, ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ := by
      simp only [hUdef]
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro q _
      by_cases hc : Nat.Coprime (q.1 * q.2) e
      · rw [if_pos hc]
        refine (norm_mul _ _).le.trans ?_
        have h1 : ‖p.2 ((q.1 * q.2 : ℕ) : ZMod p.1)‖ ≤ 1 :=
          DirichletCharacter.norm_le_one p.2 _
        exact mul_le_of_le_one_left (norm_nonneg _) h1
      · rw [if_neg hc, norm_zero]
        exact norm_nonneg _
    have hsum_q : ∑ q ∈ P, ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
            if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖ ≤
        Kp * ((N : ℝ) * (1 + L) ^ 2) * Real.exp (-(c0 / 2) * Real.sqrt L) +
          ((P.card : ℝ) * (L / Real.log 2)) := by
      have h1 : ∑ q ∈ P, (Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
              Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ))
          = Kp * Real.exp (-(c0 / 2) * Real.sqrt L) *
              (∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) +
            (P.card : ℝ) * (e.primeFactors.card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro q _
          ring
      have hXsum : (∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) ≤ (N : ℝ) * (1 + L) ^ 2 := by
        have hqle : ∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) ≤
            (N : ℝ) * ∑ q ∈ P, (1 : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro q _
          rw [Nat.cast_mul, one_div, div_eq_mul_inv]
        refine hqle.trans ?_
        apply mul_le_mul_of_nonneg_left _ hNpos.le
        have := sw349_pair_recip_sum_le_a7m4 hN4096 hi
        have hL' : (1 + L) ^ 2 = (1 + Real.log (N : ℝ)) ^ 2 := by rw [hL]
        rwa [hL']
      have hcard_e : (e.primeFactors.card : ℝ) ≤ L / Real.log 2 := by
        have h := sw349_card_primeFactors_le_log_a7m4 e he1
        have hloge : Real.log (e : ℝ) ≤ L := by
          have hepos : (0 : ℝ) < (e : ℝ) := by
            exact_mod_cast (show 0 < e by omega)
          rw [hL]
          apply Real.log_le_log hepos
          exact_mod_cast heN
        have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        calc (e.primeFactors.card : ℝ) ≤ Real.log (e : ℝ) / Real.log 2 := h
          _ ≤ L / Real.log 2 := div_le_div_of_nonneg_right hloge hl2.le
      calc ∑ q ∈ P, ‖∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
              if Nat.Coprime m e then p.2 ((m : ℕ) : ZMod p.1) else 0‖
          ≤ ∑ q ∈ P, (Kp * ((N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) *
                Real.exp (-(c0 / 2) * Real.sqrt L) + (e.primeFactors.card : ℝ)) :=
              Finset.sum_le_sum hq_bound
        _ = Kp * Real.exp (-(c0 / 2) * Real.sqrt L) *
              (∑ q ∈ P, (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ)) +
            (P.card : ℝ) * (e.primeFactors.card : ℝ) := h1
        _ ≤ Kp * Real.exp (-(c0 / 2) * Real.sqrt L) *
              ((N : ℝ) * (1 + L) ^ 2) +
            (P.card : ℝ) * (L / Real.log 2) := by
              apply add_le_add
              · apply mul_le_mul_of_nonneg_left hXsum (by positivity)
              · apply mul_le_mul_of_nonneg_left hcard_e (by positivity)
        _ = Kp * ((N : ℝ) * (1 + L) ^ 2) *
              Real.exp (-(c0 / 2) * Real.sqrt L) +
            (P.card : ℝ) * (L / Real.log 2) := by ring
    have hPcard : (P.card : ℝ) ≤ 4 * (N : ℝ) ^ (5 / 6 : ℝ) :=
      sw349_card_switchedPairs_le_a7m4 hN4096 hi
    have hU_final : ‖U e p‖ ≤
        Kp * ((N : ℝ) * (1 + L) ^ 2) * Real.exp (-(c0 / 2) * Real.sqrt L) +
          4 * (N : ℝ) ^ (5 / 6 : ℝ) * (L / Real.log 2) := by
      refine hU_le.trans (hsum_q.trans ?_)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hPcard
        (div_nonneg hLpos.le (Real.log_pos (by norm_num)).le))
    -- compare with Bsmall
    have hKpNle : Kp * ((N : ℝ) * (1 + L) ^ 2) *
        Real.exp (-(c0 / 2) * Real.sqrt L) =
        Kp * (N : ℝ) * (1 + L) ^ 2 * Real.exp (-(c0 / 2) * Real.sqrt L) := by ring
    rw [hBsmalldef]
    linarith [hU_final, hKpNle]
  -- sum the small part
  have hPsmall_weight : (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ))) ≤ U0 := by
    let Q0 : ℕ := ⌊U0⌋₊
    have hQ0 : (Q0 : ℝ) ≤ U0 := Nat.floor_le hU0_nonneg
    have hsub : Psmall ⊆ LeanLab.PNTPort.BV.primSigma Q0 := by
      intro p hp
      have hpA : p ∈ PA := (Finset.mem_filter.mp hp).1
      have hpA' := Finset.mem_filter.mp hpA
      have hpIn : p ∈ LeanLab.PNTPort.BV.primSigma D := hpA'.1
      have hpnot : ¬ U0 < (p.1 : ℝ) := (Finset.mem_filter.mp hp).2
      have hpU : (p.1 : ℝ) ≤ U0 := le_of_not_gt hpnot
      have hp_le_floor : p.1 ≤ Q0 := Nat.le_floor hpU
      unfold LeanLab.PNTPort.BV.primSigma at hpIn ⊢
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨
        (Finset.mem_Icc.mp (Finset.mem_sigma.mp hpIn).1).1, hp_le_floor⟩,
        (Finset.mem_sigma.mp hpIn).2⟩
    have hsumQ := LeanLab.PNTPort.BV.sum_inv_totient_primSigma_le Q0
      (fun _ => True) (by norm_num : (0 : ℝ) ≤ 1)
    have hsumQ' : (∑ p ∈ LeanLab.PNTPort.BV.primSigma Q0, (1 : ℝ) / (p.1.totient : ℝ)) ≤
        (Q0 : ℝ) := by
      have h := hsumQ
      have hset : (LeanLab.PNTPort.BV.primSigma Q0).filter (fun _ => True) =
          LeanLab.PNTPort.BV.primSigma Q0 := by ext p; simp
      rw [hset] at h
      simpa using h
    calc (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)))
        ≤ ∑ p ∈ LeanLab.PNTPort.BV.primSigma Q0, (1 / (p.1.totient : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _))
      _ ≤ (Q0 : ℝ) := hsumQ'
      _ ≤ U0 := hQ0
  have hBsmall_nonneg : 0 ≤ Bsmall := by
    rw [hBsmalldef]
    positivity
  have hSmall : (∑ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
      ≤ Cfin * (N : ℝ) / L ^ 5 := by
    have hinner_bound : ∀ e ∈ Finset.Icc 1 D,
        (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖
        ≤ (1 / (e.totient : ℝ)) * (U0 * Bsmall) := by
      intro e he
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      have heN : e ≤ N := le_trans (Finset.mem_Icc.mp he).2 hDN
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (Nat.cast_nonneg _))
      calc ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖
          ≤ ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * Bsmall := by
            apply Finset.sum_le_sum
            intro p hp
            exact mul_le_mul_of_nonneg_left (hsmallpoint p hp e he1 heN)
              (div_nonneg zero_le_one (Nat.cast_nonneg _))
        _ = (∑ p ∈ Psmall, (1 / (p.1.totient : ℝ))) * Bsmall := by
            rw [← Finset.sum_mul]
        _ ≤ U0 * Bsmall := by
            apply mul_le_mul_of_nonneg_right hPsmall_weight hBsmall_nonneg
    have hsum_small_le : (∑ e ∈ Finset.Icc 1 D,
          (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
        ≤ Ctot * (1 + L) * (U0 * Bsmall) := by
      calc (∑ e ∈ Finset.Icc 1 D,
            (1 / (e.totient : ℝ)) * ∑ p ∈ Psmall, (1 / (p.1.totient : ℝ)) * ‖U e p‖)
          ≤ ∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ)) * (U0 * Bsmall) :=
            Finset.sum_le_sum hinner_bound
        _ = (∑ e ∈ Finset.Icc 1 D, (1 / (e.totient : ℝ))) * (U0 * Bsmall) := by
            rw [← Finset.sum_mul]
        _ ≤ (Ctot * (1 + Real.log (D : ℝ))) * (U0 * Bsmall) := by
            apply mul_le_mul_of_nonneg_right (hsumtot D) (by positivity)
        _ ≤ (Ctot * (1 + L)) * (U0 * Bsmall) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (by linarith : 1 + Real.log (D : ℝ) ≤ 1 + L) hCtot.le
    refine hsum_small_le.trans ?_
    have hBsplit : Ctot * (1 + L) * (U0 * Bsmall) =
        Ctot * (1 + L) * (U0 * (Kp * (N : ℝ) * (1 + L) ^ 2 *
          Real.exp (-(c0 / 2) * Real.sqrt L))) +
        Ctot * (1 + L) * (U0 * (4 * (N : ℝ) ^ (5 / 6 : ℝ) * (L / Real.log 2))) := by
      rw [hBsmalldef]
      ring
    rw [hBsplit]
    have hterm_exp : Ctot * (1 + L) * (U0 * (Kp * (N : ℝ) * (1 + L) ^ 2 *
          Real.exp (-(c0 / 2) * Real.sqrt L))) ≤ (Cfin / 2) * (N : ℝ) / L ^ 5 := by
      have hL2 : 1 + L ≤ 2 * L := by linarith
      have hL3 : (1 + L) ^ 3 ≤ 8 * L ^ 3 := by
        have h1 : 0 ≤ 1 + L := by linarith
        have p := pow_le_pow_left₀ h1 hL2 3
        nlinarith
      have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hexp_pos : 0 < Real.exp (-(c0 / 2) * Real.sqrt L) := Real.exp_pos _
      have hcoef : Ctot * (1 + L) * (U0 * (Kp * (N : ℝ) * (1 + L) ^ 2 *
            Real.exp (-(c0 / 2) * Real.sqrt L))) =
          Ctot * Kp * (N : ℝ) * U0 * (1 + L) ^ 3 *
            Real.exp (-(c0 / 2) * Real.sqrt L) := by ring
      rw [hcoef, hU0def]
      have hstep1 : Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) * (1 + L) ^ 3 *
            Real.exp (-(c0 / 2) * Real.sqrt L) ≤
          Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) * (8 * L ^ 3) *
            Real.exp (-(c0 / 2) * Real.sqrt L) := by
        have hnon : 0 ≤ Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) *
            Real.exp (-(c0 / 2) * Real.sqrt L) := by
          have hK0' : 0 ≤ Kp := hKp0
          positivity
        have := mul_le_mul_of_nonneg_left hL3 hnon
        have heq : Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) *
            Real.exp (-(c0 / 2) * Real.sqrt L) * (1 + L) ^ 3 =
            Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) * (1 + L) ^ 3 *
              Real.exp (-(c0 / 2) * Real.sqrt L) := by ring
        -- use direct nlinarith? simpler:
        calc Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) * (1 + L) ^ 3 *
              Real.exp (-(c0 / 2) * Real.sqrt L)
            = (Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) *
                Real.exp (-(c0 / 2) * Real.sqrt L)) * (1 + L) ^ 3 := by ring
          _ ≤ (Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) *
                Real.exp (-(c0 / 2) * Real.sqrt L)) * (8 * L ^ 3) := this
          _ = _ := by ring
      have hstep2 : Ctot * Kp * (N : ℝ) * (L ^ 9 / 262144) * (8 * L ^ 3) *
            Real.exp (-(c0 / 2) * Real.sqrt L) =
          (8 * Ctot * Kp / 262144) * (N : ℝ) * (L ^ 12 *
            Real.exp (-(c0 / 2) * Real.sqrt L)) := by ring
      have hstep3 : L ^ 12 * Real.exp (-(c0 / 2) * Real.sqrt L) ≤ 1 / L ^ 5 := by
        have hL17 := hdec17
        have hL5pos : 0 < L ^ 5 := pow_pos hLpos 5
        rw [le_div_iff₀ hL5pos]
        have hmul : (L ^ 12 * Real.exp (-(c0 / 2) * Real.sqrt L)) * L ^ 5 =
            L ^ 17 * Real.exp (-(c0 / 2) * Real.sqrt L) := by ring
        rw [hmul]
        exact hL17
      have hstep4 : (8 * Ctot * Kp / 262144) * (N : ℝ) * (L ^ 12 *
            Real.exp (-(c0 / 2) * Real.sqrt L)) ≤
          (8 * Ctot * Kp / 262144) * (N : ℝ) * (1 / L ^ 5) := by
        apply mul_le_mul_of_nonneg_left hstep3
        positivity
      have hstep5 : (8 * Ctot * Kp / 262144) * (N : ℝ) * (1 / L ^ 5) ≤
          (Cfin / 2) * (N : ℝ) / L ^ 5 := by
        have hcoefle : (8 * Ctot * Kp / 262144) ≤ Cfin / 2 := by
          have hCtp' : Ctot ≤ Ctp := hCtpC
          have hS1 : 1 ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCtp0, hCbp0]
          have hSnon : 0 ≤ Kp + Ctp + Cbp + 1 := by linarith
          have hKpS : Kp ≤ Kp + Ctp + Cbp + 1 := by linarith [hCtp0, hCbp0]
          have hCtpS : Ctp ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCbp0]
          have hprod : Kp * Ctp ≤ (Kp + Ctp + Cbp + 1) ^ 2 := by
            have := mul_le_mul hKpS hCtpS hCtp0 hSnon
            nlinarith
          have hS24 : (Kp + Ctp + Cbp + 1) ^ 2 ≤ (Kp + Ctp + Cbp + 1) ^ 4 :=
            pow_le_pow_right₀ hS1 (by norm_num : 2 ≤ 4)
          rw [hCfin]
          have hnum : 8 * Ctot * Kp / 262144 ≤ Ctp * Kp := by
            have hpos : 0 < Ctp * Kp + 1 := by nlinarith [hKp0,hCtp0]
            have h1 : 8 * Ctot * Kp / 262144 ≤ Ctot * Kp := by
              rw [div_le_iff₀ (by norm_num : (0:ℝ) < 262144)]
              have hCtpKp : 0 ≤ Ctot * Kp := mul_nonneg hCtot.le hKp0
              nlinarith
            have h2 : Ctot * Kp ≤ Ctp * Kp := by
              apply mul_le_mul_of_nonneg_right hCtp' hKp0
            linarith
          have h3 : Ctp * Kp ≤ (Kp + Ctp + Cbp + 1) ^ 2 := by
            have := mul_le_mul hCtpS hKpS hKp0 hSnon
            nlinarith
          have h4 : (Kp + Ctp + Cbp + 1) ^ 2 ≤
              10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 / 2 := by
            have hS4non : 0 ≤ (Kp + Ctp + Cbp + 1) ^ 4 := by positivity
            have h10 : (1 : ℝ) ≤ 10 ^ 12 / 2 := by norm_num
            calc (Kp + Ctp + Cbp + 1) ^ 2 ≤ (Kp + Ctp + Cbp + 1) ^ 4 := hS24
              _ = 1 * (Kp + Ctp + Cbp + 1) ^ 4 := by ring
              _ ≤ (10 ^ 12 / 2) * (Kp + Ctp + Cbp + 1) ^ 4 :=
                  mul_le_mul_of_nonneg_right h10 hS4non
              _ = 10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 / 2 := by ring
          linarith
        calc (8 * Ctot * Kp / 262144) * (N : ℝ) * (1 / L ^ 5)
            = (8 * Ctot * Kp / 262144) * ((N : ℝ) / L ^ 5) := by ring
          _ ≤ (Cfin / 2) * ((N : ℝ) / L ^ 5) := by
              apply mul_le_mul_of_nonneg_right hcoefle (by positivity)
          _ = (Cfin / 2) * (N : ℝ) / L ^ 5 := by ring
      linarith [hstep1, hstep2, hstep4]
    have hterm_poly : Ctot * (1 + L) * (U0 * (4 * (N : ℝ) ^ (5 / 6 : ℝ) *
          (L / Real.log 2))) ≤ (Cfin / 2) * (N : ℝ) / L ^ 5 := by
      have hL2 : 1 + L ≤ 2 * L := by linarith
      have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hcoef : Ctot * (1 + L) * (U0 * (4 * (N : ℝ) ^ (5 / 6 : ℝ) *
            (L / Real.log 2))) =
          (4 * Ctot / Real.log 2) * (N : ℝ) ^ (5 / 6 : ℝ) * U0 * L * (1 + L) := by
        ring
      rw [hcoef, hU0def]
      have hstepL : L ^ 9 * L * (1 + L) ≤ 2 * L ^ 11 := by
        have : L ^ 9 * L = L ^ 10 := by ring
        rw [this]
        have h1 : L ^ 10 * (1 + L) ≤ L ^ 10 * (2 * L) := by
          apply mul_le_mul_of_nonneg_left hL2 (by positivity)
        calc L ^ 10 * (1 + L) ≤ L ^ 10 * (2 * L) := h1
          _ = 2 * L ^ 11 := by ring
      have hpoly_expr : (4 * Ctot / Real.log 2) * (N : ℝ) ^ (5 / 6 : ℝ) *
            (L ^ 9 / 262144) * L * (1 + L) =
          (4 * Ctot / (262144 * Real.log 2)) * (N : ℝ) ^ (5 / 6 : ℝ) *
            (L ^ 9 * L * (1 + L)) := by
        field_simp <;> ring
      rw [hpoly_expr]
      have hstep1 : (4 * Ctot / (262144 * Real.log 2)) * (N : ℝ) ^ (5 / 6 : ℝ) *
            (L ^ 9 * L * (1 + L)) ≤
          (4 * Ctot / (262144 * Real.log 2)) * (N : ℝ) ^ (5 / 6 : ℝ) *
            (2 * L ^ 11) := by
        apply mul_le_mul_of_nonneg_left hstepL
        positivity
      have hNpow : (N : ℝ) ^ (5 / 6 : ℝ) = (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hNpos _).ne']
        rw [← Real.rpow_add hNpos]
        norm_num
      have hstep2 : (N : ℝ) ^ (5 / 6 : ℝ) * (2 * L ^ 11) ≤ 2 * ((N : ℝ) / L ^ 5) := by
        have hdiv1 : L ^ 11 / (N : ℝ) ^ (1 / 6 : ℝ) ≤ 1 / L ^ 5 := by
          calc L ^ 11 / (N : ℝ) ^ (1 / 6 : ℝ) ≤ L ^ 11 / L ^ 16 := by
                apply div_le_div_of_nonneg_left (by positivity) (by positivity) hlog16
            _ = 1 / L ^ 5 := by
                field_simp <;> ring
        rw [hNpow]
        calc (N : ℝ) / (N : ℝ) ^ (1 / 6 : ℝ) * (2 * L ^ 11)
            = (N : ℝ) * (2 * (L ^ 11 / (N : ℝ) ^ (1 / 6 : ℝ))) := by
                field_simp <;> ring
          _ ≤ (N : ℝ) * (2 * (1 / L ^ 5)) := by
                apply mul_le_mul_of_nonneg_left _ hNpos.le
                apply mul_le_mul_of_nonneg_left hdiv1 (by norm_num)
          _ = 2 * ((N : ℝ) / L ^ 5) := by ring
      have hstep3 : (4 * Ctot / (262144 * Real.log 2)) * (N : ℝ) ^ (5 / 6 : ℝ) *
            (2 * L ^ 11) ≤
          (8 * Ctot / (262144 * Real.log 2)) * ((N : ℝ) / L ^ 5) := by
        calc (4 * Ctot / (262144 * Real.log 2)) * (N : ℝ) ^ (5 / 6 : ℝ) *
              (2 * L ^ 11)
            = (4 * Ctot / (262144 * Real.log 2)) *
                ((N : ℝ) ^ (5 / 6 : ℝ) * (2 * L ^ 11)) := by ring
          _ ≤ (4 * Ctot / (262144 * Real.log 2)) * (2 * ((N : ℝ) / L ^ 5)) := by
                apply mul_le_mul_of_nonneg_left hstep2; positivity
          _ = (8 * Ctot / (262144 * Real.log 2)) * ((N : ℝ) / L ^ 5) := by ring
      have hstep4 : (8 * Ctot / (262144 * Real.log 2)) * ((N : ℝ) / L ^ 5) ≤
          (Cfin / 2) * (N : ℝ) / L ^ 5 := by
        have hcoefle : (8 * Ctot / (262144 * Real.log 2)) ≤ Cfin / 2 := by
          have hCtp' : Ctot ≤ Ctp := hCtpC
          have hS1 : 1 ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCtp0, hCbp0]
          have hS4 : Kp + Ctp + Cbp + 1 ≤ (Kp + Ctp + Cbp + 1) ^ 4 := by
            have h := pow_le_pow_right₀ hS1 (by norm_num : 1 ≤ 4)
            simpa using h
          have hloghalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
            have := Real.log_two_gt_d9
            linarith
          have h1 : 8 * Ctot / (262144 * Real.log 2) ≤ 16 * Ctot / 262144 := by
            have hden1 : (0 : ℝ) < 262144 * Real.log 2 := by positivity
            have hden2 : (131072 : ℝ) ≤ 262144 * Real.log 2 := by nlinarith
            have hle := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 8 * Ctot by positivity)
              (by norm_num : (0 : ℝ) < 131072) hden2
            calc 8 * Ctot / (262144 * Real.log 2)
                ≤ 8 * Ctot / 131072 := hle
              _ = 16 * Ctot / 262144 := by field_simp <;> ring
          have h2 : 16 * Ctot / 262144 ≤ Ctot := by
            rw [div_le_iff₀ (by norm_num : (0:ℝ) < 262144)]
            have hC0 : 0 ≤ Ctot := hCtot.le
            nlinarith
          have h3 : Ctot ≤ Kp + Ctp + Cbp + 1 := by linarith [hKp0, hCbp0, hCtp']
          rw [hCfin]
          have hS4non : 0 ≤ (Kp + Ctp + Cbp + 1) ^ 4 := by positivity
          have h4 : (Kp + Ctp + Cbp + 1) ^ 4 ≤
              10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 / 2 := by
            have h10 : (1 : ℝ) ≤ 10 ^ 12 / 2 := by norm_num
            calc (Kp + Ctp + Cbp + 1) ^ 4 = 1 * (Kp + Ctp + Cbp + 1) ^ 4 := by ring
              _ ≤ (10 ^ 12 / 2) * (Kp + Ctp + Cbp + 1) ^ 4 :=
                  mul_le_mul_of_nonneg_right h10 hS4non
              _ = 10 ^ 12 * (Kp + Ctp + Cbp + 1) ^ 4 / 2 := by ring
          linarith
        calc (8 * Ctot / (262144 * Real.log 2)) * ((N : ℝ) / L ^ 5)
            ≤ (Cfin / 2) * ((N : ℝ) / L ^ 5) := by
              apply mul_le_mul_of_nonneg_right hcoefle (by positivity)
          _ = (Cfin / 2) * (N : ℝ) / L ^ 5 := by ring
      linarith [hstep1, hstep2, hstep3]
    have hsum2 := add_le_add hterm_exp hterm_poly
    have hEq2 : Cfin / 2 * (N : ℝ) / L ^ 5 + Cfin / 2 * (N : ℝ) / L ^ 5 =
        Cfin * (N : ℝ) / L ^ 5 := by ring
    exact le_trans hsum2 (le_of_eq hEq2)
  -- combine large and small
  have hcomb : Cfin * (N : ℝ) / L ^ 5 + Cfin * (N : ℝ) / L ^ 5 =
      (2 * Cfin) * (N : ℝ) / L ^ 5 := by ring
  exact le_trans (add_le_add hLarge hSmall) (le_of_eq hcomb)

lemma sw349_log_pow_le_const_rpow_a7m4 (k : ℕ) {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∃ X0 : ℝ, 1 ≤ X0 ∧ ∀ x : ℝ, X0 ≤ x →
      (Real.log x) ^ k ≤ c * x ^ r := by
  have hlo : (fun x : ℝ => Real.log x ^ ((k : ℝ))) =o[Filter.atTop]
      fun x : ℝ => x ^ r :=
    isLittleO_log_rpow_rpow_atTop (s := r) (k : ℝ) hr
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (hlo.bound hc)
  refine ⟨max X1 1, le_max_right _ _, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxX : X1 ≤ x := le_trans (le_max_left _ _) hx
  have h := hX1 x hxX
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hpow0 : 0 ≤ (Real.log x) ^ (k : ℝ) := Real.rpow_nonneg hlog0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hpow0,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) r),
    Real.rpow_natCast] at h
  exact h

set_option maxHeartbeats 2000000 in
lemma sw349_leaf_bound_a7m4 :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        (∑ d ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ B⌉₊).filter
            (fun d => Squarefree d ∧ d.Coprime N),
          |(∑ q ∈ switchedPairsAux_a7m4 N i,
              (((Finset.range (N + 1)).filter
                (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
            (∑ q ∈ switchedPairsAux_a7m4 N i,
              (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
              (d.totient : ℝ)|) ≤ η * Θ N := by
  classical
  obtain ⟨Cbad, hCbad, hbad⟩ := sw349_principal_bad_le_a7m4
  obtain ⟨Cnp, hCnp, N1np, hnp⟩ := sw349_nonprincipal_le_a7m4
  refine ⟨20, by norm_num, fun η hη => ?_⟩
  have htw : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  have hηt : 0 < η * LeanLab.ChenExplicit.twinC := mul_pos hη htw
  obtain ⟨Xlog, hXlog1, hXlog⟩ := sw349_log_pow_le_const_rpow_a7m4 20 (r := 1 / 2)
    (c := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨Xp1, hXp11, hXp1⟩ := sw349_log_pow_le_const_rpow_a7m4 5 (r := 1 / 10)
    (c := η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) (by norm_num) (by positivity)
  obtain ⟨Xp2, hXp21, hXp2⟩ := sw349_log_pow_le_const_rpow_a7m4 5 (r := 1 / 6)
    (c := η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) (by norm_num) (by positivity)
  obtain ⟨XlogA, hXlogA⟩ := Filter.eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually
      (Filter.eventually_ge_atTop (max 1 (3 * Cnp / (η * LeanLab.ChenExplicit.twinC)))))
  let A1 : ℕ := Nat.ceil (max Xlog 1)
  let A2 : ℕ := Nat.ceil (max Xp1 1)
  let A3 : ℕ := Nat.ceil (max Xp2 1)
  let A4 : ℕ := Nat.ceil (max XlogA 1)
  let N0 : ℕ := max (max 4096 N1np) (max (max A1 A2) (max (max A3 A4) 4))
  refine ⟨N0, fun N hEven hN i hi => ?_⟩
  have hN' : max (max 4096 N1np) (max (max A1 A2) (max (max A3 A4) 4)) ≤ N := hN
  simp only [max_le_iff] at hN'
  obtain ⟨⟨hN4096, hNN1⟩, ⟨⟨hNA1, hNA2⟩, ⟨⟨hNA3, hNA4⟩, hN4⟩⟩⟩ := hN'
  have hN2 : 2 ≤ N := by omega
  have hN4' : 4 ≤ N := hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hL4 : (4 : ℝ) ≤ Real.log (N : ℝ) := sw349_log_ge_four_a7m4 (by omega)
  set L : ℝ := Real.log (N : ℝ) with hL
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  -- threshold instances
  have hge_Xlog : max Xlog 1 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hNA1)
  have hlog20_half : L ^ 20 ≤ (1 / 2) * Real.sqrt (N : ℝ) := by
    have h := hXlog (N : ℝ) (le_trans (le_max_left _ _) hge_Xlog)
    have hsqrt : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    rw [hL, hsqrt]
    exact h
  have hge_Xp1 : max Xp1 1 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hNA2)
  have hP1 : L ^ 5 ≤ (η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) * (N : ℝ) ^ (1 / 10 : ℝ) := by
    have h := hXp1 (N : ℝ) (le_trans (le_max_left _ _) hge_Xp1)
    rw [hL]
    exact h
  have hge_Xp2 : max Xp2 1 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hNA3)
  have hP2 : L ^ 5 ≤ (η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) * (N : ℝ) ^ (1 / 6 : ℝ) := by
    have h := hXp2 (N : ℝ) (le_trans (le_max_left _ _) hge_Xp2)
    rw [hL]
    exact h
  have hge_XlogA : max XlogA 1 ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hNA4)
  have hlogA_le : max 1 (3 * Cnp / (η * LeanLab.ChenExplicit.twinC)) ≤ L := by
    have h := hXlogA (N : ℝ) (le_trans (le_max_left _ _) hge_XlogA)
    simpa [hL] using h
  -- D bounds
  set D : ℕ := ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ (20 : ℝ)⌉₊ with hDdef
  set V : ℝ := Real.sqrt (N : ℝ) / L ^ 20 with hV
  have hVeq : (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ (20 : ℝ) = V := by
    rw [hV, Real.sqrt_eq_rpow, hL, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hD_eq : (D : ℝ) = (⌈V⌉₊ : ℝ) := by
    simp only [hDdef, hVeq]
  have hV2 : 2 ≤ V := by
    rw [hV]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < L ^ 20)]
    nlinarith [hlog20_half]
  have hD2le : 2 ≤ D := by
    have hceil : V ≤ (⌈V⌉₊ : ℝ) := Nat.le_ceil V
    have h2 : (2 : ℝ) ≤ (D : ℝ) := by
      rw [hD_eq]; exact le_trans hV2 hceil
    exact_mod_cast h2
  have hDle2V : (D : ℝ) ≤ 2 * V := by
    have hlt : (⌈V⌉₊ : ℝ) < V + 1 := Nat.ceil_lt_add_one (by linarith [hV2])
    have h1 : V + 1 ≤ 2 * V := by linarith
    linarith [hD_eq, hlt, h1]
  have hDle20 : (D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) / (Real.log N) ^ (20 : ℝ) := by
    calc (D : ℝ) ≤ 2 * V := hDle2V
      _ = 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ (20 : ℝ)) := by rw [hVeq]
      _ = 2 * Real.sqrt (N : ℝ) / (Real.log N) ^ (20 : ℝ) := by
          rw [Real.sqrt_eq_rpow]
          ring
  have hDN : D ≤ N := by
    have hsqrtle : Real.sqrt (N : ℝ) ≤ (N : ℝ) / 2 := by
      rw [Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)]
      have hN4r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4'
      nlinarith
    have hVle : V ≤ (N : ℝ) / 2 := by
      rw [hV]
      have hL20ge1 : 1 ≤ L ^ 20 := one_le_pow₀ hL1
      have hdiv : Real.sqrt (N : ℝ) / L ^ 20 ≤ Real.sqrt (N : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < L ^ 20)]
        calc Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) * 1 := by ring
          _ ≤ Real.sqrt (N : ℝ) * L ^ 20 :=
              mul_le_mul_of_nonneg_left hL20ge1 (Real.sqrt_nonneg _)
      linarith
    have hDle : (D : ℝ) ≤ (N : ℝ) / 2 + 1 := by
      have hlt : (⌈V⌉₊ : ℝ) < V + 1 := Nat.ceil_lt_add_one (by linarith [hV2])
      have h1 : V + 1 ≤ (N : ℝ) / 2 + 1 := by linarith
      linarith [hD_eq, hlt, h1]
    have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hleN : (N : ℝ) / 2 + 1 ≤ (N : ℝ) := by linarith
    have : (D : ℝ) ≤ (N : ℝ) := le_trans hDle hleN
    exact_mod_cast this
  have hD2sq : (D : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by
    have h1 : (D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
      have := hDle20
      have hL20ge1 : 1 ≤ (Real.log N : ℝ) ^ (20 : ℝ) := by
        rw [← hL, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact one_le_pow₀ hL1
      have hsqrt0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
      have hdiv : 2 * Real.sqrt (N : ℝ) / (Real.log N : ℝ) ^ (20 : ℝ) ≤
          2 * Real.sqrt (N : ℝ) := by
        have hpos20 : (0 : ℝ) < (Real.log N : ℝ) ^ (20 : ℝ) :=
          lt_of_lt_of_le zero_lt_one hL20ge1
        rw [div_le_iff₀ hpos20]
        calc 2 * Real.sqrt (N : ℝ) = 2 * Real.sqrt (N : ℝ) * 1 := by ring
          _ ≤ 2 * Real.sqrt (N : ℝ) * (Real.log N : ℝ) ^ (20 : ℝ) :=
              mul_le_mul_of_nonneg_left hL20ge1 (by positivity)
      linarith
    have hsqN : (2 * Real.sqrt (N : ℝ)) ^ 2 = 4 * (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hNpos.le]
      ring
    calc (D : ℝ) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 * (N : ℝ) := hsqN
  -- the remainder is at most the sum over all d up to D
  set P : Finset (ℕ × ℕ) := switchedPairsAux_a7m4 N i with hPdef
  have hPpos : ∀ q ∈ P, 0 < q.1 * q.2 := by
    intro q hq
    rcases sw349_pair_props_a7m4 hN2 hi (hq : q ∈ switchedPairsAux_a7m4 N i) with
      ⟨hq1P, hq2P, -⟩
    exact Nat.mul_pos (by have := hq1P.two_le; omega)
      (by have := hq2P.two_le; omega)
  have hPle : ∀ q ∈ P, q.1 * q.2 ≤ N := by
    intro q hq
    rcases sw349_pair_props_a7m4 hN2 hi (hq : q ∈ switchedPairsAux_a7m4 N i) with
      ⟨-, -, -, -, -, -, -, -, -, -, -, hprodle⟩
    exact hprodle
  have hrem_le : (∑ d ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ (20 : ℝ)⌉₊).filter
        (fun d => Squarefree d ∧ d.Coprime N),
      |(∑ q ∈ P,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)|)
      ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          |(∑ q ∈ P,
            (((Finset.range (N + 1)).filter
              (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
          (∑ q ∈ P,
            (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
            (d.totient : ℝ)| := by
    rw [hDdef]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      obtain ⟨hdR, hsq, hcop⟩ := hd
      have hdlt : d < D := Finset.mem_range.mp hdR
      have hdne : d ≠ 0 := by
        intro h0
        subst h0
        exact not_squarefree_zero hsq
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcop⟩
    · intro d _ _; exact abs_nonneg _
  refine hrem_le.trans ?_
  have hsplit_Sd : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        |(∑ q ∈ P,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)|)
      ≤ (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          (1 / (d.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
                (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖) +
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          (1 / (d.totient : ℝ)) *
            ∑ q ∈ P,
              (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
                (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ)) := by
    have hterm : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        |(∑ q ∈ P,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
        (∑ q ∈ P,
          (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
          (d.totient : ℝ)|
        ≤ (1 / (d.totient : ℝ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase
                (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖ +
          (1 / (d.totient : ℝ)) *
            ∑ q ∈ P,
              (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
                (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ) := by
      intro d hd
      have hdI := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI.1).1
      haveI : NeZero d := ⟨by omega⟩
      have h := sw349_Sd_bound_a7m4 (N := N) (d := d) hdI.2 P hPpos hPle
      have hsumχ_inst : (∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => FunLike.toDecidableEq a b)
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
          = ∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
            (fun a b => Classical.propDecidable (a = b))
            (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖ := by
        refine sw349_sum_erase_univ_congr_inst_a7m4 (1 : DirichletCharacter ℂ d) _ _
          (fun χ : DirichletCharacter ℂ d =>
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
      have h' : |(∑ q ∈ P,
            (((Finset.range (N + 1)).filter
              (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
          (∑ q ∈ P,
            (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
            (d.totient : ℝ)| ≤ (1 / (d.totient : ℝ)) *
            ((∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
              (fun a b => Classical.propDecidable (a = b))
              (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖) +
              ∑ q ∈ P,
                (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
                  (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ)) := by
        rw [← hsumχ_inst]
        exact h
      calc _ ≤ (1 / (d.totient : ℝ)) *
            ((∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
              (fun a b => Classical.propDecidable (a = b))
              (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
              ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                  χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖) +
              ∑ q ∈ P,
                (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
                  (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ)) := h'
        _ = _ := by rw [mul_add]
    calc (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          |(∑ q ∈ P, _) - (∑ q ∈ P, _) / (d.totient : ℝ)|)
        ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
            ((1 / (d.totient : ℝ)) *
              ∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
                  (fun a b => Classical.propDecidable (a = b))
                  (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
                ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
                  ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                    χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖ +
            (1 / (d.totient : ℝ)) *
              ∑ q ∈ P,
                (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
                  (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_add_distrib]
  refine hsplit_Sd.trans ?_
  have hnp_app := hnp (N := N) (D := D) (i := i) hNN1 hN4096 hD2le hDN hD2sq hDle20 hi
  have hbad_app := hbad (N := N) (D := D) (i := i) hN4096 hDN hi
  have hnp_app' : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
              (fun a b => Classical.propDecidable (a = b))
              (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
      ≤ Cnp * (N : ℝ) / L ^ 5 := by
    simpa [hL, hPdef] using hnp_app
  have hbad_app' : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ q ∈ P,
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      ≤ Cbad * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) * (1 + L) ^ 3 := by
    simpa [hL, hPdef] using hbad_app
  refine (add_le_add hnp_app' hbad_app').trans ?_
  have hTheta_ge : LeanLab.ChenExplicit.twinC * (N : ℝ) / L ^ 2 ≤ Θ N := by
    unfold Θ CN
    have hodd := oddFactor_one_le N
    have h1 : LeanLab.ChenExplicit.twinC ≤ oddFactor N * LeanLab.ChenExplicit.twinC := by
      calc LeanLab.ChenExplicit.twinC = 1 * LeanLab.ChenExplicit.twinC := by ring
        _ ≤ oddFactor N * LeanLab.ChenExplicit.twinC :=
            mul_le_mul_of_nonneg_right hodd htw.le
    have hL2pos : (0 : ℝ) < L ^ 2 := by positivity
    rw [hL]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hNpos.le)
      (by rw [← hL]; exact hL2pos.le)
  have hRHS : η * (LeanLab.ChenExplicit.twinC * (N : ℝ) / L ^ 2) ≤ η * Θ N :=
    mul_le_mul_of_nonneg_left hTheta_ge hη.le
  have hNA1 : 3 * Cnp / (η * LeanLab.ChenExplicit.twinC) ≤ L := by
    have := le_trans (le_max_right _ _) hlogA_le
    exact this
  have h1le1 : Cnp * (N : ℝ) / L ^ 5 ≤
      (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 := by
    have hCnp_le : Cnp ≤ η * LeanLab.ChenExplicit.twinC * L ^ 3 / 3 := by
      have hLcube : L ≤ L ^ 3 := by
        have h := pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 3)
        simpa using h
      have h1 : 3 * Cnp ≤ η * LeanLab.ChenExplicit.twinC * L := by
        have h := mul_le_mul_of_nonneg_left hNA1 hηt.le
        have hcancel : (η * LeanLab.ChenExplicit.twinC) *
            (3 * Cnp / (η * LeanLab.ChenExplicit.twinC)) = 3 * Cnp := by
          field_simp <;> ring
        rwa [hcancel] at h
      have h2 := mul_le_mul_of_nonneg_left hLcube hηt.le
      have h3 := le_trans h1 h2
      linarith
    calc Cnp * (N : ℝ) / L ^ 5
        ≤ (η * LeanLab.ChenExplicit.twinC * L ^ 3 / 3) * (N : ℝ) / L ^ 5 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hCnp_le hNpos.le
      _ = (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 := by
          field_simp <;> ring
  have htw_pos : 0 < η * LeanLab.ChenExplicit.twinC := hηt
  have h2le1 : Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + L) ^ 3 ≤
      (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 := by
    have hL3 : (1 + L) ^ 3 ≤ 8 * L ^ 3 := by
      have h1 : 1 + L ≤ 2 * L := by linarith
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + L) h1 3
      calc (1 + L) ^ 3 ≤ (2 * L) ^ 3 := h
        _ = 8 * L ^ 3 := by ring
    have hNsplit : (N : ℝ) = (N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    have hNpow10 : (0 : ℝ) < (N : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hNpow910 : (0 : ℝ) ≤ (N : ℝ) ^ (9 / 10 : ℝ) := Real.rpow_nonneg hNpos.le _
    have hCbad0 : 0 < Cbad := hCbad
    have hN10_lower : 24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC) ≤
        (N : ℝ) ^ (1 / 10 : ℝ) := by
      have hcpos : 0 < η * LeanLab.ChenExplicit.twinC / (24 * Cbad) := by positivity
      have h1 := hP1
      have h2 : (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5 ≤
          (N : ℝ) ^ (1 / 10 : ℝ) := by
        calc (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5
            ≤ (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) *
                ((η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) * (N : ℝ) ^ (1 / 10 : ℝ)) := by
              apply mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (N : ℝ) ^ (1 / 10 : ℝ) := by
              field_simp
      have heq : 24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC) =
          (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5 := by ring
      rwa [heq]
    have h1 : Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + L) ^ 3 ≤
        8 * Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * L ^ 3 := by
      have hnon : 0 ≤ Cbad * (N : ℝ) ^ (9 / 10 : ℝ) := mul_nonneg hCbad.le hNpow910
      have h := mul_le_mul_of_nonneg_left hL3 hnon
      calc Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + L) ^ 3
          ≤ Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * (8 * L ^ 3) := h
        _ = 8 * Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * L ^ 3 := by ring
    have h2 : (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 =
        (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) / L ^ 2 := by
      rw [← hNsplit]
    have h3 : (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (9 / 10 : ℝ) * (24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC))) /
            L ^ 2 = 8 * Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * L ^ 3 := by
      field_simp <;> ring
    have h4 : (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (9 / 10 : ℝ) * (24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC))) /
            L ^ 2 ≤ (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (9 / 10 : ℝ) * (N : ℝ) ^ (1 / 10 : ℝ)) / L ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left hN10_lower hNpow910
    rw [h2]
    refine h1.trans (le_trans ?_ h4)
    rw [h3]
  have h3le1 : Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + L) ^ 3 ≤
      (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 := by
    have hL3 : (1 + L) ^ 3 ≤ 8 * L ^ 3 := by
      have h1 : 1 + L ≤ 2 * L := by linarith
      have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + L) h1 3
      calc (1 + L) ^ 3 ≤ (2 * L) ^ 3 := h
        _ = 8 * L ^ 3 := by ring
    have hNsplit : (N : ℝ) = (N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ) := by
      rw [← Real.rpow_add hNpos]
      norm_num
    have hNpow6 : (0 : ℝ) < (N : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hNpow56 : (0 : ℝ) ≤ (N : ℝ) ^ (5 / 6 : ℝ) := Real.rpow_nonneg hNpos.le _
    have hN6_lower : 24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC) ≤
        (N : ℝ) ^ (1 / 6 : ℝ) := by
      have h2 : (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5 ≤
          (N : ℝ) ^ (1 / 6 : ℝ) := by
        calc (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5
            ≤ (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) *
                ((η * LeanLab.ChenExplicit.twinC / (24 * Cbad)) * (N : ℝ) ^ (1 / 6 : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hP2 (by positivity)
          _ = (N : ℝ) ^ (1 / 6 : ℝ) := by field_simp
      have heq : 24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC) =
          (24 * Cbad / (η * LeanLab.ChenExplicit.twinC)) * L ^ 5 := by ring
      rwa [heq]
    have h1 : Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + L) ^ 3 ≤
        8 * Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * L ^ 3 := by
      have hnon : 0 ≤ Cbad * (N : ℝ) ^ (5 / 6 : ℝ) := mul_nonneg hCbad.le hNpow56
      have h := mul_le_mul_of_nonneg_left hL3 hnon
      calc Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + L) ^ 3
          ≤ Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * (8 * L ^ 3) := h
        _ = 8 * Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * L ^ 3 := by ring
    have h2 : (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 =
        (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ)) / L ^ 2 := by
      rw [← hNsplit]
    have h3 : (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (5 / 6 : ℝ) * (24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC))) /
            L ^ 2 = 8 * Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * L ^ 3 := by
      field_simp <;> ring
    have h4 : (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (5 / 6 : ℝ) * (24 * Cbad * L ^ 5 / (η * LeanLab.ChenExplicit.twinC))) /
            L ^ 2 ≤ (η * LeanLab.ChenExplicit.twinC / 3) *
          ((N : ℝ) ^ (5 / 6 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ)) / L ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left hN6_lower hNpow56
    rw [h2]
    refine h1.trans (le_trans ?_ h4)
    rw [h3]
  calc Cnp * (N : ℝ) / L ^ 5 +
        Cbad * ((N : ℝ) ^ (9 / 10 : ℝ) + (N : ℝ) ^ (5 / 6 : ℝ)) * (1 + L) ^ 3
      = Cnp * (N : ℝ) / L ^ 5 +
          Cbad * (N : ℝ) ^ (9 / 10 : ℝ) * (1 + L) ^ 3 +
          Cbad * (N : ℝ) ^ (5 / 6 : ℝ) * (1 + L) ^ 3 := by ring
    _ ≤ (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 +
          (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 +
          (η * LeanLab.ChenExplicit.twinC / 3) * (N : ℝ) / L ^ 2 := by
        linarith [h1le1, h2le1, h3le1]
    _ = η * (LeanLab.ChenExplicit.twinC * (N : ℝ) / L ^ 2) := by ring
    _ ≤ η * Θ N := hRHS
/-- LEAF: Wu 2004 page 40, the remainder of the switched sequence is negligible by
the bilinear mean value theorem of Bombieri and Vinogradov type cited there, at
level square root N over log N to B. Class HARD. -/
theorem leaf_switched_remainder_a7m4 :
    ∃ B : ℝ, 0 < B ∧ ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
        switchedRemainderAux_a7m4 N i B ≤ η * Θ N := by
  obtain ⟨B, hB, hR⟩ := sw349_leaf_bound_a7m4
  refine ⟨B, hB, fun η hη => ?_⟩
  obtain ⟨N0, h0⟩ := hR η hη
  refine ⟨N0, fun N hEven hN i hi => ?_⟩
  have h := h0 N hEven hN i hi
  simpa [switchedRemainderAux_a7m4] using h
/-- `switched_finite_upper`, exactly as stated in `Decomp349b`, proved from the three
leaves above. CONDITIONAL ON the LEAFs. -/
theorem switched_finite_upper_of_leaves_a7m4 :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ,
      ∀ N : ℕ, Even N → N0 ≤ N →
        ∀ i : Fin 12, i ∈ ({6, 7, 9} : Finset (Fin 12)) →
          sieveTerms N i ≤ switchedMainAux_a7m4 N i + η * Θ N := by
  intro η hη
  obtain ⟨B, hB, hR⟩ := leaf_switched_remainder_a7m4
  obtain ⟨N1, h1⟩ := leaf_switching_a7m4 (η / 3) (by positivity)
  obtain ⟨N2, h2⟩ := leaf_switched_sieve_a7m4 (η / 3) (by positivity) B hB
  obtain ⟨N3, h3⟩ := hR (η / 3) (by positivity)
  refine ⟨max N1 (max N2 N3), fun N hEven hN i hi => ?_⟩
  have a1 := h1 N hEven (le_of_max_le_left hN) i hi
  have a2 := h2 N hEven (le_of_max_le_left (le_of_max_le_right hN)) i hi
  have a3 := h3 N hEven (le_of_max_le_right (le_of_max_le_right hN)) i hi
  linarith

end LeanLab.ChenDoubleSieve.Task349
