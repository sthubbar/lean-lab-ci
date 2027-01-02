import LeanLab.ChenDoubleSieve.Decomp349c
import LeanLab.ChenDoubleSieve.SPLIT_leaf_high_band_low_Aux1_q7v4t9

/-!
Split of `pair_high_upper` from Decomp349cSplitFinite.
The high first-prime range N^(1/10) < p1 < N^(41/125) is cut at the
two intermediate exponents N^(1/6) and N^(1/4), giving three finite
switched linear-sieve upper estimates whose sum is the sealed statement.
AI wrote the Lean code. Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349.SplitFinite
open Task275 Task348 Task349
open Wu41 (S)
open Wu04Functional (IsBuchstab)

theorem principal_bad_P_q7v4t9 :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ P : Finset (ℕ × ℕ), (∀ q ∈ P, q ∈ refinedPairs N) →
      ∀ D : ℕ, 1 ≤ D → D ≤ N →
        (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
          (1 / (d.totient : ℝ)) *
            ∑ q ∈ P,
              (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
                (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
        ≤ C * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C0, hC0, htot⟩ := sw349_totient_restricted_a7m4
  obtain ⟨Ctot, hCtot, hsumtot⟩ := LeanLab.PNTPort.BV.sum_inv_totient_le
  refine ⟨32 * C0 + 16 * Ctot, by positivity, 4096, fun N hN P hP D hD1 hDN => ?_⟩
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hL4 : (4 : ℝ) ≤ Real.log (N : ℝ) := sw349_log_ge_four_a7m4 hN
  have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2half : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hcard := card_refsubset_q7v4t9 hN2 hP
  have hsq := sum_inv_sq_pq_q7v4t9 hN hP
  set Sd : Finset ℕ := (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N) with hSd
  let Bad : ℕ × ℕ → ℕ → ℝ := fun q d =>
    (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
      (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ)
  let A : ℕ × ℕ → ℕ → ℝ := fun q d =>
    if ¬ Nat.Coprime (q.1 * q.2) d then
      (2 : ℝ) * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) else 0
  have hbad_qd : ∀ q ∈ P, ∀ d ∈ Sd, Bad q d ≤ A q d + Real.log (N : ℝ) / Real.log 2 := by
    intro q hq d hd
    obtain ⟨hq1P, hq2P, -, -, hltq, -, -, -, -, hprodle, -, -, -⟩ :=
      refpair_props_q7v4t9 hN2 (hP q hq)
    have hdI := Finset.mem_filter.mp hd
    have hdIcc := Finset.mem_Icc.mp hdI.1
    have hd1 : 1 ≤ d := hdIcc.1
    have hdN : d ≤ N := le_trans hdIcc.2 hDN
    set M : ℕ := N / (q.1 * q.2) with hM
    set Tq : Finset ℕ := (Finset.range (M + 1)).filter Nat.Prime with hTq
    change ((Tq.filter (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℝ) ≤
      (if ¬ Nat.Coprime (q.1 * q.2) d then
        (2 : ℝ) * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) else 0) + Real.log (N : ℝ) / Real.log 2
    by_cases hnc : ¬ Nat.Coprime (q.1 * q.2) d
    · rw [if_pos hnc]
      have hsub : Tq.filter (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d) ⊆ Tq :=
        Finset.filter_subset _ _
      have h1 : ((Tq.filter (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℝ) ≤
          (Tq.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have h2 : (Tq.card : ℝ) ≤ (M : ℝ) + 1 := by
        have : Tq ⊆ Finset.range (M + 1) := Finset.filter_subset _ _
        have hc := Finset.card_le_card this
        rw [Finset.card_range] at hc
        exact_mod_cast hc
      have hMge1 : 1 ≤ M := by
        rw [hM]
        exact (Nat.one_le_div_iff (by have := hq1P.two_le; have := hq2P.two_le; positivity)).mpr hprodle
      have hMle : (M : ℝ) ≤ (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) := by
        have hcast : (M : ℝ) ≤ (N : ℝ) / ((q.1 * q.2 : ℕ) : ℝ) := Nat.cast_div_le
        have hc : ((q.1 * q.2 : ℕ) : ℝ) = (q.1 : ℝ) * (q.2 : ℝ) := by push_cast; ring
        rwa [hc] at hcast
      have h21 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hMge1
      have hnonneg : 0 ≤ Real.log (N : ℝ) / Real.log 2 := div_nonneg hLpos.le hl2pos.le
      have hM2eq : (2 : ℝ) * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) =
          2 * ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) := by ring
      rw [hM2eq]
      linarith [h1, h2, hMle, h21, hnonneg]
    · rw [if_neg hnc]
      have hc : Nat.Coprime (q.1 * q.2) d := not_not.mp hnc
      have hsub : Tq.filter (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d) ⊆ d.primeFactors := by
        intro m hm
        rw [Finset.mem_filter] at hm
        have hmP : m.Prime := (Finset.mem_filter.mp hm.1).2
        have hnc2 : ¬ Nat.Coprime (q.1 * q.2 * m) d := hm.2
        have hnm : ¬ Nat.Coprime m d := by
          intro hcmd; exact hnc2 (Nat.Coprime.mul_left hc hcmd)
        have hmd : m ∣ d := by
          by_contra h; exact hnm ((Nat.Prime.coprime_iff_not_dvd hmP).mpr h)
        exact Nat.mem_primeFactors.mpr ⟨hmP, hmd, by omega⟩
      have h1 : ((Tq.filter (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℝ) ≤
          (d.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have h2 := sw349_card_primeFactors_le_log_a7m4 d hd1
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hlogd : Real.log (d : ℝ) ≤ Real.log (N : ℝ) := by
        rw [Real.log_le_log_iff hdpos hNpos]; exact_mod_cast hdN
      have h3 : (d.primeFactors.card : ℝ) ≤ Real.log (N : ℝ) / Real.log 2 :=
        le_trans h2 (div_le_div_of_nonneg_right hlogd hl2pos.le)
      linarith [le_trans h1 h3]
  have hsum_dq : (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ∑ q ∈ P, Bad q d)
      ≤ (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ∑ q ∈ P, A q d) +
        (P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2) *
          (∑ d ∈ Sd, (1 / (d.totient : ℝ))) := by
    have hper : ∀ d ∈ Sd,
        (1 / (d.totient : ℝ)) * ∑ q ∈ P, Bad q d
        ≤ (1 / (d.totient : ℝ)) * ((∑ q ∈ P, A q d) +
            (P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2)) := by
      intro d hd
      apply mul_le_mul_of_nonneg_left _ (div_nonneg zero_le_one (Nat.cast_nonneg _))
      calc ∑ q ∈ P, Bad q d ≤ ∑ q ∈ P, (A q d + Real.log (N : ℝ) / Real.log 2) :=
            Finset.sum_le_sum fun q hq => hbad_qd q hq d hd
        _ = (∑ q ∈ P, A q d) + (P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    calc ∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ∑ q ∈ P, Bad q d
        ≤ ∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ((∑ q ∈ P, A q d) +
            (P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2)) := Finset.sum_le_sum hper
      _ = (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ∑ q ∈ P, A q d) +
          (P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2) *
            (∑ d ∈ Sd, (1 / (d.totient : ℝ))) := by
          have hsplit : (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ((∑ q ∈ P, A q d) +
              (P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2))) =
              (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ∑ q ∈ P, A q d) +
              ∑ d ∈ Sd, (1 / (d.totient : ℝ)) *
                ((P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2)) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro d _
            ring
          rw [hsplit]
          congr 1
          calc ∑ d ∈ Sd, (1 / (d.totient : ℝ)) *
                ((P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2))
              = ∑ d ∈ Sd, ((P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2)) *
                  (1 / (d.totient : ℝ)) := by
                apply Finset.sum_congr rfl; intro d _; ring
            _ = ((P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2)) *
                  (∑ d ∈ Sd, (1 / (d.totient : ℝ))) := by
                rw [Finset.mul_sum]
  have hfirst : (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ∑ q ∈ P, A q d)
      ≤ 32 * C0 * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2 := by
    have hswap : (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ∑ q ∈ P, A q d)
        = ∑ q ∈ P, ∑ d ∈ Sd, (1 / (d.totient : ℝ)) * A q d := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hswap]
    have hq_bound : ∀ q ∈ P,
        (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * A q d) ≤
          8 * C0 * (Real.log (N : ℝ) + 1) * (N : ℝ) /
            (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) := by
      intro q hq
      obtain ⟨hq1P, hq2P, -, -, hltq, -, -, -, -, hprodle, -, -, -⟩ :=
        refpair_props_q7v4t9 hN2 (hP q hq)
      have hq1pos : (0 : ℝ) < (q.1 : ℝ) := by exact_mod_cast hq1P.pos
      have hq2pos : (0 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hq2P.pos
      have hq1le : 1 ≤ q.1 := hq1P.one_lt.le
      have hq2le : 1 ≤ q.2 := hq2P.one_lt.le
      have hAeq : (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * A q d) =
          (2 : ℝ) * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) *
            ∑ d ∈ Sd.filter (fun d => ¬ Nat.Coprime (q.1 * q.2) d),
              (1 / (d.totient : ℝ)) := by
        have hsub : ∀ d, (1 / (d.totient : ℝ)) * A q d =
            if ¬ Nat.Coprime (q.1 * q.2) d then
              ((2 : ℝ) * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))) * (1 / (d.totient : ℝ))
            else 0 := by intro d; dsimp only [A]; split_ifs <;> ring
        simp_rw [hsub, ← Finset.sum_filter, Finset.mul_sum]
      rw [hAeq]
      have hinner_le : (∑ d ∈ Sd.filter (fun d => ¬ Nat.Coprime (q.1 * q.2) d),
            (1 / (d.totient : ℝ))) ≤
          C0 * (Real.log (D : ℝ) + 1) * (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) := by
        have hsub : Sd.filter (fun d => ¬ Nat.Coprime (q.1 * q.2) d) ⊆
            (Finset.Icc 1 D).filter (fun d => q.1 ∣ d ∨ q.2 ∣ d) := by
          intro d hd
          rw [Finset.mem_filter] at hd
          have hdI := Finset.mem_filter.mp hd.1
          have hnc : ¬ Nat.Coprime (q.1 * q.2) d := hd.2
          have hdiv : q.1 ∣ d ∨ q.2 ∣ d := by
            by_contra h
            push Not at h
            have hc1 : Nat.Coprime q.1 d := (Nat.Prime.coprime_iff_not_dvd hq1P).mpr h.1
            have hc2 : Nat.Coprime q.2 d := (Nat.Prime.coprime_iff_not_dvd hq2P).mpr h.2
            exact hnc (Nat.Coprime.mul_left hc1 hc2)
          exact Finset.mem_filter.mpr ⟨hdI.1, hdiv⟩
        have hle1 : (∑ d ∈ Sd.filter (fun d => ¬ Nat.Coprime (q.1 * q.2) d),
              (1 / (d.totient : ℝ))) ≤
            ∑ d ∈ (Finset.Icc 1 D).filter (fun d => q.1 ∣ d ∨ q.2 ∣ d),
              (1 / (d.totient : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro d _ _
          exact div_nonneg zero_le_one (Nat.cast_nonneg _)
        have hsplit : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => q.1 ∣ d ∨ q.2 ∣ d),
            (1 / (d.totient : ℝ))) ≤
            (∑ d ∈ (Finset.Icc 1 D).filter (fun d => q.1 ∣ d), (1 / (d.totient : ℝ))) +
            (∑ d ∈ (Finset.Icc 1 D).filter (fun d => q.2 ∣ d), (1 / (d.totient : ℝ))) := by
          let F : ℕ → ℝ := fun d => if q.1 ∣ d ∨ q.2 ∣ d then 1 / (d.totient : ℝ) else 0
          have hL : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => q.1 ∣ d ∨ q.2 ∣ d),
              (1 / (d.totient : ℝ))) = ∑ d ∈ Finset.Icc 1 D, F d := by
            rw [Finset.sum_filter]
          have hR1 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => q.1 ∣ d),
              (1 / (d.totient : ℝ))) = ∑ d ∈ Finset.Icc 1 D,
                (if q.1 ∣ d then 1 / (d.totient : ℝ) else 0) := by rw [Finset.sum_filter]
          have hR2 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => q.2 ∣ d),
              (1 / (d.totient : ℝ))) = ∑ d ∈ Finset.Icc 1 D,
                (if q.2 ∣ d then 1 / (d.totient : ℝ) else 0) := by rw [Finset.sum_filter]
          rw [hL, hR1, hR2, ← Finset.sum_add_distrib]
          apply Finset.sum_le_sum
          intro d _
          dsimp only [F]
          by_cases h1 : q.1 ∣ d <;> by_cases h2 : q.2 ∣ d <;> simp [h1, h2]
        have h2 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => q.1 ∣ d), (1 / (d.totient : ℝ))) ≤
            C0 * (1 + Real.log (D : ℝ)) / ((q.1 : ℝ) - 1) := by
          have h := htot D q.1 hq1le
          rw [Nat.totient_prime hq1P, Nat.cast_sub hq1P.one_lt.le, Nat.cast_one] at h
          simpa using h
        have h3 : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => q.2 ∣ d), (1 / (d.totient : ℝ))) ≤
            C0 * (1 + Real.log (D : ℝ)) / ((q.2 : ℝ) - 1) := by
          have h := htot D q.2 hq2le
          rw [Nat.totient_prime hq2P, Nat.cast_sub hq2P.one_lt.le, Nat.cast_one] at h
          simpa using h
        calc (∑ d ∈ Sd.filter (fun d => ¬ Nat.Coprime (q.1 * q.2) d), (1 / (d.totient : ℝ)))
            ≤ ∑ d ∈ (Finset.Icc 1 D).filter (fun d => q.1 ∣ d ∨ q.2 ∣ d),
                (1 / (d.totient : ℝ)) := hle1
          _ ≤ _ := le_trans hsplit (add_le_add h2 h3)
          _ ≤ C0 * (Real.log (D : ℝ) + 1) *
                (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) := by
            apply le_of_eq
            have hq1_2 : (2 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast hq1P.two_le
            have hq2_2 : (2 : ℝ) ≤ (q.2 : ℝ) := by exact_mod_cast hq2P.two_le
            have hden1 : ((q.1 : ℝ) - 1) ≠ 0 := by linarith
            have hden2 : ((q.2 : ℝ) - 1) ≠ 0 := by linarith
            field_simp [hden1, hden2]; try ring
      have hlogD_le : Real.log (D : ℝ) ≤ Real.log (N : ℝ) := by
        have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
        rw [Real.log_le_log_iff hDpos hNpos]; exact_mod_cast hDN
      have hpm1 : (1 : ℝ) ≤ (q.1 : ℝ) - 1 := by
        have := hq1P.two_le; exact_mod_cast (by omega : 1 ≤ q.1 - 1)
      have hqm1 : (1 : ℝ) ≤ (q.2 : ℝ) - 1 := by
        have := hq2P.two_le; exact_mod_cast (by omega : 1 ≤ q.2 - 1)
      have hsum_inv : (1 / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)) ≤ 4 / (q.1 : ℝ) := by
        have hp1 : (0 : ℝ) < (q.1 : ℝ) - 1 := by linarith
        have hq1m1 : (0 : ℝ) < (q.2 : ℝ) - 1 := by linarith
        have hq_gt : (q.1 : ℝ) < (q.2 : ℝ) := by exact_mod_cast hltq
        have h1 : (1 : ℝ) / ((q.1 : ℝ) - 1) ≤ 2 / (q.1 : ℝ) := by
          rw [div_le_div_iff₀ hp1 hq1pos]; nlinarith
        have h2 : (1 : ℝ) / ((q.2 : ℝ) - 1) ≤ 1 / ((q.1 : ℝ) - 1) := by
          exact one_div_le_one_div_of_le hp1 (by linarith)
        calc (1 : ℝ) / ((q.1 : ℝ) - 1) + 1 / ((q.2 : ℝ) - 1)
            ≤ 2 / (q.1 : ℝ) + 1 / ((q.1 : ℝ) - 1) := add_le_add h1 h2
          _ ≤ 2 / (q.1 : ℝ) + 2 / (q.1 : ℝ) := by
                linarith [h1]
          _ = 4 / (q.1 : ℝ) := by ring
      have h2 : (2 : ℝ) * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) *
            (∑ d ∈ Sd.filter (fun d => ¬ Nat.Coprime (q.1 * q.2) d),
              (1 / (d.totient : ℝ))) ≤
          (2 : ℝ) * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) *
            (C0 * (Real.log (D : ℝ) + 1) * (4 / (q.1 : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans hinner_le (mul_le_mul_of_nonneg_left hsum_inv (by positivity))
      refine h2.trans ?_
      have hD1 : (Real.log (D : ℝ) + 1) ≤ (Real.log (N : ℝ) + 1) := by linarith
      have hcoef : (2 : ℝ) * (N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)) *
            (C0 * (Real.log (D : ℝ) + 1) * (4 / (q.1 : ℝ))) =
          8 * C0 * (Real.log (D : ℝ) + 1) * (N : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) := by
        field_simp; ring
      rw [hcoef]
      have hposden1 : (0 : ℝ) < ((q.1 : ℝ) ^ 2) * (q.2 : ℝ) := by positivity
      apply div_le_div_of_nonneg_right _ hposden1.le
      apply mul_le_mul_of_nonneg_right _ hNpos.le
      apply mul_le_mul_of_nonneg_left hD1
      positivity
    calc ∑ q ∈ P, (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * A q d)
        ≤ ∑ q ∈ P, 8 * C0 * (Real.log (N : ℝ) + 1) * (N : ℝ) /
            (((q.1 : ℝ) ^ 2) * (q.2 : ℝ)) := Finset.sum_le_sum hq_bound
      _ = 8 * C0 * (Real.log (N : ℝ) + 1) * (N : ℝ) *
            (∑ q ∈ P, (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (q.2 : ℝ))) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
      _ ≤ 8 * C0 * (Real.log (N : ℝ) + 1) * (N : ℝ) *
            (4 * (1 + Real.log (N : ℝ)) / (N : ℝ) ^ kappa1) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 32 * C0 * ((N : ℝ) / (N : ℝ) ^ kappa1) *
            (1 + Real.log (N : ℝ)) ^ 2 := by field_simp; ring
      _ = 32 * C0 * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2 := by
          have hpow : (N : ℝ) / (N : ℝ) ^ kappa1 = (N : ℝ) ^ (1 - kappa1) := by
            rw [Real.rpow_sub hNpos, Real.rpow_one]
          rw [hpow]
  have hsecond : (P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2) *
        (∑ d ∈ Sd, (1 / (d.totient : ℝ))) ≤
      16 * Ctot * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2 := by
    have hsumSd : (∑ d ∈ Sd, (1 / (d.totient : ℝ))) ≤ Ctot * (1 + Real.log (N : ℝ)) := by
      have hle := hsumtot D
      have hlogD_le : Real.log (D : ℝ) ≤ Real.log (N : ℝ) := by
        have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
        rw [Real.log_le_log_iff hDpos hNpos]; exact_mod_cast hDN
      have hsub : Sd ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
      have hle_sub : (∑ d ∈ Sd, (1 / (d.totient : ℝ))) ≤
          ∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro d _ _
        exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      calc ∑ d ∈ Sd, (1 / (d.totient : ℝ))
          ≤ ∑ d ∈ Finset.Icc 1 D, (1 / (d.totient : ℝ)) := hle_sub
        _ ≤ Ctot * (1 + Real.log (D : ℝ)) := hle
        _ ≤ Ctot * (1 + Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hCtot.le
    have hN86 : (N : ℝ) ^ (5 / 6 : ℝ) ≤ (N : ℝ) ^ (1 - kappa1) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num [kappa1])
    have hLlog : Real.log (N : ℝ) / Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
      rw [div_le_iff₀ hl2pos]; nlinarith [hLpos]
    have hstep1 : (P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2) ≤
        (4 * (N : ℝ) ^ (5 / 6 : ℝ)) * (2 * Real.log (N : ℝ)) :=
      mul_le_mul hcard hLlog (by positivity) (by positivity)
    have hsum_nonneg : 0 ≤ ∑ d ∈ Sd, (1 / (d.totient : ℝ)) :=
      Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
    have hstepA : (P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2) *
        (∑ d ∈ Sd, (1 / (d.totient : ℝ))) ≤
        (4 * (N : ℝ) ^ (5 / 6 : ℝ)) * (2 * Real.log (N : ℝ)) *
          (∑ d ∈ Sd, (1 / (d.totient : ℝ))) :=
      mul_le_mul_of_nonneg_right hstep1 hsum_nonneg
    have hstepB : (4 * (N : ℝ) ^ (5 / 6 : ℝ)) * (2 * Real.log (N : ℝ)) *
          (∑ d ∈ Sd, (1 / (d.totient : ℝ))) ≤
        (4 * (N : ℝ) ^ (5 / 6 : ℝ)) * (2 * Real.log (N : ℝ)) *
          (Ctot * (1 + Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_left hsumSd (by positivity)
    refine (hstepA.trans hstepB).trans ?_
    have h1 : (4 * (N : ℝ) ^ (5 / 6 : ℝ)) * (2 * Real.log (N : ℝ)) ≤
        8 * (N : ℝ) ^ (1 - kappa1) * Real.log (N : ℝ) := by
      have := mul_le_mul_of_nonneg_right hN86 (by positivity : 0 ≤ 8 * Real.log (N : ℝ))
      nlinarith
    have h2 : (4 * (N : ℝ) ^ (5 / 6 : ℝ)) * (2 * Real.log (N : ℝ)) *
          (Ctot * (1 + Real.log (N : ℝ))) ≤
        8 * (N : ℝ) ^ (1 - kappa1) * Real.log (N : ℝ) *
          (Ctot * (1 + Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    refine h2.trans ?_
    have hlog_le : Real.log (N : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
    have hNexp_pos : 0 ≤ (N : ℝ) ^ (1 - kappa1) := Real.rpow_nonneg hNpos.le _
    have hCtotN : 0 ≤ Ctot * ((N : ℝ) ^ (1 - kappa1)) := mul_nonneg hCtot.le hNexp_pos
    have hlog_prod : Real.log (N : ℝ) * (1 + Real.log (N : ℝ)) ≤
        (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hlog_le (by positivity)
    have hbase : 8 * (Ctot * (N : ℝ) ^ (1 - kappa1)) ≤
        16 * (Ctot * (N : ℝ) ^ (1 - kappa1)) :=
      mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 16) hCtotN
    calc 8 * (N : ℝ) ^ (1 - kappa1) * Real.log (N : ℝ) *
          (Ctot * (1 + Real.log (N : ℝ)))
        = 8 * (Ctot * (N : ℝ) ^ (1 - kappa1)) *
            (Real.log (N : ℝ) * (1 + Real.log (N : ℝ))) := by ring
      _ ≤ 8 * (Ctot * (N : ℝ) ^ (1 - kappa1)) *
            ((1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hlog_prod (by positivity)
      _ = 8 * (Ctot * (N : ℝ) ^ (1 - kappa1)) * (1 + Real.log (N : ℝ)) ^ 2 := by ring
      _ ≤ 16 * (Ctot * (N : ℝ) ^ (1 - kappa1)) * (1 + Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = 16 * Ctot * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2 := by ring
  change (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ∑ q ∈ P, Bad q d) ≤
    (32 * C0 + 16 * Ctot) * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2
  calc (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ∑ q ∈ P, Bad q d)
      ≤ (∑ d ∈ Sd, (1 / (d.totient : ℝ)) * ∑ q ∈ P, A q d) +
        (P.card : ℝ) * (Real.log (N : ℝ) / Real.log 2) *
          (∑ d ∈ Sd, (1 / (d.totient : ℝ))) := hsum_dq
    _ ≤ 32 * C0 * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2 +
        16 * Ctot * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2 :=
        add_le_add hfirst hsecond
    _ = (32 * C0 + 16 * Ctot) * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2 := by ring

theorem div_log_pow_le_etaTheta_q7v4t9 (η : ℝ) (hη : 0 < η) (C : ℝ) (hC : 0 ≤ C)
    (m : ℕ) (hm : 3 ≤ m) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      C * ((N : ℝ) / (Real.log (N : ℝ)) ^ m) ≤ η * Θ N := by
  have htw : 0 < LeanLab.ChenExplicit.twinC := LeanLab.ChenExplicit.twinC_pos
  rcases eq_or_lt_of_le hC with rfl | hCpos
  · refine ⟨0, fun N _ => ?_⟩
    simp only [zero_mul]
    have hθ : 0 ≤ Θ N := by
      unfold Θ; have := CN_pos N; positivity
    exact mul_nonneg hη.le hθ
  · set X : ℝ := 3 * C / (η * LeanLab.ChenExplicit.twinC) + 2 with hX
    have hXpos : 0 < X := by rw [hX]; positivity
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop X))
    refine ⟨max N0 2, fun N hN => ?_⟩
    have hN0' : N0 ≤ N := le_of_max_le_left hN
    have hN2 : 2 ≤ N := le_of_max_le_right hN
    have hN1r : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
    have hLX : X ≤ Real.log (N : ℝ) := hN0 N hN0'
    have hLX2 : (3 * C / (η * LeanLab.ChenExplicit.twinC)) ≤ Real.log (N : ℝ) := by
      rw [hX] at hLX; linarith
    have hLge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
      have hXge1 : (1 : ℝ) ≤ X := by
        rw [hX]
        have : (0 : ℝ) ≤ 3 * C / (η * LeanLab.ChenExplicit.twinC) := by positivity
        linarith
      linarith
    have hm2 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hLm : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ m := by
      have h : Real.log (N : ℝ) ^ 1 ≤ Real.log (N : ℝ) ^ m :=
        pow_le_pow_right₀ hLge1 (by omega)
      simpa using h
    have hLposm : 0 < (Real.log (N : ℝ)) ^ m := pow_pos hLpos m
    have hstep : C ≤ η * LeanLab.ChenExplicit.twinC * Real.log (N : ℝ) := by
      have h1 : C * 3 ≤ η * LeanLab.ChenExplicit.twinC * Real.log (N : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hLX2 (by positivity : 0 ≤ η * LeanLab.ChenExplicit.twinC)
        have e : η * LeanLab.ChenExplicit.twinC * (3 * C / (η * LeanLab.ChenExplicit.twinC)) = 3 * C := by
          field_simp
        linarith
      linarith
    have hm2 : 1 ≤ m - 2 := by omega
    have hpow_ge : Real.log (N : ℝ) ≤ (Real.log (N : ℝ)) ^ (m - 2) := by
      calc Real.log (N : ℝ) = (Real.log (N : ℝ)) ^ 1 := by ring
        _ ≤ (Real.log (N : ℝ)) ^ (m - 2) := pow_le_pow_right₀ hLge1 hm2
    have hC_le : C ≤ η * LeanLab.ChenExplicit.twinC * (Real.log (N : ℝ)) ^ (m - 2) :=
      le_trans hstep (mul_le_mul_of_nonneg_left hpow_ge (by positivity))
    have hmain : C * (N : ℝ) ≤
        (η * LeanLab.ChenExplicit.twinC * (Real.log (N : ℝ)) ^ (m - 2)) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hC_le hNpos.le
    have hcalc : C * ((N : ℝ) / (Real.log (N : ℝ)) ^ m) =
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ m := by ring
    rw [hcalc, div_le_iff₀ hLposm]
    have hθ := sws_Theta_lower_a7m4 N hN2
    have hθ3 : η * (LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log (N : ℝ) ^ 2) ≤ η * Θ N :=
      mul_le_mul_of_nonneg_left hθ hη.le
    have hpow_split : (Real.log (N : ℝ)) ^ m =
        (Real.log (N : ℝ)) ^ 2 * (Real.log (N : ℝ)) ^ (m - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have heq : η * (LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log (N : ℝ) ^ 2) *
          (Real.log (N : ℝ)) ^ m =
        η * LeanLab.ChenExplicit.twinC * (Real.log (N : ℝ)) ^ (m - 2) * (N : ℝ) := by
      rw [hpow_split]
      field_simp [hLpos.ne']
    calc C * (N : ℝ) ≤
        (η * LeanLab.ChenExplicit.twinC * (Real.log (N : ℝ)) ^ (m - 2)) * (N : ℝ) := hmain
      _ = η * (LeanLab.ChenExplicit.twinC * (N : ℝ) / Real.log (N : ℝ) ^ 2) *
          (Real.log (N : ℝ)) ^ m := by rw [heq]
      _ ≤ η * Θ N * (Real.log (N : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_right hθ3 (by positivity)

theorem remainder_bound_P_q7v4t9 (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → Even N →
      ∀ P : Finset (ℕ × ℕ), (∀ q ∈ P, q ∈ refinedPairs N) →
        (∑ d ∈ (Finset.range ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ (20 : ℝ)⌉₊).filter
            (fun d => Squarefree d ∧ Nat.Coprime d N),
          |(∑ q ∈ P,
              (((Finset.range (N + 1)).filter
                (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ d ∣ N - q.1 * q.2 * m)).card : ℝ)) -
            (∑ q ∈ P,
              (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) /
              (d.totient : ℝ)|)
        ≤ (η / 4) * Θ N := by
  obtain ⟨Cnp, hCnp, N1np, hnp⟩ := nonprincipal_P_q7v4t9
  obtain ⟨Cbad, hCbad, N0bad, hbad⟩ := principal_bad_P_q7v4t9
  obtain ⟨NE1, hE1⟩ := div_log_pow_le_etaTheta_q7v4t9 (η := η / 8) (by positivity) Cnp hCnp.le 5 (by norm_num)
  obtain ⟨NE2, hE2⟩ := poly_le_etaTheta_c_q7v4t9 (η := η / 8) (by positivity) (C := 4 * Cbad)
    (by positivity) (a := (1 - kappa1 : ℝ)) (by norm_num [kappa1]) (b := ((2 : ℕ) : ℝ)) (by norm_num)
  obtain ⟨Nz, hNz⟩ := sws_z_bounds_a7m4 20 (by norm_num : (0 : ℝ) < 20)
  refine ⟨max (max (max NE1 NE2) (max N1np N0bad)) (max Nz 4096), fun N hN hEven P hP => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hNE1', hNE2'⟩, ⟨hN1np', hNbad'⟩⟩, ⟨hNz', hN4096⟩⟩ := hN
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  set D : ℕ := ⌈(N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ (20 : ℝ)⌉₊ with hDdef
  set V : ℝ := Real.sqrt (N : ℝ) / (Real.log N) ^ 20 with hVdef
  have hVeq : (N : ℝ) ^ (1 / 2 : ℝ) / (Real.log N) ^ (20 : ℝ) = V := by
    rw [hVdef, Real.sqrt_eq_rpow, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hD_eq : (D : ℝ) = (⌈V⌉₊ : ℝ) := by simp only [hDdef, hVeq]
  obtain ⟨hz2, -, -, -, hzsq, -, -, hQpos, hzpos⟩ := hNz N hNz'
  have hV4 : 4 ≤ V := by
    have hzsq' : (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (20 : ℝ))) ^ 2 =
        (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (20 : ℝ) := hzsq
    have hzd : 2 ≤ Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (20 : ℝ)) := hz2
    have hzsq2 : (4 : ℝ) ≤ (Real.sqrt ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (20 : ℝ))) ^ 2 := by
      nlinarith [hzd]
    rw [hzsq'] at hzsq2
    have := hzsq2
    rwa [hVeq] at this
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h14 : (1 : ℝ) ≤ Real.log (4 : ℝ) := by rw [hl4]; linarith
    exact le_trans h14 (Real.log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ N by omega)))
  have hL20ge1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 20 := by
    have hpow : (1 : ℝ) ^ 20 ≤ (Real.log (N : ℝ)) ^ 20 :=
      pow_le_pow_left₀ (by norm_num) hL1 20
    simpa using hpow
  have hVle_sqrt : V ≤ Real.sqrt (N : ℝ) := by
    rw [hVdef]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Real.log N) ^ 20)]
    calc Real.sqrt (N : ℝ) = Real.sqrt (N : ℝ) * 1 := by ring
      _ ≤ Real.sqrt (N : ℝ) * (Real.log N) ^ 20 :=
          mul_le_mul_of_nonneg_left (by simpa using hL20ge1) (Real.sqrt_nonneg _)
  have hD2le : 2 ≤ D := by
    have h : (2 : ℝ) ≤ (D : ℝ) := by
      rw [hD_eq]
      have hceil : V ≤ (⌈V⌉₊ : ℝ) := Nat.le_ceil V
      linarith
    exact_mod_cast h
  have hDle2V : (D : ℝ) ≤ 2 * V := by
    have hlt : (⌈V⌉₊ : ℝ) < V + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith [hD_eq, hV4]
  have hDN : D ≤ N := by
    have hsqrtle : Real.sqrt (N : ℝ) ≤ (N : ℝ) / 2 := by
      rw [Real.sqrt_le_left (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)]
      have h4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 4 ≤ N by omega)
      nlinarith
    have hDle : (D : ℝ) ≤ V + 1 := by
      rw [hD_eq]
      have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ V)
      linarith
    have hV1 : (D : ℝ) ≤ (N : ℝ) := by nlinarith [hVle_sqrt, hsqrtle, hDle, hNpos]
    exact_mod_cast hV1
  have hD2sq : (D : ℝ) ^ 2 ≤ 4 * (N : ℝ) := by
    have h1 : (D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by nlinarith [hDle2V, hVle_sqrt]
    have hsq : (2 * Real.sqrt (N : ℝ)) ^ 2 = 4 * (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hNpos.le]; ring
    calc (D : ℝ) ^ 2 ≤ (2 * Real.sqrt (N : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = 4 * (N : ℝ) := hsq
  have hDle20 : (D : ℝ) ≤ 2 * Real.sqrt (N : ℝ) / (Real.log N) ^ (20 : ℝ) := by
    have : (D : ℝ) ≤ 2 * V := hDle2V
    rw [hVdef] at this
    have hpow : (Real.log N) ^ (20 : ℝ) = (Real.log N) ^ 20 := by
      rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow]
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using this
  have hPpos : ∀ q ∈ P, 0 < q.1 * q.2 := by
    intro q hq
    obtain ⟨hq1P, hq2P, -, -, -, -, -, -, -, -, -, -, -⟩ := refpair_props_q7v4t9 hN2 (hP q hq)
    exact Nat.mul_pos hq1P.pos hq2P.pos
  have hPle : ∀ q ∈ P, q.1 * q.2 ≤ N := by
    intro q hq
    obtain ⟨-, -, -, -, -, -, -, -, -, hprodle, -, -, -⟩ := refpair_props_q7v4t9 hN2 (hP q hq)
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
        intro h0; subst h0; exact not_squarefree_zero hsq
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
        rw [← hsumχ_inst]; exact h
      calc _ ≤ _ := h'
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
  have hnp_app := hnp (N := N) (D := D) (Pair := P) hN1np' hN4096 hD2le hDN hD2sq hDle20 hP
  have hbad_app := hbad N hNbad' P hP D (by omega : 1 ≤ D) hDN
  have hnp_app' : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ χ ∈ @Finset.erase (DirichletCharacter ℂ d)
              (fun a b => Classical.propDecidable (a = b))
              (Finset.univ : Finset (DirichletCharacter ℂ d)) (1 : DirichletCharacter ℂ d),
            ‖∑ q ∈ P, χ ((N : ZMod d)⁻¹) *
              ∑ m ∈ (Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime,
                χ (((q.1 * q.2 * m : ℕ)) : ZMod d)‖)
      ≤ Cnp * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 := by
    simpa using hnp_app
  have hbad_app' : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d N),
        (1 / (d.totient : ℝ)) *
          ∑ q ∈ P,
            (((((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).filter
              (fun m => ¬ Nat.Coprime (q.1 * q.2 * m) d)).card : ℕ) : ℝ))
      ≤ Cbad * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2 := by
    simpa using hbad_app
  refine (add_le_add hnp_app' hbad_app').trans ?_
  have hE1' : Cnp * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 ≤ (η / 8) * Θ N := by
    have h := hE1 N hNE1'
    have he : Cnp * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 =
        Cnp * ((N : ℝ) / (Real.log (N : ℝ)) ^ 5) := by ring
    rwa [he]
  have hL1' : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have hl4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h14 : (1 : ℝ) ≤ Real.log (4 : ℝ) := by rw [hl4]; linarith
    exact le_trans h14 (Real.log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ N by omega)))
  have hE2' : Cbad * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2 ≤ (η / 8) * Θ N := by
    have h1L : (1 + Real.log (N : ℝ)) ^ 2 =
        (Real.log (N : ℝ)) ^ 2 * ((1 + Real.log (N : ℝ)) / Real.log (N : ℝ)) ^ 2 := by
      field_simp [hLpos.ne']
    have hratio : ((1 + Real.log (N : ℝ)) / Real.log (N : ℝ)) ^ 2 ≤ 4 := by
      have h2 : (1 + Real.log (N : ℝ)) / Real.log (N : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hLpos]; linarith
      have h0 : 0 ≤ (1 + Real.log (N : ℝ)) / Real.log (N : ℝ) := by positivity
      nlinarith
    have hCbadpos : 0 ≤ Cbad := hCbad.le
    have hpow : 0 ≤ (N : ℝ) ^ (1 - kappa1) := Real.rpow_nonneg hNpos.le _
    have hrew : Cbad * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2 ≤
        (4 * Cbad) * ((N : ℝ) ^ (1 - kappa1) * (Real.log (N : ℝ)) ^ 2) := by
      rw [h1L]
      have hmm := mul_le_mul_of_nonneg_left hratio
        (by positivity : 0 ≤ Cbad * (N : ℝ) ^ (1 - kappa1) * (Real.log (N : ℝ)) ^ 2)
      calc Cbad * (N : ℝ) ^ (1 - kappa1) *
            ((Real.log (N : ℝ)) ^ 2 * ((1 + Real.log (N : ℝ)) / Real.log (N : ℝ)) ^ 2)
          = (Cbad * (N : ℝ) ^ (1 - kappa1) * (Real.log (N : ℝ)) ^ 2) *
              ((1 + Real.log (N : ℝ)) / Real.log (N : ℝ)) ^ 2 := by ring
        _ ≤ (Cbad * (N : ℝ) ^ (1 - kappa1) * (Real.log (N : ℝ)) ^ 2) * 4 := hmm
        _ = (4 * Cbad) * ((N : ℝ) ^ (1 - kappa1) * (Real.log (N : ℝ)) ^ 2) := by ring
    have hE2r : 4 * Cbad * ((N : ℝ) ^ (1 - kappa1) * (Real.log (N : ℝ)) ^ ((2 : ℕ) : ℝ)) ≤
        (η / 8) * Θ N := hE2 N hNE2'
    rw [Real.rpow_natCast] at hE2r
    exact le_trans hrew hE2r
  calc Cnp * (N : ℝ) / (Real.log (N : ℝ)) ^ 5 +
        Cbad * (N : ℝ) ^ (1 - kappa1) * (1 + Real.log (N : ℝ)) ^ 2
      ≤ (η / 8) * Θ N + (η / 8) * Θ N := add_le_add hE1' hE2'
    _ = (η / 4) * Θ N := by ring

theorem pair_high_switch_P_q7v4t9 (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ P : Finset (ℕ × ℕ), (∀ q ∈ P, q ∈ refinedPairs N) →
        (∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) →
      ∑ q ∈ P,
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        ∑ q ∈ P,
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)
          + (η / 4) * Θ N := by
  obtain ⟨Ne, hNe⟩ := pair_exc_sum_high_q7v4t9 η hη
  refine ⟨max Ne 2, fun N hEven hN P hPsub hPnot => ?_⟩
  have hN2 : 2 ≤ N := le_of_max_le_right hN
  have hNe' := hNe N (le_of_max_le_left hN) hEven
  have hpoint : ∀ q ∈ P,
      (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ) +
        (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ) := by
    intro q hq
    have hqref : q ∈ refinedPairs N := hPsub q hq
    obtain ⟨hq1P, hq2P, -, -, hlt, -, hκ, -, hσ, -, -, -, -⟩ :=
      refpair_props_q7v4t9 hN2 hqref
    have hsz := pair_switch_size_q7v4t9 hN2 hκ hσ hlt
    have hle := sw_pair_le_a7m4 N q.1 q.2 q.2 hq1P hq2P hsz
      (by exact_mod_cast hq2P.pos.le)
    exact hle
  have hsum := Finset.sum_le_sum hpoint
  have hsub : ∑ q ∈ P, (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ) ≤
      ∑ q ∈ (refinedPairs N).filter
          (fun q => ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro q hq
      exact Finset.mem_filter.mpr ⟨hPsub q hq, hPnot q hq⟩
    · intro q _ _
      positivity
  calc ∑ q ∈ P, (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ)
      ≤ ∑ q ∈ P, ((((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ) +
        (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ)) := hsum
    _ = (∑ q ∈ P, (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)) +
        ∑ q ∈ P, (((primeSequence N).filter (fun a => q.1 * q.2 ∣ a ∧
          (a = q.1 * q.2 ∨ q.1 * (q.1 * q.2) ∣ a ∨ ¬ Nat.Coprime a N))).card : ℝ) :=
        Finset.sum_add_distrib
    _ ≤ (∑ q ∈ P, (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)) +
        (η / 4) * Θ N := by
        have := le_trans hsub hNe'
        linarith

theorem pair_high_upper_P_q7v4t9 (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∀ P : Finset (ℕ × ℕ), (∀ q ∈ P, q ∈ refinedPairs N) →
        (∀ q ∈ P, ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) →
      ∑ q ∈ P,
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ P,
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨Nsw, hsw⟩ := pair_high_switch_P_q7v4t9 η hη
  obtain ⟨K, hKnonneg, hKprod⟩ := linearDensity_prod_f_a7m4
  obtain ⟨C, hCpos, hCjr⟩ := LeanLab.AlmostPrimeSums.Decomp1527b.jr_upper K hKnonneg
  obtain ⟨NM, hNM⟩ := main_bound_P_q7v4t9 C hCpos (η / 4) hη4 20 (by norm_num)
  obtain ⟨NE, hNE⟩ := exception_bound_P_q7v4t9 η hη 20 (by norm_num)
  obtain ⟨Nrem, hNrem⟩ := remainder_bound_P_q7v4t9 η hη
  obtain ⟨Nz, hNz⟩ := sws_z_bounds_a7m4 20 (by norm_num : (0 : ℝ) < 20)
  refine ⟨max (max (max (max Nsw NM) (max NE (max Nrem Nz))) 4096) 2, fun N hEven hN P hPsub hPnot => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨⟨hNsw', hNM'⟩, ⟨hNE', ⟨hNrem', hNz'⟩⟩⟩, hN4096⟩, hN2⟩ := hN
  have hsw' : (∑ q ∈ P, (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ)) ≤
      (∑ q ∈ P, (((Finset.range (N + 1)).filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)) +
        (η / 4) * Θ N := hsw N hEven hNsw' P hPsub hPnot
  set Q : ℝ := (N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (20 : ℝ) with hQdef
  set z : ℝ := Real.sqrt Q with hzdef
  obtain ⟨hz2, -, hlogzpos, hlogzlow, hzsq, hlogzrel, hlogQ1, hQpos, hzpos⟩ := hNz N hNz'
  have hN1r : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0r : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLpos : 0 < Real.log (N : ℝ) := Real.log_pos hN1r
  obtain ⟨s, hs_sup, hs_P, hs_w, hs_X, hs_nu_p, hs_nu_d, hs_V⟩ :=
    sws_sieve_instance_P_q7v4t9 N P z hEven
  have hLD := sws_LinearDensity_a7m4 K hKprod s N z hEven hs_P hs_nu_p
  have hPz : ∀ p ∈ s.prodPrimes.primeFactors, (p : ℝ) < z := by
    intro p hp
    rw [hs_P, sws_PS_primeFactors_a7m4 N z] at hp
    exact (Wu41.mem_PS.mp hp).2.2.1
  have hX0 : 0 ≤ s.totalMass := by
    rw [hs_X]; apply Finset.sum_nonneg; intro q _; positivity
  have hz1 : (1 : ℝ) ≤ z := by linarith [hz2]
  have hzz : z ≤ z ^ 2 := by nlinarith [hz2, hzpos]
  have hz25 : z ^ 2 ≤ z ^ 5 := by
    have hz3 : (1 : ℝ) ≤ z ^ 3 := by
      have := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hz1 3
      simpa using this
    exact pow_le_pow_right₀ hz1 (by norm_num : 2 ≤ 5)
  have hjr := hCjr s z (z ^ 2) hz2 hzz hz25 hPz hLD hX0
  have hlogz2 : Real.log (z ^ 2) = 2 * Real.log z := by
    rw [show z ^ 2 = z * z by ring, Real.log_mul hzpos.ne' hzpos.ne']; ring
  have hratio : Real.log (z ^ 2) / Real.log z = 2 := by
    rw [hlogz2]; exact mul_div_cancel_right₀ 2 hlogzpos.ne'
  have hlogz2Q : Real.log (z ^ 2) = Real.log Q := by rw [hzsq]
  have hjr2 := hjr
  rw [hs_X, hs_V, hratio, LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_two, hlogz2Q] at hjr2
  have hrem_le := sws_rem_sum_le_P_q7v4t9 N P z s 20 hs_sup hs_P hs_w hs_X hs_nu_d
    (hzsq.trans hQdef)
  have hrem_bound := hNrem N hNrem' hEven P hPsub
  have hremS : (∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < z ^ 2),
      |s.rem d|) ≤ (η / 4) * Θ N := le_trans hrem_le hrem_bound
  have hmain : (∑ q ∈ P,
        (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
      Task363.localDensity N z *
        (Real.exp eulerMascheroniConstant +
          C * (Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (20 : ℝ))) ^ (-(1 / 3 : ℝ))) ≤
      8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
        (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) + (η / 4) * Θ N := by
    simpa [hzdef, hQdef, LeanLab.AlmostPrimeSums.Decomp1527a.Fsieve_two] using
      hNM N hEven hNM' P hPsub
  have hjr2' : s.siftedSum ≤
      (∑ q ∈ P,
            (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
          Task363.localDensity N z *
            (Real.exp eulerMascheroniConstant +
              C * (Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (20 : ℝ))) ^ (-(1 / 3 : ℝ))) +
          ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < z ^ 2),
            |s.rem d| := by
    simpa [hQdef, mul_assoc] using hjr2
  have hsifted_le : s.siftedSum ≤
      8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
        (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) + (η / 2) * Θ N := by
    calc s.siftedSum
        ≤ (∑ q ∈ P,
              (((Finset.range (N / (q.1 * q.2) + 1)).filter Nat.Prime).card : ℝ)) *
            Task363.localDensity N z *
              (Real.exp eulerMascheroniConstant +
                C * (Real.log ((N : ℝ) ^ (1 / 2 : ℝ) / (log N) ^ (20 : ℝ))) ^ (-(1 / 3 : ℝ))) +
            ∑ d ∈ s.prodPrimes.divisors.filter (fun d : ℕ => (d : ℝ) < z ^ 2),
              |s.rem d| := hjr2'
      _ ≤ (8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
            (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
              Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) + (η / 4) * Θ N) +
            (η / 4) * Θ N := add_le_add hmain hremS
      _ = 8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
            (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
              Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) + (η / 2) * Θ N := by ring
  have hcount := sws_switchedCount_le_card_P_q7v4t9 N P z
  have hsift_eq := sws_siftedSum_eq_P_q7v4t9 N P z s hs_sup hs_P hs_w
  have hcount' : (∑ q ∈ P, (((Finset.range (N + 1)).filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ))
      ≤ s.siftedSum + ((Finset.card (Finset.filter (fun x : (ℕ × ℕ) × ℕ =>
          ((N - x.1.1 * x.1.2 * x.2 : ℕ) : ℝ) < z)
        (Finset.filter (fun x : (ℕ × ℕ) × ℕ => x.1.1 * x.1.2 * x.2 ≤ N)
          (Finset.product P
            (Finset.filter Nat.Prime (Finset.range (N + 1))))))) : ℝ) := by
    rw [hsift_eq]
    exact hcount
  have hexc := hNE N hNE' hEven P hPsub
  have hfinal_le : (∑ q ∈ P, (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ)) ≤
      8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
        (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) + η * Θ N := by
    have h1 := hsw'
    have h2 := hcount'
    have h3 := hsifted_le
    have h4 := hexc
    linarith
  have hmain_eq : 8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
        (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) =
      CN N * N / log N *
        ∑ q ∈ P, refinedWeight N q.1 /
          (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))) := by
    have hsum : (∑ q ∈ P, refinedWeight N q.1 /
          (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))) =
        ∑ q ∈ P, 8 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))) := by
      apply Finset.sum_congr rfl
      intro q hq
      have hqnot : ¬ (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hPnot q hq
      have hrw : refinedWeight N q.1 = 8 := by
        unfold refinedWeight; rw [if_neg hqnot]
      rw [hrw]
    rw [hsum]
    have hsum8 : (∑ q ∈ P, 8 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) =
        8 * ∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
          Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hsum8]
    ring
  calc (∑ q ∈ P, (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ))
      ≤ 8 * CN N * (N : ℝ) / Real.log (N : ℝ) *
          (∑ q ∈ P, 1 / (((q.1 : ℝ) * (q.2 : ℝ)) *
            Real.log ((N : ℝ) / ((q.1 : ℝ) * (q.2 : ℝ))))) + η * Θ N := hfinal_le
    _ = CN N * N / log N *
          ∑ q ∈ P, refinedWeight N q.1 /
            (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))) + η * Θ N := by
        rw [hmain_eq]

end LeanLab.ChenDoubleSieve.Task349.SplitFinite
