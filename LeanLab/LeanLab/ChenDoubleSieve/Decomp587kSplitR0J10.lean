import LeanLab.ChenDoubleSieve.Decomp587k
import LeanLab.ChenDoubleSieve.Task587CapChain1122
import LeanLab.ChenDoubleSieve.P2M_Decomp587k_r0j10_short

/-!
Split of `r0j10_short` from `LeanLab.ChenDoubleSieve.Decomp587k`.
Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30. Source: https://arxiv.org/abs/0705.1652.
The window two to seven halves for phi is cut at 21 / 10 and 11 / 5.
Above 11 / 5 the kernel argument is at least 61 / 20 on the whole box, so a uniform cap
564 / 1000 on Buchstab's function and the exact reciprocal polynomial moment close it;
that glue is proved here. The cap and the two low windows are the LEAFs.
AI wrote the Lean code. Binary Goldbach is open.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
open Real Set Finset MeasureTheory
namespace LeanLab.ChenDoubleSieve.Task587.SplitR0J10
open Wu04Functional

/-- Buchstab function cap, Wu 2004 Lemma 2.10 page 9 with the numerical values of
omega used for Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30. For u at least 61 / 20 one has omega u at most
564 / 1000; numerically the last crossing of this level is below 61 / 20 and omega tends to
exp of minus gamma, about 0.5615. PROVED in Task587CapChain1122. -/
theorem omega_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (61 / 20 : ℝ) ≤ u) :
    ω u ≤ (564 / 1000 : ℝ) :=
  CapChain.cap_564 hω hu

/-- The stepped cap chain for omega above two, in the additive form used by the
integral bound. Wu 2004 Lemma 2.10 page 9 values. -/
private theorem omega_chain {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (2 : ℝ) ≤ u) :
    ω u ≤ (563 / 1000 : ℝ) + (564 / 1000 - 563 / 1000) * (if u < (31 / 10 : ℝ) then 1 else 0)
      + (5644 / 10000 - 564 / 1000) * (if u < (61 / 20 : ℝ) then 1 else 0)
      + (567144 / 1000000 - 5644 / 10000) * (if u < (3 : ℝ) then 1 else 0) := by
  rcases lt_or_ge u 3 with h₁ | h₁
  · have h₂ : u < (61 / 20 : ℝ) := by linarith
    have h₃ : u < (31 / 10 : ℝ) := by linarith
    rw [if_pos h₃, if_pos h₂, if_pos h₁]
    have h := Wu04Buchstab.buchstab_le_567144 hω hu
    norm_num
    linarith
  · rw [if_neg (not_lt.mpr h₁)]
    rcases lt_or_ge u (61 / 20) with h₂ | h₂
    · have h₃ : u < (31 / 10 : ℝ) := by linarith
      rw [if_pos h₃, if_pos h₂]
      have h := buchstab_le_5644 hω h₁
      norm_num
      linarith
    · rw [if_neg (not_lt.mpr h₂)]
      rcases lt_or_ge u (31 / 10) with h₃ | h₃
      · rw [if_pos h₃]
        have h := CapChain.cap_564 hω h₂
        norm_num
        linarith
      · rw [if_neg (not_lt.mpr h₃)]
        have h := CapChain.cap_563 hω h₃
        norm_num
        linarith

/-- The reciprocal kernel is integrable on the ordered domain of the cell.
Wu 2004 pages 9 and 26, derived compact-domain fact. -/
private theorem recip_integrable :
    IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
  have hpos : ∀ x ∈ domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ∀ j, 0 < x j := by
    intro x hx j
    have h : (0 : ℝ) < (r0j10_lo j : ℝ) := by fin_cases j <;> norm_num [r0j10_lo]
    exact h.trans_le (hx.2 j).1
  apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
  exact ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx =>
    (mul_pos (prod_pos fun j _ => hpos x hx j) (hpos x hx 1)).ne')

/-- The reciprocal kernel integral over the whole cell is at most its polynomial moment.
Wu 2004 page 26, derived polynomial quadrature. -/
private theorem recip_integral_le :
    (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        1 / ((∏ j, x j) * x 1)) ≤
      ((28115168055807306195501361370824709393345950877 : ℝ) /
        1698121333462368779596680399144727984510051240000) := by
  have h := setIntegral_mono_on recip_integrable (cellPoly_integrable 4 (1 : Fin 3) r0j10_lo r0j10_hi)
    (Wu04I1.domain_isCompact _ _).isClosed.measurableSet
    (fun x hx => by
      simpa using reciprocal_le_cellPoly 4 (1 : Fin 3) r0j10_lo r0j10_hi
        (fun j => by fin_cases j <;> norm_num [r0j10_lo])
        (fun j => by fin_cases j <;> norm_num [r0j10_lo, r0j10_hi]) hx)
  rw [r0j10_integral] at h
  exact h

/-- The domain of the cell has finite volume. -/
private theorem domain_ne_top :
    volume (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) ≠ ⊤ := by
  have hle : volume (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) ≤
      volume (Set.Icc (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) :=
    measure_mono (fun x hx => ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩)
  refine ne_top_of_le_ne_top ?_ hle
  rw [volume_Icc_pi]
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)

/-- The integral of a box indicator over the cell is at most the box volume.
Wu 2004 page 26, derived volume bookkeeping. -/
private theorem box_integral_le {blo bhi : Fin 3 → ℝ} (hle : blo ≤ bhi) :
    (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        (Set.Icc blo bhi).indicator (fun _ => (1 : ℝ)) x) ≤ ∏ j, (bhi j - blo j) := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  have hb : volume (Set.Icc blo bhi) ≠ ⊤ := by
    rw [volume_Icc_pi]
    exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)
  exact (ENNReal.toReal_mono hb (measure_mono (Set.inter_subset_right))).trans_eq
    (volume_Icc_pi_toReal hle)

/-- On the part of the cell where the kernel argument is below `A`, the reciprocal kernel
lies below a six step majorant built from the corner geometry.
Wu 2004 page 26, derived corner bookkeeping. -/
private theorem recip_step {φ A : ℝ} (hφ : (21 / 10 : ℝ) ≤ φ) (hA : (-2 : ℝ) < A)
    (t : Fin 7 → ℚ) (z : Fin 6 → ℚ)
    (ht0 : (t 0 : ℝ) ≤ (21 / 10 - 5 / 11) / (2 + A))
    (ht6 : (t 6 : ℝ) = 10 / 29)
    (hcp : ∀ i : Fin 6, (0 : ℚ) < t i.castSucc) (hzp : ∀ i : Fin 6, (0 : ℚ) < z i)
    (hz : ∀ i : Fin 6, (z i : ℝ) ≤ max (10 / 29) (21 / 10 - (2 + A) * (t i.succ : ℝ)))
    {x : Fin 3 → ℝ}
    (hx : x ∈ domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)))
    (hlt : (φ - ∑ j, x j) / x 1 < A) :
    1 / ((∏ j, x j) * x 1) ≤ ∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
      (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
        (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
        (fun _ => (1 : ℝ)) x := by
  have hxlo : ∀ j, (0 : ℝ) < x j := by
    intro j
    have h : (0 : ℝ) < (r0j10_lo j : ℝ) := by fin_cases j <;> norm_num [r0j10_lo]
    exact h.trans_le (hx.2 j).1
  have hx1 : (0 : ℝ) < x 1 := hxlo 1
  have h01 : x 0 ≤ x 1 := hx.1 (by decide)
  have hx2top : x 2 ≤ (5 / 11 : ℝ) := by
    have h := (hx.2 2).2
    simpa [r0j10_hi] using h
  -- the argument bound forces `x₂` to be large
  have hdiv : φ - ∑ j, x j < A * x 1 := (div_lt_iff₀ hx1).mp hlt
  have hsum : ∑ j, x j = x 0 + x 1 + x 2 := by rw [Fin.sum_univ_three]
  have hx2low : (21 / 10 : ℝ) - (2 + A) * x 1 < x 2 := by
    have := hdiv
    rw [hsum] at this
    nlinarith [this, hφ, h01]
  have hx1low : (t 0 : ℝ) ≤ x 1 := by
    have h2A : (0 : ℝ) < 2 + A := by linarith
    have h5 : (21 / 10 : ℝ) - (2 + A) * x 1 < 5 / 11 := lt_of_lt_of_le hx2low hx2top
    have h6 := ht0
    rw [le_div_iff₀ h2A] at h6
    nlinarith [h5, h6]
  obtain ⟨hx0lo, hx0hi⟩ := hx.2 0
  obtain ⟨hx1lo, hx1hi⟩ := hx.2 1
  have hmain : ∀ i : Fin 6, (t i.castSucc : ℝ) ≤ x 1 → x 1 ≤ (t i.succ : ℝ) →
      1 / ((∏ j, x j) * x 1) ≤ (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
          (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
          (fun _ => (1 : ℝ)) x := by
    intro i h1 h2
    have htpos : (0 : ℝ) < (t i.castSucc : ℝ) := by exact_mod_cast hcp i
    have hzpos : (0 : ℝ) < (z i : ℝ) := by exact_mod_cast hzp i
    have hzi : (z i : ℝ) ≤ x 2 := by
      have h1' : (21 / 10 : ℝ) - (2 + A) * (t i.succ : ℝ) ≤
          (21 / 10 : ℝ) - (2 + A) * x 1 := by nlinarith [h2, hA]
      have h2' : (z i : ℝ) ≤ max (10 / 29) (21 / 10 - (2 + A) * (t i.succ : ℝ)) := hz i
      have h3' : (10 / 29 : ℝ) ≤ x 2 := by
        have h : (r0j10_lo 2 : ℝ) ≤ x 2 := (hx.2 2).1
        norm_num [r0j10_lo] at h
        exact h
      have := max_le h3' (le_of_lt (lt_of_le_of_lt h1' hx2low))
      linarith [h2']
    have hmem : x ∈ Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
        (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ)) := by
      refine ⟨fun j => ?_, fun j => ?_⟩
      · fin_cases j
        · simpa [r0j10_lo] using hx0lo
        · simpa using h1
        · simpa using hzi
      · fin_cases j
        · simpa [r0j10_hi] using hx0hi
        · simpa using h2
        · simpa using hx2top
    rw [Set.indicator_of_mem hmem, mul_one]
    have hpR : (0 : ℝ) < (100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ) := by
      refine mul_pos (mul_pos (by norm_num) (pow_pos htpos 2)) hzpos
    have hcoe : ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) =
        1 / ((100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) := by
      push_cast
      ring
    have hcpos : (0 : ℝ) < (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) := by
      rw [hcoe]
      exact one_div_pos.mpr hpR
    rw [div_le_iff₀ (mul_pos (prod_pos fun j _ => hxlo j) hx1)]
    have hprod : (100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ) ≤ (∏ j, x j) * x 1 := by
      rw [Fin.prod_univ_three]
      have s1 : (100 / 353 : ℝ) * (t i.castSucc : ℝ) ≤ x 0 * x 1 :=
        mul_le_mul (by simpa [r0j10_lo] using hx0lo) h1 (le_of_lt htpos) (le_of_lt (hxlo 0))
      have s2 : ((100 / 353 : ℝ) * (t i.castSucc : ℝ)) * (t i.castSucc : ℝ) ≤
          (x 0 * x 1) * x 1 :=
        mul_le_mul s1 h1 (le_of_lt htpos) (mul_pos (hxlo 0) (hxlo 1)).le
      have s3 : (((100 / 353 : ℝ) * (t i.castSucc : ℝ)) * (t i.castSucc : ℝ)) * (z i : ℝ) ≤
          ((x 0 * x 1) * x 1) * x 2 :=
        mul_le_mul s2 hzi (le_of_lt hzpos) (mul_pos (mul_pos (hxlo 0) (hxlo 1)) (hxlo 1)).le
      nlinarith [s3]
    have hcast : (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) * ((100 / 353 : ℝ) *
        (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) = 1 := by
      rw [hcoe]
      exact div_mul_cancel₀ 1 hpR.ne'
    calc (1 : ℝ) = (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
          ((100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) := hcast.symm
      _ ≤ (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
          ((∏ j, x j) * x 1) := mul_le_mul_of_nonneg_left hprod (le_of_lt hcpos)
  have hnonneg : ∀ i : Fin 6, (0 : ℝ) ≤ (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
      (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
        (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
        (fun _ => (1 : ℝ)) x := by
    intro i
    refine mul_nonneg (le_of_lt ?_) ?_
    · have hp : (0 : ℚ) < (100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i) :=
        mul_pos (mul_pos (by norm_num) (pow_pos (hcp i) 2)) (hzp i)
      have hpR : (0 : ℝ) < (100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ) := by
        have h1 : (0 : ℝ) < (t i.castSucc : ℝ) := by exact_mod_cast hcp i
        have h2 : (0 : ℝ) < (z i : ℝ) := by exact_mod_cast hzp i
        exact mul_pos (mul_pos (by norm_num) (pow_pos h1 2)) h2
      have hcoe : ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) =
          1 / ((100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) := by
        push_cast
        ring
      rw [hcoe]
      exact one_div_pos.mpr hpR
    · rw [Set.indicator]
      split_ifs <;> norm_num
  rcases le_total (x 1) (t 1 : ℝ) with h1 | h1
  · refine (hmain 0 hx1low h1).trans ?_
    exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
      (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
        (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
        (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 0)
  · rcases le_total (x 1) (t 2 : ℝ) with h2 | h2
    · refine (hmain 1 h1 h2).trans ?_
      exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
        (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
          (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
          (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 1)
    · rcases le_total (x 1) (t 3 : ℝ) with h3 | h3
      · refine (hmain 2 h2 h3).trans ?_
        exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
          (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
            (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
            (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 2)
      · rcases le_total (x 1) (t 4 : ℝ) with h4 | h4
        · refine (hmain 3 h3 h4).trans ?_
          exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
            (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
              (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
              (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 3)
        · rcases le_total (x 1) (t 5 : ℝ) with h5 | h5
          · refine (hmain 4 h4 h5).trans ?_
            exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
              (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
                (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
                (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 4)
          · refine (hmain 5 h5 ?_).trans ?_
            · rw [show (t (Fin.succ 5) : ℚ) = t 6 from rfl, ht6]
              simpa [r0j10_hi] using hx1hi
            · exact Finset.single_le_sum (f := fun i : Fin 6 => (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 *
                (z i)) : ℚ) * (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
                  (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
                  (fun _ => (1 : ℝ)) x) (fun i _ => hnonneg i) (Finset.mem_univ 5)

/-- The corner quadrature bound for one window. Wu 2004 page 26, derived corner bookkeeping. -/
private theorem window_step_bound {φ A : ℝ} (hφ : (21 / 10 : ℝ) ≤ φ) (hA : (-2 : ℝ) < A)
    (t : Fin 7 → ℚ) (z : Fin 6 → ℚ)
    (ht0 : (t 0 : ℝ) ≤ (21 / 10 - 5 / 11) / (2 + A))
    (ht6 : (t 6 : ℝ) = 10 / 29)
    (htmono : ∀ i : Fin 6, t i.castSucc ≤ t i.succ)
    (hcp : ∀ i : Fin 6, (0 : ℚ) < t i.castSucc) (hzp : ∀ i : Fin 6, (0 : ℚ) < z i)
    (hzb : ∀ i : Fin 6, z i ≤ 5 / 11)
    (hz : ∀ i : Fin 6, (z i : ℝ) ≤ max (10 / 29) (21 / 10 - (2 + A) * (t i.succ : ℝ)))
    {Q : ℚ}
    (hQ : (∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ)) ≤ Q) :
    (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        (if (φ - ∑ j, x j) / x 1 < A then 1 / ((∏ j, x j) * x 1) else 0)) ≤ (Q : ℝ) := by
  have hvol : ∀ i : Fin 6,
      (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
          (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
          (fun _ => (1 : ℝ)) x) ≤
      ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) := by
    intro i
    have hle : (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ)) ≤
        (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ)) := by
      intro j
      fin_cases j
      · norm_num
      · simpa using htmono i
      · have h' : ((z i : ℚ) : ℝ) ≤ ((5 / 11 : ℚ) : ℝ) := by exact_mod_cast hzb i
        simpa using h'
    refine (box_integral_le hle).trans_eq ?_
    rw [Fin.prod_univ_three]
    push_cast
    norm_num
  have hSmeas : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < A} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hInt2 : IntegrableOn (fun x : Fin 3 → ℝ =>
      ∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
          (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
          (fun _ => (1 : ℝ)) x)
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
    apply integrable_finset_sum
    intro i _
    exact ((integrableOn_const (C := (1 : ℝ)) domain_ne_top).indicator measurableSet_Icc).const_mul _
  refine (setIntegral_mono_on
    (show IntegrableOn (fun x : Fin 3 → ℝ =>
        if (φ - ∑ j, x j) / x 1 < A then 1 / ((∏ j, x j) * x 1) else 0)
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume from
      MeasureTheory.IntegrableOn.indicator recip_integrable hSmeas) hInt2
    (Wu04I1.domain_isCompact _ _).isClosed.measurableSet
    (fun x hx => by
      by_cases h : (φ - ∑ j, x j) / x 1 < A
      · rw [if_pos h]
        exact recip_step hφ hA t z ht0 ht6 hcp hzp hz hx h
      · rw [if_neg h]
        exact Finset.sum_nonneg (fun i _ => by
          refine mul_nonneg ?_ ?_
          · have h1 : (0 : ℝ) < (t i.castSucc : ℝ) := by exact_mod_cast hcp i
            have h2 : (0 : ℝ) < (z i : ℝ) := by exact_mod_cast hzp i
            have hcoe : ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) =
                1 / ((100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) := by
              push_cast
              ring
            rw [hcoe]
            exact (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (pow_pos h1 2)) h2)).le
          · rw [Set.indicator]
            split_ifs <;> norm_num))).trans ?_
  have hstep : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
          (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
          (fun _ => (1 : ℝ)) x) =
      ∑ i : Fin 6, ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) *
        (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
          (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
            (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
            (fun _ => (1 : ℝ)) x) := by
    rw [MeasureTheory.integral_finsetSum]
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [MeasureTheory.integral_const_mul]
    · intro i _
      exact ((integrableOn_const (C := (1 : ℝ)) domain_ne_top).indicator measurableSet_Icc).const_mul _
  rw [hstep]
  have hmid : (∑ i : Fin 6, ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) *
        (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
          (Set.Icc (fun j => (((![(100 / 353 : ℚ), t i.castSucc, z i]) : Fin 3 → ℚ) j : ℝ))
            (fun j => (((![(10 / 29 : ℚ), t i.succ, (5 / 11 : ℚ)]) : Fin 3 → ℚ) j : ℝ))).indicator
            (fun _ => (1 : ℝ)) x)) ≤
      ∑ i : Fin 6, ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) *
        (((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) : ℝ) := by
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h1 : (0 : ℝ) < (t i.castSucc : ℝ) := by exact_mod_cast hcp i
    have h2 : (0 : ℝ) < (z i : ℝ) := by exact_mod_cast hzp i
    have hcoe : ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) =
        1 / ((100 / 353 : ℝ) * (t i.castSucc : ℝ) ^ 2 * (z i : ℝ)) := by
      push_cast
      ring
    have hpos : (0 : ℝ) ≤ ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) := by
      rw [hcoe]
      exact (one_div_pos.mpr (mul_pos (mul_pos (by norm_num) (pow_pos h1 2)) h2)).le
    exact mul_le_mul_of_nonneg_left (hvol i) hpos
  have hQ' : (∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) : ℚ) ≤ Q := hQ
  have hcastsum : ((∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) : ℚ) : ℝ) =
      ∑ i : Fin 6, ((1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) : ℝ) *
        ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) := by
    push_cast
    ring
  have hQ'' : ((∑ i : Fin 6, (1 / ((100 / 353 : ℚ) * (t i.castSucc) ^ 2 * (z i)) : ℚ) *
        ((10 / 29 - 100 / 353 : ℚ) * (t i.succ - t i.castSucc) * (5 / 11 - z i) : ℚ) : ℚ) : ℝ) ≤ (Q : ℝ) := by
    exact_mod_cast hQ'
  rw [hcastsum] at hQ''
  linarith [hmid, hQ'']

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30, numerical maximisation of the Buchstab
integral, low window phi between 2 and 21 / 10. Class HARD. -/
theorem window_low {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (21 / 10 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤ ((9342453 / 1000000000) : ℝ) := by
  have hlopos : ∀ j, (0 : ℝ) < (r0j10_lo j : ℝ) := fun j => by
    fin_cases j <;> norm_num [r0j10_lo]
  have harg2 : ∀ x ∈ domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      (2 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
    intro x hx
    have hx1 : (0 : ℝ) < x 1 := (hlopos 1).trans_le (hx.2 1).1
    refine Task562.argument_ge_of_box (k := (1 : Fin 3)) (a := (2 : ℝ)) (P := (2 : ℝ))
      (lo := fun j => (r0j10_lo j : ℝ)) (hi := fun j => (r0j10_hi j : ℝ))
      (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hx1 hφ ?_
    norm_num [r0j10_hi, Fin.sum_univ_three]
  have hgI : IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := recip_integrable
  have hfI : IntegrableOn (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume :=
    kernel_integrable_above_one hω _ _ φ hlopos (fun x hx => le_trans (by norm_num) (harg2 x hx))
  have hpt : ∀ x ∈ domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤
        (567144 / 1000000 : ℝ) * (1 / ((∏ j, x j) * x 1)) := by
    intro x hx
    have hDp : (0 : ℝ) < (∏ j, x j) * x 1 := by
      have hp : ∀ j, (0 : ℝ) < x j := fun j => (hlopos j).trans_le (hx.2 j).1
      exact mul_pos (prod_pos fun j _ => hp j) (hp 1)
    have hc := Wu04Buchstab.buchstab_le_567144 hω (harg2 x hx)
    have hcoe : (567144 / 1000000 : ℝ) * (1 / ((∏ j, x j) * x 1)) =
        (567144 / 1000000 : ℝ) / ((∏ j, x j) * x 1) := by field_simp
    rw [hcoe]
    exact div_le_div_of_nonneg_right hc hDp.le
  have hRint : IntegrableOn (fun x : Fin 3 → ℝ =>
      (567144 / 1000000 : ℝ) * (1 / ((∏ j, x j) * x 1)))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume :=
    hgI.const_mul _
  have hmono := setIntegral_mono_on hfI hRint
    (Wu04I1.domain_isCompact _ _).isClosed.measurableSet hpt
  have hmul : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      (567144 / 1000000 : ℝ) * (1 / ((∏ j, x j) * x 1))) =
      (567144 / 1000000 : ℝ) * (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        1 / ((∏ j, x j) * x 1)) :=
    MeasureTheory.integral_const_mul _ _
  have hM := recip_integral_le
  have hcoarse : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) ≤
      (567144 / 1000000 : ℝ) *
        ((28115168055807306195501361370824709393345950877 : ℝ) /
          1698121333462368779596680399144727984510051240000) := by
    rw [hmul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hM (by norm_num))
  exact LeanLab.P2M.Decomp587k_r0j10.solution hω hz hφ (le_trans hφtop (by norm_num))

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30, numerical maximisation of the Buchstab
integral, middle window phi between 21 / 10 and 11 / 5. Class HARD. -/
theorem window_mid {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (21 / 10 : ℝ) ≤ φ) (hφtop : φ ≤ (11 / 5 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤ ((9342453 / 1000000000) : ℝ) := by
  have hlopos : ∀ j, (0 : ℝ) < (r0j10_lo j : ℝ) := fun j => by
    fin_cases j <;> norm_num [r0j10_lo]
  have harg2 : ∀ x ∈ domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      (2 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
    intro x hx
    have hx1 : (0 : ℝ) < x 1 := (hlopos 1).trans_le (hx.2 1).1
    refine Task562.argument_ge_of_box (k := (1 : Fin 3)) (a := (2 : ℝ)) (P := (21 / 10 : ℝ))
      (lo := fun j => (r0j10_lo j : ℝ)) (hi := fun j => (r0j10_hi j : ℝ))
      (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hx1 hφ ?_
    norm_num [r0j10_hi, Fin.sum_univ_three]
  have hT1 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      (if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      (3469 / 1000000 : ℝ) := by
    have h := window_step_bound hφ (A := (3 : ℝ)) (by norm_num) (Q := (3469 / 1000000 : ℚ))
        (t := ![329 / 1000, 3847 / 11600, 4847 / 14500, 19541 / 58000, 9847 / 29000, 19847 / 58000, 10 / 29])
        (z := ![205 / 464, 1243 / 2900, 4819 / 11600, 2333 / 5800, 4513 / 11600, 109 / 290])
        (by norm_num) (by norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by norm_num [Fin.sum_univ_six])
    simpa using h
  have hT2 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      (if (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      (5314 / 1000000 : ℝ) := by
    have h := window_step_bound hφ (A := (61 / 20 : ℝ)) (by norm_num) (Q := (5314 / 1000000 : ℚ))
        (t := ![1629 / 5000, 57241 / 174000, 72241 / 217500, 97241 / 290000, 147241 / 435000, 297241 / 870000, 10 / 29])
        (z := ![1526659 / 3480000, 1838659 / 4350000, 2358659 / 5800000, 3398659 / 8700000, 6518659 / 17400000, 52 / 145])
        (by norm_num) (by norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by norm_num [Fin.sum_univ_six])
    simpa using h
  have hT3 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      (if (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      (7549 / 1000000 : ℝ) := by
    have h := window_step_bound hφ (A := (31 / 10 : ℝ)) (by norm_num) (Q := (7549 / 1000000 : ℚ))
        (t := ![1613 / 5000, 56777 / 174000, 71777 / 217500, 96777 / 290000, 146777 / 435000, 296777 / 870000, 10 / 29])
        (z := ![252791 / 580000, 302291 / 725000, 1154373 / 2900000, 549791 / 1450000, 1044791 / 2900000, 10 / 29])
        (by norm_num) (by norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by intro i; fin_cases i <;> norm_num)
        (by norm_num [Fin.sum_univ_six])
    simpa using h
  have hT1' : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
        (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ (3469 / 1000000 : ℝ) := hT1
  have hT2' : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
        (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ (5314 / 1000000 : ℝ) := hT2
  have hT3' : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
        (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ (7549 / 1000000 : ℝ) := hT3
  have hgI : IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := recip_integrable
  have hm1 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hm2 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hm3 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hf1I : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
      (fun x => 1 / ((∏ j, x j) * x 1)))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := hgI.indicator hm1
  have hf2I : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
      (fun x => 1 / ((∏ j, x j) * x 1)))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := hgI.indicator hm2
  have hf3I : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
      (fun x => 1 / ((∏ j, x j) * x 1)))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := hgI.indicator hm3
  have hfI : IntegrableOn (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1))
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume :=
    kernel_integrable_above_one hω _ _ φ hlopos (fun x hx => le_trans (by norm_num) (harg2 x hx))
  set P1 : (Fin 3 → ℝ) → ℝ := fun x => (563 / 1000 : ℝ) * (1 / ((∏ j, x j) * x 1)) with hP1
  set P2 : (Fin 3 → ℝ) → ℝ := fun x => (1 / 1000 : ℝ) *
    ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP2
  set P3 : (Fin 3 → ℝ) → ℝ := fun x => (4 / 10000 : ℝ) *
    ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP3
  set P4 : (Fin 3 → ℝ) → ℝ := fun x => (2744 / 1000000 : ℝ) *
    ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
      (fun y => 1 / ((∏ j, y j) * y 1)) x) with hP4
  have hP1I : IntegrableOn P1 (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
    rw [hP1]; exact hgI.const_mul _
  have hP2I : IntegrableOn P2 (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
    rw [hP2]; exact hf1I.const_mul _
  have hP3I : IntegrableOn P3 (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
    rw [hP3]; exact hf2I.const_mul _
  have hP4I : IntegrableOn P4 (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume := by
    rw [hP4]; exact hf3I.const_mul _
  have hpt : ∀ x ∈ domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1) ≤ P1 x + P2 x + P3 x + P4 x := by
    intro x hx
    have hDp : (0 : ℝ) < (∏ j, x j) * x 1 := by
      have hp : ∀ j, (0 : ℝ) < x j := fun j => (hlopos j).trans_le (hx.2 j).1
      exact mul_pos (prod_pos fun j _ => hp j) (hp 1)
    have hc := omega_chain hω (harg2 x hx)
    have e1 : (if (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ) then (1 : ℝ) else 0) /
          ((∏ j, x j) * x 1) =
        {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x := by
      by_cases h : (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)
      · rw [Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)} from h),
          if_pos h]
      · rw [Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)} from h),
          if_neg h, zero_div]
    have e2 : (if (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ) then (1 : ℝ) else 0) /
          ((∏ j, x j) * x 1) =
        {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x := by
      by_cases h : (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)
      · rw [Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)} from h),
          if_pos h]
      · rw [Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)} from h),
          if_neg h, zero_div]
    have e3 : (if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then (1 : ℝ) else 0) /
          ((∏ j, x j) * x 1) =
        {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x := by
      by_cases h : (φ - ∑ j, x j) / x 1 < (3 : ℝ)
      · rw [Set.indicator_of_mem (show x ∈ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)} from h),
          if_pos h]
      · rw [Set.indicator_of_notMem (show x ∉ {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)} from h),
          if_neg h, zero_div]
    calc ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)
        ≤ ((563 / 1000 : ℝ) + (564 / 1000 - 563 / 1000) *
              (if (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ) then 1 else 0)
            + (5644 / 10000 - 564 / 1000) *
              (if (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ) then 1 else 0)
            + (567144 / 1000000 - 5644 / 10000) *
              (if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then 1 else 0)) /
            ((∏ j, x j) * x 1) := div_le_div_of_nonneg_right hc hDp.le
      _ = (563 / 1000 : ℝ) * (1 / ((∏ j, x j) * x 1))
            + (1 / 1000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ) then (1 : ℝ) else 0) /
              ((∏ j, x j) * x 1))
            + (4 / 10000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ) then (1 : ℝ) else 0) /
              ((∏ j, x j) * x 1))
            + (2744 / 1000000 : ℝ) * ((if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then (1 : ℝ) else 0) /
              ((∏ j, x j) * x 1)) := by
          field_simp
          ring
      _ = P1 x + P2 x + P3 x + P4 x := by
          rw [hP1, hP2, hP3, hP4, e1, e2, e3]
  have hRint : IntegrableOn (fun x : Fin 3 → ℝ => P1 x + P2 x + P3 x + P4 x)
      (domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ))) volume :=
    ((hP1I.add hP2I).add hP3I).add hP4I
  have hmono := setIntegral_mono_on hfI hRint
    (Wu04I1.domain_isCompact _ _).isClosed.measurableSet hpt
  have hP1v : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P1 x) =
      (563 / 1000 : ℝ) * (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        1 / ((∏ j, x j) * x 1)) := by
    rw [hP1]
    exact MeasureTheory.integral_const_mul _ _
  have hP2v : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P2 x) =
      (1 / 1000 : ℝ) * (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP2]
    exact MeasureTheory.integral_const_mul _ _
  have hP3v : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P3 x) =
      (4 / 10000 : ℝ) * (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP3]
    exact MeasureTheory.integral_const_mul _ _
  have hP4v : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P4 x) =
      (2744 / 1000000 : ℝ) * (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP4]
    exact MeasureTheory.integral_const_mul _ _
  have h12 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        P1 x + P2 x) = (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P1 x)
        + (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P2 x) :=
    MeasureTheory.integral_add hP1I hP2I
  have h123 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        P1 x + P2 x + P3 x) =
      (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P1 x + P2 x)
        + (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P3 x) :=
    MeasureTheory.integral_add (hP1I.add hP2I) hP3I
  have h1234 : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        P1 x + P2 x + P3 x + P4 x) =
      (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P1 x + P2 x + P3 x)
        + (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)), P4 x) :=
    MeasureTheory.integral_add ((hP1I.add hP2I).add hP3I) hP4I
  have hM : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      1 / ((∏ j, x j) * x 1)) ≤
      ((28115168055807306195501361370824709393345950877 : ℝ) /
        1698121333462368779596680399144727984510051240000) := recip_integral_le
  have hfin : (563 / 1000 : ℝ) * (((28115168055807306195501361370824709393345950877 : ℝ) /
        1698121333462368779596680399144727984510051240000))
      + (1 / 1000 : ℝ) * (7549 / 1000000 : ℝ) + (4 / 10000 : ℝ) * (5314 / 1000000 : ℝ)
      + (2744 / 1000000 : ℝ) * (3469 / 1000000 : ℝ) ≤ ((9342453 / 1000000000) : ℝ) := by
    norm_num
  have key : (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
        ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) ≤
      (563 / 1000 : ℝ) * (((28115168055807306195501361370824709393345950877 : ℝ) /
        1698121333462368779596680399144727984510051240000))
      + (1 / 1000 : ℝ) * (7549 / 1000000 : ℝ) + (4 / 10000 : ℝ) * (5314 / 1000000 : ℝ)
      + (2744 / 1000000 : ℝ) * (3469 / 1000000 : ℝ) := by
    have e1 := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 563 / 1000)
    have e2 := mul_le_mul_of_nonneg_left hT3' (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have e3 := mul_le_mul_of_nonneg_left hT2' (by norm_num : (0 : ℝ) ≤ 4 / 10000)
    have e4 := mul_le_mul_of_nonneg_left hT1' (by norm_num : (0 : ℝ) ≤ 2744 / 1000000)
    rw [h1234, h123, h12, hP1v, hP2v, hP3v, hP4v] at hmono
    linarith [hmono, e1, e2, e3, e4]
  calc buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ
      = (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
          ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) := rfl
    _ ≤ _ := key
    _ ≤ _ := hfin

/-- A corner bound puts the kernel argument above `A` on the whole box.
Wu 2004 page 26, derived corner arithmetic. -/
theorem argument_ge {d : ℕ} (k : Fin d) {lo hi : Fin d → ℚ} {φ P A : ℝ}
    (hA : 0 ≤ A) (hlo : ∀ j, 0 < lo j) (hφ : P ≤ φ)
    (hcorner : A * (hi k : ℝ) + ∑ j, (hi j : ℝ) ≤ P)
    {x : Fin d → ℝ} (hx : x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ))) :
    A ≤ (φ - ∑ j, x j) / x k := by
  have hxk : (0 : ℝ) < x k := by
    have h : (0 : ℝ) < (lo k : ℝ) := by exact_mod_cast hlo k
    exact h.trans_le (hx.2 k).1
  exact Task562.argument_ge_of_box (k := k) (a := A) (P := P)
    (lo := fun j => (lo j : ℝ)) (hi := fun j => (hi j : ℝ))
    hA ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hxk hφ hcorner

/-- The reciprocal certificate with an arbitrary cap `C` valid from `A ≥ 1` on.
Wu 2004 pages 9 and 26, derived uniform polynomial reduction. -/
theorem cell_integral_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {n : ℕ}
    (N : ℕ) (lo hi : Fin (n + 2) → ℚ) {φ A C : ℝ} (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hcap : ∀ u : ℝ, A ≤ u → ω u ≤ C)
    (hlo : ∀ j, 0 < lo j) (hle : ∀ j, lo j ≤ hi j)
    (harg : ∀ x ∈ domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)),
      A ≤ (φ - ∑ j, x j) / x ⟨n, by omega⟩) :
    buchstabIntegral ω n (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) φ ≤
      C * ∫ x in domain (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)),
        cellPoly N ⟨n, by omega⟩ lo hi x := by
  have hl (j : Fin (n + 2)) : (0 : ℝ) < lo j := by exact_mod_cast hlo j
  have hf := kernel_integrable_above_one hω (fun j => (lo j : ℝ)) (fun j => (hi j : ℝ)) φ hl
    (fun x hx => hA.trans (harg x hx))
  have hm := setIntegral_mono_on hf
    ((cellPoly_integrable N ⟨n, by omega⟩ lo hi).const_mul C)
    (Wu04I1.domain_isCompact _ _).measurableSet (fun x hx => by
      have hp (j : Fin (n + 2)) : 0 < x j := (hl j).trans_le (hx.2 j).1
      have hd : 0 < (∏ j, x j) * x ⟨n, by omega⟩ := mul_pos (prod_pos fun j _ => hp j) (hp _)
      have hw := div_le_div_of_nonneg_right (hcap _ (harg x hx)) hd.le
      calc
        _ ≤ C / ((∏ j, x j) * x ⟨n, by omega⟩) := hw
        _ = C * (1 / ((∏ j, x j) * x ⟨n, by omega⟩)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (reciprocal_le_cellPoly N _ lo hi hlo hle hx) hC)
  simpa only [buchstabIntegral, MeasureTheory.integral_const_mul] using hm

/-- The window phi at least 11 / 5, CONDITIONAL ON the LEAF `omega_cap`.
Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30. -/
theorem window_high {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ} (hφ : (11 / 5 : ℝ) ≤ φ) :
    buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤ ((9342453 / 1000000000) : ℝ) := by
  have h := cell_integral_cap hω (n := 1) 4 r0j10_lo r0j10_hi (A := (61 / 20 : ℝ)) (C := (564 / 1000 : ℝ))
    (by norm_num) (by norm_num) (fun u hu => omega_cap hω hu)
    (by intro j; fin_cases j <;> norm_num [r0j10_lo])
    (by intro j; fin_cases j <;> norm_num [r0j10_lo, r0j10_hi])
    (fun x hx => argument_ge (d := 3) (1 : Fin 3) (lo := r0j10_lo) (hi := r0j10_hi)
      (A := (61 / 20 : ℝ)) (P := (11 / 5 : ℝ)) (by norm_num)
      (by intro j; fin_cases j <;> norm_num [r0j10_lo]) hφ
      (by norm_num [r0j10_hi, Fin.sum_univ_three]) hx)
  change buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤
    (564 / 1000 : ℝ) * (∫ x in domain (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)),
      cellPoly 4 (1 : Fin 3) r0j10_lo r0j10_hi x) at h
  rw [r0j10_integral] at h
  exact h.trans (by norm_num)

/-- Exactly the parent statement `r0j10_short`, PROVED from the LEAFs
`omega_cap`, `window_low` and `window_mid`. CONDITIONAL ON those LEAFs.
Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 1 page 30. -/
theorem r0j10_short_of_leaves {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (7 / 2 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r0j10_lo j : ℝ)) (fun j => (r0j10_hi j : ℝ)) φ ≤ ((9342453 / 1000000000) : ℝ) := by
  rcases le_total φ (21 / 10 : ℝ) with h1 | h1
  · exact window_low hω hz hφ h1
  rcases le_total φ (11 / 5 : ℝ) with h2 | h2
  · exact window_mid hω hz h1 h2
  · exact window_high hω h2

end LeanLab.ChenDoubleSieve.Task587.SplitR0J10
