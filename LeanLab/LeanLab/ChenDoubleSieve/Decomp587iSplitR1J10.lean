import LeanLab.ChenDoubleSieve.Decomp587i
import LeanLab.ChenDoubleSieve.Task587CapChain1122

/-!
Split of `r1j10_short` from `LeanLab.ChenDoubleSieve.Decomp587i`.
Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 2 page 30. Source: https://arxiv.org/abs/0705.1652.
The window two to seven halves for phi is cut at 419 / 200 and 219 / 100.
Above 219 / 100 the kernel argument is at least 61 / 20 on the whole box, so a uniform cap
564 / 1000 on Buchstab's function and the exact reciprocal polynomial moment close it;
that glue is proved here. The cap and the two low windows are the LEAFs.
AI wrote the Lean code. Binary Goldbach is open.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
open Real Set Finset MeasureTheory
namespace LeanLab.ChenDoubleSieve.Task587.SplitR1J10
open Wu04Functional

/-- Buchstab function cap, Wu 2004 Lemma 2.10 page 9 with the numerical values of
omega used for Lemma 5.2 page 26, D2,10, Table 1 row 2 page 30. For u at least 61 / 20 one has omega u at most
564 / 1000; numerically the last crossing of this level is below 61 / 20 and omega tends to
exp of minus gamma, about 0.5615. PROVED in Task587CapChain1122. -/
theorem omega_cap {ω : ℝ → ℝ} (hω : IsBuchstab ω) {u : ℝ} (hu : (61 / 20 : ℝ) ≤ u) :
    ω u ≤ (564 / 1000 : ℝ) :=
  CapChain.cap_564 hω hu

/-- The reciprocal kernel is integrable on the cell domain. -/
private theorem recip_integrable :
    IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume := by
  have hpos : ∀ x ∈ domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
      ∀ j, 0 < x j := by
    intro x hx j
    have h : (0 : ℝ) < (r1j10_lo j : ℝ) := by fin_cases j <;> norm_num [r1j10_lo]
    exact h.trans_le (hx.2 j).1
  apply ContinuousOn.integrableOn_compact (Wu04I1.domain_isCompact _ _)
  exact ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx =>
    (mul_pos (prod_pos fun j _ => hpos x hx j) (hpos x hx 1)).ne')

/-- The reciprocal kernel integral is at most the exact polynomial moment.
Wu 2004 page 26, derived polynomial quadrature. -/
private theorem recip_integral_le :
    (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        1 / ((∏ j, x j) * x 1)) ≤
      ((15447704285083063763653746492263661320799 : ℝ) /
        1044263836943294616159848850448182477440000) := by
  have h := setIntegral_mono_on recip_integrable (cellPoly_integrable 4 (1 : Fin 3) r1j10_lo r1j10_hi)
    (Wu04I1.domain_isCompact _ _).isClosed.measurableSet
    (fun x hx => by
      simpa using reciprocal_le_cellPoly 4 (1 : Fin 3) r1j10_lo r1j10_hi
        (fun j => by fin_cases j <;> norm_num [r1j10_lo])
        (fun j => by fin_cases j <;> norm_num [r1j10_lo, r1j10_hi]) hx)
  rw [r1j10_integral] at h
  exact h

/-- The cell domain has finite volume. -/
private theorem domain_ne_top :
    volume (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) ≠ ⊤ := by
  have hle : volume (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) ≤
      volume (Set.Icc (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) :=
    measure_mono (fun x hx => ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩)
  refine ne_top_of_le_ne_top ?_ hle
  rw [volume_Icc_pi]
  exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)

/-- A box indicator integrates over the cell to at most the box volume. -/
private theorem box_integral_le {blo bhi : Fin 3 → ℝ} (hle : blo ≤ bhi) :
    (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        (Set.Icc blo bhi).indicator (fun _ => (1 : ℝ)) x) ≤ ∏ j, (bhi j - blo j) := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc, MeasureTheory.setIntegral_const]
  simp only [smul_eq_mul, mul_one]
  have hb : volume (Set.Icc blo bhi) ≠ ⊤ := by
    rw [volume_Icc_pi]
    exact ENNReal.prod_ne_top (fun i _ => ENNReal.ofReal_ne_top)
  exact (ENNReal.toReal_mono hb (measure_mono (Set.inter_subset_right))).trans_eq
    (volume_Icc_pi_toReal hle)

/-- The cut corner lies below the third coordinate inside the low region.
Wu 2004 page 26, derived corner bookkeeping. -/
private theorem cell_z_le {φ A : ℝ} (hφ : (419 / 200 : ℝ) ≤ φ) (hA : (-1 : ℝ) < A)
    {t' u' zz : ℚ}
    (hz : (zz : ℝ) ≤ max (25 / 72) (419 / 200 - (u' : ℝ) - (1 + A) * (t' : ℝ)))
    {x : Fin 3 → ℝ}
    (hx : x ∈ domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)))
    (hlt : (φ - ∑ j, x j) / x 1 < A)
    (h0 : x 0 ≤ (u' : ℝ)) (h1 : x 1 ≤ (t' : ℝ)) :
    (zz : ℝ) ≤ x 2 := by
  have hx1p : (0 : ℝ) < x 1 := by
    have h : (0 : ℝ) < (r1j10_lo 1 : ℝ) := by norm_num [r1j10_lo]
    exact h.trans_le (hx.2 1).1
  have hx2lo : (25 / 72 : ℝ) ≤ x 2 := by
    have h : (r1j10_lo 2 : ℝ) = 25 / 72 := by norm_num [r1j10_lo]
    rw [← h]; exact (hx.2 2).1
  have hsum : ∑ j, x j = x 0 + x 1 + x 2 := Fin.sum_univ_three x
  have hkey : φ - x 0 - x 1 - x 2 < A * x 1 := by
    have h := hlt
    rw [div_lt_iff₀ hx1p] at h
    linarith [h, hsum]
  rcases lt_or_ge (zz : ℝ) (25 / 72) with hz1 | hz1
  · linarith
  · rcases lt_or_ge (25 / 72 : ℝ) (419 / 200 - (u' : ℝ) - (1 + A) * (t' : ℝ)) with hc | hc
    · -- the raw cut is above 25/72, so the maximum is the raw cut
      have hm : max (25 / 72 : ℝ) (419 / 200 - (u' : ℝ) - (1 + A) * (t' : ℝ)) =
          419 / 200 - (u' : ℝ) - (1 + A) * (t' : ℝ) := max_eq_right hc.le
      rw [hm] at hz
      have h1A : (0 : ℝ) ≤ 1 + A := by linarith
      have e1 : (1 + A) * x 1 ≤ (1 + A) * (t' : ℝ) := mul_le_mul_of_nonneg_left h1 h1A
      have hraw : 419 / 200 - (u' : ℝ) - (1 + A) * (t' : ℝ) ≤ φ - x 0 - (1 + A) * x 1 := by
        linarith [hφ, h0, e1]
      have hfin : φ - x 0 - (1 + A) * x 1 < x 2 := by linarith [hkey, hsum]
      linarith [hz, hraw, hfin]
    · -- the raw cut is below 25/72, so the maximum is 25/72
      have hm : max (25 / 72 : ℝ) (419 / 200 - (u' : ℝ) - (1 + A) * (t' : ℝ)) = 25 / 72 :=
        max_eq_left hc
      rw [hm] at hz
      linarith [hz, hz1, hx2lo]

/-- The reciprocal kernel at a point of the low region is at most the cell corner value.
Wu 2004 page 26, derived corner bookkeeping. -/
private theorem cell_recip_le {t u zz t' u' : ℚ} (ht : 0 < t) (hu : 0 < u) (hz0 : 0 < zz)
    {x : Fin 3 → ℝ}
    (hx : x ∈ domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)))
    (h0 : (u : ℝ) ≤ x 0) (h1 : (t : ℝ) ≤ x 1) (hzx : (zz : ℝ) ≤ x 2) :
    1 / ((∏ j, x j) * x 1) ≤ (1 / ((u : ℚ) * (t : ℚ) ^ 2 * (zz : ℚ)) : ℚ) := by
  have hx1p : (0 : ℝ) < x 1 := by
    have h : (0 : ℝ) < (r1j10_lo 1 : ℝ) := by norm_num [r1j10_lo]
    exact h.trans_le (hx.2 1).1
  have hxp : ∀ j, (0 : ℝ) < x j := by
    intro j
    have h : (0 : ℝ) < (r1j10_lo j : ℝ) := by fin_cases j <;> norm_num [r1j10_lo]
    exact h.trans_le (hx.2 j).1
  have huR : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu
  have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hzR : (0 : ℝ) < (zz : ℝ) := by exact_mod_cast hz0
  have hden : (0 : ℝ) < (u : ℝ) * (t : ℝ) ^ 2 * (zz : ℝ) := by positivity
  have hD : (0 : ℝ) < (∏ j, x j) * x 1 := mul_pos (prod_pos fun j _ => hxp j) hx1p
  have hx0p : (0 : ℝ) < x 0 := hxp 0
  have s1 : (u : ℝ) * (t : ℝ) ≤ x 0 * x 1 := mul_le_mul h0 h1 htR.le hx0p.le
  have s2 : ((u : ℝ) * (t : ℝ)) * (t : ℝ) ≤ (x 0 * x 1) * x 1 :=
    mul_le_mul s1 h1 htR.le (mul_pos hx0p hx1p).le
  have s3 : (((u : ℝ) * (t : ℝ)) * (t : ℝ)) * (zz : ℝ) ≤ ((x 0 * x 1) * x 1) * x 2 :=
    mul_le_mul s2 hzx hzR.le (mul_pos (mul_pos hx0p hx1p) hx1p).le
  have hprod : (u : ℝ) * (t : ℝ) ^ 2 * (zz : ℝ) ≤ (∏ j, x j) * x 1 := by
    rw [Fin.prod_univ_three]
    nlinarith [s3]
  have hcast : ((1 / ((u : ℚ) * (t : ℚ) ^ 2 * (zz : ℚ)) : ℚ) : ℝ) =
      1 / ((u : ℝ) * (t : ℝ) ^ 2 * (zz : ℝ)) := by push_cast; ring
  rw [hcast, div_le_div_iff₀ hD hden]
  simpa using hprod


/-- Corner quadrature: the low region mass is at most the corner sum over the box grid.
Wu 2004 page 26, derived corner bookkeeping. -/
private theorem grid_bound {φ A : ℝ} (hφ : (419 / 200 : ℝ) ≤ φ) (hA : (-1 : ℝ) < A)
    (t : Fin 7 → ℚ) (u : Fin 6 → Fin 5 → ℚ) (z : Fin 6 → Fin 4 → ℚ)
    (ht0 : (t 0 : ℝ) ≤ (419 / 200 - 10 / 23) / (2 + A))
    (ht6 : (t 6 : ℝ) = 25 / 72)
    (htpos : ∀ i : Fin 6, (0 : ℚ) < t i.castSucc)
    (htmono : ∀ i : Fin 6, t i.castSucc ≤ t i.succ)
    (hu0 : ∀ i : Fin 6, u i 0 = 50 / 177)
    (hupos : ∀ (i : Fin 6) (j : Fin 5), (0 : ℚ) < u i j)
    (humono : ∀ (i : Fin 6) (j : Fin 4), u i j.castSucc ≤ u i j.succ)
    (hut : ∀ i : Fin 6, u i (Fin.last 4) = t i.succ)
    (hzpos : ∀ (i : Fin 6) (j : Fin 4), (0 : ℚ) < z i j)
    (hzb : ∀ (i : Fin 6) (j : Fin 4), z i j ≤ 10 / 23)
    (hz : ∀ (i : Fin 6) (j : Fin 4),
      (z i j : ℝ) ≤ max (25 / 72) (419 / 200 - (u i j.succ : ℝ) - (1 + A) * (t i.succ : ℝ)))
    {Q : ℚ}
    (hQ : (∑ p : Fin 6 × Fin 4,
        (1 / ((u p.1 p.2.castSucc : ℚ) * (t p.1.castSucc : ℚ) ^ 2 * (z p.1 p.2 : ℚ)) : ℚ) *
          ((u p.1 p.2.succ - u p.1 p.2.castSucc) * (t p.1.succ - t p.1.castSucc) *
            (10 / 23 - z p.1 p.2)) : ℚ) ≤ Q) :
    (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        (if (φ - ∑ j, x j) / x 1 < A then 1 / ((∏ j, x j) * x 1) else 0)) ≤ (Q : ℝ) := by
  classical
  have h2A : (0 : ℝ) < 2 + A := by linarith
  set cf : Fin 6 × Fin 4 → ℝ := fun p =>
    ((1 / ((u p.1 p.2.castSucc : ℚ) * (t p.1.castSucc : ℚ) ^ 2 * (z p.1 p.2 : ℚ)) : ℚ) : ℝ) with hcf
  set S : (Fin 3 → ℝ) → ℝ := fun x => ∑ p : Fin 6 × Fin 4, cf p *
    (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
      (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
      (fun _ => (1 : ℝ)) x with hS
  have hboxle : ∀ p : Fin 6 × Fin 4,
      (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ)) ≤
      (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
    intro p k
    have h1 : (u p.1 p.2.castSucc : ℝ) ≤ (u p.1 p.2.succ : ℝ) := by exact_mod_cast humono p.1 p.2
    have h2 : (t p.1.castSucc : ℝ) ≤ (t p.1.succ : ℝ) := by exact_mod_cast htmono p.1
    fin_cases k
    · simpa using h1
    · simpa using h2
    · show (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ)) 2 ≤
        (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) 2
      simpa using (show (z p.1 p.2 : ℝ) ≤ ((10 / 23 : ℚ) : ℝ) from by exact_mod_cast hzb p.1 p.2)
  have hcfpos : ∀ p : Fin 6 × Fin 4, 0 < cf p := by
    intro p
    have h1 : (0 : ℚ) < u p.1 p.2.castSucc := hupos _ _
    have h2 : (0 : ℚ) < t p.1.castSucc := htpos _
    have h3 : (0 : ℚ) < z p.1 p.2 := hzpos _ _
    have hd : (0 : ℚ) < (u p.1 p.2.castSucc : ℚ) * (t p.1.castSucc : ℚ) ^ 2 * (z p.1 p.2 : ℚ) := by
      positivity
    have h : (0 : ℚ) < (1 / ((u p.1 p.2.castSucc : ℚ) * (t p.1.castSucc : ℚ) ^ 2 * (z p.1 p.2 : ℚ)) : ℚ) :=
      one_div_pos.mpr hd
    show (0 : ℝ) < ((1 / ((u p.1 p.2.castSucc : ℚ) * (t p.1.castSucc : ℚ) ^ 2 * (z p.1 p.2 : ℚ)) : ℚ) : ℝ)
    exact_mod_cast h
  have hpt : ∀ x ∈ domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
      (if (φ - ∑ j, x j) / x 1 < A then 1 / ((∏ j, x j) * x 1) else 0) ≤ S x := by
    intro x hx
    by_cases hlt : (φ - ∑ j, x j) / x 1 < A
    · rw [if_pos hlt]
      simp only [hS]
      have hx1p : (0 : ℝ) < x 1 := by
        have h : (0 : ℝ) < (r1j10_lo 1 : ℝ) := by norm_num [r1j10_lo]
        exact h.trans_le (hx.2 1).1
      have hx2hi : x 2 ≤ (10 / 23 : ℝ) := by
        have h : (r1j10_hi 2 : ℝ) = 10 / 23 := by norm_num [r1j10_hi]
        rw [← h]; exact (hx.2 2).2
      have hx1hi : x 1 ≤ (25 / 72 : ℝ) := by
        have h : (r1j10_hi 1 : ℝ) = 25 / 72 := by norm_num [r1j10_hi]
        rw [← h]; exact (hx.2 1).2
      have hx01 : x 0 ≤ x 1 := hx.1 (show (0 : Fin 3) ≤ 1 by decide)
      have hsum : ∑ j, x j = x 0 + x 1 + x 2 := Fin.sum_univ_three x
      have hkey : φ - x 0 - x 1 - x 2 < A * x 1 := by
        have h := hlt
        rw [div_lt_iff₀ hx1p] at h
        linarith [h, hsum]
      have hx1low : ((t 0 : ℚ) : ℝ) ≤ x 1 := by
        have h6 := ht0
        rw [le_div_iff₀ h2A] at h6
        nlinarith [h6, hkey, hx01, hx2hi, hφ]
      rcases le_total (x 1) ((t 1 : ℚ) : ℝ) with h1 | h1
      · have h1a : ((t 0 : ℚ) : ℝ) ≤ x 1 := hx1low
        have h1b : x 1 ≤ ((t 1 : ℚ) : ℝ) := h1
        rcases le_total (x 0) ((u 0 1 : ℚ) : ℝ) with k1 | k1
        · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
              (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((0 : Fin 6), (0 : Fin 4))))
          ·
            have h0a : ((u 0 0 : ℚ) : ℝ) ≤ x 0 := by
              have hu : ((u 0 0 : ℚ)) = (r1j10_lo 0 : ℚ) := by rw [hu0 0]; norm_num [r1j10_lo]
              rw [hu]; exact (hx.2 0).1
            have h0b : x 0 ≤ ((u 0 1 : ℚ) : ℝ) := k1
            have hzx : (z 0 0 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 0 0) hx hlt h0b h1b
            have hmem : x ∈ Set.Icc (fun k => (((![u 0 0, t 0, z 0 0] : Fin 3 → ℚ) k) : ℝ))
                (fun k => (((![u 0 1, t 1, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
              refine ⟨fun k => ?_, fun k => ?_⟩
              · fin_cases k
                · simpa using h0a
                · simpa using h1a
                · simpa using hzx
              · fin_cases k
                · simpa using h0b
                · simpa using h1b
                · simpa using hx2hi
            show 1 / ((∏ j, x j) * x 1) ≤ cf ((0 : Fin 6), (0 : Fin 4)) *
              (Set.Icc (fun k => (((![u 0 0, t 0, z 0 0] : Fin 3 → ℚ) k) : ℝ))
                (fun k => (((![u 0 1, t 1, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                (fun _ => (1 : ℝ)) x
            rw [Set.indicator_of_mem hmem, mul_one]
            exact cell_recip_le (t := t 0) (u := u 0 0) (zz := z 0 0) (t' := t 1) (u' := u 0 1)
              (htpos 0) (hupos 0 _) (hzpos 0 0) hx h0a h1a hzx
          · refine mul_nonneg (hcfpos p).le ?_
            rw [Set.indicator]
            split_ifs <;> norm_num
        · have k1 : ((u 0 1 : ℚ) : ℝ) ≤ x 0 := k1
          rcases le_total (x 0) ((u 0 2 : ℚ) : ℝ) with k2 | k2
          · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                  (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                  (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((0 : Fin 6), (1 : Fin 4))))
            ·
              have h0a : ((u 0 1 : ℚ) : ℝ) ≤ x 0 := k1
              have h0b : x 0 ≤ ((u 0 2 : ℚ) : ℝ) := k2
              have hzx : (z 0 1 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 0 1) hx hlt h0b h1b
              have hmem : x ∈ Set.Icc (fun k => (((![u 0 1, t 0, z 0 1] : Fin 3 → ℚ) k) : ℝ))
                  (fun k => (((![u 0 2, t 1, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                refine ⟨fun k => ?_, fun k => ?_⟩
                · fin_cases k
                  · simpa using h0a
                  · simpa using h1a
                  · simpa using hzx
                · fin_cases k
                  · simpa using h0b
                  · simpa using h1b
                  · simpa using hx2hi
              show 1 / ((∏ j, x j) * x 1) ≤ cf ((0 : Fin 6), (1 : Fin 4)) *
                (Set.Icc (fun k => (((![u 0 1, t 0, z 0 1] : Fin 3 → ℚ) k) : ℝ))
                  (fun k => (((![u 0 2, t 1, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                  (fun _ => (1 : ℝ)) x
              rw [Set.indicator_of_mem hmem, mul_one]
              exact cell_recip_le (t := t 0) (u := u 0 1) (zz := z 0 1) (t' := t 1) (u' := u 0 2)
                (htpos 0) (hupos 0 _) (hzpos 0 1) hx h0a h1a hzx
            · refine mul_nonneg (hcfpos p).le ?_
              rw [Set.indicator]
              split_ifs <;> norm_num
          · have k2 : ((u 0 2 : ℚ) : ℝ) ≤ x 0 := k2
            rcases le_total (x 0) ((u 0 3 : ℚ) : ℝ) with k3 | k3
            · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                  (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                    (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((0 : Fin 6), (2 : Fin 4))))
              ·
                have h0a : ((u 0 2 : ℚ) : ℝ) ≤ x 0 := k2
                have h0b : x 0 ≤ ((u 0 3 : ℚ) : ℝ) := k3
                have hzx : (z 0 2 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 0 2) hx hlt h0b h1b
                have hmem : x ∈ Set.Icc (fun k => (((![u 0 2, t 0, z 0 2] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u 0 3, t 1, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                  refine ⟨fun k => ?_, fun k => ?_⟩
                  · fin_cases k
                    · simpa using h0a
                    · simpa using h1a
                    · simpa using hzx
                  · fin_cases k
                    · simpa using h0b
                    · simpa using h1b
                    · simpa using hx2hi
                show 1 / ((∏ j, x j) * x 1) ≤ cf ((0 : Fin 6), (2 : Fin 4)) *
                  (Set.Icc (fun k => (((![u 0 2, t 0, z 0 2] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u 0 3, t 1, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                    (fun _ => (1 : ℝ)) x
                rw [Set.indicator_of_mem hmem, mul_one]
                exact cell_recip_le (t := t 0) (u := u 0 2) (zz := z 0 2) (t' := t 1) (u' := u 0 3)
                  (htpos 0) (hupos 0 _) (hzpos 0 2) hx h0a h1a hzx
              · refine mul_nonneg (hcfpos p).le ?_
                rw [Set.indicator]
                split_ifs <;> norm_num
            · have k3 : ((u 0 3 : ℚ) : ℝ) ≤ x 0 := k3
              refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                  (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                    (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((0 : Fin 6), (3 : Fin 4))))
              ·
                have h0a : ((u 0 3 : ℚ) : ℝ) ≤ x 0 := k3
                have h0b : x 0 ≤ ((u 0 4 : ℚ) : ℝ) := by
                  have hh : u 0 4 = t 1 := hut 0
                  rw [hh]; exact hx01.trans h1b
                have hzx : (z 0 3 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 0 3) hx hlt h0b h1b
                have hmem : x ∈ Set.Icc (fun k => (((![u 0 3, t 0, z 0 3] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u 0 4, t 1, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                  refine ⟨fun k => ?_, fun k => ?_⟩
                  · fin_cases k
                    · simpa using h0a
                    · simpa using h1a
                    · simpa using hzx
                  · fin_cases k
                    · simpa using h0b
                    · simpa using h1b
                    · simpa using hx2hi
                show 1 / ((∏ j, x j) * x 1) ≤ cf ((0 : Fin 6), (3 : Fin 4)) *
                  (Set.Icc (fun k => (((![u 0 3, t 0, z 0 3] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u 0 4, t 1, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                    (fun _ => (1 : ℝ)) x
                rw [Set.indicator_of_mem hmem, mul_one]
                exact cell_recip_le (t := t 0) (u := u 0 3) (zz := z 0 3) (t' := t 1) (u' := u 0 4)
                  (htpos 0) (hupos 0 _) (hzpos 0 3) hx h0a h1a hzx
              · refine mul_nonneg (hcfpos p).le ?_
                rw [Set.indicator]
                split_ifs <;> norm_num
      · have h1 : ((t 1 : ℚ) : ℝ) ≤ x 1 := h1
        rcases le_total (x 1) ((t 2 : ℚ) : ℝ) with h2 | h2
        · have h1a : ((t 1 : ℚ) : ℝ) ≤ x 1 := h1
          have h1b : x 1 ≤ ((t 2 : ℚ) : ℝ) := h2
          rcases le_total (x 0) ((u 1 1 : ℚ) : ℝ) with k1 | k1
          · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                  (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                  (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((1 : Fin 6), (0 : Fin 4))))
            ·
              have h0a : ((u 1 0 : ℚ) : ℝ) ≤ x 0 := by
                have hu : ((u 1 0 : ℚ)) = (r1j10_lo 0 : ℚ) := by rw [hu0 1]; norm_num [r1j10_lo]
                rw [hu]; exact (hx.2 0).1
              have h0b : x 0 ≤ ((u 1 1 : ℚ) : ℝ) := k1
              have hzx : (z 1 0 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 1 0) hx hlt h0b h1b
              have hmem : x ∈ Set.Icc (fun k => (((![u 1 0, t 1, z 1 0] : Fin 3 → ℚ) k) : ℝ))
                  (fun k => (((![u 1 1, t 2, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                refine ⟨fun k => ?_, fun k => ?_⟩
                · fin_cases k
                  · simpa using h0a
                  · simpa using h1a
                  · simpa using hzx
                · fin_cases k
                  · simpa using h0b
                  · simpa using h1b
                  · simpa using hx2hi
              show 1 / ((∏ j, x j) * x 1) ≤ cf ((1 : Fin 6), (0 : Fin 4)) *
                (Set.Icc (fun k => (((![u 1 0, t 1, z 1 0] : Fin 3 → ℚ) k) : ℝ))
                  (fun k => (((![u 1 1, t 2, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                  (fun _ => (1 : ℝ)) x
              rw [Set.indicator_of_mem hmem, mul_one]
              exact cell_recip_le (t := t 1) (u := u 1 0) (zz := z 1 0) (t' := t 2) (u' := u 1 1)
                (htpos 1) (hupos 1 _) (hzpos 1 0) hx h0a h1a hzx
            · refine mul_nonneg (hcfpos p).le ?_
              rw [Set.indicator]
              split_ifs <;> norm_num
          · have k1 : ((u 1 1 : ℚ) : ℝ) ≤ x 0 := k1
            rcases le_total (x 0) ((u 1 2 : ℚ) : ℝ) with k2 | k2
            · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                  (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                    (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((1 : Fin 6), (1 : Fin 4))))
              ·
                have h0a : ((u 1 1 : ℚ) : ℝ) ≤ x 0 := k1
                have h0b : x 0 ≤ ((u 1 2 : ℚ) : ℝ) := k2
                have hzx : (z 1 1 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 1 1) hx hlt h0b h1b
                have hmem : x ∈ Set.Icc (fun k => (((![u 1 1, t 1, z 1 1] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u 1 2, t 2, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                  refine ⟨fun k => ?_, fun k => ?_⟩
                  · fin_cases k
                    · simpa using h0a
                    · simpa using h1a
                    · simpa using hzx
                  · fin_cases k
                    · simpa using h0b
                    · simpa using h1b
                    · simpa using hx2hi
                show 1 / ((∏ j, x j) * x 1) ≤ cf ((1 : Fin 6), (1 : Fin 4)) *
                  (Set.Icc (fun k => (((![u 1 1, t 1, z 1 1] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u 1 2, t 2, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                    (fun _ => (1 : ℝ)) x
                rw [Set.indicator_of_mem hmem, mul_one]
                exact cell_recip_le (t := t 1) (u := u 1 1) (zz := z 1 1) (t' := t 2) (u' := u 1 2)
                  (htpos 1) (hupos 1 _) (hzpos 1 1) hx h0a h1a hzx
              · refine mul_nonneg (hcfpos p).le ?_
                rw [Set.indicator]
                split_ifs <;> norm_num
            · have k2 : ((u 1 2 : ℚ) : ℝ) ≤ x 0 := k2
              rcases le_total (x 0) ((u 1 3 : ℚ) : ℝ) with k3 | k3
              · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                    (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                      (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((1 : Fin 6), (2 : Fin 4))))
                ·
                  have h0a : ((u 1 2 : ℚ) : ℝ) ≤ x 0 := k2
                  have h0b : x 0 ≤ ((u 1 3 : ℚ) : ℝ) := k3
                  have hzx : (z 1 2 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 1 2) hx hlt h0b h1b
                  have hmem : x ∈ Set.Icc (fun k => (((![u 1 2, t 1, z 1 2] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u 1 3, t 2, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                    refine ⟨fun k => ?_, fun k => ?_⟩
                    · fin_cases k
                      · simpa using h0a
                      · simpa using h1a
                      · simpa using hzx
                    · fin_cases k
                      · simpa using h0b
                      · simpa using h1b
                      · simpa using hx2hi
                  show 1 / ((∏ j, x j) * x 1) ≤ cf ((1 : Fin 6), (2 : Fin 4)) *
                    (Set.Icc (fun k => (((![u 1 2, t 1, z 1 2] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u 1 3, t 2, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                      (fun _ => (1 : ℝ)) x
                  rw [Set.indicator_of_mem hmem, mul_one]
                  exact cell_recip_le (t := t 1) (u := u 1 2) (zz := z 1 2) (t' := t 2) (u' := u 1 3)
                    (htpos 1) (hupos 1 _) (hzpos 1 2) hx h0a h1a hzx
                · refine mul_nonneg (hcfpos p).le ?_
                  rw [Set.indicator]
                  split_ifs <;> norm_num
              · have k3 : ((u 1 3 : ℚ) : ℝ) ≤ x 0 := k3
                refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                    (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                      (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((1 : Fin 6), (3 : Fin 4))))
                ·
                  have h0a : ((u 1 3 : ℚ) : ℝ) ≤ x 0 := k3
                  have h0b : x 0 ≤ ((u 1 4 : ℚ) : ℝ) := by
                    have hh : u 1 4 = t 2 := hut 1
                    rw [hh]; exact hx01.trans h1b
                  have hzx : (z 1 3 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 1 3) hx hlt h0b h1b
                  have hmem : x ∈ Set.Icc (fun k => (((![u 1 3, t 1, z 1 3] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u 1 4, t 2, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                    refine ⟨fun k => ?_, fun k => ?_⟩
                    · fin_cases k
                      · simpa using h0a
                      · simpa using h1a
                      · simpa using hzx
                    · fin_cases k
                      · simpa using h0b
                      · simpa using h1b
                      · simpa using hx2hi
                  show 1 / ((∏ j, x j) * x 1) ≤ cf ((1 : Fin 6), (3 : Fin 4)) *
                    (Set.Icc (fun k => (((![u 1 3, t 1, z 1 3] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u 1 4, t 2, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                      (fun _ => (1 : ℝ)) x
                  rw [Set.indicator_of_mem hmem, mul_one]
                  exact cell_recip_le (t := t 1) (u := u 1 3) (zz := z 1 3) (t' := t 2) (u' := u 1 4)
                    (htpos 1) (hupos 1 _) (hzpos 1 3) hx h0a h1a hzx
                · refine mul_nonneg (hcfpos p).le ?_
                  rw [Set.indicator]
                  split_ifs <;> norm_num
        · have h2 : ((t 2 : ℚ) : ℝ) ≤ x 1 := h2
          rcases le_total (x 1) ((t 3 : ℚ) : ℝ) with h3 | h3
          · have h1a : ((t 2 : ℚ) : ℝ) ≤ x 1 := h2
            have h1b : x 1 ≤ ((t 3 : ℚ) : ℝ) := h3
            rcases le_total (x 0) ((u 2 1 : ℚ) : ℝ) with k1 | k1
            · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                  (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                    (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((2 : Fin 6), (0 : Fin 4))))
              ·
                have h0a : ((u 2 0 : ℚ) : ℝ) ≤ x 0 := by
                  have hu : ((u 2 0 : ℚ)) = (r1j10_lo 0 : ℚ) := by rw [hu0 2]; norm_num [r1j10_lo]
                  rw [hu]; exact (hx.2 0).1
                have h0b : x 0 ≤ ((u 2 1 : ℚ) : ℝ) := k1
                have hzx : (z 2 0 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 2 0) hx hlt h0b h1b
                have hmem : x ∈ Set.Icc (fun k => (((![u 2 0, t 2, z 2 0] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u 2 1, t 3, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                  refine ⟨fun k => ?_, fun k => ?_⟩
                  · fin_cases k
                    · simpa using h0a
                    · simpa using h1a
                    · simpa using hzx
                  · fin_cases k
                    · simpa using h0b
                    · simpa using h1b
                    · simpa using hx2hi
                show 1 / ((∏ j, x j) * x 1) ≤ cf ((2 : Fin 6), (0 : Fin 4)) *
                  (Set.Icc (fun k => (((![u 2 0, t 2, z 2 0] : Fin 3 → ℚ) k) : ℝ))
                    (fun k => (((![u 2 1, t 3, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                    (fun _ => (1 : ℝ)) x
                rw [Set.indicator_of_mem hmem, mul_one]
                exact cell_recip_le (t := t 2) (u := u 2 0) (zz := z 2 0) (t' := t 3) (u' := u 2 1)
                  (htpos 2) (hupos 2 _) (hzpos 2 0) hx h0a h1a hzx
              · refine mul_nonneg (hcfpos p).le ?_
                rw [Set.indicator]
                split_ifs <;> norm_num
            · have k1 : ((u 2 1 : ℚ) : ℝ) ≤ x 0 := k1
              rcases le_total (x 0) ((u 2 2 : ℚ) : ℝ) with k2 | k2
              · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                    (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                      (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((2 : Fin 6), (1 : Fin 4))))
                ·
                  have h0a : ((u 2 1 : ℚ) : ℝ) ≤ x 0 := k1
                  have h0b : x 0 ≤ ((u 2 2 : ℚ) : ℝ) := k2
                  have hzx : (z 2 1 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 2 1) hx hlt h0b h1b
                  have hmem : x ∈ Set.Icc (fun k => (((![u 2 1, t 2, z 2 1] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u 2 2, t 3, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                    refine ⟨fun k => ?_, fun k => ?_⟩
                    · fin_cases k
                      · simpa using h0a
                      · simpa using h1a
                      · simpa using hzx
                    · fin_cases k
                      · simpa using h0b
                      · simpa using h1b
                      · simpa using hx2hi
                  show 1 / ((∏ j, x j) * x 1) ≤ cf ((2 : Fin 6), (1 : Fin 4)) *
                    (Set.Icc (fun k => (((![u 2 1, t 2, z 2 1] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u 2 2, t 3, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                      (fun _ => (1 : ℝ)) x
                  rw [Set.indicator_of_mem hmem, mul_one]
                  exact cell_recip_le (t := t 2) (u := u 2 1) (zz := z 2 1) (t' := t 3) (u' := u 2 2)
                    (htpos 2) (hupos 2 _) (hzpos 2 1) hx h0a h1a hzx
                · refine mul_nonneg (hcfpos p).le ?_
                  rw [Set.indicator]
                  split_ifs <;> norm_num
              · have k2 : ((u 2 2 : ℚ) : ℝ) ≤ x 0 := k2
                rcases le_total (x 0) ((u 2 3 : ℚ) : ℝ) with k3 | k3
                · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                      (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                        (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((2 : Fin 6), (2 : Fin 4))))
                  ·
                    have h0a : ((u 2 2 : ℚ) : ℝ) ≤ x 0 := k2
                    have h0b : x 0 ≤ ((u 2 3 : ℚ) : ℝ) := k3
                    have hzx : (z 2 2 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 2 2) hx hlt h0b h1b
                    have hmem : x ∈ Set.Icc (fun k => (((![u 2 2, t 2, z 2 2] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u 2 3, t 3, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                      refine ⟨fun k => ?_, fun k => ?_⟩
                      · fin_cases k
                        · simpa using h0a
                        · simpa using h1a
                        · simpa using hzx
                      · fin_cases k
                        · simpa using h0b
                        · simpa using h1b
                        · simpa using hx2hi
                    show 1 / ((∏ j, x j) * x 1) ≤ cf ((2 : Fin 6), (2 : Fin 4)) *
                      (Set.Icc (fun k => (((![u 2 2, t 2, z 2 2] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u 2 3, t 3, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                        (fun _ => (1 : ℝ)) x
                    rw [Set.indicator_of_mem hmem, mul_one]
                    exact cell_recip_le (t := t 2) (u := u 2 2) (zz := z 2 2) (t' := t 3) (u' := u 2 3)
                      (htpos 2) (hupos 2 _) (hzpos 2 2) hx h0a h1a hzx
                  · refine mul_nonneg (hcfpos p).le ?_
                    rw [Set.indicator]
                    split_ifs <;> norm_num
                · have k3 : ((u 2 3 : ℚ) : ℝ) ≤ x 0 := k3
                  refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                      (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                        (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((2 : Fin 6), (3 : Fin 4))))
                  ·
                    have h0a : ((u 2 3 : ℚ) : ℝ) ≤ x 0 := k3
                    have h0b : x 0 ≤ ((u 2 4 : ℚ) : ℝ) := by
                      have hh : u 2 4 = t 3 := hut 2
                      rw [hh]; exact hx01.trans h1b
                    have hzx : (z 2 3 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 2 3) hx hlt h0b h1b
                    have hmem : x ∈ Set.Icc (fun k => (((![u 2 3, t 2, z 2 3] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u 2 4, t 3, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                      refine ⟨fun k => ?_, fun k => ?_⟩
                      · fin_cases k
                        · simpa using h0a
                        · simpa using h1a
                        · simpa using hzx
                      · fin_cases k
                        · simpa using h0b
                        · simpa using h1b
                        · simpa using hx2hi
                    show 1 / ((∏ j, x j) * x 1) ≤ cf ((2 : Fin 6), (3 : Fin 4)) *
                      (Set.Icc (fun k => (((![u 2 3, t 2, z 2 3] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u 2 4, t 3, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                        (fun _ => (1 : ℝ)) x
                    rw [Set.indicator_of_mem hmem, mul_one]
                    exact cell_recip_le (t := t 2) (u := u 2 3) (zz := z 2 3) (t' := t 3) (u' := u 2 4)
                      (htpos 2) (hupos 2 _) (hzpos 2 3) hx h0a h1a hzx
                  · refine mul_nonneg (hcfpos p).le ?_
                    rw [Set.indicator]
                    split_ifs <;> norm_num
          · have h3 : ((t 3 : ℚ) : ℝ) ≤ x 1 := h3
            rcases le_total (x 1) ((t 4 : ℚ) : ℝ) with h4 | h4
            · have h1a : ((t 3 : ℚ) : ℝ) ≤ x 1 := h3
              have h1b : x 1 ≤ ((t 4 : ℚ) : ℝ) := h4
              rcases le_total (x 0) ((u 3 1 : ℚ) : ℝ) with k1 | k1
              · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                    (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                      (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((3 : Fin 6), (0 : Fin 4))))
                ·
                  have h0a : ((u 3 0 : ℚ) : ℝ) ≤ x 0 := by
                    have hu : ((u 3 0 : ℚ)) = (r1j10_lo 0 : ℚ) := by rw [hu0 3]; norm_num [r1j10_lo]
                    rw [hu]; exact (hx.2 0).1
                  have h0b : x 0 ≤ ((u 3 1 : ℚ) : ℝ) := k1
                  have hzx : (z 3 0 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 3 0) hx hlt h0b h1b
                  have hmem : x ∈ Set.Icc (fun k => (((![u 3 0, t 3, z 3 0] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u 3 1, t 4, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                    refine ⟨fun k => ?_, fun k => ?_⟩
                    · fin_cases k
                      · simpa using h0a
                      · simpa using h1a
                      · simpa using hzx
                    · fin_cases k
                      · simpa using h0b
                      · simpa using h1b
                      · simpa using hx2hi
                  show 1 / ((∏ j, x j) * x 1) ≤ cf ((3 : Fin 6), (0 : Fin 4)) *
                    (Set.Icc (fun k => (((![u 3 0, t 3, z 3 0] : Fin 3 → ℚ) k) : ℝ))
                      (fun k => (((![u 3 1, t 4, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                      (fun _ => (1 : ℝ)) x
                  rw [Set.indicator_of_mem hmem, mul_one]
                  exact cell_recip_le (t := t 3) (u := u 3 0) (zz := z 3 0) (t' := t 4) (u' := u 3 1)
                    (htpos 3) (hupos 3 _) (hzpos 3 0) hx h0a h1a hzx
                · refine mul_nonneg (hcfpos p).le ?_
                  rw [Set.indicator]
                  split_ifs <;> norm_num
              · have k1 : ((u 3 1 : ℚ) : ℝ) ≤ x 0 := k1
                rcases le_total (x 0) ((u 3 2 : ℚ) : ℝ) with k2 | k2
                · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                      (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                        (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((3 : Fin 6), (1 : Fin 4))))
                  ·
                    have h0a : ((u 3 1 : ℚ) : ℝ) ≤ x 0 := k1
                    have h0b : x 0 ≤ ((u 3 2 : ℚ) : ℝ) := k2
                    have hzx : (z 3 1 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 3 1) hx hlt h0b h1b
                    have hmem : x ∈ Set.Icc (fun k => (((![u 3 1, t 3, z 3 1] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u 3 2, t 4, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                      refine ⟨fun k => ?_, fun k => ?_⟩
                      · fin_cases k
                        · simpa using h0a
                        · simpa using h1a
                        · simpa using hzx
                      · fin_cases k
                        · simpa using h0b
                        · simpa using h1b
                        · simpa using hx2hi
                    show 1 / ((∏ j, x j) * x 1) ≤ cf ((3 : Fin 6), (1 : Fin 4)) *
                      (Set.Icc (fun k => (((![u 3 1, t 3, z 3 1] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u 3 2, t 4, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                        (fun _ => (1 : ℝ)) x
                    rw [Set.indicator_of_mem hmem, mul_one]
                    exact cell_recip_le (t := t 3) (u := u 3 1) (zz := z 3 1) (t' := t 4) (u' := u 3 2)
                      (htpos 3) (hupos 3 _) (hzpos 3 1) hx h0a h1a hzx
                  · refine mul_nonneg (hcfpos p).le ?_
                    rw [Set.indicator]
                    split_ifs <;> norm_num
                · have k2 : ((u 3 2 : ℚ) : ℝ) ≤ x 0 := k2
                  rcases le_total (x 0) ((u 3 3 : ℚ) : ℝ) with k3 | k3
                  · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                        (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                          (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((3 : Fin 6), (2 : Fin 4))))
                    ·
                      have h0a : ((u 3 2 : ℚ) : ℝ) ≤ x 0 := k2
                      have h0b : x 0 ≤ ((u 3 3 : ℚ) : ℝ) := k3
                      have hzx : (z 3 2 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 3 2) hx hlt h0b h1b
                      have hmem : x ∈ Set.Icc (fun k => (((![u 3 2, t 3, z 3 2] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u 3 3, t 4, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                        refine ⟨fun k => ?_, fun k => ?_⟩
                        · fin_cases k
                          · simpa using h0a
                          · simpa using h1a
                          · simpa using hzx
                        · fin_cases k
                          · simpa using h0b
                          · simpa using h1b
                          · simpa using hx2hi
                      show 1 / ((∏ j, x j) * x 1) ≤ cf ((3 : Fin 6), (2 : Fin 4)) *
                        (Set.Icc (fun k => (((![u 3 2, t 3, z 3 2] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u 3 3, t 4, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                          (fun _ => (1 : ℝ)) x
                      rw [Set.indicator_of_mem hmem, mul_one]
                      exact cell_recip_le (t := t 3) (u := u 3 2) (zz := z 3 2) (t' := t 4) (u' := u 3 3)
                        (htpos 3) (hupos 3 _) (hzpos 3 2) hx h0a h1a hzx
                    · refine mul_nonneg (hcfpos p).le ?_
                      rw [Set.indicator]
                      split_ifs <;> norm_num
                  · have k3 : ((u 3 3 : ℚ) : ℝ) ≤ x 0 := k3
                    refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                        (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                          (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((3 : Fin 6), (3 : Fin 4))))
                    ·
                      have h0a : ((u 3 3 : ℚ) : ℝ) ≤ x 0 := k3
                      have h0b : x 0 ≤ ((u 3 4 : ℚ) : ℝ) := by
                        have hh : u 3 4 = t 4 := hut 3
                        rw [hh]; exact hx01.trans h1b
                      have hzx : (z 3 3 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 3 3) hx hlt h0b h1b
                      have hmem : x ∈ Set.Icc (fun k => (((![u 3 3, t 3, z 3 3] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u 3 4, t 4, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                        refine ⟨fun k => ?_, fun k => ?_⟩
                        · fin_cases k
                          · simpa using h0a
                          · simpa using h1a
                          · simpa using hzx
                        · fin_cases k
                          · simpa using h0b
                          · simpa using h1b
                          · simpa using hx2hi
                      show 1 / ((∏ j, x j) * x 1) ≤ cf ((3 : Fin 6), (3 : Fin 4)) *
                        (Set.Icc (fun k => (((![u 3 3, t 3, z 3 3] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u 3 4, t 4, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                          (fun _ => (1 : ℝ)) x
                      rw [Set.indicator_of_mem hmem, mul_one]
                      exact cell_recip_le (t := t 3) (u := u 3 3) (zz := z 3 3) (t' := t 4) (u' := u 3 4)
                        (htpos 3) (hupos 3 _) (hzpos 3 3) hx h0a h1a hzx
                    · refine mul_nonneg (hcfpos p).le ?_
                      rw [Set.indicator]
                      split_ifs <;> norm_num
            · have h4 : ((t 4 : ℚ) : ℝ) ≤ x 1 := h4
              rcases le_total (x 1) ((t 5 : ℚ) : ℝ) with h5 | h5
              · have h1a : ((t 4 : ℚ) : ℝ) ≤ x 1 := h4
                have h1b : x 1 ≤ ((t 5 : ℚ) : ℝ) := h5
                rcases le_total (x 0) ((u 4 1 : ℚ) : ℝ) with k1 | k1
                · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                      (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                        (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((4 : Fin 6), (0 : Fin 4))))
                  ·
                    have h0a : ((u 4 0 : ℚ) : ℝ) ≤ x 0 := by
                      have hu : ((u 4 0 : ℚ)) = (r1j10_lo 0 : ℚ) := by rw [hu0 4]; norm_num [r1j10_lo]
                      rw [hu]; exact (hx.2 0).1
                    have h0b : x 0 ≤ ((u 4 1 : ℚ) : ℝ) := k1
                    have hzx : (z 4 0 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 4 0) hx hlt h0b h1b
                    have hmem : x ∈ Set.Icc (fun k => (((![u 4 0, t 4, z 4 0] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u 4 1, t 5, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                      refine ⟨fun k => ?_, fun k => ?_⟩
                      · fin_cases k
                        · simpa using h0a
                        · simpa using h1a
                        · simpa using hzx
                      · fin_cases k
                        · simpa using h0b
                        · simpa using h1b
                        · simpa using hx2hi
                    show 1 / ((∏ j, x j) * x 1) ≤ cf ((4 : Fin 6), (0 : Fin 4)) *
                      (Set.Icc (fun k => (((![u 4 0, t 4, z 4 0] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u 4 1, t 5, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                        (fun _ => (1 : ℝ)) x
                    rw [Set.indicator_of_mem hmem, mul_one]
                    exact cell_recip_le (t := t 4) (u := u 4 0) (zz := z 4 0) (t' := t 5) (u' := u 4 1)
                      (htpos 4) (hupos 4 _) (hzpos 4 0) hx h0a h1a hzx
                  · refine mul_nonneg (hcfpos p).le ?_
                    rw [Set.indicator]
                    split_ifs <;> norm_num
                · have k1 : ((u 4 1 : ℚ) : ℝ) ≤ x 0 := k1
                  rcases le_total (x 0) ((u 4 2 : ℚ) : ℝ) with k2 | k2
                  · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                        (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                          (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((4 : Fin 6), (1 : Fin 4))))
                    ·
                      have h0a : ((u 4 1 : ℚ) : ℝ) ≤ x 0 := k1
                      have h0b : x 0 ≤ ((u 4 2 : ℚ) : ℝ) := k2
                      have hzx : (z 4 1 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 4 1) hx hlt h0b h1b
                      have hmem : x ∈ Set.Icc (fun k => (((![u 4 1, t 4, z 4 1] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u 4 2, t 5, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                        refine ⟨fun k => ?_, fun k => ?_⟩
                        · fin_cases k
                          · simpa using h0a
                          · simpa using h1a
                          · simpa using hzx
                        · fin_cases k
                          · simpa using h0b
                          · simpa using h1b
                          · simpa using hx2hi
                      show 1 / ((∏ j, x j) * x 1) ≤ cf ((4 : Fin 6), (1 : Fin 4)) *
                        (Set.Icc (fun k => (((![u 4 1, t 4, z 4 1] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u 4 2, t 5, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                          (fun _ => (1 : ℝ)) x
                      rw [Set.indicator_of_mem hmem, mul_one]
                      exact cell_recip_le (t := t 4) (u := u 4 1) (zz := z 4 1) (t' := t 5) (u' := u 4 2)
                        (htpos 4) (hupos 4 _) (hzpos 4 1) hx h0a h1a hzx
                    · refine mul_nonneg (hcfpos p).le ?_
                      rw [Set.indicator]
                      split_ifs <;> norm_num
                  · have k2 : ((u 4 2 : ℚ) : ℝ) ≤ x 0 := k2
                    rcases le_total (x 0) ((u 4 3 : ℚ) : ℝ) with k3 | k3
                    · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                          (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                            (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((4 : Fin 6), (2 : Fin 4))))
                      ·
                        have h0a : ((u 4 2 : ℚ) : ℝ) ≤ x 0 := k2
                        have h0b : x 0 ≤ ((u 4 3 : ℚ) : ℝ) := k3
                        have hzx : (z 4 2 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 4 2) hx hlt h0b h1b
                        have hmem : x ∈ Set.Icc (fun k => (((![u 4 2, t 4, z 4 2] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u 4 3, t 5, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                          refine ⟨fun k => ?_, fun k => ?_⟩
                          · fin_cases k
                            · simpa using h0a
                            · simpa using h1a
                            · simpa using hzx
                          · fin_cases k
                            · simpa using h0b
                            · simpa using h1b
                            · simpa using hx2hi
                        show 1 / ((∏ j, x j) * x 1) ≤ cf ((4 : Fin 6), (2 : Fin 4)) *
                          (Set.Icc (fun k => (((![u 4 2, t 4, z 4 2] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u 4 3, t 5, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                            (fun _ => (1 : ℝ)) x
                        rw [Set.indicator_of_mem hmem, mul_one]
                        exact cell_recip_le (t := t 4) (u := u 4 2) (zz := z 4 2) (t' := t 5) (u' := u 4 3)
                          (htpos 4) (hupos 4 _) (hzpos 4 2) hx h0a h1a hzx
                      · refine mul_nonneg (hcfpos p).le ?_
                        rw [Set.indicator]
                        split_ifs <;> norm_num
                    · have k3 : ((u 4 3 : ℚ) : ℝ) ≤ x 0 := k3
                      refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                          (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                            (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((4 : Fin 6), (3 : Fin 4))))
                      ·
                        have h0a : ((u 4 3 : ℚ) : ℝ) ≤ x 0 := k3
                        have h0b : x 0 ≤ ((u 4 4 : ℚ) : ℝ) := by
                          have hh : u 4 4 = t 5 := hut 4
                          rw [hh]; exact hx01.trans h1b
                        have hzx : (z 4 3 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 4 3) hx hlt h0b h1b
                        have hmem : x ∈ Set.Icc (fun k => (((![u 4 3, t 4, z 4 3] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u 4 4, t 5, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                          refine ⟨fun k => ?_, fun k => ?_⟩
                          · fin_cases k
                            · simpa using h0a
                            · simpa using h1a
                            · simpa using hzx
                          · fin_cases k
                            · simpa using h0b
                            · simpa using h1b
                            · simpa using hx2hi
                        show 1 / ((∏ j, x j) * x 1) ≤ cf ((4 : Fin 6), (3 : Fin 4)) *
                          (Set.Icc (fun k => (((![u 4 3, t 4, z 4 3] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u 4 4, t 5, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                            (fun _ => (1 : ℝ)) x
                        rw [Set.indicator_of_mem hmem, mul_one]
                        exact cell_recip_le (t := t 4) (u := u 4 3) (zz := z 4 3) (t' := t 5) (u' := u 4 4)
                          (htpos 4) (hupos 4 _) (hzpos 4 3) hx h0a h1a hzx
                      · refine mul_nonneg (hcfpos p).le ?_
                        rw [Set.indicator]
                        split_ifs <;> norm_num
              · have h5 : ((t 5 : ℚ) : ℝ) ≤ x 1 := h5
                have h1a : ((t 5 : ℚ) : ℝ) ≤ x 1 := h5
                have h1b : x 1 ≤ ((t 6 : ℚ) : ℝ) := by
                  have h : ((t 6 : ℚ) : ℝ) = (25 / 72 : ℝ) := by rw [ht6]
                  rw [h]; exact hx1hi
                rcases le_total (x 0) ((u 5 1 : ℚ) : ℝ) with k1 | k1
                · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                      (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                        (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((5 : Fin 6), (0 : Fin 4))))
                  ·
                    have h0a : ((u 5 0 : ℚ) : ℝ) ≤ x 0 := by
                      have hu : ((u 5 0 : ℚ)) = (r1j10_lo 0 : ℚ) := by rw [hu0 5]; norm_num [r1j10_lo]
                      rw [hu]; exact (hx.2 0).1
                    have h0b : x 0 ≤ ((u 5 1 : ℚ) : ℝ) := k1
                    have hzx : (z 5 0 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 5 0) hx hlt h0b h1b
                    have hmem : x ∈ Set.Icc (fun k => (((![u 5 0, t 5, z 5 0] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u 5 1, t 6, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                      refine ⟨fun k => ?_, fun k => ?_⟩
                      · fin_cases k
                        · simpa using h0a
                        · simpa using h1a
                        · simpa using hzx
                      · fin_cases k
                        · simpa using h0b
                        · simpa using h1b
                        · simpa using hx2hi
                    show 1 / ((∏ j, x j) * x 1) ≤ cf ((5 : Fin 6), (0 : Fin 4)) *
                      (Set.Icc (fun k => (((![u 5 0, t 5, z 5 0] : Fin 3 → ℚ) k) : ℝ))
                        (fun k => (((![u 5 1, t 6, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                        (fun _ => (1 : ℝ)) x
                    rw [Set.indicator_of_mem hmem, mul_one]
                    exact cell_recip_le (t := t 5) (u := u 5 0) (zz := z 5 0) (t' := t 6) (u' := u 5 1)
                      (htpos 5) (hupos 5 _) (hzpos 5 0) hx h0a h1a hzx
                  · refine mul_nonneg (hcfpos p).le ?_
                    rw [Set.indicator]
                    split_ifs <;> norm_num
                · have k1 : ((u 5 1 : ℚ) : ℝ) ≤ x 0 := k1
                  rcases le_total (x 0) ((u 5 2 : ℚ) : ℝ) with k2 | k2
                  · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                        (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                          (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((5 : Fin 6), (1 : Fin 4))))
                    ·
                      have h0a : ((u 5 1 : ℚ) : ℝ) ≤ x 0 := k1
                      have h0b : x 0 ≤ ((u 5 2 : ℚ) : ℝ) := k2
                      have hzx : (z 5 1 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 5 1) hx hlt h0b h1b
                      have hmem : x ∈ Set.Icc (fun k => (((![u 5 1, t 5, z 5 1] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u 5 2, t 6, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                        refine ⟨fun k => ?_, fun k => ?_⟩
                        · fin_cases k
                          · simpa using h0a
                          · simpa using h1a
                          · simpa using hzx
                        · fin_cases k
                          · simpa using h0b
                          · simpa using h1b
                          · simpa using hx2hi
                      show 1 / ((∏ j, x j) * x 1) ≤ cf ((5 : Fin 6), (1 : Fin 4)) *
                        (Set.Icc (fun k => (((![u 5 1, t 5, z 5 1] : Fin 3 → ℚ) k) : ℝ))
                          (fun k => (((![u 5 2, t 6, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                          (fun _ => (1 : ℝ)) x
                      rw [Set.indicator_of_mem hmem, mul_one]
                      exact cell_recip_le (t := t 5) (u := u 5 1) (zz := z 5 1) (t' := t 6) (u' := u 5 2)
                        (htpos 5) (hupos 5 _) (hzpos 5 1) hx h0a h1a hzx
                    · refine mul_nonneg (hcfpos p).le ?_
                      rw [Set.indicator]
                      split_ifs <;> norm_num
                  · have k2 : ((u 5 2 : ℚ) : ℝ) ≤ x 0 := k2
                    rcases le_total (x 0) ((u 5 3 : ℚ) : ℝ) with k3 | k3
                    · refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                          (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                            (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((5 : Fin 6), (2 : Fin 4))))
                      ·
                        have h0a : ((u 5 2 : ℚ) : ℝ) ≤ x 0 := k2
                        have h0b : x 0 ≤ ((u 5 3 : ℚ) : ℝ) := k3
                        have hzx : (z 5 2 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 5 2) hx hlt h0b h1b
                        have hmem : x ∈ Set.Icc (fun k => (((![u 5 2, t 5, z 5 2] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u 5 3, t 6, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                          refine ⟨fun k => ?_, fun k => ?_⟩
                          · fin_cases k
                            · simpa using h0a
                            · simpa using h1a
                            · simpa using hzx
                          · fin_cases k
                            · simpa using h0b
                            · simpa using h1b
                            · simpa using hx2hi
                        show 1 / ((∏ j, x j) * x 1) ≤ cf ((5 : Fin 6), (2 : Fin 4)) *
                          (Set.Icc (fun k => (((![u 5 2, t 5, z 5 2] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u 5 3, t 6, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                            (fun _ => (1 : ℝ)) x
                        rw [Set.indicator_of_mem hmem, mul_one]
                        exact cell_recip_le (t := t 5) (u := u 5 2) (zz := z 5 2) (t' := t 6) (u' := u 5 3)
                          (htpos 5) (hupos 5 _) (hzpos 5 2) hx h0a h1a hzx
                      · refine mul_nonneg (hcfpos p).le ?_
                        rw [Set.indicator]
                        split_ifs <;> norm_num
                    · have k3 : ((u 5 3 : ℚ) : ℝ) ≤ x 0 := k3
                      refine le_trans ?_ (Finset.single_le_sum (f := fun p : Fin 6 × Fin 4 => cf p *
                          (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                            (fun _ => (1 : ℝ)) x) (fun p _ => ?_) (Finset.mem_univ ((5 : Fin 6), (3 : Fin 4))))
                      ·
                        have h0a : ((u 5 3 : ℚ) : ℝ) ≤ x 0 := k3
                        have h0b : x 0 ≤ ((u 5 4 : ℚ) : ℝ) := by
                          have hh : u 5 4 = t 6 := hut 5
                          rw [hh]; exact hx01.trans h1b
                        have hzx : (z 5 3 : ℝ) ≤ x 2 := cell_z_le hφ hA (hz 5 3) hx hlt h0b h1b
                        have hmem : x ∈ Set.Icc (fun k => (((![u 5 3, t 5, z 5 3] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u 5 4, t 6, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ)) := by
                          refine ⟨fun k => ?_, fun k => ?_⟩
                          · fin_cases k
                            · simpa using h0a
                            · simpa using h1a
                            · simpa using hzx
                          · fin_cases k
                            · simpa using h0b
                            · simpa using h1b
                            · simpa using hx2hi
                        show 1 / ((∏ j, x j) * x 1) ≤ cf ((5 : Fin 6), (3 : Fin 4)) *
                          (Set.Icc (fun k => (((![u 5 3, t 5, z 5 3] : Fin 3 → ℚ) k) : ℝ))
                            (fun k => (((![u 5 4, t 6, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
                            (fun _ => (1 : ℝ)) x
                        rw [Set.indicator_of_mem hmem, mul_one]
                        exact cell_recip_le (t := t 5) (u := u 5 3) (zz := z 5 3) (t' := t 6) (u' := u 5 4)
                          (htpos 5) (hupos 5 _) (hzpos 5 3) hx h0a h1a hzx
                      · refine mul_nonneg (hcfpos p).le ?_
                        rw [Set.indicator]
                        split_ifs <;> norm_num
    · rw [if_neg hlt]
      simp only [hS]
      apply Finset.sum_nonneg
      intro p _
      refine mul_nonneg (hcfpos p).le ?_
      rw [Set.indicator]
      split_ifs <;> norm_num
  have hSint : IntegrableOn S (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume := by
    rw [hS]
    apply integrable_finset_sum
    intro p _
    exact ((integrableOn_const (C := (1 : ℝ)) domain_ne_top).indicator measurableSet_Icc).const_mul _
  have hmeas : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < A} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hleft : IntegrableOn (fun x : Fin 3 → ℝ =>
      if (φ - ∑ j, x j) / x 1 < A then 1 / ((∏ j, x j) * x 1) else 0)
      (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume :=
    recip_integrable.indicator hmeas
  have hmono := setIntegral_mono_on hleft hSint
    (Wu04I1.domain_isCompact _ _).isClosed.measurableSet hpt
  refine hmono.trans ?_
  have hvol : ∀ p : Fin 6 × Fin 4,
      (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
          (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
          (fun _ => (1 : ℝ)) x) ≤
      ((u p.1 p.2.succ - u p.1 p.2.castSucc) * (t p.1.succ - t p.1.castSucc) *
        (10 / 23 - z p.1 p.2) : ℚ) := by
    intro p
    refine (box_integral_le (hboxle p)).trans_eq ?_
    simp [Fin.prod_univ_three]
    try push_cast
    try ring
  have hcalc : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)), S x) ≤
      ((∑ p : Fin 6 × Fin 4,
        (1 / ((u p.1 p.2.castSucc : ℚ) * (t p.1.castSucc : ℚ) ^ 2 * (z p.1 p.2 : ℚ)) : ℚ) *
          ((u p.1 p.2.succ - u p.1 p.2.castSucc) * (t p.1.succ - t p.1.castSucc) *
            (10 / 23 - z p.1 p.2)) : ℚ) : ℝ) := by
    rw [hS, MeasureTheory.integral_finset_sum]
    · have : ∀ p : Fin 6 × Fin 4,
          (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
            cf p * (Set.Icc (fun k => (((![u p.1 p.2.castSucc, t p.1.castSucc, z p.1 p.2] : Fin 3 → ℚ) k) : ℝ))
              (fun k => (((![u p.1 p.2.succ, t p.1.succ, (10 / 23 : ℚ)] : Fin 3 → ℚ) k) : ℝ))).indicator
              (fun _ => (1 : ℝ)) x) ≤
          cf p * (((u p.1 p.2.succ - u p.1 p.2.castSucc) * (t p.1.succ - t p.1.castSucc) *
            (10 / 23 - z p.1 p.2) : ℚ) : ℝ) := by
        intro p
        rw [MeasureTheory.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hvol p) (hcfpos p).le
      refine (Finset.sum_le_sum (fun p _ => this p)).trans_eq ?_
      push_cast
      refine Finset.sum_congr rfl (fun p _ => ?_)
      simp only [hcf]
      push_cast
      ring
    · intro p _
      exact ((integrableOn_const (C := (1 : ℝ)) domain_ne_top).indicator measurableSet_Icc).const_mul _
  exact hcalc.trans (by exact_mod_cast hQ)

/-- Corner quadrature for the low region at kernel argument cap `3`. -/
private theorem Tlow_three {φ : ℝ} (hφ : (419 / 200 : ℝ) ≤ φ) :
    (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        (if (φ - ∑ j, x j) / x 1 < 3 then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      (((180869 / 100000000) : ℚ) : ℝ) :=
  grid_bound (φ := φ) (A := 3) hφ (by norm_num)
    (t := ![(13 / 40), (71 / 216), (359 / 1080), (121 / 360), (367 / 1080), (371 / 1080), (25 / 72)]) (u := ![![(50 / 177), (14989 / 50976), (7789 / 25488), (5389 / 16992), (71 / 216)], ![(50 / 177), (75181 / 254880), (39181 / 127440), (27181 / 84960), (359 / 1080)], ![(50 / 177), (25139 / 84960), (13139 / 42480), (9139 / 28320), (121 / 360)], ![(50 / 177), (75653 / 254880), (39653 / 127440), (27653 / 84960), (367 / 1080)], ![(50 / 177), (75889 / 254880), (39889 / 127440), (27889 / 84960), (371 / 1080)], ![(50 / 177), (5075 / 16992), (2675 / 8496), (625 / 1888), (25 / 72)]]) (z := ![![(10 / 23), (10 / 23), (10 / 23), (10 / 23)], ![(10 / 23), (10 / 23), (10 / 23), (1169 / 2700)], ![(10 / 23), (10 / 23), (181751 / 424800), (373 / 900)], ![(10 / 23), (30061 / 70800), (522833 / 1274400), (1069 / 2700)], ![(539303 / 1274400), (9627 / 23600), (500413 / 1274400), (1019 / 2700)], ![(173081 / 424800), (27701 / 70800), (159331 / 424800), (323 / 900)]])
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (Q := ((180869 / 100000000) : ℚ)) (by decide +kernel)

/-- Corner quadrature for the low region at kernel argument cap `61 / 20`. -/
private theorem Tlow_three05 {φ : ℝ} (hφ : (419 / 200 : ℝ) ≤ φ) :
    (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        (if (φ - ∑ j, x j) / x 1 < 61 / 20 then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      (((293893 / 100000000) : ℚ) : ℝ) :=
  grid_bound (φ := φ) (A := 61 / 20) hφ (by norm_num)
    (t := ![(13 / 40), (71 / 216), (359 / 1080), (121 / 360), (367 / 1080), (371 / 1080), (25 / 72)]) (u := ![![(50 / 177), (14989 / 50976), (7789 / 25488), (5389 / 16992), (71 / 216)], ![(50 / 177), (75181 / 254880), (39181 / 127440), (27181 / 84960), (359 / 1080)], ![(50 / 177), (25139 / 84960), (13139 / 42480), (9139 / 28320), (121 / 360)], ![(50 / 177), (75653 / 254880), (39653 / 127440), (27653 / 84960), (367 / 1080)], ![(50 / 177), (75889 / 254880), (39889 / 127440), (27889 / 84960), (371 / 1080)], ![(50 / 177), (5075 / 16992), (2675 / 8496), (625 / 1888), (25 / 72)]]) (z := ![![(10 / 23), (10 / 23), (10 / 23), (10 / 23)], ![(10 / 23), (10 / 23), (45541 / 106200), (8993 / 21600)], ![(10 / 23), (180307 / 424800), (14551 / 35400), (2863 / 7200)], ![(53771 / 127440), (103889 / 254880), (8353 / 21240), (1637 / 4320)], ![(258707 / 637200), (497969 / 1274400), (39877 / 106200), (7781 / 21600)], ![(82853 / 212400), (158831 / 424800), (4221 / 11800), (25 / 72)]])
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (Q := ((293893 / 100000000) : ℚ)) (by decide +kernel)

/-- Corner quadrature for the low region at kernel argument cap `31 / 10`. -/
private theorem Tlow_three1 {φ : ℝ} (hφ : (419 / 200 : ℝ) ≤ φ) :
    (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        (if (φ - ∑ j, x j) / x 1 < 31 / 10 then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      (((426831 / 100000000) : ℚ) : ℝ) :=
  grid_bound (φ := φ) (A := 31 / 10) hφ (by norm_num)
    (t := ![(13 / 40), (71 / 216), (359 / 1080), (121 / 360), (367 / 1080), (371 / 1080), (25 / 72)]) (u := ![![(50 / 177), (14989 / 50976), (7789 / 25488), (5389 / 16992), (71 / 216)], ![(50 / 177), (75181 / 254880), (39181 / 127440), (27181 / 84960), (359 / 1080)], ![(50 / 177), (25139 / 84960), (13139 / 42480), (9139 / 28320), (121 / 360)], ![(50 / 177), (75653 / 254880), (39653 / 127440), (27653 / 84960), (367 / 1080)], ![(50 / 177), (75889 / 254880), (39889 / 127440), (27889 / 84960), (371 / 1080)], ![(50 / 177), (5075 / 16992), (2675 / 8496), (625 / 1888), (25 / 72)]]) (z := ![![(10 / 23), (10 / 23), (548203 / 1274400), (1507 / 3600)], ![(10 / 23), (16913 / 39825), (525311 / 1274400), (1439 / 3600)], ![(59621 / 141600), (10823 / 26550), (167473 / 424800), (457 / 1200)], ![(172019 / 424800), (15556 / 39825), (479527 / 1274400), (1303 / 3600)], ![(6607 / 16992), (5951 / 15930), (91327 / 254880), (25 / 72)], ![(52777 / 141600), (4733 / 13275), (25 / 72), (25 / 72)]])
    (by norm_num) (by norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i; fin_cases i <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (Q := ((426831 / 100000000) : ℚ)) (by decide +kernel)


/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 2 page 30, numerical maximisation of the Buchstab
integral, low window phi between 2 and 419 / 200. Class HARD. -/
theorem window_low {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (419 / 200 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)) φ ≤ ((8347739 / 1000000000) : ℝ) := by
  exact LeanLab.P2M.Decomp587i_r1j10.solution hω hz hφ (le_trans hφtop (by norm_num))

/-- The stepped cap chain for omega above two, in the additive form used by the integral bound.
Wu 2004 Lemma 2.10 page 9 values. -/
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

/-- LEAF: Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 2 page 30, numerical maximisation of the Buchstab
integral, middle window phi between 419 / 200 and 219 / 100. Class HARD. -/
theorem window_mid {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : (419 / 200 : ℝ) ≤ φ) (hφtop : φ ≤ (219 / 100 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)) φ ≤ ((8347739 / 1000000000) : ℝ) := by
  have hlopos : ∀ j, (0 : ℝ) < (r1j10_lo j : ℝ) := fun j => by
    fin_cases j <;> norm_num [r1j10_lo]
  have harg2 : ∀ x ∈ domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
      (2 : ℝ) ≤ (φ - ∑ j, x j) / x 1 := by
    intro x hx
    have hx1 : (0 : ℝ) < x 1 := (hlopos 1).trans_le (hx.2 1).1
    refine Task562.argument_ge_of_box (k := (1 : Fin 3)) (a := (2 : ℝ)) (P := (419 / 200 : ℝ))
      (lo := fun j => (r1j10_lo j : ℝ)) (hi := fun j => (r1j10_hi j : ℝ))
      (by norm_num) ⟨fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩ hx1 hφ ?_
    norm_num [r1j10_hi, Fin.sum_univ_three]
  have hT1 : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
      (if (φ - ∑ j, x j) / x 1 < (3 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      ((180869 / 100000000 : ℚ) : ℝ) := Tlow_three hφ
  have hT2 : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
      (if (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      ((293893 / 100000000 : ℚ) : ℝ) := Tlow_three05 hφ
  have hT3 : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
      (if (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ) then 1 / ((∏ j, x j) * x 1) else 0)) ≤
      ((426831 / 100000000 : ℚ) : ℝ) := Tlow_three1 hφ
  have hT1' : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
      ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
        (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ ((180869 / 100000000 : ℚ) : ℝ) := hT1
  have hT2' : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
      ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
        (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ ((293893 / 100000000 : ℚ) : ℝ) := hT2
  have hT3' : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
      ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
        (fun y => 1 / ((∏ j, y j) * y 1)) x)) ≤ ((426831 / 100000000 : ℚ) : ℝ) := hT3
  have hgI : IntegrableOn (fun x : Fin 3 → ℝ => 1 / ((∏ j, x j) * x 1))
      (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume := recip_integrable
  have hm1 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hm2 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hm3 : MeasurableSet {x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hf1I : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
      (fun x => 1 / ((∏ j, x j) * x 1)))
      (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume := hgI.indicator hm1
  have hf2I : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
      (fun x => 1 / ((∏ j, x j) * x 1)))
      (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume := hgI.indicator hm2
  have hf3I : IntegrableOn ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
      (fun x => 1 / ((∏ j, x j) * x 1)))
      (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume := hgI.indicator hm3
  have hfI : IntegrableOn (fun x : Fin 3 → ℝ => ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1))
      (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume :=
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
  have hP1I : IntegrableOn P1 (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume := by
    rw [hP1]; exact hgI.const_mul _
  have hP2I : IntegrableOn P2 (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume := by
    rw [hP2]; exact hf1I.const_mul _
  have hP3I : IntegrableOn P3 (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume := by
    rw [hP3]; exact hf2I.const_mul _
  have hP4I : IntegrableOn P4 (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume := by
    rw [hP4]; exact hf3I.const_mul _
  have hpt : ∀ x ∈ domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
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
      (domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ))) volume :=
    ((hP1I.add hP2I).add hP3I).add hP4I
  have hmono := setIntegral_mono_on hfI hRint
    (Wu04I1.domain_isCompact _ _).isClosed.measurableSet hpt
  have hP1v : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)), P1 x) =
      (563 / 1000 : ℝ) * (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        1 / ((∏ j, x j) * x 1)) := by
    rw [hP1]
    exact MeasureTheory.integral_const_mul _ _
  have hP2v : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)), P2 x) =
      (1 / 1000 : ℝ) * (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (31 / 10 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP2]
    exact MeasureTheory.integral_const_mul _ _
  have hP3v : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)), P3 x) =
      (4 / 10000 : ℝ) * (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (61 / 20 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP3]
    exact MeasureTheory.integral_const_mul _ _
  have hP4v : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)), P4 x) =
      (2744 / 1000000 : ℝ) * (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        ({x : Fin 3 → ℝ | (φ - ∑ j, x j) / x 1 < (3 : ℝ)}.indicator
          (fun y => 1 / ((∏ j, y j) * y 1)) x)) := by
    rw [hP4]
    exact MeasureTheory.integral_const_mul _ _
  have h12 : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        P1 x + P2 x) = (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)), P1 x)
        + (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)), P2 x) :=
    MeasureTheory.integral_add hP1I hP2I
  have h123 : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        P1 x + P2 x + P3 x) =
      (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)), P1 x + P2 x)
        + (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)), P3 x) :=
    MeasureTheory.integral_add (hP1I.add hP2I) hP3I
  have h1234 : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        P1 x + P2 x + P3 x + P4 x) =
      (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)), P1 x + P2 x + P3 x)
        + (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)), P4 x) :=
    MeasureTheory.integral_add ((hP1I.add hP2I).add hP3I) hP4I
  have hM : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
      1 / ((∏ j, x j) * x 1)) ≤
      ((15447704285083063763653746492263661320799 : ℝ) /
        1044263836943294616159848850448182477440000) := recip_integral_le
  have hfin : (563 / 1000 : ℝ) * (((15447704285083063763653746492263661320799 : ℝ) /
        1044263836943294616159848850448182477440000))
      + (1 / 1000 : ℝ) * (426831 / 100000000 : ℝ) + (4 / 10000 : ℝ) * (293893 / 100000000 : ℝ)
      + (2744 / 1000000 : ℝ) * (180869 / 100000000 : ℝ) ≤ ((8347739 / 1000000000) : ℝ) := by
    norm_num
  have key : (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
        ω ((φ - ∑ j, x j) / x 1) / ((∏ j, x j) * x 1)) ≤
      (563 / 1000 : ℝ) * (((15447704285083063763653746492263661320799 : ℝ) /
        1044263836943294616159848850448182477440000))
      + (1 / 1000 : ℝ) * (426831 / 100000000 : ℝ) + (4 / 10000 : ℝ) * (293893 / 100000000 : ℝ)
      + (2744 / 1000000 : ℝ) * (180869 / 100000000 : ℝ) := by
    have e1 := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 563 / 1000)
    have e2 := mul_le_mul_of_nonneg_left hT3' (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have e3 := mul_le_mul_of_nonneg_left hT2' (by norm_num : (0 : ℝ) ≤ 4 / 10000)
    have e4 := mul_le_mul_of_nonneg_left hT1' (by norm_num : (0 : ℝ) ≤ 2744 / 1000000)
    rw [h1234, h123, h12, hP1v, hP2v, hP3v, hP4v] at hmono
    linarith [hmono, e1, e2, e3, e4]
  calc buchstabIntegral ω 1 (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)) φ
      = (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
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

/-- The window phi at least 219 / 100, CONDITIONAL ON the LEAF `omega_cap`.
Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 2 page 30. -/
theorem window_high {ω : ℝ → ℝ} (hω : IsBuchstab ω) {φ : ℝ} (hφ : (219 / 100 : ℝ) ≤ φ) :
    buchstabIntegral ω 1 (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)) φ ≤ ((8347739 / 1000000000) : ℝ) := by
  have h := cell_integral_cap hω (n := 1) 4 r1j10_lo r1j10_hi (A := (61 / 20 : ℝ)) (C := (564 / 1000 : ℝ))
    (by norm_num) (by norm_num) (fun u hu => omega_cap hω hu)
    (by intro j; fin_cases j <;> norm_num [r1j10_lo])
    (by intro j; fin_cases j <;> norm_num [r1j10_lo, r1j10_hi])
    (fun x hx => argument_ge (d := 3) (1 : Fin 3) (lo := r1j10_lo) (hi := r1j10_hi)
      (A := (61 / 20 : ℝ)) (P := (219 / 100 : ℝ)) (by norm_num)
      (by intro j; fin_cases j <;> norm_num [r1j10_lo]) hφ
      (by norm_num [r1j10_hi, Fin.sum_univ_three]) hx)
  change buchstabIntegral ω 1 (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)) φ ≤
    (564 / 1000 : ℝ) * (∫ x in domain (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)),
      cellPoly 4 (1 : Fin 3) r1j10_lo r1j10_hi x) at h
  rw [r1j10_integral] at h
  exact h.trans (by norm_num)

/-- Exactly the parent statement `r1j10_short`, PROVED from the LEAFs
`omega_cap`, `window_low` and `window_mid`. CONDITIONAL ON those LEAFs.
Wu 2004 Lemma 5.2 page 26, D2,10, Table 1 row 2 page 30. -/
theorem r1j10_short_of_leaves {ω : ℝ → ℝ} (hω : IsBuchstab ω) (hz : ZeroBelowOne ω)
    {φ : ℝ} (hφ : 2 ≤ φ) (hφtop : φ ≤ (7 / 2 : ℝ)) :
    buchstabIntegral ω 1 (fun j => (r1j10_lo j : ℝ)) (fun j => (r1j10_hi j : ℝ)) φ ≤ ((8347739 / 1000000000) : ℝ) := by
  rcases le_total φ (419 / 200 : ℝ) with h1 | h1
  · exact window_low hω hz hφ h1
  rcases le_total φ (219 / 100 : ℝ) with h2 | h2
  · exact window_mid hω hz h1 h2
  · exact window_high hω h2

end LeanLab.ChenDoubleSieve.Task587.SplitR1J10
