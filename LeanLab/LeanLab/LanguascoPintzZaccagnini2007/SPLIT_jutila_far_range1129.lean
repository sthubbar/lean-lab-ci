import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_theorem18_1129

/-!
Split of `leaf_jutila_far_range1129`, Jutila 1977, Math. Scand. 41, page 51, first sentence of
section 3: for `4/5 ≤ α ≤ 1 - ε` the assertions of display 1.8 follow from Jutila's reference 6,
which the page image of journal page 61 shows to be Huxley and Jutila, Large values of Dirichlet
polynomials IV, Acta Arith. 33, 1977, 89 to 104. That paper is not in papers.

What the sources in papers do give for this range:
* Huxley 1972, Invent. Math. 15, page 165, display 1.10: `N(α, T) ≪ T^(2(1-α)) l^44` for
  `5/6 ≤ α ≤ 1`, `l = log T`, for the Riemann zeta function only, uniformly in `α`. This covers
  the modulus one part of the far range for `α ≥ 5/6`, since `(log T)^44 ≪_ε T^(ε^2)` and
  `ε^2 ≤ ε (1 - α)` when `α < 1 - ε`.
* Montgomery 1971, Lecture Notes 227, printed page 99, display 12.14: exponent `2(1-σ)/σ` with
  `(log QT)^14` for `4/5 ≤ σ ≤ 1`. Since `2/σ ≤ 2 + ε` forces `σ ≥ 2/(2+ε) > 1 - ε`, it covers
  no part of the far range.
* Huxley 1975, Acta Arith. 26, display 1.1: exponent `12(1-σ)/5 + ε`, too weak. Display 1.2:
  `N(σ, T) ≪ T^(2(1-σ)+ε)` for zeta and `σ > 4/5`, but page 439 lets the constant depend on `α`,
  so it is not used here.

So the far range is cut in two: the zeta zeros with `α ≥ 5/6`, from Huxley 1972, and the
residual, moduli at least two or `α < 5/6`, which stays cited to Jutila's reference 6.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: Huxley 1972, On the difference between consecutive primes, Invent. Math. 15, page 165,
display 1.10, with `N(α, T)` of page 164 display 1.4 and `l = log T`: the number of zeros
`β + iγ` of the Riemann zeta function with `α ≤ β ≤ 1`, `-T ≤ γ ≤ T` is `≪ T^(2(1-α)) l^44`
uniformly for `5/6 ≤ α ≤ 1`. The count is the sum of analytic multiplicities over an arbitrary
finite set of zeros of the rectangle, in the style of `jutilaRect481`. Stated for `T ≥ 2` so
that `log T` is positive. Class HARD. CITED: Huxley proves display 1.9 in his sections 2 to 6
by the Halasz and Montgomery large values method; 1.10 is its case `α ≥ 5/6`. -/
theorem leaf_huxley1972_display110_1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α T : ℝ, 5 / 6 ≤ α → α ≤ 1 → 2 ≤ T →
      ∀ G : Finset ℂ,
        (∀ ρ ∈ G, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ G, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (2 * (1 - α)) * Real.log T ^ 44 := by
  exact?
  sorry

/-- LEAF: Jutila 1977 page 51, section 3, first sentence, the part of the range
`4/5 ≤ α < 1 - ε` of display 1.8 that Huxley 1972 display 1.10 does not reach: every triple has
modulus at least two, or else `α < 5/6`. Class HARD. CITED: a zero density result of density
hypothesis strength in the `Q` aspect from Jutila's reference 6, not proved in Jutila 1977.
WAITING COPY: Huxley and Jutila, Large values of Dirichlet polynomials IV, Acta Arith. 33, 1977, 89 to 104, Jutila reference 6, not in papers. -/
theorem leaf_jutila_far_range_residual1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ (z.1 ≠ 1 ∨ α < 5 / 6)) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  obtain ⟨C, hC, h⟩ := leaf_jutila_far_range1129 ε hε
  exact ⟨C, hC, fun α T Q hα hαε hT F hF =>
    h α T Q hα hαε hT F (fun z hz => (hF z hz).1)⟩

/-- The absorption of the logarithm power: `(log x)^44 ≤ (44/ε^2)^44 x^(ε^2)` for `x ≥ 1`.
Used to pass from Huxley 1972 display 1.10 to the shape of Jutila 1977 display 1.8. -/
theorem log_pow44_le_rpow1129 (ε : ℝ) (hε : 0 < ε) (x : ℝ) (hx : 1 ≤ x) :
    Real.log x ^ 44 ≤ (44 / ε ^ 2) ^ 44 * x ^ (ε ^ 2) := by
  have hx0 : 0 ≤ x := by linarith
  have hδ : 0 < ε ^ 2 / 44 := by positivity
  have h := Real.log_le_rpow_div hx0 hδ
  have h1 : Real.log x ^ 44 ≤ (x ^ (ε ^ 2 / 44) / (ε ^ 2 / 44)) ^ 44 :=
    pow_le_pow_left₀ (Real.log_nonneg hx) h 44
  have h2 : (x ^ (ε ^ 2 / 44)) ^ 44 = x ^ (ε ^ 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]
    congr 1
    push_cast
    ring
  have h3 : (x ^ (ε ^ 2 / 44) / (ε ^ 2 / 44)) ^ 44 = (44 / ε ^ 2) ^ 44 * x ^ (ε ^ 2) := by
    rw [div_pow, h2]
    field_simp
  rw [h3] at h1
  exact h1

/-- A triple of modulus one in Jutila's index set carries the Riemann zeta function:
the only character of modulus one is trivial and its L function is zeta. -/
theorem Lfun481_modulus_one1129 (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hz : z.1 = 1) :
    Lfun481 z.2.1 = riemannZeta := by
  rcases z with ⟨r, χ, ρ⟩
  simp only at hz
  subst hz
  have hχ : χ = 1 := DirichletCharacter.level_one χ
  funext s
  simp [Lfun481, hχ, DirichletCharacter.LFunction_modOne_eq]

/-- Two triples of modulus one with the same zero are equal. -/
theorem modulus_one_triple_ext1129 (z w : Σ r : ℕ, DirichletCharacter ℂ r × ℂ)
    (hz : z.1 = 1) (hw : w.1 = 1) (h : z.2.2 = w.2.2) : z = w := by
  rcases z with ⟨r, χ, ρ⟩
  rcases w with ⟨r', χ', ρ'⟩
  simp only at hz hw h
  subst hz
  subst hw
  subst h
  rw [DirichletCharacter.level_one χ, DirichletCharacter.level_one χ']

/-- Jutila 1977 page 51, first sentence of section 3, for the zeta zeros with `α ≥ 5/6`:
derived from Huxley 1972 display 1.10. CONDITIONAL ON `leaf_huxley1972_display110_1129`.
No `sorry` in this proof. -/
theorem far_range_zeta_part1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 5 / 6 ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 = 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  obtain ⟨C1, hC1, hH⟩ := leaf_huxley1972_display110_1129
  set K : ℝ := (44 / ε ^ 2) ^ 44 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨C1 * K * 2, by positivity, ?_⟩
  intro α T Q hα hαε hT F hF
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := Real.rpow_nonneg (by positivity) _
  rcases F.eq_empty_or_nonempty with hemp | ⟨z0, hz0⟩
  · rw [hemp, Finset.sum_empty]
    positivity
  have hQ : 1 ≤ Q := by
    have h := (hF z0 hz0).1.2.1
    rw [(hF z0 hz0).2] at h
    simpa using h
  have hα1 : α ≤ 1 := by linarith
  -- pass to the finite set of zeta zeros
  have hinj : Set.InjOn (fun z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ => z.2.2) (F : Set _) := by
    intro z hz w hw h
    exact modulus_one_triple_ext1129 z w (hF z hz).2 (hF w hw).2 h
  have hsum : (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) =
      ∑ ρ ∈ F.image (fun z => z.2.2), (analyticOrderNatAt riemannZeta ρ : ℝ) := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [Lfun481_modulus_one1129 z (hF z hz).2]
  set T' : ℝ := max T 2 with hT'
  have hT'2 : 2 ≤ T' := le_max_right _ _
  have hTT' : T ≤ T' := le_max_left _ _
  have hT'le : T' ≤ 2 * T := max_le (by linarith) (by linarith)
  have hG : ∀ ρ ∈ F.image (fun z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ => z.2.2),
      riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T' := by
    intro ρ hρ
    rw [Finset.mem_image] at hρ
    obtain ⟨z, hz, rfl⟩ := hρ
    obtain ⟨⟨_, _, _, h0, h1, h2, h3⟩, hone⟩ := hF z hz
    rw [Lfun481_modulus_one1129 z hone] at h0
    exact ⟨h0, h1, h2, h3.trans hTT'⟩
  have key := hH α T' hα hα1 hT'2 _ hG
  rw [hsum]
  refine key.trans ?_
  have hT'1 : 1 ≤ T' := by linarith
  have hT'0 : 0 < T' := by linarith
  have hlog := log_pow44_le_rpow1129 ε hε T' hT'1
  have he : 2 * (1 - α) + ε ^ 2 ≤ (2 + ε) * (1 - α) := by nlinarith
  have he0 : 0 ≤ (2 + ε) * (1 - α) := by
    have : 0 ≤ 1 - α := by linarith
    positivity
  have he1 : (2 + ε) * (1 - α) ≤ 1 := by nlinarith
  have hA : T' ^ (2 * (1 - α)) * Real.log T' ^ 44 ≤ K * T' ^ ((2 + ε) * (1 - α)) := by
    calc T' ^ (2 * (1 - α)) * Real.log T' ^ 44
        ≤ T' ^ (2 * (1 - α)) * (K * T' ^ (ε ^ 2)) :=
          mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg hT'0.le _)
      _ = K * T' ^ (2 * (1 - α) + ε ^ 2) := by
          rw [Real.rpow_add hT'0]; ring
      _ ≤ K * T' ^ ((2 + ε) * (1 - α)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT'1 he) hK0
  have hbase : T' ≤ 2 * (Q ^ 2 * T) := by
    have hQ2 : 1 ≤ Q ^ 2 := one_le_pow₀ hQ
    have : T ≤ Q ^ 2 * T := le_mul_of_one_le_left (by linarith) hQ2
    linarith
  have hD : T' ^ ((2 + ε) * (1 - α)) ≤ 2 * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
    calc T' ^ ((2 + ε) * (1 - α))
        ≤ (2 * (Q ^ 2 * T)) ^ ((2 + ε) * (1 - α)) :=
          Real.rpow_le_rpow hT'0.le hbase he0
      _ = 2 ^ ((2 + ε) * (1 - α)) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 2 * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
          refine mul_le_mul_of_nonneg_right ?_ hB
          calc (2 : ℝ) ^ ((2 + ε) * (1 - α)) ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
            _ = 2 := Real.rpow_one 2
  calc C1 * T' ^ (2 * (1 - α)) * Real.log T' ^ 44
      = C1 * (T' ^ (2 * (1 - α)) * Real.log T' ^ 44) := by ring
    _ ≤ C1 * (K * T' ^ ((2 + ε) * (1 - α))) := mul_le_mul_of_nonneg_left hA hC1
    _ ≤ C1 * (K * (2 * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hK0) hC1
    _ = C1 * K * 2 * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by ring

/-- Jutila 1977 page 51, section 3, first sentence: the range `4/5 ≤ α < 1 - ε` of display 1.8,
assembled from Huxley 1972 display 1.10 for the zeta zeros with `α ≥ 5/6` and the narrower
residual cited to Jutila's reference 6. Same statement as `leaf_jutila_far_range1129`.
No `sorry` in this proof. -/
theorem leaf_jutila_far_range1129_split :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  obtain ⟨C1, hC1, h1⟩ := far_range_zeta_part1129 ε hε
  obtain ⟨C2, hC2, h2⟩ := leaf_jutila_far_range_residual1129 ε hε
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro α T Q hα hαε hT F hF
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := Real.rpow_nonneg (by positivity) _
  by_cases hlow : α < 5 / 6
  · have a := h2 α T Q hα hαε hT F (fun z hz => ⟨hF z hz, Or.inr hlow⟩)
    nlinarith
  · rw [not_lt] at hlow
    rw [← Finset.sum_filter_add_sum_filter_not F (fun z => z.1 = 1)]
    have a := h1 α T Q hlow hαε hT (F.filter (fun z => z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    have b := h2 α T Q hα hαε hT (F.filter (fun z => ¬ z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, Or.inl hz.2⟩)
    nlinarith

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.log_pow44_le_rpow1129
#print axioms LeanLab.LPZ2007.Lfun481_modulus_one1129
#print axioms LeanLab.LPZ2007.modulus_one_triple_ext1129
#print axioms LeanLab.LPZ2007.far_range_zeta_part1129
#print axioms LeanLab.LPZ2007.leaf_jutila_far_range1129_split
