/-
Split118SieveTwoHuxleyF: the MEDIUM LEAF leaf118TwoHB_mertens_riemann_unif of
Split118SieveTwoHuxleyE.lean split into its number theory and its real analysis, Cai 2002, P0044,
pages 603 to 604, display 4.13. ROUTE BURST S9 burst-20261210, KEEP GOING.
* leaf118TwoHF_cell, EASY: Mertens on cells, the sum of 1/p over primes p in [N^u, N^v) is
  log (v/u) up to η for large N, uniformly in b0 ≤ u ≤ v ≤ b1, from mertens2_block of
  AlmostPrimes/Decomp1528b.lean.
* leaf118TwoHF_riemann, MEDIUM: no prime in it; weighted points t_p in [b0, b1) whose mass on every
  cell [u, v) is log (v/u) up to η give, for F continuous on [a0, a1] × [b0, b1], a weighted sum of
  F (a, t_p) over t_p < β' at most the integral of F(a, b)/b over [b0, β'] plus δ, once η is small.
* huxF_rpow_le_iff and huxF_lt_rpow_iff, PROVED: N^u ≤ p iff u ≤ log p / log N, and the strict form.
* leaf118TwoHB_mertens_riemann_unif_of_split, PROVED from the two LEAFs: the exact statement.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split118SieveTwoHuxleyE

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Cai 2002 page 604, display 4.13, Mertens' second theorem on cells: for
0 < b0 ≤ b1 < 1 and η > 0, for large N and all b0 ≤ u ≤ v ≤ b1, the sum of 1/p over primes p in
[N^u, N^v) differs from log (v / u) by at most η.
Class EASY: mertens2_block of AlmostPrimes/Decomp1528b.lean with y just below N^u and x just
below N^v, the boundary primes contributing at most 2 N^(-b0). -/
theorem leaf118TwoHF_cell (b0 b1 : ℝ) (hb0 : 0 < b0) (hb1 : b1 < 1) (η : ℝ) (hη : 0 < η) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ u v : ℝ, b0 ≤ u → u ≤ v → v ≤ b1 →
      |∑ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u ≤ (p : ℝ) ∧
          (p : ℝ) < (N : ℝ) ^ v), 1 / (p : ℝ) - Real.log (v / u)| ≤ η := by
  obtain ⟨N1, hN1⟩ : ∃ N1 : ℕ,
      Real.exp (max (Real.log 2 / b0) (max (8 / (b0 * η)) (Real.log (8 / η) / b0))) < (N1 : ℝ) :=
    exists_nat_gt _
  refine ⟨N1 + 1, fun N hN u v hu huv hv => ?_⟩
  have hNgt : (N1 : ℝ) < (N : ℝ) := by
    have h1 : N1 + 1 ≤ N := hN
    exact_mod_cast (by omega : N1 < N)
  have hCpos : 0 < max (Real.log 2 / b0) (max (8 / (b0 * η)) (Real.log (8 / η) / b0)) :=
    lt_of_lt_of_le (div_pos (Real.log_pos one_lt_two) hb0) (le_max_left _ _)
  have hexp1 : (1 : ℝ) < Real.exp (max (Real.log 2 / b0) (max (8 / (b0 * η)) (Real.log (8 / η) / b0))) := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hCpos
  have hexplt : Real.exp (max (Real.log 2 / b0) (max (8 / (b0 * η)) (Real.log (8 / η) / b0))) <
      (N : ℝ) := lt_trans hN1 hNgt
  have hlogN : max (Real.log 2 / b0) (max (8 / (b0 * η)) (Real.log (8 / η) / b0)) ≤
      Real.log (N : ℝ) := by
    calc max (Real.log 2 / b0) (max (8 / (b0 * η)) (Real.log (8 / η) / b0))
        = Real.log (Real.exp (max (Real.log 2 / b0) (max (8 / (b0 * η)) (Real.log (8 / η) / b0)))) :=
          (Real.log_exp _).symm
      _ ≤ Real.log (N : ℝ) := le_of_lt (Real.log_lt_log (Real.exp_pos _) hexplt)
  have hlog2b : Real.log 2 / b0 ≤ Real.log (N : ℝ) := le_trans (le_max_left _ _) hlogN
  have hlog8 : 8 / (b0 * η) ≤ Real.log (N : ℝ) :=
    le_trans ((le_max_left _ _).trans (le_max_right _ _)) hlogN
  have hlog8' : Real.log (8 / η) / b0 ≤ Real.log (N : ℝ) :=
    le_trans ((le_max_right _ _).trans (le_max_right _ _)) hlogN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (Real.exp_pos _) hexplt
  have hN1le : (1 : ℝ) ≤ (N : ℝ) := le_of_lt (lt_trans hexp1 hexplt)
  have hlogNpos : 0 < Real.log (N : ℝ) :=
    lt_of_lt_of_le (div_pos (Real.log_pos one_lt_two) hb0)
      (le_trans (le_max_left _ _) hlogN)
  have hb0le1 : b0 ≤ 1 := le_trans hu (le_trans huv (le_trans hv (le_of_lt hb1)))
  have hu0 : 0 < u := lt_of_lt_of_le hb0 hu
  have hv0 : 0 < v := lt_of_lt_of_le hu0 huv
  have hv1 : v ≤ 1 := le_trans hv (le_of_lt hb1)
  set A : ℝ := (N : ℝ) ^ u with hA
  set B : ℝ := (N : ℝ) ^ v with hB
  have hApos : 0 < A := Real.rpow_pos_of_pos hNpos u
  have hBpos : 0 < B := Real.rpow_pos_of_pos hNpos v
  have hAleB : A ≤ B := Real.rpow_le_rpow_of_exponent_le hN1le huv
  have hlogA : Real.log A = u * Real.log (N : ℝ) := Real.log_rpow hNpos u
  have hlogB : Real.log B = v * Real.log (N : ℝ) := Real.log_rpow hNpos v
  have hBleN : B ≤ (N : ℝ) := by
    calc B = (N : ℝ) ^ v := hB
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1le hv1
      _ = (N : ℝ) := Real.rpow_one _
  have hb0mul : ∀ z : ℝ, z / b0 * b0 = z := by
    intro z; field_simp
  have hA2 : 2 ≤ A := by
    have h1 : (N : ℝ) ^ b0 ≤ A := by
      rw [hA]; exact Real.rpow_le_rpow_of_exponent_le hN1le hu
    have h2 : 2 ≤ (N : ℝ) ^ b0 := by
      rw [Real.rpow_def_of_pos hNpos, ← Real.exp_log (by norm_num : (0:ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      calc Real.log 2 = Real.log 2 / b0 * b0 := (hb0mul _).symm
        _ ≤ Real.log (N : ℝ) * b0 := by
            apply mul_le_mul_of_nonneg_right hlog2b hb0.le
        _ = Real.log (N : ℝ) * b0 := rfl
    linarith
  have hAge8 : 8 / η ≤ A := by
    have h1 : (N : ℝ) ^ b0 ≤ A := by
      rw [hA]; exact Real.rpow_le_rpow_of_exponent_le hN1le hu
    have h2 : 8 / η ≤ (N : ℝ) ^ b0 := by
      rw [Real.rpow_def_of_pos hNpos, ← Real.exp_log (by positivity : (0:ℝ) < 8 / η)]
      apply Real.exp_le_exp.mpr
      calc Real.log (8 / η) = Real.log (8 / η) / b0 * b0 := (hb0mul _).symm
        _ ≤ Real.log (N : ℝ) * b0 := by
            apply mul_le_mul_of_nonneg_right hlog8' hb0.le
        _ = Real.log (N : ℝ) * b0 := rfl
    linarith
  set T := (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ A ≤ (p : ℝ) ∧ (p : ℝ) < B) with hT
  set Bs := (Ioc ⌊A⌋₊ ⌊B⌋₊).filter Nat.Prime with hBs
  have hTsub : T ⊆ insert ⌊A⌋₊ Bs := by
    intro p hp
    rw [hT, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨-, hpprime, hpA, hpB⟩ := hp
    by_cases hlt : ⌊A⌋₊ < p
    · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlt, ?_⟩, hpprime⟩)
      exact Nat.le_floor (le_of_lt hpB)
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      have h1 : p ≤ ⌊A⌋₊ := not_lt.mp hlt
      have h2 : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hApos.le
      have h3 : (p : ℝ) ≤ (⌊A⌋₊ : ℝ) := by exact_mod_cast h1
      have h4 : (p : ℝ) = (⌊A⌋₊ : ℝ) := by linarith
      exact_mod_cast h4
  have hBsub : Bs ⊆ insert ⌊B⌋₊ T := by
    intro p hp
    rw [hBs, Finset.mem_filter, Finset.mem_Ioc] at hp
    obtain ⟨⟨hAp, hBp⟩, hpprime⟩ := hp
    by_cases hlt : (p : ℝ) < B
    · refine Finset.mem_insert_of_mem ?_
      rw [hT, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hpprime, ?_, hlt⟩
      · have h1 : (p : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast hBp
        have h2 : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hBpos.le
        have h3 : (p : ℝ) ≤ (N : ℝ) := by linarith
        have h4 : (p : ℝ) < (N : ℝ) + 1 := by linarith
        exact_mod_cast h4
      · have h1 : (⌊A⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by
          have h6 : ⌊A⌋₊ + 1 ≤ p := by omega
          exact_mod_cast h6
        have h2 := Nat.lt_floor_add_one A
        linarith
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      have h1 : B ≤ (p : ℝ) := not_lt.mp hlt
      have h2 : (p : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast hBp
      have h3 : (⌊B⌋₊ : ℝ) ≤ B := Nat.floor_le hBpos.le
      have h4 : (p : ℝ) = (⌊B⌋₊ : ℝ) := by linarith
      exact_mod_cast h4
  have hfloorA2 : (2 : ℝ) ≤ (⌊A⌋₊ : ℝ) := by
    have h : ((2 : ℕ) : ℝ) ≤ A := by push_cast; linarith
    have := Nat.le_floor h
    exact_mod_cast this
  have hsumT : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ Bs, (1 : ℝ) / (p : ℝ) + 1 / (⌊A⌋₊ : ℝ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hTsub
      (fun i _ _ => div_nonneg zero_le_one (Nat.cast_nonneg i))
    have h2 : ∑ p ∈ insert ⌊A⌋₊ Bs, (1 : ℝ) / (p : ℝ) =
        1 / (⌊A⌋₊ : ℝ) + ∑ p ∈ Bs, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_insert (by
        rw [hBs, Finset.mem_filter, Finset.mem_Ioc]
        rintro ⟨⟨h3, -⟩, -⟩
        exact absurd h3 (lt_irrefl _))
    linarith
  have hfloorBA : 1 / (⌊B⌋₊ : ℝ) ≤ 1 / (⌊A⌋₊ : ℝ) := by
    have h1 : (⌊A⌋₊ : ℝ) ≤ (⌊B⌋₊ : ℝ) := by
      have := Nat.floor_mono hAleB
      exact_mod_cast this
    have h2 : 0 < (⌊A⌋₊ : ℝ) := by linarith
    exact one_div_le_one_div_of_le h2 h1
  have hsumB : ∑ p ∈ Bs, (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ T, (1 : ℝ) / (p : ℝ) + 1 / (⌊A⌋₊ : ℝ) := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ)) hBsub
      (fun i _ _ => div_nonneg zero_le_one (Nat.cast_nonneg i))
    by_cases hmem : ⌊B⌋₊ ∈ T
    · rw [Finset.insert_eq_of_mem hmem] at h1
      have h2 : (0 : ℝ) ≤ 1 / (⌊A⌋₊ : ℝ) := by
        apply div_nonneg zero_le_one
        have : (0 : ℝ) < (⌊A⌋₊ : ℝ) := by linarith
        linarith
      linarith
    · rw [Finset.sum_insert hmem] at h1
      linarith [hfloorBA]
  -- the Mertens block bound
  have hblk := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block (x := B) (y := A) hA2 hAleB
  have hlogAB : Real.log (Real.log B) - Real.log (Real.log A) = Real.log (v / u) := by
    have h2 : Real.log (v * Real.log (N : ℝ)) = Real.log v + Real.log (Real.log (N : ℝ)) :=
      Real.log_mul (ne_of_gt hv0) (ne_of_gt hlogNpos)
    have h3 : Real.log (u * Real.log (N : ℝ)) = Real.log u + Real.log (Real.log (N : ℝ)) :=
      Real.log_mul (ne_of_gt hu0) (ne_of_gt hlogNpos)
    have h4 : Real.log (v / u) = Real.log v - Real.log u :=
      Real.log_div (ne_of_gt hv0) (ne_of_gt hu0)
    rw [hlogA, hlogB, h2, h3, h4]
    ring
  have hblock : |∑ p ∈ Bs, (1 : ℝ) / (p : ℝ) - Real.log (v / u)| ≤ 4 / Real.log A := by
    rw [← hBs, hlogAB] at hblk
    exact hblk
  -- error bounds
  have hlogApos : 0 < Real.log A := by rw [hlogA]; exact mul_pos hu0 hlogNpos
  have herr1 : 4 / Real.log A ≤ η / 2 := by
    have h1 : 8 / η ≤ Real.log A := by
      rw [hlogA]
      have h2 : b0 * Real.log (N : ℝ) ≤ u * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right hu hlogNpos.le
      have h3 : b0 * (8 / (b0 * η)) ≤ b0 * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_left hlog8 hb0.le
      have h4 : b0 * (8 / (b0 * η)) = 8 / η := by field_simp
      linarith
    have h5 : 4 / Real.log A ≤ 4 / (8 / η) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity : (0:ℝ) < 8 / η) h1
    have h6 : 4 / (8 / η) = η / 2 := by
      field_simp
      ring
    linarith
  have hfloor : 1 / (⌊A⌋₊ : ℝ) ≤ η / 2 := by
    have h5 : (⌊A⌋₊ : ℝ) > A - 1 := by
      have h6 := Nat.lt_floor_add_one A
      linarith
    rcases le_total η 4 with h4 | h4
    · have h7 : 1 ≤ 4 / η := (le_div_iff₀ hη).mpr (by linarith)
      have hge : 4 / η ≤ (⌊A⌋₊ : ℝ) := by
        rw [div_le_iff₀ hη]
        have h8 : (8 : ℝ) ≤ A * η := by
          have h9 : 8 / η ≤ A := hAge8
          rw [div_le_iff₀ hη] at h9
          linarith
        have h10 : (A - 1) * η < (⌊A⌋₊ : ℝ) * η := by
          apply mul_lt_mul_of_pos_right _ hη
          linarith
        nlinarith [h8, h10, h4]
      have h6 : 0 < 4 / η := by positivity
      calc 1 / (⌊A⌋₊ : ℝ) ≤ 1 / (4 / η) := one_div_le_one_div_of_le h6 hge
        _ = η / 4 := by field_simp
        _ ≤ η / 2 := by linarith
    · have hge : (2 : ℝ) ≤ (⌊A⌋₊ : ℝ) := by linarith
      calc 1 / (⌊A⌋₊ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hge
        _ ≤ η / 2 := by linarith
  -- finish
  have hsub : |∑ p ∈ T, (1 : ℝ) / (p : ℝ) - ∑ p ∈ Bs, (1 : ℝ) / (p : ℝ)| ≤ 1 / (⌊A⌋₊ : ℝ) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsplit : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) - Real.log (v / u) =
      (∑ p ∈ T, (1 : ℝ) / (p : ℝ) - ∑ p ∈ Bs, (1 : ℝ) / (p : ℝ)) +
      (∑ p ∈ Bs, (1 : ℝ) / (p : ℝ) - Real.log (v / u)) := by ring
  rw [hsplit]
  calc |(∑ p ∈ T, (1 : ℝ) / (p : ℝ) - ∑ p ∈ Bs, (1 : ℝ) / (p : ℝ)) +
        (∑ p ∈ Bs, (1 : ℝ) / (p : ℝ) - Real.log (v / u))|
      ≤ |∑ p ∈ T, (1 : ℝ) / (p : ℝ) - ∑ p ∈ Bs, (1 : ℝ) / (p : ℝ)| +
        |∑ p ∈ Bs, (1 : ℝ) / (p : ℝ) - Real.log (v / u)| := abs_add_le _ _
    _ ≤ 1 / (⌊A⌋₊ : ℝ) + 4 / Real.log A := by linarith
    _ ≤ η := by linarith




/-- Uniform continuity of `F` on the compact box, in the `b`-variable alone. -/
private lemma huxF_uniform (F : ℝ × ℝ → ℝ) (a0 a1 b0 b1 : ℝ)
    (hF : ContinuousOn F (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1)) :
    ∀ ε > 0, ∃ ρ > 0, ∀ a ∈ Set.Icc a0 a1, ∀ b ∈ Set.Icc b0 b1,
      ∀ b' ∈ Set.Icc b0 b1, |b - b'| ≤ ρ → |F (a, b) - F (a, b')| ≤ ε := by
  intro ε hε
  have hK : IsCompact (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1) := isCompact_Icc.prod isCompact_Icc
  have hu : UniformContinuousOn F (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1) :=
    hK.uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff_le] at hu
  obtain ⟨ρ, hρ, H⟩ := hu ε hε
  refine ⟨ρ, hρ, ?_⟩
  intro a ha b hb b' hb' hbb
  have h1 : ((a, b) : ℝ × ℝ) ∈ Set.Icc a0 a1 ×ˢ Set.Icc b0 b1 := ⟨ha, hb⟩
  have h2 : ((a, b') : ℝ × ℝ) ∈ Set.Icc a0 a1 ×ˢ Set.Icc b0 b1 := ⟨ha, hb'⟩
  have hd : dist ((a, b) : ℝ × ℝ) (a, b') ≤ ρ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    exact hbb
  have := H (a, b) h1 (a, b') h2 hd
  rwa [Real.dist_eq] at this

/-- One cell of the Riemann sum: masses within `η` of `log (y/x)` give the upper bound by the
integral plus `2 ε log (y/x)` plus `η (A + ε)`. -/
private lemma huxF_cell_step (F : ℝ × ℝ → ℝ) (a x y A ε η : ℝ) (S : Finset ℕ) (t w : ℕ → ℝ)
    (hx0 : 0 < x) (hxy : x ≤ y) (hFx : |F (a, x)| ≤ A) (hε0 : 0 ≤ ε)
    (hmod : ∀ b ∈ Set.Icc x y, |F (a, b) - F (a, x)| ≤ ε)
    (hintf : IntervalIntegrable (fun b : ℝ => F (a, b) / b) MeasureTheory.volume x y)
    (hw : ∀ p ∈ S, 0 ≤ w p)
    (hmass : |(∑ p ∈ S.filter (fun p => x ≤ t p ∧ t p < y), w p) - Real.log (y / x)| ≤ η) :
    ∑ p ∈ S.filter (fun p => x ≤ t p ∧ t p < y), w p * F (a, t p) ≤
      (∫ b in x..y, F (a, b) / b) + 2 * ε * Real.log (y / x) + η * (A + ε) := by
  have hstep1 : ∑ p ∈ S.filter (fun p => x ≤ t p ∧ t p < y), w p * F (a, t p) ≤
      (F (a, x) + ε) * ∑ p ∈ S.filter (fun p => x ≤ t p ∧ t p < y), w p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum ?_
    intro p hp
    obtain ⟨hpS, hp1, hp2⟩ := Finset.mem_filter.mp hp
    have hb := (abs_le.mp (hmod (t p) ⟨hp1, le_of_lt hp2⟩)).2
    calc w p * F (a, t p) ≤ w p * (F (a, x) + ε) := mul_le_mul_of_nonneg_left (by linarith) (hw p hpS)
      _ = (F (a, x) + ε) * w p := by ring
  have hcell2 : (F (a, x) + ε) * ∑ p ∈ S.filter (fun p => x ≤ t p ∧ t p < y), w p ≤
      (F (a, x) + ε) * Real.log (y / x) + η * (A + ε) := by
    have hx' : |F (a, x) + ε| ≤ A + ε := by
      calc |F (a, x) + ε| ≤ |F (a, x)| + |ε| := abs_add_le _ _
        _ = |F (a, x)| + ε := by rw [abs_of_nonneg hε0]
        _ ≤ A + ε := by linarith
    have h0 : (0 : ℝ) ≤ A + ε := by nlinarith [abs_nonneg (F (a, x)), hFx, hε0]
    calc (F (a, x) + ε) * (∑ p ∈ S.filter (fun p => x ≤ t p ∧ t p < y), w p)
        = (F (a, x) + ε) * Real.log (y / x) +
          (F (a, x) + ε) * ((∑ p ∈ S.filter (fun p => x ≤ t p ∧ t p < y), w p) -
            Real.log (y / x)) := by ring
      _ ≤ (F (a, x) + ε) * Real.log (y / x) +
          |(F (a, x) + ε) * ((∑ p ∈ S.filter (fun p => x ≤ t p ∧ t p < y), w p) -
            Real.log (y / x))| := by
            linarith [le_abs_self ((F (a, x) + ε) * ((∑ p ∈ S.filter (fun p => x ≤ t p ∧ t p < y), w p) - Real.log (y / x)))]
      _ = (F (a, x) + ε) * Real.log (y / x) +
          |F (a, x) + ε| * |(∑ p ∈ S.filter (fun p => x ≤ t p ∧ t p < y), w p) - Real.log (y / x)| := by
            rw [abs_mul]
      _ ≤ (F (a, x) + ε) * Real.log (y / x) + (A + ε) * η := by
            linarith [mul_le_mul hx' hmass (abs_nonneg _) h0]
      _ = (F (a, x) + ε) * Real.log (y / x) + η * (A + ε) := by ring
  have hintc : IntervalIntegrable (fun b : ℝ => (F (a, x) - ε) / b) MeasureTheory.volume x y := by
    have h1 : ContinuousOn (fun b : ℝ => (F (a, x) - ε) / b) (Set.uIcc x y) := by
      rw [Set.uIcc_of_le hxy]
      refine ContinuousOn.div continuousOn_const continuousOn_id ?_
      intro b hb
      exact ne_of_gt (lt_of_lt_of_le hx0 hb.1)
    exact h1.intervalIntegrable
  have heq : (∫ b in x..y, (F (a, x) - ε) / b) = (F (a, x) - ε) * Real.log (y / x) := by
    have h1 : (∫ b in x..y, (F (a, x) - ε) / b) = ∫ b in x..y, (F (a, x) - ε) * b⁻¹ := by
      refine intervalIntegral.integral_congr ?_
      intro b _
      rw [div_eq_mul_inv]
    rw [h1, intervalIntegral.integral_const_mul, integral_inv_of_pos hx0 (lt_of_lt_of_le hx0 hxy)]
  have hmono : (∫ b in x..y, (F (a, x) - ε) / b) ≤ ∫ b in x..y, F (a, b) / b := by
    refine intervalIntegral.integral_mono_on (f := fun b : ℝ => (F (a, x) - ε) / b)
      (g := fun b : ℝ => F (a, b) / b) hxy hintc hintf ?_
    intro b hb
    have hb0 : 0 < b := lt_of_lt_of_le hx0 hb.1
    have hb' := (abs_le.mp (hmod b hb)).1
    exact div_le_div_of_nonneg_right (by linarith) hb0.le
  have hint : (F (a, x) + ε) * Real.log (y / x) ≤
      (∫ b in x..y, F (a, b) / b) + 2 * ε * Real.log (y / x) := by
    rw [heq] at hmono
    linarith
  linarith [hstep1, hcell2, hint]

/-- The index of the cell containing `β'`. -/
private lemma huxF_index {u : ℕ → ℝ} {m : ℕ} {β' : ℝ} (h0 : u 0 ≤ β') (hm : β' < u m) :
    ∃ k, k < m ∧ u k ≤ β' ∧ β' < u (k + 1) := by
  have hne : ∃ j, β' < u j := ⟨m, hm⟩
  have hk0 : 0 < Nat.find hne := by
    rcases Nat.eq_zero_or_pos (Nat.find hne) with h | h
    · exfalso
      have hspec := Nat.find_spec hne
      rw [h] at hspec
      linarith
    · exact h
  have hkpos : Nat.find hne - 1 + 1 = Nat.find hne := by omega
  refine ⟨Nat.find hne - 1, ?_, ?_, ?_⟩
  · have := Nat.find_min' hne hm
    omega
  · exact not_lt.mp (Nat.find_min hne (by omega))
  · rw [hkpos]
    exact Nat.find_spec hne

/-- LEAF: Cai 2002 page 604, display 4.13, the Riemann sum step with no prime in it: for F
continuous on [a0, a1] × [b0, b1], 0 < b0 < b1, and δ > 0 there is η > 0 such that for every
finite family of points t_p in [b0, b1) with weights w_p ≥ 0 whose mass on every cell [u, v),
b0 ≤ u ≤ v ≤ b1, is log (v / u) up to η, the sum of w_p F (a, t_p) over t_p < β' is at most the
integral of F(a, b)/b over [b0, β'] plus δ, for all a in [a0, a1] and β' in [b0, b1].
Class MEDIUM: a partition of [b0, b1] of mesh below the modulus of uniform continuity of F, and
upper Riemann sums for F(a, b)/b. -/
theorem leaf118TwoHF_riemann (F : ℝ × ℝ → ℝ) (a0 a1 b0 b1 : ℝ) (hb0 : 0 < b0) (hb01 : b0 < b1)
    (hF : ContinuousOn F (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ (S : Finset ℕ) (t w : ℕ → ℝ),
      (∀ p ∈ S, b0 ≤ t p ∧ t p < b1) → (∀ p ∈ S, 0 ≤ w p) →
      (∀ u v : ℝ, b0 ≤ u → u ≤ v → v ≤ b1 →
        |∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), w p - Real.log (v / u)| ≤ η) →
      ∀ a ∈ Set.Icc a0 a1, ∀ β' ∈ Set.Icc b0 b1,
        ∑ p ∈ S.filter (fun p => t p < β'), w p * F (a, t p) ≤
          (∫ b in b0..β', F (a, b) / b) + δ := by
  have hK : IsCompact (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨A0, hA0⟩ := hK.exists_bound_of_continuousOn hF
  let A : ℝ := max A0 0
  have hA0le : 0 ≤ A := le_max_right A0 0
  have hAle : ∀ a ∈ Set.Icc a0 a1, ∀ b ∈ Set.Icc b0 b1, |F (a, b)| ≤ A := by
    intro a ha b hb
    have h1 := hA0 (a, b) ⟨ha, hb⟩
    rw [Real.norm_eq_abs] at h1
    exact le_trans h1 (le_max_left A0 0)
  have hmod := huxF_uniform F a0 a1 b0 b1 hF
  have hLpos : 0 < Real.log (b1 / b0) := by
    apply Real.log_pos
    rw [lt_div_iff₀ hb0]; linarith
  let ε : ℝ := min 1 (δ / (8 * (Real.log (b1 / b0) + 1)))
  have hεpos : 0 < ε := lt_min one_pos (by positivity)
  have hεle1 : ε ≤ 1 := min_le_left 1 _
  have hεle : ε ≤ δ / (8 * (Real.log (b1 / b0) + 1)) := min_le_right 1 _
  have hεδ : 2 * ε * Real.log (b1 / b0) ≤ δ / 2 := by
    have hL1 : 0 < Real.log (b1 / b0) + 1 := by linarith
    have hmul : ε * (Real.log (b1 / b0) + 1) ≤ δ / 8 := by
      calc ε * (Real.log (b1 / b0) + 1)
          ≤ (δ / (8 * (Real.log (b1 / b0) + 1))) * (Real.log (b1 / b0) + 1) :=
            mul_le_mul_of_nonneg_right hεle hL1.le
        _ = δ / 8 := by field_simp
    nlinarith [hmul, hLpos, hεpos, hδ]
  obtain ⟨ρ, hρpos, hρ⟩ := hmod ε hεpos
  obtain ⟨n0, hn0⟩ := exists_nat_gt ((b1 - b0) / ρ)
  let m : ℕ := max n0 1
  have hmpos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right n0 1)
  have hmge : n0 ≤ m := le_max_left n0 1
  have hmesh : (b1 - b0) / (m : ℝ) ≤ ρ := by
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have h1 : (b1 - b0) / ρ < (n0 : ℝ) := hn0
    rw [div_lt_iff₀ hρpos] at h1
    have h2 : (n0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmge
    rw [div_le_iff₀ hm0]
    nlinarith
  let u : ℕ → ℝ := fun j => b0 + (b1 - b0) * (j : ℝ) / (m : ℝ)
  have hu0 : u 0 = b0 := by simp [u]
  have hum : u m = b1 := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
    simp only [u]
    field_simp
    ring
  have hstepu : ∀ j : ℕ, u (j + 1) - u j = (b1 - b0) / (m : ℝ) := by
    intro j
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hmpos)
    simp only [u]
    push_cast
    field_simp
    ring
  have hmonou : ∀ j j' : ℕ, j < j' → u j < u j' := by
    intro j j' hjj
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    have hj : (j : ℝ) < (j' : ℝ) := by exact_mod_cast hjj
    have h1 : (b1 - b0) * (j : ℝ) < (b1 - b0) * (j' : ℝ) := mul_lt_mul_of_pos_left hj (by linarith)
    simp only [u]
    have h2 := div_lt_div_of_pos_right h1 hm0
    linarith
  have hub : ∀ j ≤ m, b0 ≤ u j ∧ u j ≤ b1 := by
    intro j hj
    constructor
    · have h0 : 0 ≤ (b1 - b0) * (j : ℝ) / (m : ℝ) := by positivity
      simp only [u]; linarith
    · rcases lt_or_eq_of_le hj with h | h
      · have hh := hmonou j m h
        rw [hum] at hh; exact le_of_lt hh
      · rw [h, hum]
  let η : ℝ := δ / (4 * (((m : ℝ) + 1) * (A + 1) + 1))
  have hηpos : 0 < η := by
    apply div_pos hδ
    positivity
  have hηb : η * ((m : ℝ) + 1) * (A + ε) ≤ δ / 2 := by
    have hPK : (0 : ℝ) < 4 * (((m : ℝ) + 1) * (A + 1) + 1) := by positivity
    have hstep1 : η * ((m : ℝ) + 1) * (A + ε) ≤ η * ((m : ℝ) + 1) * (A + 1) := by
      have h0 : 0 ≤ η * ((m : ℝ) + 1) := by positivity
      have h1 : 0 ≤ 1 - ε := by linarith
      nlinarith [mul_nonneg h0 h1, hA0le]
    have hstep2 : η * ((m : ℝ) + 1) * (A + 1) ≤ δ / 2 := by
      have hexp : η * ((m : ℝ) + 1) * (A + 1) =
          δ * (((m : ℝ) + 1) * (A + 1)) / (4 * (((m : ℝ) + 1) * (A + 1) + 1)) := by
        simp only [η]; field_simp
      rw [hexp, div_le_iff₀ hPK]
      nlinarith
    linarith
  refine ⟨η, hηpos, ?_⟩
  intro S t w hpts hw hmass a ha β' hβ'
  have hintI : ∀ x y : ℝ, b0 ≤ x → y ≤ b1 → x ≤ y →
      IntervalIntegrable (fun b : ℝ => F (a, b) / b) MeasureTheory.volume x y := by
    intro x y hx hy hxy
    have hcont : ContinuousOn (fun b : ℝ => F (a, b) / b) (Set.uIcc x y) := by
      rw [Set.uIcc_of_le hxy]
      have h1 : ContinuousOn (fun b : ℝ => F (a, b)) (Set.Icc x y) :=
        hF.comp (by fun_prop : ContinuousOn (fun b : ℝ => ((a, b) : ℝ × ℝ)) (Set.Icc x y))
          (fun b hb => ⟨ha, ⟨le_trans hx hb.1, le_trans hb.2 hy⟩⟩)
      exact h1.div continuousOn_id (fun b hb => ne_of_gt (lt_of_lt_of_le hb0 (le_trans hx hb.1)))
    exact hcont.intervalIntegrable
  have hmodcell : ∀ x y : ℝ, b0 ≤ x → y ≤ b1 → y - x ≤ ρ → x ≤ y →
      ∀ b ∈ Set.Icc x y, |F (a, b) - F (a, x)| ≤ ε := by
    intro x y hx hy hρ' hxy b hb
    have hd : |b - x| ≤ ρ := by
      rw [abs_of_nonneg (by linarith [hb.1])]; linarith [hb.2]
    exact hρ a ha b ⟨le_trans hx hb.1, le_trans hb.2 hy⟩ x ⟨hx, le_trans hxy hy⟩ hd
  have key : ∀ n : ℕ, n ≤ m →
      ∑ p ∈ S.filter (fun p => t p < u n), w p * F (a, t p) ≤
        (∫ b in b0..u n, F (a, b) / b) + 2 * ε * Real.log (u n / b0) +
          η * (n : ℝ) * (A + ε) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hempty : S.filter (fun p => t p < u 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p hp
        rw [hu0]
        exact not_lt.mpr (hpts p hp).1
      rw [hempty, hu0]
      have h1 : b0 / b0 = 1 := div_self (ne_of_gt hb0)
      rw [h1, Real.log_one]
      simp
    | succ n ih =>
      intro hn1
      have hnm : n < m := by omega
      have hn : n ≤ m := by omega
      have ih' := ih hn
      have hone : (S.filter (fun p => t p < u (n + 1))).filter (fun p => t p < u n) =
          S.filter (fun p => t p < u n) := by
        rw [Finset.filter_filter]
        refine Finset.filter_congr ?_
        intro p hp
        exact ⟨fun h => h.2,
          fun h => ⟨lt_of_lt_of_le h (le_of_lt (hmonou n (n + 1) (by omega))), h⟩⟩
      have htwo : (S.filter (fun p => t p < u (n + 1))).filter (fun p => ¬ t p < u n) =
          S.filter (fun p => u n ≤ t p ∧ t p < u (n + 1)) := by
        rw [Finset.filter_filter]
        refine Finset.filter_congr ?_
        intro p hp
        exact ⟨fun h => ⟨not_lt.mp h.2, h.1⟩, fun h => ⟨h.2, not_lt.mpr h.1⟩⟩
      have hsplit := Finset.sum_filter_add_sum_filter_not
        (s := S.filter (fun p => t p < u (n + 1))) (p := fun p => t p < u n)
        (f := fun p => w p * F (a, t p))
      rw [← hsplit, hone, htwo]
      have hcell : ∑ p ∈ S.filter (fun p => u n ≤ t p ∧ t p < u (n + 1)), w p * F (a, t p) ≤
          (∫ b in u n..u (n + 1), F (a, b) / b) + 2 * ε * Real.log (u (n + 1) / u n) +
            η * (A + ε) := by
        refine huxF_cell_step F a (u n) (u (n + 1)) A ε η S t w ?_ ?_ ?_ hεpos.le ?_ ?_ hw ?_
        · exact lt_of_lt_of_le hb0 (hub n hn).1
        · exact le_of_lt (hmonou n (n + 1) (by omega))
        · exact hAle a ha (u n) (hub n hn)
        · exact hmodcell (u n) (u (n + 1)) (hub n hn).1 (hub (n + 1) (by omega)).2
            (by rw [hstepu n]; exact hmesh) (le_of_lt (hmonou n (n + 1) (by omega)))
        · exact hintI (u n) (u (n + 1)) (hub n hn).1 (hub (n + 1) (by omega)).2
            (le_of_lt (hmonou n (n + 1) (by omega)))
        · exact hmass (u n) (u (n + 1)) (hub n hn).1
            (le_of_lt (hmonou n (n + 1) (by omega))) (hub (n + 1) (by omega)).2
      have hIntAdd : (∫ b in b0..u n, F (a, b) / b) + (∫ b in u n..u (n + 1), F (a, b) / b) =
          ∫ b in b0..u (n + 1), F (a, b) / b :=
        intervalIntegral.integral_add_adjacent_intervals
          (hintI b0 (u n) (le_refl b0) (hub n hn).2 (hub n hn).1)
          (hintI (u n) (u (n + 1)) (hub n hn).1 (hub (n + 1) (by omega)).2
            (le_of_lt (hmonou n (n + 1) (by omega))))
      have hLogAdd : 2 * ε * Real.log (u (n + 1) / b0) =
          2 * ε * Real.log (u n / b0) + 2 * ε * Real.log (u (n + 1) / u n) := by
        have h1 : u n ≠ 0 := ne_of_gt (lt_of_lt_of_le hb0 (hub n hn).1)
        have h2 : u (n + 1) ≠ 0 := ne_of_gt (lt_of_lt_of_le hb0 (hub (n + 1) (by omega)).1)
        have h3 : b0 ≠ 0 := ne_of_gt hb0
        have e1 : u (n + 1) / b0 = (u (n + 1) / u n) * (u n / b0) := by
          field_simp
        rw [e1, Real.log_mul (by positivity) (by positivity)]
        ring
      have hEtaAdd : η * ((n : ℝ) + 1) * (A + ε) = η * (n : ℝ) * (A + ε) + η * (A + ε) := by
        ring
      have hncast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [hncast, hEtaAdd]
      linarith [ih', hcell, hIntAdd, hLogAdd]
  have key2 : ∑ p ∈ S.filter (fun p => t p < β'), w p * F (a, t p) ≤
      (∫ b in b0..β', F (a, b) / b) + 2 * ε * Real.log (β' / b0) +
        η * ((m : ℝ) + 1) * (A + ε) := by
    rcases lt_or_eq_of_le hβ'.2 with hlt | heq
    · obtain ⟨k, hkm, hk1, hk2⟩ :=
        huxF_index (u := u) (m := m) (β' := β') (by rw [hu0]; exact hβ'.1) (by rw [hum]; exact hlt)
      have hkeyk := key k (le_of_lt hkm)
      have hs := Finset.sum_filter_add_sum_filter_not (s := S.filter (fun p => t p < β'))
        (p := fun p => t p < u k) (f := fun p => w p * F (a, t p))
      have hone : (S.filter (fun p => t p < β')).filter (fun p => t p < u k) =
          S.filter (fun p => t p < u k) := by
        rw [Finset.filter_filter]
        refine Finset.filter_congr ?_
        intro p hp
        exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h hk1, h⟩⟩
      have htwo : (S.filter (fun p => t p < β')).filter (fun p => ¬ t p < u k) =
          S.filter (fun p => u k ≤ t p ∧ t p < β') := by
        rw [Finset.filter_filter]
        refine Finset.filter_congr ?_
        intro p hp
        exact ⟨fun h => ⟨not_lt.mp h.2, h.1⟩, fun h => ⟨h.2, not_lt.mpr h.1⟩⟩
      rw [← hs, hone, htwo]
      have hcell : ∑ p ∈ S.filter (fun p => u k ≤ t p ∧ t p < β'), w p * F (a, t p) ≤
          (∫ b in u k..β', F (a, b) / b) + 2 * ε * Real.log (β' / u k) + η * (A + ε) := by
        refine huxF_cell_step F a (u k) β' A ε η S t w ?_ ?_ ?_ hεpos.le ?_ ?_ hw ?_
        · exact lt_of_lt_of_le hb0 (hub k (le_of_lt hkm)).1
        · exact hk1
        · exact hAle a ha (u k) (hub k (le_of_lt hkm))
        · exact hmodcell (u k) β' (hub k (le_of_lt hkm)).1 hβ'.2
            (by linarith [hk2, hstepu k, hmesh]) hk1
        · exact hintI (u k) β' (hub k (le_of_lt hkm)).1 hβ'.2 hk1
        · exact hmass (u k) β' (hub k (le_of_lt hkm)).1 hk1 hβ'.2
      have hIntAdd : (∫ b in b0..u k, F (a, b) / b) + (∫ b in u k..β', F (a, b) / b) =
          ∫ b in b0..β', F (a, b) / b :=
        intervalIntegral.integral_add_adjacent_intervals
          (hintI b0 (u k) (le_refl b0) (hub k (le_of_lt hkm)).2 (hub k (le_of_lt hkm)).1)
          (hintI (u k) β' (hub k (le_of_lt hkm)).1 hβ'.2 hk1)
      have hLogAdd : 2 * ε * Real.log (β' / b0) =
          2 * ε * Real.log (u k / b0) + 2 * ε * Real.log (β' / u k) := by
        have h1 : u k ≠ 0 := ne_of_gt (lt_of_lt_of_le hb0 (hub k (le_of_lt hkm)).1)
        have h2 : β' ≠ 0 := ne_of_gt (lt_of_lt_of_le hb0 hβ'.1)
        have h3 : b0 ≠ 0 := ne_of_gt hb0
        have e1 : β' / b0 = (β' / u k) * (u k / b0) := by
          field_simp
        rw [e1, Real.log_mul (div_ne_zero h2 h1) (div_ne_zero h1 h3)]
        ring
      have heta : η * (k : ℝ) * (A + ε) + η * (A + ε) ≤ η * ((m : ℝ) + 1) * (A + ε) := by
        have h0 : 0 ≤ η * (A + ε) := by positivity
        have h1 : ((k : ℝ) + 1) * (η * (A + ε)) ≤ ((m : ℝ) + 1) * (η * (A + ε)) := by
          apply mul_le_mul_of_nonneg_right _ h0
          have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_of_lt hkm
          linarith
        nlinarith [h1]
      linarith [hkeyk, hcell, hIntAdd, hLogAdd, heta]
    · rw [heq, ← hum]
      have hk := key m le_rfl
      have h0 : 0 ≤ η * (A + ε) := by positivity
      have heta : η * (m : ℝ) * (A + ε) ≤ η * ((m : ℝ) + 1) * (A + ε) := by nlinarith [h0]
      linarith [hk, heta]
  have hlogβ : 2 * ε * Real.log (β' / b0) ≤ δ / 2 := by
    have h1 : Real.log (β' / b0) ≤ Real.log (b1 / b0) := by
      apply Real.log_le_log (by apply div_pos _ hb0; linarith [hβ'.1])
      exact (div_le_div_iff_of_pos_right hb0).mpr hβ'.2
    have h2 : 0 ≤ 2 * ε := by linarith [hεpos]
    nlinarith [hεδ, h1, h2]
  linarith [key2, hlogβ, hηb]


/-- N^u ≤ p iff u ≤ log p / log N, for N ≥ 2 and p > 0. PROVED. -/
theorem huxF_rpow_le_iff (N p : ℕ) (hN : 2 ≤ N) (hp : 0 < p) (u : ℝ) :
    (N : ℝ) ^ u ≤ (p : ℝ) ↔ u ≤ Real.log p / Real.log N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [← Real.log_le_log_iff (by positivity) hp0, Real.log_rpow hN0, le_div_iff₀ hL]

/-- p < N^v iff log p / log N < v, for N ≥ 2 and p > 0. PROVED. -/
theorem huxF_lt_rpow_iff (N p : ℕ) (hN : 2 ≤ N) (hp : 0 < p) (v : ℝ) :
    (p : ℝ) < (N : ℝ) ^ v ↔ Real.log p / Real.log N < v := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [← Real.log_lt_log_iff hp0 (by positivity), Real.log_rpow hN0, div_lt_iff₀ hL]

/-- The exact statement of leaf118TwoHB_mertens_riemann_unif, PROVED from leaf118TwoHF_cell and
leaf118TwoHF_riemann with S the primes in [N^b0, N^b1), t_p = log p / log N and w_p = 1/p. -/
theorem leaf118TwoHB_mertens_riemann_unif_of_split (F : ℝ × ℝ → ℝ) (a0 a1 b0 b1 : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 < b1) (hb1 : b1 < 1)
    (hF : ContinuousOn F (Set.Icc a0 a1 ×ˢ Set.Icc b0 b1)) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ a ∈ Set.Icc a0 a1, ∀ β' ∈ Set.Icc b0 b1,
      ∑ p ∈ (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ b0 ≤ (p : ℝ) ∧
          (p : ℝ) < (N : ℝ) ^ β'),
        (1 / (p : ℝ)) * F (a, Real.log p / Real.log N) ≤ (∫ b in b0..β', F (a, b) / b) + δ := by
  obtain ⟨η, hη, hR⟩ := leaf118TwoHF_riemann F a0 a1 b0 b1 hb0 hb01 hF δ hδ
  obtain ⟨N1, hC⟩ := leaf118TwoHF_cell b0 b1 hb0 hb1 η hη
  refine ⟨max N1 2, fun N hN a ha β' hβ' => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  set S := (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ b0 ≤ (p : ℝ) ∧
    (p : ℝ) < (N : ℝ) ^ b1) with hS
  set t : ℕ → ℝ := fun p => Real.log p / Real.log N with ht
  have hcell : ∀ u v : ℝ, b0 ≤ u → u ≤ v → v ≤ b1 →
      S.filter (fun p => u ≤ t p ∧ t p < v) =
        (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ u ≤ (p : ℝ) ∧
          (p : ℝ) < (N : ℝ) ^ v) := by
    intro u v hu huv hv
    ext p
    simp only [hS, ht, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hr, hpr, h0, h1⟩, hu', hv'⟩
      exact ⟨hr, hpr, (huxF_rpow_le_iff N p hN2 hpr.pos u).mpr hu',
        (huxF_lt_rpow_iff N p hN2 hpr.pos v).mpr hv'⟩
    · rintro ⟨hr, hpr, hu', hv'⟩
      have hu'' := (huxF_rpow_le_iff N p hN2 hpr.pos u).mp hu'
      have hv'' := (huxF_lt_rpow_iff N p hN2 hpr.pos v).mp hv'
      exact ⟨⟨hr, hpr, (huxF_rpow_le_iff N p hN2 hpr.pos b0).mpr (le_trans hu hu''),
        (huxF_lt_rpow_iff N p hN2 hpr.pos b1).mpr (lt_of_lt_of_le hv'' hv)⟩, hu'', hv''⟩
  have hpts : ∀ p ∈ S, b0 ≤ t p ∧ t p < b1 := by
    intro p hp
    obtain ⟨_, hpr, h0, h1⟩ := Finset.mem_filter.mp hp
    exact ⟨(huxF_rpow_le_iff N p hN2 hpr.pos b0).mp h0, (huxF_lt_rpow_iff N p hN2 hpr.pos b1).mp h1⟩
  have hw : ∀ p ∈ S, 0 ≤ (fun p : ℕ => 1 / (p : ℝ)) p := fun p _ => by positivity
  have hmass : ∀ u v : ℝ, b0 ≤ u → u ≤ v → v ≤ b1 →
      |∑ p ∈ S.filter (fun p => u ≤ t p ∧ t p < v), (fun p : ℕ => 1 / (p : ℝ)) p -
        Real.log (v / u)| ≤ η := by
    intro u v hu huv hv
    rw [hcell u v hu huv hv]
    exact hC N hN1 u v hu huv hv
  have key := hR S t (fun p => 1 / (p : ℝ)) hpts hw hmass a ha β' hβ'
  have hfil : S.filter (fun p => t p < β') =
      (range (N + 1)).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ b0 ≤ (p : ℝ) ∧
        (p : ℝ) < (N : ℝ) ^ β') := by
    have := hcell b0 β' le_rfl hβ'.1 hβ'.2
    rw [← this]
    apply Finset.filter_congr
    intro p hp
    exact ⟨fun h => ⟨(hpts p hp).1, h⟩, fun h => h.2⟩
  rw [← hfil]
  exact key

/-- Check, not a new statement: same type as the LEAF of Split118SieveTwoHuxleyE.lean. -/
example : (type_of% @leaf118TwoHB_mertens_riemann_unif) =
    (type_of% @leaf118TwoHB_mertens_riemann_unif_of_split) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.huxF_rpow_le_iff
#print axioms LeanLab.Cai2002.huxF_lt_rpow_iff
#print axioms LeanLab.Cai2002.leaf118TwoHB_mertens_riemann_unif_of_split
