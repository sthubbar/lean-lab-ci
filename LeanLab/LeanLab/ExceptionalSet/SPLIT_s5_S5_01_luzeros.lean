/-
Split of Feed1122WindowCount.leaf_lu_major_and_mass39. Cloud unit S5-01.
P0095 W. C. Lu, Exceptional set of Goldbach number, Journal of Number Theory 130, 2010.

The companion module defines the labelled Dirichlet zeros and the small exception predicate.
The display 39 proof reduces the total mass to the cited log-free density estimate on page 2369.
The display 84 and 85 proofs reduce the bounds to estimates for the three major arc components
on the existing Lemma 1 window. These components are Lu's displays 24 to 26 on page 2365.
The small exception assembly uses the proved Siegel gap and the exceptional power deficit.

mass39_luFamily transfers the display 39 bound to every fixed cutoff.
leaf_lu_major_and_mass39_of_leaves combines the two major arc cases conditional on the three leaves.
Both cases retain the term D6 of display 63. Lu bounds its sum of squares in display 86.

AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.Feed1122LeafWindowCount
import LeanLab.ExceptionalSet.SPLIT_SPLIT_s5_S5_01_luzeros_812

namespace LeanLab.ExceptionalSet.SplitS5LuZeros
open LeanLab.ExceptionalSet
open LeanLab.ExceptionalSet.Lu2010Assembly
open LeanLab.ExceptionalSet.Lu2010Formula63
open LeanLab.ExceptionalSet.Lu2010Main63
open LeanLab.ExceptionalSet.Lu2010ZeroIntegral

attribute [local instance] Classical.propDecidable

/-- LEAF: Lu 2010, p. 2369 display (39), `Σ_{q ≤ P} W₀(q, 4πN/(qQ), N) ≪ 1`. HARD.
From the zero density estimates (37) and (38) of Huxley and Jutila by the usual method.
Stated with the finiteness of the zero set, which is true and which the sum needs. -/
theorem leaf_mass39_display :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (luZeroSet (height39 N) N).Finite ∧
      ∑ x ∈ luFamilyH height39 N, weight N x.rho ≤ C := by
  refine leaf_mass39_of_density38 (luFamilyH height39) ?_ ?_
  · intro N hN x hx
    simpa [luFamilyH, leaf_mass39_finite hN] using hx
  · -- Lu 2010, page 2369, cited log-free density estimate in display 38.
    sorry

/-- LEAF: Lu 2010, p. 2391 display (84), the case without an exceptional zero or with
`λ̃ > (log log log N)^-1`. HARD.
For every large cutoff `M`, the major arc integral exceeds
`S(k)(b-a)d((log log log N)^-1 + O((log log N)^-1/2)) - |D₆(k)|` on the window, with `D₆` the
printed expression (63) for Lu's zero family.  Lu derives it from (27), (29), (83) and the
bounds for `D₄` of Section 10.  The `O` constant may be enlarged, hence the `∀ Cerr ≥ Cerr0`. -/
theorem leaf_major84_noexc :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ Cerr0 : ℝ, ∀ Cerr : ℝ, Cerr0 ≤ Cerr → ∃ N0 : ℕ,
      ∀ N : ℕ, N0 ≤ N → ¬ SmallExc N → ∀ k ∈ Win N, Even k →
        LeanLab.ExceptionalSet.BG2026.Sing k * (bb N - aa N) * dd N *
          ((Real.log (Real.log (Real.log N)))⁻¹ - Cerr * (Real.log (Real.log N)) ^ (-(1 / 2) : ℝ))
          - ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖ < (Lu2010Arcs.D1c N k).re := by
  refine leaf_major84_of_components Lu2010Arcs.D1c majorD3 majorD4 majorD5
    (fun M N k => Lu2010Eq63.printed63 N (luFamily M N) M k) leaf_major_decomposition ?_
  -- Lu page 2366 display 29, page 2391 display 83 and the three D4 bounds
    -- immediately before display 84.
  sorry

/-- LEAF: Lu 2010, p. 2392 display (85), the case `λ̃ ≤ (log log log N)^-1`. HARD.
For every large cutoff `M` there is `c₁ > 0`, from Siegel's theorem, with
`D₁(k) ≥ S(k)(b-a)d c₁ P^-0.00001 log P (2c^-1 + O((log log log N)^-0.1)) - |D₆(k)|` on the
window.  Lu derives it from Lemma 35, (64), (27), (29), Jutila's density estimate and (38). -/
theorem leaf_major85_exc :
    ∃ M0 : ℝ, ∀ M : ℝ, M0 ≤ M → ∃ c1 : ℝ, 0 < c1 ∧ ∃ Cerr0 : ℝ, ∀ Cerr : ℝ, Cerr0 ≤ Cerr →
      ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → SmallExc N → ∀ k ∈ Win N, Even k →
        LeanLab.ExceptionalSet.BG2026.Sing k * (bb N - aa N) * dd N * c1 * PP N ^ (-0.00001 : ℝ) *
          Real.log (PP N) * (2 * c⁻¹ - Cerr * (Real.log (Real.log (Real.log N))) ^ (-0.1 : ℝ))
          - ‖Lu2010Eq63.printed63 N (luFamily M N) M k‖ ≤ (Lu2010Arcs.D1c N k).re := by
  refine leaf_major85_of_components Lu2010Arcs.D1c majorD3 majorD4 majorD5
    (fun M N k => Lu2010Eq63.printed63 N (luFamily M N) M k) leaf_major_decomposition ?_
  -- Lu page 2392 combines Lemma 35 and display 64 with Li page 479 display 4.10
    -- and the hybrid density estimates. The component error must retain the zero gap.
  sorry

/-- For `1 ≤ q ≤ P` and `N ≥ 1`, `N^0.1285 ≤ 4πN/(qQ)`. -/
theorem rpow_le_height39 {N q : ℕ} (hN : 1 ≤ N) (hq : 1 ≤ q) (hqP : (q : ℝ) ≤ PP N) :
    (N : ℝ) ^ (0.1285 : ℝ) ≤ height39 N q := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  unfold height39
  have hpos : 0 < (q : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) := by positivity
  rw [le_div_iff₀ hpos]
  have h1 : (q : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ c * (N : ℝ) ^ (3 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right hqP (by positivity)
  have h2 : (N : ℝ) ^ (0.1285 : ℝ) * ((N : ℝ) ^ c * (N : ℝ) ^ (3 / 4 : ℝ)) = N := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    unfold c
    norm_num
  have h3 : (N : ℝ) ≤ 4 * Real.pi * N := by
    have : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  calc (N : ℝ) ^ (0.1285 : ℝ) * ((q : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ))
      ≤ (N : ℝ) ^ (0.1285 : ℝ) * ((N : ℝ) ^ c * (N : ℝ) ^ (3 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = N := h2
    _ ≤ 4 * Real.pi * N := h3

/-- Display (39) gives `Mass39` for Lu's family with any constant cutoff `M`: for large `N` the
cutoff is below every height `4πN/(qQ)`, `q ≤ P`, and the weights `N^(β-1)` are nonnegative. -/
theorem mass39_luFamily (h39 : ∃ C : ℝ, 0 ≤ C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (luZeroSet (height39 N) N).Finite ∧
      ∑ x ∈ luFamilyH height39 N, weight N x.rho ≤ C) (M : ℝ) :
    Mass39 (luFamily M) := by
  obtain ⟨C, hC0, N0, h⟩ := h39
  have hev : ∀ᶠ N : ℕ in Filter.atTop, M ≤ (N : ℝ) ^ (0.1285 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.1285)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop M
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨C, hC0, max N0 N1, fun N hN hN1' => ?_⟩
  obtain ⟨hfin, hsum⟩ := h N (le_trans (le_max_left _ _) hN)
  have hM := hN1 N (le_trans (le_max_right _ _) hN)
  have hsub : luZeroSet (fun _ => M) N ⊆ luZeroSet (height39 N) N := by
    rintro x ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, ?_, h5⟩
    have hq : 1 ≤ x.modulus := x.modulus_pos
    exact le_trans h4 (le_trans hM (rpow_le_height39 hN1' hq h1))
  have hfin' : (luZeroSet (fun _ => M) N).Finite := hfin.subset hsub
  have hfam : luFamily M N = hfin'.toFinset := by
    unfold luFamily luFamilyH
    simp only [dif_pos hfin']
  have hbig : luFamilyH height39 N = hfin.toFinset := by
    unfold luFamilyH
    simp only [dif_pos hfin]
  rw [hbig] at hsum
  rw [hfam]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hsum
  · intro x hx
    rw [Set.Finite.mem_toFinset] at hx ⊢
    exact hsub hx
  · intro x _ _
    unfold weight
    positivity

/-- `leaf_lu_major_and_mass39` of `Feed1122WindowCount`, statement verbatim, from the leaves:
Lu's zero family with a cutoff large for both displays, and the case split on `SmallExc N`. -/
theorem leaf_lu_major_and_mass39_of_leaves :
    ∃ (family : ℕ → Finset Exponent) (M : ℕ → ℝ),
      Mass39 family ∧ Nonempty (MajorInputs63 family M) := by
  obtain ⟨MB, hB⟩ := leaf_major84_noexc
  obtain ⟨MC, hC⟩ := leaf_major85_exc
  obtain ⟨CB, hB'⟩ := hB (max MB MC) (le_max_left _ _)
  obtain ⟨c1, hc1, CC, hC'⟩ := hC (max MB MC) (le_max_right _ _)
  obtain ⟨NB, hNB⟩ := hB' (max CB CC) (le_max_left _ _)
  obtain ⟨NC, hNC⟩ := hC' (max CB CC) (le_max_right _ _)
  refine ⟨luFamily (max MB MC), fun _ => max MB MC,
    mass39_luFamily leaf_mass39_display (max MB MC),
    ⟨⟨max NB NC, max CB CC, c1, hc1, fun N hN => ?_⟩⟩⟩
  by_cases h : SmallExc N
  · exact Or.inr (hNC N (le_trans (le_max_right _ _) hN) h)
  · exact Or.inl (hNB N (le_trans (le_max_left _ _) hN) h)

example : type_of% @LeanLab.ExceptionalSet.Feed1122WindowCount.leaf_lu_major_and_mass39 :=
  leaf_lu_major_and_mass39_of_leaves

end LeanLab.ExceptionalSet.SplitS5LuZeros

#print axioms LeanLab.ExceptionalSet.SplitS5LuZeros.rpow_le_height39
#print axioms LeanLab.ExceptionalSet.SplitS5LuZeros.mass39_luFamily
#print axioms LeanLab.ExceptionalSet.SplitS5LuZeros.leaf_lu_major_and_mass39_of_leaves
