/-
Split of the sealed density theorem for the transcendental case into four
analytic leaves: the major arc lower bound, the minor arc upper bound, the
trivial arc little-o bound, and the critical endpoint band where the main arc
coefficient fails to dominate the minor arc coefficient. The assembly
`lz_density_tr_split` combines them with the proved counting and conversion
links.
-/
import LeanLab.LZPowersOfTwo.Statements
import LeanLab.LZPowersOfTwo.Decomp293b

open Real Finset MeasureTheory Filter

noncomputable section
namespace LeanLab.LZPowersOfTwo

/-- LEAF: the major arc lower bound. For admissible coefficients, small positive
eta and epsilon below 1/(8 l1), eventually the real part of the integral over
the major arc is at least the explicit main coefficient times eta squared X L
to the s. -/
theorem lz_density_leaf_major (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (γ η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hμ : ∀ i, μ i ≠ 0) (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) :
    ∀ᶠ X : ℝ in atTop,
      (1 - 4 * l1 * ε) / (2 * |l1 * l2|) * η ^ 2 * X * (cutoff293 s μ ε X) ^ s ≤
        (∫ α in major293 X, integrand293 s l1 l2 μ γ η ε X α).re := by
  sorry

/-- LEAF: the minor arc upper bound. For admissible coefficients and an irrational
ratio of the stated kind, positive eta below both lattice spacings and positive
epsilon below 1/(8 l1), eventually the norm of the integral over the minor arc
is at most the sum of the contraction term nu to the s minus 2 times Cq of the
two denominators and an arbitrary positive tolerance, all times eta X L to the s. -/
theorem lz_density_leaf_minor (ν : ℝ) (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (γ η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hi : Irrational (l1 / l2))
    (hc : (ν = nuTr ∧ IsTr (l1 / l2)) ∨ (ν = nuAlg ∧ IsAlg (l1 / l2)))
    (hμ : ∀ i, μ i ≠ 0) (r1 r2 : ℚ)
    (hr1 : (r1 : ℝ) = l1 / μ 0) (hr2 : (r2 : ℝ) = l2 / μ 1)
    (hη : 0 < η) (hη1 : η < |l1 / r1.num|) (hη2 : η < |l2 / r2.num|)
    (hε : 0 < ε) (hε' : ε < 1 / (8 * l1)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop,
      ‖∫ α in minor293 X (cutoff293 s μ ε X), integrand293 s l1 l2 μ γ η ε X α‖ ≤
        (ν ^ (s - 2) * Cq r1.den r2.den + δ) * η * X * (cutoff293 s μ ε X) ^ s := by
  sorry

/-- LEAF: the trivial arc little-o bound. For admissible coefficients with
nonzero l1, l2 and mu, small positive eta and positive epsilon below 1,
eventually the norm of the integral over the trivial arc is at most any
positive tolerance times X L to the s. -/
theorem lz_density_leaf_trivial (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (γ η ε : ℝ)
    (hs : 2 ≤ s) (h1 : l1 ≠ 0) (h2 : l2 ≠ 0) (hμ : ∀ i, μ i ≠ 0)
    (hη : 0 < η) (hε : 0 < ε) (hε' : ε < 1) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ X : ℝ in atTop,
      ‖∫ α in trivial293 X (cutoff293 s μ ε X), integrand293 s l1 l2 μ γ η ε X α‖ ≤
        δ * X * (cutoff293 s μ ε X) ^ s := by
  intro δ hδ
  have ha1 : 0 < |l1| := abs_pos.mpr h1
  have ha2 : 0 < |l2| := abs_pos.mpr h2
  set C : ℝ := max (max 1 (4 * log 4 / δ)) (max (1 / (2 * |l1|)) (1 / (2 * |l2|))) with hC
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCδ : 4 * log 4 / δ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCl1 : 1 / (2 * |l1|) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCl2 : 1 / (2 * |l2|) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  filter_upwards [TrivialSmall293.cutoff_eventually293 s μ ε hs hμ hε C, eventually_ge_atTop 1]
    with X hX hX1
  obtain ⟨hCL, hCL2⟩ := hX
  set L := cutoff293 s μ ε X with hLdef
  have hL1 : 1 ≤ L := hC1.trans hCL
  have hL : 0 < L := by linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hlogX : 0 ≤ log X := log_nonneg hX1
  have key : ∀ l : ℝ, 0 < |l| → 1 / (2 * |l|) ≤ C → 1 / (2 * L ^ 2) ≤ |l| := by
    intro l hl hCl
    have h3 : 1 / (2 * |l|) ≤ L ^ 2 := (hCl.trans hCL).trans hLL
    rw [div_le_iff₀ (by positivity)] at h3 ⊢
    nlinarith
  have hb := TrivialSmall293.trivial_bound293 s l1 l2 μ γ η ε X hX1 hL
    (key l1 ha1 hCl1) (key l2 ha2 hCl2)
  refine hb.trans ?_
  have h4 : 4 * log 4 * log X ≤ δ * L ^ 2 := by
    have h5 : 4 * log 4 / δ * log X ≤ L ^ 2 :=
      (mul_le_mul_of_nonneg_right hCδ hlogX).trans hCL2
    have h6 : δ * (4 * log 4 / δ * log X) ≤ δ * L ^ 2 := mul_le_mul_of_nonneg_left h5 hδ.le
    have h7 : δ * (4 * log 4 / δ * log X) = 4 * log 4 * log X := by field_simp
    linarith
  have hLs : 0 ≤ L ^ s := by positivity
  have hX0 : 0 ≤ X := by linarith
  have h8 : L ^ s * (4 / L ^ 2) * (log 4 * X * log X) =
      (4 * log 4 * log X) / L ^ 2 * (X * L ^ s) := by
    field_simp
  have h9 : (4 * log 4 * log X) / L ^ 2 ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    exact h4
  rw [h8]
  calc
    _ ≤ δ * (X * L ^ s) := mul_le_mul_of_nonneg_right h9 (by positivity)
    _ = _ := by ring

/-- LEAF: the critical endpoint band of the density estimate. Under the same
admissible data, when the parameter s reaches the critical threshold s0 and the
main arc coefficient is at most the minor arc contraction coefficient, the
usual positive margin is unavailable, and this leaf supplies directly the
eventual density lower bound for the counted solutions. -/
theorem lz_density_leaf_critical (ν : ℝ) (s : ℕ) (l1 l2 : ℝ) (μ : ℕ → ℝ) (γ η ε : ℝ)
    (hs : 2 ≤ s) (h1 : 1 < l1) (h2 : l2 < -1) (hr : 1 ≤ |l1 / l2|)
    (hi : Irrational (l1 / l2))
    (hc : (ν = nuTr ∧ IsTr (l1 / l2)) ∨ (ν = nuAlg ∧ IsAlg (l1 / l2)))
    (hμ : ∀ i, μ i ≠ 0) (r1 r2 : ℚ)
    (hr1 : (r1 : ℝ) = l1 / μ 0) (hr2 : (r2 : ℝ) = l2 / μ 1)
    (hη : 0 < η) (hη1 : η < |l1 / r1.num|) (hη2 : η < |l2 / r2.num|)
    (hε : 0 < ε) (hε' : ε < 1 / (8 * l1))
    (hM : 0 < ∑ i : Fin s, |μ i|)
    (hs0 : s0 ν l1 l2 r1.den r2.den η ≤ s)
    (hcrit : (1 - 4 * l1 * ε) / (2 * |l1 * l2|) * η ≤ ν ^ (s - 2) * Cq r1.den r2.den) :
    ∃ c X0 : ℝ, 0 < c ∧ ∀ X, X0 ≤ X →
      c * X * (log X) ^ (s - 2) ≤ NX l1 l2 (fun i : Fin s => μ i) γ η ε X := by
  sorry

/-- Assembly of the exact sealed statement from the four leaves. -/
theorem lz_density_tr_split : DensityStatement nuTr IsTr := by
  intro l1 l2 μ h1 h2 h3 h4 h5 h6 r1 r2 hr1 hr2
  refine ⟨1, by norm_num, ?_⟩
  intro η hη _hη0 hη1 hη2 γ s hs hs0
  refine ⟨1 / (8 * l1), by positivity, ?_⟩
  intro ε hε hε'
  have hη1' : η < |l1 / r1.num| := by
    have hl1 : 0 < l1 := by linarith
    have hq : 0 < (r1.num : ℝ) := by
      by_contra hq
      push Not at hq
      have hle : l1 / (r1.num : ℝ) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hl1.le hq
      linarith
    have hpos : 0 < l1 / r1.num := div_pos hl1 hq
    rwa [abs_of_pos hpos]
  have hM : 0 < ∑ i : Fin s, |μ i| := by
    refine Finset.sum_pos (fun i _ => abs_pos.mpr (h6 i)) ?_
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hε1 : ε < 1 := by
    have hd : 1 / (8 * l1) < (1 : ℝ) := (div_lt_one (by positivity)).mpr (by linarith)
    exact hε'.trans hd
  have hc : (nuTr = nuTr ∧ IsTr (l1 / l2)) ∨ (nuTr = nuAlg ∧ IsAlg (l1 / l2)) :=
    Or.inl ⟨rfl, h5⟩
  by_cases hgap : 0 < (1 - 4 * l1 * ε) / (2 * |l1 * l2|) * η -
      nuTr ^ (s - 2) * Cq r1.den r2.den
  · let gap := (1 - 4 * l1 * ε) / (2 * |l1 * l2|) * η -
      nuTr ^ (s - 2) * Cq r1.den r2.den
    have hg : 0 < gap := hgap
    have Hmajor := lz_density_leaf_major s l1 l2 μ γ η ε hs h1 h2 h3 h6 hη hε hε'
    have Hminor := lz_density_leaf_minor nuTr s l1 l2 μ γ η ε hs h1 h2 h3 h4 hc h6
      r1 r2 hr1 hr2 hη hη1' hη2 hε hε' (gap / 4) (by positivity)
    have Htrivial := lz_density_leaf_trivial s l1 l2 μ γ η ε hs (by linarith) (by linarith)
      h6 hη hε hε1 (gap * η / 4) (by positivity)
    have hcount : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
        c * X * (cutoff293 s μ ε X) ^ s ≤
          η * (log X) ^ 2 * NX l1 l2 (fun i : Fin s => μ i) γ η ε X := by
      refine ⟨gap * η / 2, by positivity, ?_⟩
      filter_upwards [Hmajor, Hminor, Htrivial, eventually_ge_atTop (2 : ℝ),
        eventually_ge_atTop ((2 * ∑ i : Fin s, |μ i|) / ε)] with X hmajor hminor htrivial hX hXM
      obtain ⟨hint, hcount⟩ := count_integral293 s l1 l2 μ γ η ε X hη hε hX
      have hL : 0 ≤ cutoff293 s μ ε X := cutoff_nonneg293 s μ ε X hM
        (by simpa [mul_comm] using (div_le_iff₀ hε).mp hXM)
      have hW : 0 ≤ X * (cutoff293 s μ ε X) ^ s := mul_nonneg (by linarith) (pow_nonneg hL _)
      have hbound := arc_lower293 (integrand293 s l1 l2 μ γ η ε X) hint X
        (cutoff293 s μ ε X)
        ((1 - 4 * l1 * ε) / (2 * |l1 * l2|) * η ^ 2)
        ((nuTr ^ (s - 2) * Cq r1.den r2.den + gap / 4) * η)
        (gap * η / 4) (X * (cutoff293 s μ ε X) ^ s)
        (by nlinarith only [hmajor]) (by nlinarith only [hminor]) (by nlinarith only [htrivial])
      have heq : ((1 - 4 * l1 * ε) / (2 * |l1 * l2|) * η ^ 2 -
          (nuTr ^ (s - 2) * Cq r1.den r2.den + gap / 4) * η - gap * η / 4) = gap * η / 2 := by
        dsimp [gap]
        ring
      rw [heq] at hbound
      nlinarith only [hbound, hcount]
    obtain ⟨c, hcpos, H⟩ := hcount
    exact count_to_density293 s l1 l2 μ γ η ε c hs hM hη hε hcpos H
  · have hcrit : (1 - 4 * l1 * ε) / (2 * |l1 * l2|) * η ≤
        nuTr ^ (s - 2) * Cq r1.den r2.den := by
      have h := not_lt.mp hgap
      linarith
    exact lz_density_leaf_critical nuTr s l1 l2 μ γ η ε hs h1 h2 h3 h4 hc h6
      r1 r2 hr1 hr2 hη hη1' hη2 hε hε' hM hs0 hcrit

end LeanLab.LZPowersOfTwo
