/-
P0069 page 42. Quantitative exponent grid for the discarded C5 density.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.T131C5Boundary866
import LeanLab.BHP1997.T131PrimeWindow866
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace LeanLab.BHP1997.T131C5Grid866

open MeasureTheory Set T131C5Boundary866
open scoped ENNReal

/-- P0069 page 42. A prime belongs to a half-open exponent cell exactly
when it belongs to the corresponding half-open integer interval. -/
theorem prime_exponent_cell_mem {x a b : ℝ} (hx : 1 < x) (p : ℕ) :
    p ∈ (Finset.Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime ↔
      p.Prime ∧ a < Real.log (p : ℝ) / Real.log x ∧ Real.log (p : ℝ) / Real.log x ≤ b := by
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hL := Real.log_pos hx
  have ha : 0 < x ^ a := Real.rpow_pos_of_pos hx0 _
  have hb : 0 < x ^ b := Real.rpow_pos_of_pos hx0 _
  constructor
  · intro h
    obtain ⟨hI, hp⟩ := Finset.mem_filter.mp h
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hI
    have hloga := Real.log_lt_log ha (Nat.lt_of_floor_lt hlo)
    have hlogb := Real.log_le_log hp0 ((Nat.cast_le.mpr hhi).trans (Nat.floor_le hb.le))
    rw [Real.log_rpow hx0] at hloga hlogb
    exact ⟨hp, (lt_div_iff₀ hL).2 hloga, (div_le_iff₀ hL).2 hlogb⟩
  · rintro ⟨hp, hlo, hhi⟩
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hlo' : Real.log (x ^ a) < Real.log (p : ℝ) := by
      rw [Real.log_rpow hx0]
      exact (lt_div_iff₀ hL).mp hlo
    have hhi' : Real.log (p : ℝ) ≤ Real.log (x ^ b) := by
      rw [Real.log_rpow hx0]
      exact (div_le_iff₀ hL).mp hhi
    have hlow := (Real.log_lt_log_iff ha hp0).mp hlo'
    have hhigh := (Real.log_le_log_iff hp0 hb).mp hhi'
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨(Nat.floor_lt ha.le).2 hlow, Nat.le_floor hhigh⟩, hp⟩

/-- P0069 page 42. On a uniform mesh, half-open cells assign every
exponent above the lower endpoint to exactly one cell. -/
theorem exponent_cell_index {a b t : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N)
    (htl : a < t) (htu : t ≤ b) :
    let δ := (b - a) / N
    let edge (j : ℕ) := a + (j : ℝ) * δ
    ∃! j : ℕ, j < N ∧ edge j < t ∧ t ≤ edge (j + 1) := by
  intro δ edge
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) hN0
  let u := (t - a) / δ
  have hu0 : 0 < u := div_pos (sub_pos.mpr htl) hδ
  have hNu : u ≤ N := by
    apply (div_le_iff₀ hδ).2
    have h : (N : ℝ) * δ = b - a := by dsimp [δ]; field_simp
    linarith
  let k := ⌈u⌉₊
  have hk0 : 0 < k := Nat.ceil_pos.mpr hu0
  have hkN : k ≤ N := Nat.ceil_le.mpr hNu
  have hjlt : k - 1 < N := by omega
  have hj1 : k - 1 + 1 = k := by omega
  have hju : ((k - 1 : ℕ) : ℝ) < u := Nat.lt_ceil.mp (by omega : k - 1 < ⌈u⌉₊)
  have huk : u ≤ (k : ℝ) := Nat.le_ceil u
  have hjL : edge (k - 1) < t := by
    have h := (lt_div_iff₀ hδ).mp hju
    dsimp [edge]
    linarith
  have hjU : t ≤ edge (k - 1 + 1) := by
    rw [hj1]
    have h := (div_le_iff₀ hδ).mp huk
    dsimp [edge]
    linarith
  refine ⟨k - 1, ⟨hjlt, hjL, hjU⟩, fun j hj => ?_⟩
  have hedge : Monotone edge := by
    intro i j hij
    dsimp [edge]
    gcongr
  rcases lt_trichotomy j (k - 1) with h | h | h
  · exact False.elim (not_lt_of_ge (hj.2.2.trans (hedge (by omega))) hjL)
  · exact h
  · exact False.elim (not_lt_of_ge (hjU.trans (hedge (by omega))) hj.2.1)

/-- P0069 page 42. Integrating the five reciprocal coordinates over
a half-open exponent box gives the product of its log increments. -/
theorem c5_box_reciprocal_integral (a b : Fin 5 → ℝ)
    (ha : ∀ i, 0 < a i) (hab : ∀ i, a i ≤ b i) :
    (∫ α in Set.pi Set.univ (fun i => Ioc (a i) (b i)), ∏ i, (α i)⁻¹) =
      ∏ i, (Real.log (b i) - Real.log (a i)) := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← intervalIntegral.integral_of_le (hab i), integral_inv_of_pos (ha i) ((ha i).trans_le (hab i)),
    Real.log_div ((ha i).trans_le (hab i)).ne' (ha i).ne']

/-- P0069 page 42. On exponent boxes away from zero residual exponent,
the reciprocal residual weight changes at a controlled rate. -/
theorem c5_residual_weight_variation (α β : Fin 5 → ℝ) {η δ : ℝ}
    (hη : 0 < η) (hα : η ≤ 1 - ∑ i, α i) (hβ : η ≤ 1 - ∑ i, β i)
    (hδ : 0 ≤ δ) (hclose : ∀ i, |α i - β i| ≤ δ) :
    |(1 - ∑ i, α i)⁻¹ - (1 - ∑ i, β i)⁻¹| ≤ 5 * δ / η ^ 2 := by
  let r := 1 - ∑ i, α i
  let s := 1 - ∑ i, β i
  have hr : 0 < r := hη.trans_le hα
  have hs : 0 < s := hη.trans_le hβ
  have hsum : |(∑ i, α i) - ∑ i, β i| ≤ 5 * δ := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |α i - β i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 5, δ := Finset.sum_le_sum fun i _ => hclose i
      _ = _ := by simp [nsmul_eq_mul]
  have hgap : s - r = (∑ i, α i) - ∑ i, β i := by dsimp [r, s]; ring
  have hprod : η ^ 2 ≤ r * s := by
    rw [pow_two]
    exact mul_le_mul hα hβ hη.le hr.le
  change |r⁻¹ - s⁻¹| ≤ _
  rw [show r⁻¹ - s⁻¹ = (s - r) / (r * s) by field_simp, abs_div,
    abs_of_pos (mul_pos hr hs), hgap]
  exact (div_le_div_of_nonneg_right hsum (mul_nonneg hr.le hs.le)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod)

/-- P0069 page 42. Equal-width half-open boxes partition the exponent
box, and points in a common cell differ by at most one mesh width. -/
theorem c5_uniform_grid_boxes {a b : ℝ} (hab : a < b) {N : ℕ} (hN : 0 < N) :
    let δ := (b - a) / N
    let edge (j : ℕ) := a + (j : ℝ) * δ
    let box (j : Fin 5 → ℕ) := Set.pi Set.univ (fun i => Ioc (edge (j i)) (edge (j i + 1)))
    let S := Fintype.piFinset (fun _ : Fin 5 => Finset.range N)
    (⋃ j ∈ S, box j) = Set.pi Set.univ (fun _ : Fin 5 => Ioc a b) ∧
      Set.Pairwise (↑S) (fun j k => Disjoint (box j) (box k)) ∧
      (∀ j, ∀ α ∈ box j, ∀ β ∈ box j, ∀ i, |α i - β i| ≤ δ) := by
  classical
  intro δ edge box S
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) hN0
  have he0 : edge 0 = a := by simp [edge]
  have heN : edge N = b := by
    dsimp [edge, δ]
    field_simp
    ring
  have he : Monotone edge := by
    intro i j hij
    dsimp [edge]
    gcongr
  have hcell (j : Fin 5 → ℕ) (hj : j ∈ S) (α : Fin 5 → ℝ) (hα : α ∈ box j) (i : Fin 5) :
      α i ∈ Ioc a b := by
    have hjN := Finset.mem_range.mp (Fintype.mem_piFinset.mp hj i)
    obtain ⟨hlo, hhi⟩ := hα i (Set.mem_univ _)
    have hl : a ≤ edge (j i) := by rw [← he0]; exact he (Nat.zero_le (j i))
    have hu : edge (j i + 1) ≤ b := by rw [← heN]; exact he (by omega)
    exact ⟨hl.trans_lt hlo, hhi.trans hu⟩
  refine ⟨?_, ?_, ?_⟩
  · ext α
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, hα⟩ i _
      exact hcell j hj α hα i
    · intro hα
      have hin (i : Fin 5) := exponent_cell_index hab hN (hα i (Set.mem_univ _)).1
        (hα i (Set.mem_univ _)).2
      choose j hj using fun i => ExistsUnique.exists (hin i)
      refine ⟨j, Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (hj i).1, ?_⟩
      intro i _
      exact (hj i).2
  · intro j hj k hk hne
    rw [Set.disjoint_left]
    intro α hjα hkα
    apply hne
    funext i
    have hin := hcell j hj α hjα i
    have h := exponent_cell_index hab hN hin.1 hin.2
    exact h.unique
      ⟨Finset.mem_range.mp (Fintype.mem_piFinset.mp hj i), hjα i (Set.mem_univ _)⟩
      ⟨Finset.mem_range.mp (Fintype.mem_piFinset.mp hk i), hkα i (Set.mem_univ _)⟩
  · intro j α hα β hβ i
    obtain ⟨hαl, hαr⟩ := hα i (Set.mem_univ _)
    obtain ⟨hβl, hβr⟩ := hβ i (Set.mem_univ _)
    have hedge : edge (j i + 1) = edge (j i) + δ := by
      dsimp [edge]
      push_cast
      ring
    rw [hedge] at hαr hβr
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- P0069 page 42. The union of mesh cells containing both a point
inside an affine polytope and a point outside it is a thin set. -/
theorem c5_polytope_ambiguous_box_volume_le {m : ℕ} (a : Fin m → Fin 5 → ℝ)
    (b : Fin m → ℝ) (l u δ : ℝ) (hδ : 0 ≤ δ) :
    volume {γ : Fin 5 → ℝ | (∀ i, γ i ∈ Icc l u) ∧
      ∃ α β : Fin 5 → ℝ, (∀ r, (∑ i, a r i * α i) ≤ b r) ∧
        (¬ ∀ r, (∑ i, a r i * β i) ≤ b r) ∧
        (∀ i, |γ i - α i| ≤ δ) ∧ (∀ i, |γ i - β i| ≤ δ)} ≤
      (m : ENNReal) * (ENNReal.ofReal (10 * δ) * ENNReal.ofReal (u - l) ^ 4) := by
  let B (r : Fin m) : Set (Fin 5 → ℝ) := {γ | (∀ i, γ i ∈ Icc l u) ∧
    (∃ j, a r j ≠ 0) ∧ |(∑ i, a r i * γ i) - b r| ≤ δ * ∑ i, |a r i|}
  have hcovered : {γ : Fin 5 → ℝ | (∀ i, γ i ∈ Icc l u) ∧
      ∃ α β : Fin 5 → ℝ, (∀ r, (∑ i, a r i * α i) ≤ b r) ∧
        (¬ ∀ r, (∑ i, a r i * β i) ≤ b r) ∧
        (∀ i, |γ i - α i| ≤ δ) ∧ (∀ i, |γ i - β i| ≤ δ)}
      ⊆ ⋃ r, B r := by
    rintro γ ⟨hbox, α, β, hin, hout, hγα, hγβ⟩
    push Not at hout
    obtain ⟨r, hr⟩ := hout
    have hαr := hin r
    have hrow : ∃ j, a r j ≠ 0 := by
      by_contra! hz
      simp only [hz, zero_mul, Finset.sum_const_zero] at hαr hr
      linarith
    have hdist (η : Fin 5 → ℝ) (hη : ∀ i, |γ i - η i| ≤ δ) :
        |(∑ i, a r i * γ i) - ∑ i, a r i * η i| ≤ δ * ∑ i, |a r i| := by
      rw [← Finset.sum_sub_distrib]
      calc
        _ ≤ ∑ i, |a r i * γ i - a r i * η i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |a r i| * |γ i - η i| := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← mul_sub, abs_mul]
        _ ≤ ∑ i, |a r i| * δ :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hη i) (abs_nonneg _)
        _ = _ := by rw [← Finset.sum_mul, mul_comm]
    apply mem_iUnion.mpr
    refine ⟨r, hbox, hrow, abs_le.mpr ⟨?_, ?_⟩⟩
    · linarith [(abs_le.mp (hdist β hγβ)).1]
    · linarith [(abs_le.mp (hdist α hγα)).2]
  have hBand (r : Fin m) :
      volume (B r) ≤ ENNReal.ofReal (10 * δ) * ENNReal.ofReal (u - l) ^ 4 := by
    by_cases hrow : ∃ j, a r j ≠ 0
    · obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5))
        (fun i => |a r i|) Finset.univ_nonempty
      obtain ⟨k, hk⟩ := hrow
      have hj0 : 0 < |a r j| := (abs_pos.mpr hk).trans_le (hj k (Finset.mem_univ _))
      have hsum : ∑ i, |a r i| ≤ 5 * |a r j| := by
        calc
          _ ≤ ∑ _i : Fin 5, |a r j| := Finset.sum_le_sum fun i hi => hj i hi
          _ = _ := by simp [nsmul_eq_mul]
      have hthin : 2 * (δ * ∑ i, |a r i|) / |a r j| ≤ 10 * δ := by
        apply (div_le_iff₀ hj0).2
        nlinarith [mul_le_mul_of_nonneg_left hsum hδ]
      have hsub : B r ⊆ {γ : Fin 5 → ℝ | (∀ i, γ i ∈ Icc l u) ∧
          |(∑ i, a r i * γ i) - b r| ≤ δ * ∑ i, |a r i|} :=
        fun _ h => ⟨h.1, h.2.2⟩
      refine (measure_mono hsub).trans
        ((T131C5Boundary866.c5_polytope_band_volume_le (a r) j
          (abs_pos.mp hj0) (b r) l u (δ * ∑ i, |a r i|)).trans ?_)
      gcongr
    · have he : B r = ∅ := by
        ext γ
        simp [B, hrow]
      rw [he, measure_empty]
      exact zero_le
  calc
    _ ≤ volume (⋃ r, B r) := measure_mono hcovered
    _ ≤ ∑ r, volume (B r) := measure_iUnion_fintype_le volume B
    _ ≤ ∑ _r : Fin m, ENNReal.ofReal (10 * δ) * ENNReal.ofReal (u - l) ^ 4 :=
      Finset.sum_le_sum fun r _ => hBand r
    _ = _ := by simp [nsmul_eq_mul]

/-- P0069 page 42. On a uniform exponent mesh, the reciprocal masses of
primes may be replaced by the corresponding logarithmic increments in any
weighted collection of five-dimensional boxes, with an explicit error. -/
theorem c5_uniform_prime_grid_error {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ C X : ℝ, 0 ≤ C ∧ ∀ x : ℝ, X ≤ x → ∀ N : ℕ, 0 < N →
      let δ := (b - a) / N
      let edge (j : ℕ) := a + (j : ℝ) * δ
      let u (j : ℕ) := ∑ p ∈ (Finset.Ioc ⌊x ^ edge j⌋₊ ⌊x ^ edge (j + 1)⌋₊).filter Nat.Prime,
        (1 : ℝ) / p
      let v (j : ℕ) := Real.log (edge (j + 1)) - Real.log (edge j)
      let E := C * (Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) + δ ^ 2 * Real.log x)
      δ * Real.log x ≤ 1 →
      ∀ (S : Finset (Fin 5 → ℕ)), S ⊆ Fintype.piFinset (fun _ : Fin 5 => Finset.range N) →
      ∀ (f : (Fin 5 → ℕ) → ℝ) (B : ℝ), 0 ≤ B → (∀ p ∈ S, |f p| ≤ B) →
        |(∑ p ∈ S, f p * ∏ i, u (p i)) - (∑ p ∈ S, f p * ∏ i, v (p i))| ≤
          10 * B * (Real.log b - Real.log a + N * E) ^ 4 * (N * E) := by
  obtain ⟨C, X, hC, hX⟩ := T131PrimeWindow866.prime_reciprocal_exponent_cell_error ha
  refine ⟨C, X, hC, fun x hx N hN => ?_⟩
  intro δ edge u v E hmesh S hS f B hB hf
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hδ : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hab) hN0.le
  have haedge (j : ℕ) : a ≤ edge j := le_add_of_nonneg_right (by positivity)
  have hedge (j : ℕ) : edge (j + 1) - edge j = δ := by
    dsimp [edge]
    push_cast
    ring
  have hmono (j : ℕ) : edge j ≤ edge (j + 1) := by linarith [hedge j]
  have hcell (j : ℕ) : |u j - v j| ≤ E := by
    have hscaled : (edge (j + 1) - edge j) * Real.log x ≤ 1 := by
      rwa [hedge]
    have h := hX x hx (edge j) (edge (j + 1)) (haedge j) (hmono j) hscaled
    rw [hedge] at h
    exact h
  have hu (j : ℕ) : 0 ≤ u j := Finset.sum_nonneg fun _ _ => by positivity
  have hv (j : ℕ) : 0 ≤ v j :=
    sub_nonneg.mpr (Real.log_le_log (ha.trans_le (haedge j)) (hmono j))
  have hvsum : ∑ j ∈ Finset.range N, v j = Real.log b - Real.log a := by
    change (∑ j ∈ Finset.range N, ((fun k => Real.log (edge k)) (j + 1) -
      (fun k => Real.log (edge k)) j)) = _
    rw [Finset.sum_range_sub (fun j => Real.log (edge j)) N]
    have hleft : edge 0 = a := by simp [edge]
    have hright : edge N = b := by
      dsimp [edge, δ]
      field_simp
      ring
    rw [hleft, hright]
  have hEsum : (∑ j ∈ Finset.range N, |u j - v j|) ≤ N * E := by
    calc
      _ ≤ ∑ _j ∈ Finset.range N, E := Finset.sum_le_sum fun j _ => hcell j
      _ = _ := by simp [nsmul_eq_mul]
  have hMs : (∑ j ∈ Finset.range N, max (u j) (v j)) ≤ Real.log b - Real.log a + N * E := by
    calc
      _ ≤ ∑ j ∈ Finset.range N, (v j + |u j - v j|) := by
        apply Finset.sum_le_sum
        intro j _
        exact max_le (by linarith [le_abs_self (u j - v j)]) (by linarith [abs_nonneg (u j - v j)])
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, hvsum]
        gcongr
  exact c5_cell_product_error (Finset.range N) S hS u v (fun j _ => hu j) (fun j _ => hv j)
    f hB hf hMs hEsum

/-- P0069 page 42. A mesh with a fixed logarithmic power of cells
makes both the mesh width and the accumulated marginal error small. -/
theorem c5_mesh_error_saves_log_power {a b C A : ℝ} (hab : a ≤ b)
    (hlen : b - a ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∃ N : ℕ, 0 < N ∧
      let L := Real.log x
      let δ := (b - a) / N
      let E := C * (Real.exp (-3 * L ^ (1 / 3 : ℝ)) + δ ^ 2 * L)
      δ * L ≤ 1 ∧ δ ≤ L ^ (-A) ∧ (N : ℝ) * E ≤ 3 * C * L ^ (-A) := by
  open Filter in
  have hroot : Tendsto (fun x : ℝ => Real.log x ^ (1 / 3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  have hexp : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x ^ (2 * A + 2) * Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 := by
    open Filter in
    have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 * (2 * A + 2)) 3
      (by norm_num)).comp hroot
    filter_upwards [he.eventually (ge_mem_nhds zero_lt_one), Filter.eventually_gt_atTop (1 : ℝ)]
      with x hx hx1
    change (Real.log x ^ (1 / 3 : ℝ)) ^ (3 * (2 * A + 2)) *
      Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ 1 at hx
    rwa [← Real.rpow_mul (Real.log_pos hx1).le,
      show (1 / 3 : ℝ) * (3 * (2 * A + 2)) = 2 * A + 2 by ring] at hx
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hexp
  refine ⟨max X 3, fun x hx => ?_⟩
  let L := Real.log x
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hL1 : 1 ≤ L := by
    rw [show L = Real.log x by rfl, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos _) (Real.exp_one_lt_three.le.trans hx3)
  have hL : 0 < L := zero_lt_one.trans_le hL1
  let s := L ^ (A + 2)
  let N := ⌈s⌉₊
  have hs1 : 1 ≤ s := Real.one_le_rpow hL1 (by linarith)
  have hN : 0 < N := Nat.ceil_pos.mpr (zero_lt_one.trans_le hs1)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : s ≤ N := Nat.le_ceil s
  have hNs : (N : ℝ) ≤ 2 * s := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hs1)]
  refine ⟨N, hN, ?_⟩
  let δ := (b - a) / (N : ℝ)
  let e := Real.exp (-3 * L ^ (1 / 3 : ℝ))
  change δ * L ≤ 1 ∧ δ ≤ L ^ (-A) ∧
    (N : ℝ) * (C * (e + δ ^ 2 * L)) ≤ 3 * C * L ^ (-A)
  have hd0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hstep (r : ℝ) (hr : r ≤ A + 2) : L ^ r ≤ (N : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hL1 hr).trans hsN
  have hd : δ ≤ L ^ (-A) := by
    apply (div_le_iff₀ hN0).2
    refine hlen.trans ?_
    calc
      1 = L ^ (-A) * L ^ A := by rw [← Real.rpow_add hL, neg_add_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hstep A (by linarith)) (by positivity)
  have hmesh : δ * L ≤ 1 := by
    unfold δ
    rw [div_mul_eq_mul_div, div_le_one hN0]
    calc
      _ ≤ L := by nlinarith [mul_le_mul_of_nonneg_right hlen hL.le]
      _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := hstep 1 (by linarith)
  refine ⟨hmesh, hd, ?_⟩
  have hE : s * e ≤ L ^ (-A) := by
    have h := hX x ((le_max_left _ _).trans hx)
    change L ^ (2 * A + 2) * e ≤ 1 at h
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ L ^ (-A))
    rw [← mul_assoc, ← Real.rpow_add hL, mul_one,
      show -A + (2 * A + 2) = A + 2 by ring] at hmul
    exact hmul
  have hpoly : (N : ℝ) * (δ ^ 2 * L) ≤ L ^ (-A) := by
    have hden : L ^ (A + 1) ≤ (N : ℝ) := hstep _ (by linarith)
    have hratio : L / (N : ℝ) ≤ L ^ (-A) := by
      apply (div_le_iff₀ hN0).2
      calc
        L = L ^ (-A) * L ^ (A + 1) := by
          rw [← Real.rpow_add hL, show -A + (A + 1) = 1 by ring, Real.rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
    calc
      _ = (b - a) ^ 2 * (L / (N : ℝ)) := by dsimp [δ]; field_simp
      _ ≤ 1 * (L / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hlen hd0])
          (div_nonneg hL.le hN0.le)
      _ ≤ _ := by rw [one_mul]; exact hratio
  have heN : (N : ℝ) * e ≤ 2 * L ^ (-A) := by
    calc
      _ ≤ (2 * s) * e := mul_le_mul_of_nonneg_right hNs (by positivity)
      _ ≤ _ := by rw [mul_assoc]; gcongr
  calc
    _ = C * ((N : ℝ) * e + (N : ℝ) * (δ ^ 2 * L)) := by ring
    _ ≤ C * (2 * L ^ (-A) + L ^ (-A)) := mul_le_mul_of_nonneg_left (add_le_add heN hpoly) hC
    _ = _ := by ring

end LeanLab.BHP1997.T131C5Grid866
