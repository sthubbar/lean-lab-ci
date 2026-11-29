/-
P0069 Baker Harman Pintz 1997, Section 2, pages 6 to 10, displays 2.2, 2.3 and 2.10 to 2.16.
ROUTE BURST fable-20261129 session S4: wiring of the minor arc route under the coprimality
support of b. The rational arc step 2.11 to 2.15 is s4_local_energy_from_characters_coprime,
Gallagher 2.16 is Decomp561d.leaf_gallagher561 and the Saffari Vaughan comparison is
Decomp561d.leaf_saffari_vaughan561_split, all without sorry. The statements below are the
sealed statements of Theorem1CoprimeTwinS72, taken with type_of, and the proofs are the
proofs of S130CoprimeLocalEnergy and Theorem1CoprimeTwinS72 with the open leaves replaced by
their proved twins. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S4LocalEnergyWire
import LeanLab.BHP1997.SPLIT_leaf_saffari_vaughan561

namespace LeanLab.BHP1997.S4LocalEnergy
open Classical Complex Thm2 Section2MS
open LeanLab.BHP1997.Theorem1CoprimeTwinS72
open LeanLab.BHP1997.S130CoprimeLocalEnergy

/-- P0069 pages 9 and 10 displays 2.11 to 2.16: the local minor arc energy of S2 under the
coprimality support of b, exactly the statement of the LEAF
Theorem1CoprimeTwinS72.leaf_minor_local_energy512_coprime, from the rational arc step
s4_local_energy_from_characters_coprime, Gallagher 2.16 and the Saffari Vaughan comparison
with hypothesis iv of Theorem 2. Same proof as
S130CoprimeLocalEnergy.leaf_minor_local_energy512_coprime_of_s130. -/
theorem s4_minor_local_energy512_coprime :
    type_of% @Theorem1CoprimeTwinS72.leaf_minor_local_energy512_coprime := by
  intro B
  obtain ⟨ε₀, hε₀, hlocal⟩ := leaf_local_energy_from_characters_coprime_of_s4 B
  obtain ⟨G, hG, hGall⟩ := Decomp561d.leaf_gallagher561
  obtain ⟨V, hV, hSV⟩ := Decomp561d.leaf_saffari_vaughan561_split
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε he a b u v E
  dsimp only
  intro h1 h2 h3 h4 h5 hcop
  apply hlocal ε hε he a b u v E h1 h2 h3 h4 h5 hcop
  intro A hA
  obtain ⟨C₀, hC₀⟩ := h5 A hA
  let C : ℝ := max (max C₀ 3) (G * V * |C₀|)
  refine ⟨C, fun x hx q hq hqQ => ?_⟩
  have hxC : C₀ ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : 3 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hY : 1 ≤ length512 ε x :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hQ : 1 ≤ order512 ε x := hq.trans hqQ
  let Y := length512 ε x
  let T : ℝ := (q : ℝ) * order512 ε x
  have hY0 : 0 ≤ Y := by dsimp [Y]; linarith
  have hT : 0 < T := by
    dsimp [T]
    exact mul_pos (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hq))
      (by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hQ))
  have hTY : T ≤ Y := by
    calc
      T ≤ (order512 ε x : ℝ) ^ 2 := by
        dsimp [T]
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqQ) (Nat.cast_nonneg _)
      _ ≤ Y := Decomp561d.order_square_le_length561 ε x hY
  let M : ℝ := |C₀| * T ^ 2 * Y * Real.log x ^ (-A)
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hmulti (z : ℝ) (hz0 : T / (6 * Y) ≤ z) (hz1 : z ≤ 6 * T / Y) :
      Decomp561d.multiplicativeWindowMoment561 Y z (b x) v q (E A x q) ≤ M := by
    have hh := (hC₀ x hxC q hq hqQ).2 z hz0
      (by simpa [T, Y, length512, order512, mul_assoc] using hz1)
    change Decomp561d.multiplicativeWindowMoment561 Y z (b x) v q (E A x q) ≤
      C₀ * T ^ 2 * Y * Real.log x ^ (-A) at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg T)) hY0)
      (Real.rpow_nonneg hlog0.le _))
  have hfixed := hSV Y T hY hT hTY (b x) v q (E A x q) M hM hmulti
  have henergy := hGall Y T hY hT hTY (b x) v q (E A x q)
  calc
    Decomp561d.characterEnergy561 Y T (b x) v q (E A x q) ≤
        G / T ^ 2 * Decomp561d.fixedWindowMoment561 Y T (b x) v q (E A x q) := henergy
    _ ≤ G / T ^ 2 * (V * M) := mul_le_mul_of_nonneg_left hfixed (by positivity)
    _ = (G * V * |C₀|) * Y * Real.log x ^ (-A) := by
      dsimp [M]
      field_simp [ne_of_gt hT]
    _ ≤ C * Y * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hY0)
        (Real.rpow_nonneg hlog0.le _)


/-- P0069 page 6 display 2.3, proved on pages 8 to 10: the minor arc mean square under the
coprimality support of b, exactly the statement of
Theorem1CoprimeTwinS72.minor_arc_mean_square512_coprime, from the kernel reduction 2.10 and
the local energy 2.11 above. -/
theorem s4_minor_arc_mean_square512_coprime :
    type_of% @Theorem1CoprimeTwinS72.minor_arc_mean_square512_coprime := by
  intro B
  obtain ⟨ε₁, hε₁, hkernel⟩ := leaf_minor_kernel_reduction512 B
  obtain ⟨ε₂, hε₂, hlocal⟩ := s4_minor_local_energy512_coprime B
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε₀ a b u v E h1 h2 h3 h4 h5 hcop => ?_⟩
  exact (hkernel ε hε (lt_of_lt_of_le hε₀ (min_le_left _ _)) a b u v E h1 h2 h3 h4 h5)
    (hlocal ε hε (lt_of_lt_of_le hε₀ (min_le_right _ _)) a b u v E h1 h2 h3 h4 h5 hcop)

/-- P0069 page 6: the mean square display from the major arc estimate 2.2 and the minor arc
estimate 2.3 under the coprimality support of b, exactly the statement of
Theorem1CoprimeTwinS72.section2_mean_square_coprime. -/
theorem s4_section2_mean_square_coprime :
    type_of% @Theorem1CoprimeTwinS72.section2_mean_square_coprime := by
  intro B
  obtain ⟨ε₁, hε₁, hmajor⟩ := leaf_major_arc_mean_square512 B
  obtain ⟨ε₂, hε₂, hminor⟩ := s4_minor_arc_mean_square512_coprime B
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hε₀ a b u v E h1 h2 h3 h4 h5 hcop => ?_⟩
  exact meanSquare_of_arcs512 ε a b u v
    (hmajor ε hε (lt_of_lt_of_le hε₀ (min_le_left _ _)) a b u v E h1 h2 h3 h4 h5)
    (hminor ε hε (lt_of_lt_of_le hε₀ (min_le_right _ _)) a b u v E h1 h2 h3 h4 h5 hcop)

/-- P0069 page 3, Theorem 2 with u v nonzero and the coprimality support of b, exactly the
statement of Theorem1CoprimeTwinS72.theorem2_coprime_nondegenerate, by the page 6 reduction
conclusion_of_meanSquare. -/
theorem s4_theorem2_coprime_nondegenerate :
    type_of% @Theorem1CoprimeTwinS72.theorem2_coprime_nondegenerate := by
  intro B
  obtain ⟨ε₀, hε₀, h⟩ := s4_section2_mean_square_coprime B
  refine ⟨ε₀, hε₀, fun ε hε hεε a b u v E h1 h2 h3 h4 h5 hcop huv => ?_⟩
  exact conclusion_of_meanSquare ε hε a b u v huv (h ε hε hεε a b u v E h1 h2 h3 h4 h5 hcop)

/-- P0069 page 3, the corrected positive Theorem 2 in the window of ε, exactly the statement
of Theorem1CoprimeTwinS72.theorem2PosCoprime_paper: Theorem 2 of the paper for positive
densities u and v, with the added hypothesis that b has the coprimality support used tacitly
on pages 7 and 9. -/
theorem s4_theorem2PosCoprime_paper :
    type_of% @Theorem1CoprimeTwinS72.theorem2PosCoprime_paper := by
  intro B
  obtain ⟨ε₀, hε₀, h⟩ := s4_theorem2_coprime_nondegenerate B
  refine ⟨ε₀, hε₀, fun ε hε hεε => ?_⟩
  exact theorem2With_mono (fun _ _ u v _ hc hs hu hv => hc hs (mul_ne_zero hu.ne' hv.ne'))
    (h ε hε hεε)

end LeanLab.BHP1997.S4LocalEnergy
