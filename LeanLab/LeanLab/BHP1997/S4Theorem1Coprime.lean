/-
P0069 Baker Harman Pintz 1997, Theorem 1, pages 1 to 4, through the coprime support twin.
ROUTE BURST fable-20261129 session S4: wiring. Theorem1CoprimeTwinS72.theorem1_coprime_twin
rests on two LEAFs of its own file. Both now have twins without a sorry of their own:
the corrected Theorem 2 is S4LocalEnergy.s4_theorem2PosCoprime_paper, with Section 2 fully
proved, and the Section 5 weights with their support are
S130CoprimeWeights.section5_weights_coprime_of_s130. This file repeats the two last proofs
of Theorem1CoprimeTwinS72 with those twins. The result is CONDITIONAL only on the inputs
of Sections 3, 4 and 5 that the build log lists. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S4Theorem2Coprime
import LeanLab.BHP1997.S130CoprimeWeights

namespace LeanLab.BHP1997.DecompC165b.CoprimeTwinS4
open Classical Complex Decomp132
open LeanLab.BHP1997.Theorem1CoprimeTwinS72
open LeanLab.BHP1997.DecompC165b.CoprimeTwinS72

/-- Pages 1 to 4 and Sections 2 to 5: exactly the statement of
DecompC165b.CoprimeTwinS72.sieve_data_coprime, with the same proof, from the proved corrected
Theorem 2 and the Section 5 weights twin of S130. CONDITIONAL on the Section 3, 4 and 5
inputs only. -/
theorem s4_sieve_data_coprime :
    type_of% @DecompC165b.CoprimeTwinS72.sieve_data_coprime := by
  have h4 := section3_mean_values
  obtain ⟨Bl, ηl, hηl, hl⟩ := section4_lower h4
  obtain ⟨Bu, ηu, hηu, hu⟩ := section4_upper h4
  obtain ⟨Br, ηr, hηr, hr⟩ := S130CoprimeWeights.section5_weights_coprime_of_s130 h4 DecompC165a.lemma9
  obtain ⟨η2, hη2, h2⟩ := S4LocalEnergy.s4_theorem2PosCoprime_paper (max Bl (max Bu Br))
  let η := min η2 (min ηl (min ηu (min ηr (8.8 / 10 ^ 5))))
  have hη : 0 < η := by dsimp [η]; positivity
  let ε := η / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεη : ε < η := by dsimp [ε]; linarith
  have hε2 : ε < η2 := lt_of_lt_of_le hεη (min_le_left _ _)
  have hεl : ε < ηl := lt_of_lt_of_le hεη
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hεu : ε < ηu := lt_of_lt_of_le hεη
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hεr : ε < ηr := lt_of_lt_of_le hεη
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hε1 : ε < 8.8 / 10 ^ 5 := lt_of_lt_of_le hεη
    (le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (min_le_right _ _))))
  let B := max Bl (max Bu Br)
  obtain ⟨u0, a0, hu0, hu01, ha0, X0, hs0⟩ := hl B ε (le_max_left _ _) hε hεl
  obtain ⟨u1, a1, hu11, hu1, ha1, X1, hs1⟩ := hu B ε
    (le_trans (le_max_left _ _) (le_max_right _ _)) hε hεu
  obtain ⟨v0, v1, b0, b1, hv0, hv, hv1, hb0, hb1, ⟨Xb, hsb⟩, hc0, hc1⟩ := hr B ε
    (le_trans (le_max_right _ _) (le_max_right _ _)) hε hεr
  have hu0' : 0.99 < u0 := by linarith
  have hu' : u0 ≤ u1 := le_trans hu01 hu11
  have hu1' : u1 < 1.01 := by linarith
  refine ⟨ε, u0, u1, v0, v1, hε, hε1, hu0', hu', hu1', hv0, hv, hv1, ?_⟩
  exact correlation_transfer_coprime (h2 ε hε hε2) hε hε1 hu0' hu' hu1' hv0 hv hv1
    ha0 ha1 hb0 hb1 hc0 hc1 ⟨max X0 (max X1 Xb), fun x hx =>
      ⟨fun k hk => ⟨hs0 x (le_trans (le_max_left _ _) hx) k hk,
        hs1 x (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) k hk⟩,
       hsb x (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx)⟩⟩

end LeanLab.BHP1997.DecompC165b.CoprimeTwinS4

namespace LeanLab.BHP1997.Theorem1CoprimeTwinS72.S4
open Classical Real Filter Decomp132
open LeanLab.BHP1997.Theorem1CoprimeTwinS72

/-- P0069 Theorem 1, pages 1 to 4: twin of Theorem1CoprimeTwinS72.theorem1_coprime_twin with
the same proof from s4_sieve_data_coprime. Section 2 enters only through the proved corrected
Theorem 2. CONDITIONAL on the Section 3, 4 and 5 inputs only. -/
theorem s4_theorem1_coprime_twin : Theorem1 := by
  obtain ⟨ε, u0, u1, v0, v1, hε, hε1, hu0, hu, hu1, hv0, hv, hv1, hdata⟩ :=
    DecompC165b.CoprimeTwinS4.s4_sieve_data_coprime
  have hm := constants15 hu0 hu hu1 hv0 hv hv1
  have hδ := theta12 hε hε1
  intro θ hθ
  apply cover_short_intervals (by linarith : 0 < (11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))
    (by linarith : (11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)) < 1)
    (lt_of_lt_of_le hδ.1 hθ)
  intro A hA
  obtain ⟨C, hC⟩ := hdata A hA
  refine ⟨C, fun x hx => ?_⟩
  obtain ⟨I, J, a0, a1, b0, b1, E, ha, hb, hE, hcorr⟩ := hC x hx
  have hsub : (Finset.Icc ⌈x⌉₊ ⌊x + x ^ ((11 / 20 + ε) * (2 * (1 / 16 - 1 / 10 ^ 5)))⌋₊).filter
      (fun N => Even N ∧ ¬ IsGoldbachSum N) ⊆ E := by
    intro N hN
    obtain ⟨hNI, hEven, hnot⟩ := Finset.mem_filter.mp hN
    by_contra hNE
    obtain ⟨r, hr, h01, h10, h11⟩ := hcorr N hNI hEven hNE
    have hpos := correlation_positive hm hr h01 h10 h11
    have hle := convolution_sandwich ha hb N
    rw [prime_convolution_zero I J hnot] at hle
    linarith
  exact lt_of_le_of_lt (by exact_mod_cast Finset.card_le_card hsub) hE


end LeanLab.BHP1997.Theorem1CoprimeTwinS72.S4
