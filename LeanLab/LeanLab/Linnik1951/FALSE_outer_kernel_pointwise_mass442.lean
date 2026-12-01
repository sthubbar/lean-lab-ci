/-
FALSE. Unit sweepB1129, burst fable-20261129, session S17.
The leaf outer_kernel_pointwise_mass442 of SPLIT_outer_kernel_mass_bound442 is false as
stated: no constant G works. Its doc comment says that the lower bound on the frequency
keeps the argument of the kernel base a fixed gap away from pi over two. P0093 page 157
prints the argument as pi over two minus arctg of 1 over 2 pi alpha N, so the gap is about
1 over 2 pi alpha N and it shrinks when alpha N grows. At R equal to 1 and alpha equal to 1
the absolute kernel mass is at least a constant times N minus 1 times the cube of log N,
by outer_mass_lower452 of Decomp452c, while the leaf allows only G times the square root
of N times the cube of log N. This is a defect of the formal split, not of the paper:
P0093 integrates the signed kernel in alpha first, equations 4.4 to 4.6 on pages 157
and 158, and never bounds the absolute mass on the outer interval.

The statement below is the negation of the leaf with its body restated character for
character. The leaf file is not imported; no theorem here uses the leaf.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Decomp452c

namespace LeanLab.Linnik1951

open MeasureTheory

/-- P0093 page 157, the display of arg x before equation 4.4. The pointwise absolute
kernel mass bound of the leaf outer_kernel_pointwise_mass442 fails: at R equal to 1 and
alpha equal to 1 the mass grows like N, not like the square root of N. -/
theorem not_outer_kernel_pointwise_mass442 :
    ¬ (∃ G : ℝ, 0 < G ∧ ∀ N : ℕ, 3 ≤ N → ∀ R : ℝ, 1 ≤ R →
      R ≤ (N : ℝ) ^ (2 / 7 : ℝ) →
      ∀ α ∈ Set.Icc (4 / (N : ℝ)) (1 / R),
        (∫ t : ℝ,
          ‖(((1 / (N : ℝ) : ℝ) : ℂ) + ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I) ^
              (-(mellinLine1622 N t)) * Complex.Gamma (mellinLine1622 N t)‖ *
            Real.log ((N : ℝ) * (|t| + 2)) ^ 3) ≤
          G * Real.sqrt (N : ℝ) * Real.log N ^ 3) := by
  rintro ⟨G, hG, hbound⟩
  let c : ℝ := Real.pi / (3 * Real.sqrt (2 * Real.pi)) / (1 + 2 * Real.pi) * Real.exp (-1)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 * G / c) ^ 2)
  let N : ℕ := max 9 M
  have hN9 : 9 ≤ N := le_max_left _ _
  have hNM : M ≤ N := le_max_right _ _
  have hn : (9 : ℝ) ≤ N := by exact_mod_cast hN9
  have hnp : (0 : ℝ) < N := by linarith
  have hMN : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNM
  have hNbig : (2 * G / c) ^ 2 < (N : ℝ) := lt_of_lt_of_le hM hMN
  have hsq : 2 * G / c < Real.sqrt (N : ℝ) :=
    (Real.lt_sqrt (by positivity)).mpr hNbig
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlo := outer_mass_lower452 N hN9 1 ⟨by norm_num, le_rfl⟩
  have hup := hbound N (by omega) 1 le_rfl
    (Real.one_le_rpow (by linarith) (by norm_num)) 1
    ⟨(div_le_one hnp).mpr (by linarith), by norm_num⟩
  have htot : c * ((N : ℝ) - 1) * Real.log (N : ℝ) ^ 3 ≤
      G * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ^ 3 := hlo.trans hup
  have h1 : c * ((N : ℝ) - 1) ≤ G * Real.sqrt (N : ℝ) :=
    (mul_le_mul_iff_left₀ (pow_pos hl 3)).mp htot
  have hs0 : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hnp
  have hss : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hnp.le
  have h2 : 2 * G < c * Real.sqrt (N : ℝ) := by
    have := (div_lt_iff₀ hc).mp hsq
    linarith
  have h3 : 2 * G * Real.sqrt (N : ℝ) < c * (N : ℝ) := by
    calc
      2 * G * Real.sqrt (N : ℝ) < c * Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
        mul_lt_mul_of_pos_right h2 hs0
      _ = c * (N : ℝ) := by rw [mul_assoc, hss]
  have h4 : c * 9 ≤ c * (N : ℝ) := mul_le_mul_of_nonneg_left hn hc.le
  have h5 : c * ((N : ℝ) - 1) = c * (N : ℝ) - c := by ring
  have h6 : 0 < G * Real.sqrt (N : ℝ) := mul_pos hG hs0
  linarith

end LeanLab.Linnik1951

#print axioms LeanLab.Linnik1951.not_outer_kernel_pointwise_mass442
