import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_montgomery_zeta1129
import LeanLab.LanguascoPintzZaccagnini2007.MontgomeryKernel855
import LeanLab.LanguascoPintzZaccagnini2007.Montgomery1129HelpersB_k3q

/-!
One level below `leaf_montgomery_thm12_3_zeta1129`: Montgomery, Topics in Multiplicative Number
Theory, LNM 227, printed pages 110 to 112, the proof of display 12.16.

The printed proof has four parts.
1. Zero detection and well spaced representatives, printed pages 104 to 106, displays 12.24 to
   12.28, with the contour moved to the abscissa `α - σ`, printed page 110.
2. Two applications of the large values estimate of printed page 66, display 8.11, with `θ = α`.
   They give display 12.41, `R₁ ≪ Y^(2-2σ) (log T)^6` when `X^(2σ-1-α) ≥ A₁ M (log T)^5`, and
   display 12.43, `R₂ ≪ X^(2-2α) Y^(2α-2σ) M² (log T)^5` when display 12.42 holds,
   `Y^(2σ-2α) ≥ A₂ M³ X^(1-α) (log T)^4`.
3. Display 12.28, `N(σ, T) ≪ (R + 1) (log T)²` with `R ≤ R₁ + R₂`.
4. The choice of `X` and `Y`, printed page 112: "We take X so equality holds in (12.40) and Y so
   equality holds in (12.42)". The reference to 12.40 must mean the unnumbered condition before
   display 12.41.

Here parts 1 to 3 are one LEAF, `leaf_montgomery_12_41_12_43_zeta1129`, the bound for `N(σ, T)`
in terms of free parameters `X` and `Y`. Part 4 is machine checked with no `sorry`:
`montgomery_thm12_3_choice1129` and the main range of `leaf_montgomery_thm12_3_zeta1129_split`.

The printed proof replaces `log Y` by `log T` without comment, displays 12.30 to 12.31 and 12.40
to 12.41, so it needs `log Y ≪ log T`; and it assumes `σ < 1 - 1/log T`, printed page 111. The
range where the chosen `Y` is not a bounded power of `T`, or where `σ ≥ 1 - 1/log T`, is not
covered by the printed argument. It is kept as the LEAF
`leaf_montgomery_thm12_3_corner_zeta1129`, a restriction of the parent statement to `σ < 1` and
that range. The range `σ ≥ 1` is proved here, there being no zeros there. See the
QUESTION in the notes.

`leaf_montgomery_thm8_4_1129` states display 8.11 as printed. It is the input of part 2 and is
not yet wired: the wiring of part 1 needs the mollified Dirichlet polynomial of display 12.24.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: Montgomery, LNM 227, printed page 66, Montgomery's Theorem 8.4, displays 8.9 to 8.11:
for `S(s) = ∑_{n=N}^{2N} a_n n^(-s)` and a finite set of points `s = σ + it` with `σ ≥ σ₀`,
`|t| ≤ T`, and `|t - t'| ≥ δ` for distinct points,
`∑ |S(s)|² ≪ (1 + δ⁻¹) (N + |set| M(θ, 4T) N^θ) ∑_{n=N}^{2N} |a_n|² n^(-2σ₀)`, where
`0 ≤ σ₀ ≤ 1`. `M` is any upper bound for `|ζ|` on the region of display 8.9 with `4T`. The print
gives no range for `θ`; the range `1/2 ≤ θ ≤ 1` of its use on printed pages 111 and 112 is taken.
Class HARD. CITED: Montgomery 1971 chapter 8, pages 66 to 69. Not yet used by the wiring below. -/
theorem leaf_montgomery_thm8_4_1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T θ M : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T → 1 / 2 ≤ θ → θ ≤ 1 →
      (∀ s : ℂ, θ ≤ s.re → |s.im| ≤ 4 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
        (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
          C * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * M * (N : ℝ) ^ θ) *
            ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀) := by
  have hzeta : 1 ≤ ‖riemannZeta (2 : ℂ)‖ := by
    rw [riemannZeta_two, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
    nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
  obtain ⟨C, hC, hker⟩ := montgomery_zeta_kernel_task855
  refine ⟨18 * C, by positivity, ?_⟩
  intro N a P σ₀ δ T θ M hN _ _ hδ hT hθ hθ₁ hζ hP hsep
  have hM : 1 ≤ M := hzeta.trans (hζ 2 (by norm_num; linarith) (by norm_num; linarith) (by norm_num))
  exact montgomery_large_values_of_kernel_task855 N hN a P σ₀ δ T θ M C hδ
    (by linarith) hC hP hsep (hker N θ T M hN hθ hθ₁ hT hM hζ)

#print axioms leaf_montgomery_thm8_4_1129

set_option maxHeartbeats 4000000 in
/-- LEAF: Montgomery, LNM 227, printed pages 110 to 112, displays 12.28, 12.41, 12.42 and 12.43
in the proof of Montgomery's Theorem 12.3: for `T ≥ 2`, `1/2 ≤ α ≤ 1`,
`(1 + α)/2 < σ < 1 - 1/log T`, and parameters `1 ≤ X ≤ Y`, `Y` larger than an absolute constant,
with `X^(2σ-1-α) ≥ A₁ M (log T)^5` and `Y^(2σ-2α) ≥ A₂ M³ X^(1-α) (log T)^4`,
`N(σ, T) ≪ (Y^(2-2σ) (log T)^6 + X^(2-2α) Y^(2α-2σ) M² (log T)^5 + 1) (log T)²`.
`M` is any upper bound for `|ζ|` on the region of display 12.15 with `8T`. The print writes
`log T` for `log Y` throughout; the hypothesis `log Y ≤ B log T` makes that step valid, and the
constants depend on `B`. Count with multiplicity over any finite set of zeros. Class HARD.
CITED: Montgomery 1971 chapter 12, pages 104 to 112, with chapter 8 display 8.11. -/
theorem leaf_montgomery_12_41_12_43_zeta1129 :
    ∀ B : ℝ, 1 ≤ B → ∃ A₁ A₂ Y₀ C : ℝ, 1 ≤ A₁ ∧ 1 ≤ A₂ ∧ 1 ≤ Y₀ ∧ 0 ≤ C ∧
      ∀ α σ T M X Y : ℝ, 1 / 2 ≤ α → α ≤ 1 → (1 + α) / 2 < σ → σ < 1 - 1 / Real.log T → 2 ≤ T →
      (∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      1 ≤ X → X ≤ Y → Y₀ ≤ Y → Real.log Y ≤ B * Real.log T →
      A₁ * M * Real.log T ^ (5 : ℕ) ≤ X ^ (2 * σ - 1 - α) →
      A₂ * M ^ (3 : ℕ) * X ^ (1 - α) * Real.log T ^ (4 : ℕ) ≤ Y ^ (2 * σ - 2 * α) →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * (Y ^ (2 - 2 * σ) * Real.log T ^ (6 : ℕ) +
              X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * Real.log T ^ (5 : ℕ)) + 1) *
            Real.log T ^ (2 : ℕ) := by
  intro B hB
  obtain ⟨C0, hC0, hC0b⟩ := zero_count_interval_exists_k3q
  obtain ⟨Kres0, hKres01, hKres0b⟩ := detector_residue_small_k3q
  obtain ⟨Kser, hKser1, hKserb⟩ := detector_series_tail_small_k3q
  obtain ⟨Kzt, hKzt1, hKztb⟩ := vertical_tail_small_k3q
  obtain ⟨Cγint, hCγint0, hCγintb⟩ := gamma_integral_interval_bound_k3q
  obtain ⟨C_LV, hC_LV0, hLV⟩ := leaf_montgomery_thm8_4_1129
  let Kres : ℝ := max Kres0 (2 * Kzt + 2)
  have hKres1 : 1 ≤ Kres := le_trans hKres01 (le_max_left _ _)
  have hKreslarge : 2 * Kzt + 2 ≤ Kres := le_max_right _ _
  have hKresb : ∀ (X : ℕ) (Y : ℝ) (ρ : ℂ) (N : ℝ),
      1 ≤ Y → 1 ≤ N → (X : ℝ) ≤ Y → Y ≤ Real.exp N →
      3 / 4 ≤ ρ.re → ρ.re < 1 → Kres * N ≤ |ρ.im| →
      ‖(∑ m ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-(1 : ℂ))) *
          (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ)‖ ≤ 1 / 6 := by
    intro X Y ρ N hY hN hXY hYN h34 h1 hhigh
    have hN0 : 0 ≤ N := by linarith only [hN]
    have hle : Kres0 * N ≤ Kres * N :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hN0
    exact hKres0b X Y ρ N hY hN hXY hYN h34 h1 (hle.trans hhigh)
  let Q : ℝ := B + C0 + Kres + Kser + Kzt + Cγint + C_LV + 100
  have hQ100 : 100 ≤ Q := by
    dsimp [Q]; linarith only [hB, hC0, hKres1, hKser1, hKzt1, hCγint0, hC_LV0]
  have hQpos : 0 < Q := by linarith only [hQ100]
  let J1c : ℝ := 2 / Real.log 2 + 3
  let J2c : ℝ := 1 / Real.log 2 + 3
  let Klog : ℝ := 3 + Real.log 2
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hJ2cpos : 0 < J2c := by
    dsimp [J2c]; exact add_pos (one_div_pos.mpr hl2) (by norm_num)
  have hKlogpos : 0 < Klog := by dsimp [Klog]; positivity
  let c1 : ℝ := Real.pi / (6 * (Cγint + 1))
  have hCγ1pos : 0 < Cγint + 1 := by linarith only [hCγint0]
  have hc1pos : 0 < c1 := by
    dsimp [c1]; exact div_pos Real.pi_pos (by positivity)
  let Cs : ℝ := max Kres (2 * Kzt)
  have hCs1 : 1 ≤ Cs := le_trans hKres1 (le_max_left _ _)
  let A1min : ℝ := 256 * C_LV * J1c ^ 3 * Klog ^ 3 * B ^ 6
  let A2min : ℝ := 8 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2
  let CmainI : ℝ := 128 * C_LV * J1c ^ 3 * Klog ^ 3 * B ^ 6
  let CmainII : ℝ := 8 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2
  let Csmall : ℝ := C0 * (2 * (Kres + 1) * (B + 2) + 4)
  let Cbig : ℝ := C0 * (8 * Kzt * (B + 2) + 2)
  let Cmin : ℝ := Cbig * max CmainI CmainII + Csmall
  let T0 : ℝ := Real.exp (48 * Q ^ 2 + 100)
  have hT02 : 2 ≤ T0 := by
    have harg : 1 ≤ 48 * Q ^ 2 + 100 := by nlinarith only [hQ100, sq_nonneg Q]
    calc (2 : ℝ) ≤ 1 + (48 * Q ^ 2 + 100) := by linarith only [harg]
      _ ≤ Real.exp (48 * Q ^ 2 + 100) := by
          have h := Real.add_one_le_exp (48 * Q ^ 2 + 100)
          linarith only [h]
  let CsmallT : ℝ := C0 * (2 * T0 + 2) * (Real.log (2 * T0 + 10) / (Real.log 2) ^ 2)
  let A₁ : ℝ := max 1 A1min
  let A₂ : ℝ := max 1 A2min
  let Y₀ : ℝ := max Kser (max 1000 (Q ^ 2))
  let C : ℝ := max 1 (max Cmin CsmallT)
  refine ⟨A₁, A₂, Y₀, C, le_max_left _ _, le_max_left _ _, ?_, ?_, ?_⟩
  · exact le_trans hKser1 (le_max_left _ _)
  · exact le_trans zero_le_one (le_max_left _ _)
  intro α σ T M X Y hα0 hαle hσlo hσhi hT2 hM hX1 hXY hYY0 hlogY hcond1 hcond2 S hS
  have hTpos : 0 < T := by linarith only [hT2]
  let L : ℝ := Real.log T
  have hL0 : 0 < L := Real.log_pos (by linarith only [hT2])
  have hTL : T = Real.exp L := by dsimp [L]; exact (Real.exp_log hTpos).symm
  have hL4 : 4 < L := by
    have hlt : (1 + α) / 2 < 1 - 1 / L := lt_trans hσlo hσhi
    have h3 : (3 : ℝ) / 4 < 1 - 1 / L := by linarith only [hlt, hα0]
    have h3b : (1 : ℝ) / L < 1 / 4 := by linarith only [h3]
    have h1 : (1 : ℝ) < (1 / 4) * L := (div_lt_iff₀ hL0).mp h3b
    linarith only [h1]
  have hL1 : 1 ≤ L := by linarith only [hL4]
  have hαlt1 : α < 1 := by
    have h1 : (1 + α) / 2 < 1 - 1 / L := lt_trans hσlo hσhi
    have hinv : 0 < 1 / L := one_div_pos.mpr hL0
    linarith only [h1, hinv]
  have hσlt1 : σ < 1 := by
    have hinv : 0 < 1 / L := one_div_pos.mpr hL0
    linarith only [hσhi, hinv]
  have hσge34 : (3 : ℝ) / 4 < σ := by linarith only [hσlo, hα0]
  have hσ0 : 0 < σ := by linarith only [hσge34]
  have hσgtα : α < σ := by nlinarith only [hσlo, hαlt1]
  have hgap_pos : 0 < 1 - α := by linarith only [hαlt1]
  have hgap_gt : 2 / L < 1 - α := by
    have hlt : (1 + α) / 2 < 1 - 1 / L := lt_trans hσlo hσhi
    have h2 : 1 + α < 2 - 2 / L := by
      have hdiv := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hlt
      have heq : (1 - 1 / L) * 2 = 2 - 2 / L := by ring
      linarith only [hdiv, heq]
    linarith only [h2]
  have hsa : 1 / L < σ - α := by
    have h1 : 1 / L < (1 - α) / 2 := by
      have hg := hgap_gt
      rw [show (2 : ℝ) / L = 2 * (1 / L) by ring] at hg
      linarith only [hg]
    linarith only [h1, hσlo]
  have he0 : 0 < 2 * σ - 1 - α := by linarith only [hσlo, hαle]
  have hele : 2 * σ - 1 - α < 1 := by linarith only [hσlt1, hα0]
  have hp0 : 0 < 2 - 2 * σ := by linarith only [hσlt1]
  have hp1 : 2 - 2 * σ ≤ 1 := by linarith only [hσge34]
  have hM1 : 1 ≤ M := by
    have hzeta2 : 1 ≤ ‖riemannZeta (2 : ℂ)‖ := by
      rw [riemannZeta_two]
      have h : ((Real.pi : ℂ) ^ 2 / 6) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith only [Real.pi_gt_three]
    refine le_trans hzeta2 (hM 2 ?_ ?_ ?_)
    · simp; linarith only [hαle]
    · simp; linarith only [hT2]
    · have h21 : (2 : ℂ) - 1 = 1 := by norm_num
      rw [h21]
      norm_num
  have hM0 : 0 < M := by linarith only [hM1]
  have hY1 : 1 ≤ Y := le_trans hX1 hXY
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hY1000 : 1000 ≤ Y := by
    have h1 : 1000 ≤ max Kser (max 1000 (Q ^ 2)) :=
      le_trans (le_max_left 1000 (Q ^ 2)) (le_max_right _ _)
    exact le_trans h1 hYY0
  have hKserY : Kser ≤ Y := le_trans (le_max_left Kser _) hYY0
  have hQ2leY : Q ^ 2 ≤ Y := by
    have h1 : Q ^ 2 ≤ max 1000 (Q ^ 2) := le_max_right _ _
    have h2 : max 1000 (Q ^ 2) ≤ max Kser (max 1000 (Q ^ 2)) := le_max_right _ _
    exact le_trans (le_trans h1 h2) hYY0
  let X0 : ℕ := ⌊X⌋₊
  let Y2 : ℕ := ⌊Y ^ 2⌋₊
  have hX0nat : 1 ≤ X0 := by
    have h1 : (1 : ℕ) ≤ ⌊X⌋₊ :=
      (Nat.le_floor_iff (show (0 : ℝ) ≤ X by linarith only [hX1])).mpr (by simpa using hX1)
    simpa [X0] using h1
  have hX0leX : (X0 : ℝ) ≤ X := by
    dsimp [X0]; exact Nat.floor_le (by linarith only [hX1])
  have hXle2X0 : X ≤ 2 * (X0 : ℝ) := by
    have hlt : X < (X0 : ℝ) + 1 := by
      dsimp [X0]; exact Nat.lt_floor_add_one X
    have hge1 : (1 : ℝ) ≤ X0 := by exact_mod_cast hX0nat
    linarith only [hlt, hge1]
  have hX0Y : (X0 : ℝ) ≤ Y := hX0leX.trans hXY
  have hY2le : (Y2 : ℝ) ≤ Y ^ 2 := by
    dsimp [Y2]; exact Nat.floor_le (by positivity)
  have hYsq_le : Y ≤ Y ^ 2 - 1 := by nlinarith only [hY1000]
  have hX0leY2 : X0 < Y2 := by
    have h1 : ((X0 + 1 : ℕ) : ℝ) ≤ Y ^ 2 := by
      push_cast; linarith only [hX0leX, hXY, hYsq_le]
    have h2 : X0 + 1 ≤ ⌊Y ^ 2⌋₊ :=
      (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ Y ^ 2)).mpr h1
    dsimp [Y2]
    omega
  have hY2pos : 1 ≤ Y2 := le_trans hX0nat (le_of_lt hX0leY2)
  let N : ℝ := (B + 2) * L
  have hN1 : 1 ≤ N := by
    dsimp [N]; nlinarith only [hB, hL4]
  have hNge3L : 3 * L ≤ N := by dsimp [N]; nlinarith only [hB, hL0]
  have hBLN : B * L ≤ N := by dsimp [N]; nlinarith only [hL0]
  have hYexpBL : Y ≤ Real.exp (B * L) := by
    calc Y = Real.exp (Real.log Y) := (Real.exp_log hYpos).symm
      _ ≤ Real.exp (B * L) := Real.exp_le_exp.mpr hlogY
  have hYexpN : Y ≤ Real.exp N :=
    hYexpBL.trans (Real.exp_le_exp.mpr hBLN)
  have hXN : (X0 : ℝ) ≤ Real.exp N := (hX0leX.trans hXY).trans hYexpN
  have hX0expBL : (X0 : ℝ) ≤ Real.exp (B * L) := (hX0leX.trans hXY).trans hYexpBL
  have h1αN : 1 / (1 - α) ≤ N := by
    have h1 : 1 / (1 - α) < L / 2 := by
      rw [div_lt_iff₀ hgap_pos]
      have h' : (2 : ℝ) < (1 - α) * L := by
        have := (div_lt_iff₀ hL0).mp hgap_gt
        linarith only [this]
      nlinarith only [h']
    linarith only [h1, hNge3L, hL0]
  have h2Texp : 2 * T ≤ Real.exp N := by
    have h2le : (2 : ℝ) ≤ Real.exp (2 * L) := by
      have h := Real.add_one_le_exp (2 * L)
      linarith only [h, hL4]
    have h3 : 2 * T ≤ Real.exp (3 * L) := by
      rw [hTL]
      calc 2 * Real.exp L ≤ Real.exp (2 * L) * Real.exp L :=
            mul_le_mul_of_nonneg_right h2le (Real.exp_pos L).le
        _ = Real.exp (3 * L) := by
            rw [← Real.exp_add]; congr 1; ring
    refine h3.trans (Real.exp_le_exp.mpr ?_)
    dsimp [N]; nlinarith only [hB, hL0]
  have hM8 : ∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ M := by
    intro s h1 h2 h3
    exact hM s h1 h2 h3
  have hcond1L : A₁ * M * L ^ (5 : ℕ) ≤ X ^ (2 * σ - 1 - α) := by
    simpa [L] using hcond1
  have hcond2L : A₂ * M ^ (3 : ℕ) * X ^ (1 - α) * L ^ (4 : ℕ) ≤
      Y ^ (2 * σ - 2 * α) := by
    simpa [L] using hcond2
  have hSbasic : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ (1 : ℝ) / 2 ≤ ρ.re ∧
      ρ.re < 1 ∧ |ρ.im| ≤ T := by
    intro ρ hρ
    obtain ⟨hζ, hre, him⟩ := hS ρ hρ
    refine ⟨hζ, ?_, ?_, him⟩
    · linarith only [hσge34, hre]
    · by_contra h
      push Not at h
      exact riemannZeta_ne_zero_of_one_le_re h hζ
  -- large-T branch constants
  let Z : ℝ := Kzt * N
  by_cases hTlarge : T0 ≤ T
  · have hZdef : Z = Kzt * N := rfl
    have hQ2L : 48 * Q ^ 2 ≤ L := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < T0) hTlarge
      dsimp [T0] at h
      rw [Real.log_exp] at h
      dsimp [L]
      linarith only [h]
    have hT_ge_L4 : L ^ 4 / 24 ≤ T := by
      have h := Real.pow_div_factorial_le_exp L hL0.le 4
      norm_num [Nat.factorial] at h
      rw [hTL]
      simpa using h
    have hL100 : 100 ≤ L := by
      have hQ2 : (100 : ℝ) ^ 2 ≤ Q ^ 2 :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hQ100 2
      nlinarith only [hQ2L, hQ2]
    have hT_ge_2L2 : 2 * L ^ 2 ≤ T := by
      have hL2pos : 0 ≤ L ^ 2 := sq_nonneg L
      have hL2ge : 48 ≤ L ^ 2 := by
        have hsq : (100 : ℝ) ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hL100 2
        norm_num at hsq
        linarith only [hsq]
      have hmul : L ^ 2 * 48 ≤ L ^ 2 * L ^ 2 :=
        mul_le_mul_of_nonneg_left hL2ge hL2pos
      have h2 : 2 * L ^ 2 ≤ L ^ 4 / 24 := by
        have heq : L ^ 2 * L ^ 2 = L ^ 4 := by ring
        linarith only [hmul, heq]
      linarith only [hT_ge_L4, h2]
    have hZle : Z ≤ 2 * Q ^ 2 * L := by
      have hKztQ : Kzt ≤ Q := by dsimp [Q]; linarith only [hB, hC0, hKres1, hKser1, hCγint0, hC_LV0]
      have hB2Q : B + 2 ≤ 2 * Q := by dsimp [Q]; linarith only [hB, hC0, hKres1, hKser1, hKzt1, hCγint0, hC_LV0]
      calc Z = Kzt * ((B + 2) * L) := by dsimp [Z, N]
        _ ≤ Q * ((2 * Q) * L) := by
            apply mul_le_mul hKztQ _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hB2Q hL0.le
        _ = 2 * Q ^ 2 * L := by ring
    have hZ1 : 1 ≤ Z := by
      rw [hZdef]
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ Kzt * N := mul_le_mul hKzt1 hN1 (by norm_num) (by linarith only [hKzt1])
    have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ1
    have hZT : Z ≤ T := by
      have h1 : Z ≤ L ^ 2 / 2 := by
        have hQ2 : 48 * Q ^ 2 ≤ L := hQ2L
        nlinarith only [hZle, hQ2L, hL0]
      linarith only [h1, hT_ge_2L2, hT2]
    have hδ4pos : (0 : ℝ) < 4 * Z := by linarith only [hZpos]
    have hδ4ge1 : (1 : ℝ) ≤ 4 * Z := by linarith only [hZ1]
    let S_low : Finset ℂ := S.filter (fun ρ => ¬ (Kres * N ≤ |ρ.im|))
    let S_high : Finset ℂ := S.filter (fun ρ => Kres * N ≤ |ρ.im|)
    have hsplitS : (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
        (∑ ρ ∈ S_low, (analyticOrderNatAt riemannZeta ρ : ℝ)) +
        (∑ ρ ∈ S_high, (analyticOrderNatAt riemannZeta ρ : ℝ)) := by
      have h := Finset.sum_filter_add_sum_filter_not S (fun ρ : ℂ => Kres * N ≤ |ρ.im|)
        (fun ρ : ℂ => (analyticOrderNatAt riemannZeta ρ : ℝ))
      rw [← h]
      dsimp [S_low, S_high]
      ring
    have hKN_le : Kres * N ≤ 2 * Q ^ 2 * L := by
      have hKresQ : Kres ≤ Q := by dsimp [Q]; linarith only [hB, hC0, hKser1, hKzt1, hCγint0, hC_LV0]
      have hB2Q : B + 2 ≤ 2 * Q := by dsimp [Q]; linarith only [hB, hC0, hKres1, hKser1, hKzt1, hCγint0, hC_LV0]
      calc Kres * N = Kres * ((B + 2) * L) := by dsimp [N]
        _ ≤ Q * ((2 * Q) * L) := by
            apply mul_le_mul hKresQ _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hB2Q hL0.le
        _ = 2 * Q ^ 2 * L := by ring
    have hlow_bound : (∑ ρ ∈ S_low, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        Csmall * L ^ 2 := by
      have hδ1 : (1 : ℝ) ≤ Kres * N := by
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ Kres * N := mul_le_mul hKres1 hN1 (by norm_num) (by linarith only [hKres1])
      have hheight : |(0 : ℝ)| + 3 * (Kres * N) + 10 ≤ 2 * T := by
        rw [abs_zero]
        have h1 : 3 * (Kres * N) ≤ 6 * Q ^ 2 * L := by linarith only [hKN_le]
        have h2 : 6 * Q ^ 2 * L ≤ L ^ 2 / 8 := by
          have hQ2pos : 0 ≤ Q ^ 2 := sq_nonneg Q
          nlinarith only [hQ2L, hL0]
        have hLsq4 : (16 : ℝ) ≤ L ^ 2 := by nlinarith only [hL4]
        linarith only [hT_ge_2L2, h1, h2, hLsq4]
      have hlow_zeros : ∀ ρ ∈ S_low, riemannZeta ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧
          ρ.re < 1 ∧ |ρ.im - 0| ≤ Kres * N := by
        intro ρ hρ
        have hρS : ρ ∈ S := (Finset.mem_filter.mp hρ).1
        have hnot : ¬ (Kres * N ≤ |ρ.im|) := (Finset.mem_filter.mp hρ).2
        obtain ⟨hζ, hre, hre1, him⟩ := hSbasic ρ hρS
        refine ⟨hζ, hre, hre1, ?_⟩
        have hlt : |ρ.im| < Kres * N := lt_of_not_ge hnot
        simpa using hlt.le
      have hlowapp := hC0b T 0 (Kres * N) S_low hT2 hδ1 hheight hlow_zeros
      have hcoef_le : 2 * (Kres * N) + 2 ≤ (2 * (Kres + 1) * (B + 2) + 4) * L := by
        have hstep : (2 : ℝ) ≤ (2 * (B + 2) + 4) * L := by nlinarith only [hB, hL1]
        calc 2 * (Kres * N) + 2
            = 2 * Kres * (B + 2) * L + 2 := by dsimp [N]; ring
          _ ≤ 2 * Kres * (B + 2) * L + (2 * (B + 2) + 4) * L := by linarith only [hstep]
          _ = (2 * (Kres + 1) * (B + 2) + 4) * L := by ring
      have hCsmall_nonneg : 0 ≤ Csmall := by
        dsimp [Csmall]
        have h1 : 0 ≤ 2 * (Kres + 1) * (B + 2) + 4 := by nlinarith only [hKres1, hB]
        positivity
      calc (∑ ρ ∈ S_low, (analyticOrderNatAt riemannZeta ρ : ℝ))
          ≤ (C0 * (2 * (Kres * N) + 2)) * L := hlowapp
        _ = C0 * ((2 * (Kres * N) + 2) * L) := by ring
        _ ≤ C0 * ((2 * (Kres + 1) * (B + 2) + 4) * L ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hC0
            simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
              mul_le_mul_of_nonneg_right hcoef_le hL0.le
        _ = Csmall * L ^ 2 := by dsimp [Csmall]; ring
    obtain ⟨R, hRsub, hRsep, hRcover⟩ := exists_separated_cover_k3q S_high (4 * Z) hδ4pos
    have hRsubS : R ⊆ S := fun ρ hρ => (Finset.mem_filter.mp (hRsub hρ)).1
    have hRhigh : ∀ ρ ∈ R, Kres * N ≤ |ρ.im| := by
      intro ρ hρ
      exact (Finset.mem_filter.mp (hRsub hρ)).2
    let CI : ℂ → Prop := fun ρ => (1 / 4 : ℝ) ≤
      ‖∑ n ∈ Finset.Ioc X0 Y2,
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
          (Real.exp (-(n : ℝ) / Y) : ℂ)‖
    let P1 : Finset ℂ := R.filter (fun ρ => CI ρ)
    let P2 : Finset ℂ := R.filter (fun ρ => ¬ CI ρ)
    have hP1subR : P1 ⊆ R := Finset.filter_subset _ _
    have hP2subR : P2 ⊆ R := Finset.filter_subset _ _
    have hP1subS : P1 ⊆ S := fun ρ h => hRsubS (hP1subR h)
    have hP2subS : P2 ⊆ S := fun ρ h => hRsubS (hP2subR h)
    have hP1zeros : ∀ ρ ∈ P1, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T := by
      intro ρ hρ
      have hρS := hP1subS hρ
      obtain ⟨hζ, -, hre1, him⟩ := hSbasic ρ hρS
      have hσre : σ ≤ ρ.re := (hS ρ hρS).2.1
      exact ⟨hζ, hσre, him⟩
    have hP1sep : ∀ x ∈ P1, ∀ y ∈ P1, x ≠ y → (4 * Z) ≤ |x.im - y.im| := by
      intro x hx y hy hxy
      exact hRsep x (hP1subR hx) y (hP1subR hy) hxy
    have hP1class : ∀ ρ ∈ P1, (1 / 4 : ℝ) ≤
        ‖∑ n ∈ Finset.Ioc X0 Y2,
          (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
            (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ)‖ := by
      intro ρ hρ
      exact (Finset.mem_filter.mp hρ).2
    have hA1pos : 0 < A₁ := by
      dsimp [A₁]
      exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hA1large : 256 * C_LV * (2 / Real.log 2 + 3) ^ 3 * (3 + Real.log 2) ^ 3 * B ^ 6 ≤ A₁ := by
      have hle : A1min ≤ A₁ := le_max_right _ _
      simpa [A1min, J1c, Klog] using hle
    have hcIraw := classI_sep_bound_k3q B C_LV A₁ X Y M α σ T L X0 Y2
      hB hC_LV0 hA1pos hA1large hX1 hXY hY1 hL1 hlogY hT2 rfl hX0nat hX0leX hXle2X0
      hX0leY2 hY2le hα0 hαle hσlo hσlt1 hσ0 hM8 hM1 hcond1L hLV (4 * Z) hδ4ge1 P1
      hP1zeros hP1sep hP1class
    have hcI : (P1.card : ℝ) ≤ CmainI * Y ^ (2 - 2 * σ) * L ^ (6 : ℕ) := by
      simpa [CmainI, J1c, Klog] using hcIraw
    have hP2zeros : ∀ ρ ∈ P2, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T := by
      intro ρ hρ
      have hρS := hP2subS hρ
      obtain ⟨hζ, -, hre1, him⟩ := hSbasic ρ hρS
      have hσre : σ ≤ ρ.re := (hS ρ hρS).2.1
      exact ⟨hζ, hσre, him⟩
    have hP2sep : ∀ x ∈ P2, ∀ y ∈ P2, x ≠ y → (4 * Z) ≤ |x.im - y.im| := by
      intro x hx y hy hxy
      exact hRsep x (hP2subR hx) y (hP2subR hy) hxy
    have hP2high : ∀ ρ ∈ P2, Kres * N ≤ |ρ.im| := by
      intro ρ hρ
      exact hRhigh ρ (hP2subR hρ)
    have hP2not : ∀ ρ ∈ P2,
        ‖∑ n ∈ Finset.Ioc X0 Y2,
          (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
            (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ)‖ < 1 / 4 := by
      intro ρ hρ
      have hnot : ¬ CI ρ := (Finset.mem_filter.mp hρ).2
      exact lt_of_not_ge hnot
    have hA2large : 6 * C_LV * (1 / Real.log 2 + 3) ^ 2 * B ^ 2 /
        (Real.pi / (6 * (Cγint + 1))) ^ 2 ≤ A₂ := by
      have hbase : 6 * C_LV * J2c ^ 2 * B ^ 2 / c1 ^ 2 ≤ A2min := by
        dsimp [A2min]
        have hC0' : 0 ≤ C_LV := hC_LV0
        have hJB : (1 : ℝ) ≤ J2c * B := by
          have hJ1 : 1 ≤ J2c := by
            dsimp [J2c]; have := one_div_pos.mpr hl2; linarith only [this]
          have := mul_le_mul hJ1 hB (by norm_num) (by linarith only [hJ1])
          simpa using this
        have h6 : (6 : ℝ) ≤ 8 * (J2c * B) := by linarith only [hJB]
        have hnum : 6 * C_LV * J2c ^ 2 * B ^ 2 ≤ 8 * C_LV * J2c ^ 3 * B ^ 3 := by
          have hnon : 0 ≤ C_LV * J2c ^ 2 * B ^ 2 := by
            have hB0 : 0 < B := by linarith only [hB]
            positivity
          have hprod := mul_le_mul_of_nonneg_right h6 hnon
          have hrew : 8 * C_LV * J2c ^ 3 * B ^ 3 =
              8 * (J2c * B) * (C_LV * J2c ^ 2 * B ^ 2) := by ring
          rw [hrew]
          calc 6 * C_LV * J2c ^ 2 * B ^ 2 = 6 * (C_LV * J2c ^ 2 * B ^ 2) := by ring
            _ ≤ 8 * (J2c * B) * (C_LV * J2c ^ 2 * B ^ 2) := hprod
        have hc1sq : 0 < c1 ^ 2 := sq_pos_of_pos hc1pos
        exact div_le_div_of_nonneg_right hnum hc1sq.le
      have hle : A2min ≤ A₂ := le_max_right _ _
      have hthis := le_trans hbase hle
      simpa [J2c, c1] using hthis
    have hcIIraw := classII_sep_bound_k3q B C_LV Kres Kser Kzt Cγint A₂ X Y M α σ T L X0 Y2
      hB hC_LV0 hM1 hL1 hX1 hXY hY1 hY1000 hX0nat hX0leX hX0leY2 rfl
      hα0 hαle hαlt1 hσlo hσlt1 hσ0 hsa.le hT2 rfl hM8 hLV hcond2L hA2large
      hKres1 hKreslarge hKresb hKser1 hKserY hKserb hKzt1 hKztb hCγint0 hCγintb
      N Z hN1 h1αN hYexpN hXN hX0expBL h2Texp rfl hZT P2
      hP2zeros hP2sep hP2high hP2not
    have hcII : (P2.card : ℝ) ≤
        CmainII * X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ (2 : ℕ) * L ^ (5 : ℕ) := by
      simpa [CmainII, J2c, c1] using hcIIraw
    have hcardR : R.card = P1.card + P2.card := by
      have h := Finset.card_filter_add_card_filter_not (s := R) (p := CI)
      dsimp [P1, P2]
      exact h.symm
    have hRcard_bound : (R.card : ℝ) ≤
        CmainI * Y ^ (2 - 2 * σ) * L ^ (6 : ℕ) +
        CmainII * X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ (2 : ℕ) * L ^ (5 : ℕ) := by
      rw [hcardR]
      push_cast
      linarith only [hcI, hcII]
    let w : ℂ → ℝ := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ)
    have hw_nonneg : ∀ ρ, 0 ≤ w ρ := fun ρ => Nat.cast_nonneg _
    have hhigh_cover : (∑ ρ ∈ S_high, w ρ) ≤
        ∑ r ∈ R, ∑ ρ ∈ S_high.filter (fun ρ => |ρ.im - r.im| ≤ 4 * Z), w ρ :=
      sum_le_sum_cover_k3q R S_high w hw_nonneg (fun r ρ => |ρ.im - r.im| ≤ 4 * Z) hRcover
    have hTwin : 12 * Z + 10 ≤ T := by
      have h1 : 12 * Z ≤ L ^ 2 / 2 := by
        nlinarith only [hZle, hQ2L, hL0]
      have hLsq20 : (20 : ℝ) ≤ L ^ 2 := by nlinarith only [hL100]
      linarith only [hT_ge_2L2, h1, hLsq20]
    have hwindow_bound : ∀ r ∈ R,
        (∑ ρ ∈ S_high.filter (fun ρ => |ρ.im - r.im| ≤ 4 * Z), w ρ) ≤ Cbig * L ^ 2 := by
      intro r hr
      have hrS_high : r ∈ S_high := hRsub hr
      have hrS : r ∈ S := (Finset.mem_filter.mp hrS_high).1
      have hrT : |r.im| ≤ T := (hSbasic r hrS).2.2.2
      have hheight : |r.im| + 3 * (4 * Z) + 10 ≤ 2 * T := by
        have h1 : |r.im| + 12 * Z + 10 ≤ T + T := by linarith only [hrT, hTwin]
        linarith only [h1]
      have h4Z1 : (1 : ℝ) ≤ 4 * Z := hδ4ge1
      have hzeros : ∀ ρ ∈ S_high.filter (fun ρ => |ρ.im - r.im| ≤ 4 * Z),
          riemannZeta ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - r.im| ≤ 4 * Z := by
        intro ρ hρ
        have hρSh : ρ ∈ S_high := (Finset.mem_filter.mp hρ).1
        have hρS : ρ ∈ S := (Finset.mem_filter.mp hρSh).1
        have hdist : |ρ.im - r.im| ≤ 4 * Z := (Finset.mem_filter.mp hρ).2
        obtain ⟨hζ, hre, hre1, -⟩ := hSbasic ρ hρS
        exact ⟨hζ, hre, hre1, hdist⟩
      have hwin := hC0b T r.im (4 * Z)
        (S_high.filter (fun ρ => |ρ.im - r.im| ≤ 4 * Z)) hT2 h4Z1 hheight hzeros
      have hcoef : 2 * (4 * Z) + 2 ≤ (8 * Kzt * (B + 2) + 2) * L := by
        have hZval : Z = Kzt * ((B + 2) * L) := by rw [hZdef]
        have hstep : (2 : ℝ) ≤ 2 * L := by linarith only [hL4]
        calc 2 * (4 * Z) + 2 = 8 * Kzt * (B + 2) * L + 2 := by rw [hZval]; ring
          _ ≤ 8 * Kzt * (B + 2) * L + 2 * L := by linarith only [hstep]
          _ = (8 * Kzt * (B + 2) + 2) * L := by ring
      have hCbig_nonneg : 0 ≤ Cbig := by
        dsimp [Cbig]
        have h1 : 0 ≤ 8 * Kzt * (B + 2) + 2 := by nlinarith only [hKzt1, hB]
        positivity
      calc (∑ ρ ∈ S_high.filter (fun ρ => |ρ.im - r.im| ≤ 4 * Z), w ρ)
          ≤ (C0 * (2 * (4 * Z) + 2)) * L := hwin
        _ = C0 * ((2 * (4 * Z) + 2) * L) := by ring
        _ ≤ C0 * ((8 * Kzt * (B + 2) + 2) * L ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hC0
            simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
              mul_le_mul_of_nonneg_right hcoef hL0.le
        _ = Cbig * L ^ 2 := by dsimp [Cbig]; ring
    have hhigh_sum : (∑ ρ ∈ S_high, w ρ) ≤ (R.card : ℝ) * (Cbig * L ^ 2) := by
      calc (∑ ρ ∈ S_high, w ρ)
          ≤ ∑ r ∈ R, ∑ ρ ∈ S_high.filter (fun ρ => |ρ.im - r.im| ≤ 4 * Z), w ρ := hhigh_cover
        _ ≤ ∑ _r ∈ R, Cbig * L ^ 2 := Finset.sum_le_sum hwindow_bound
        _ = (R.card : ℝ) * (Cbig * L ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hhigh_bound : (∑ ρ ∈ S_high, w ρ) ≤
        Cbig * (CmainI * Y ^ (2 - 2 * σ) * L ^ (8 : ℕ) +
          CmainII * X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ (2 : ℕ) * L ^ (7 : ℕ)) := by
      have hCbig_nonneg : 0 ≤ Cbig := by
        dsimp [Cbig]
        have h1 : 0 ≤ 8 * Kzt * (B + 2) + 2 := by nlinarith only [hKzt1, hB]
        positivity
      calc (∑ ρ ∈ S_high, w ρ) ≤ (R.card : ℝ) * (Cbig * L ^ 2) := hhigh_sum
        _ ≤ (CmainI * Y ^ (2 - 2 * σ) * L ^ (6 : ℕ) +
              CmainII * X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ (2 : ℕ) * L ^ (5 : ℕ)) *
            (Cbig * L ^ 2) := by
            apply mul_le_mul_of_nonneg_right hRcard_bound
            exact mul_nonneg hCbig_nonneg (sq_nonneg L)
        _ = Cbig * (CmainI * Y ^ (2 - 2 * σ) * L ^ (8 : ℕ) +
              CmainII * X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ (2 : ℕ) * L ^ (7 : ℕ)) := by ring
    have hlow_nonneg : 0 ≤ (∑ ρ ∈ S_low, (analyticOrderNatAt riemannZeta ρ : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hhigh_nonneg : 0 ≤ (∑ ρ ∈ S_high, (analyticOrderNatAt riemannZeta ρ : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hC_ge : Cmin ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
    have hCmin_ge_I : Cbig * CmainI ≤ C := by
      have hmax : CmainI ≤ max CmainI CmainII := le_max_left _ _
      have hCbig_nonneg : 0 ≤ Cbig := by
        dsimp [Cbig]
        have h1 : 0 ≤ 8 * Kzt * (B + 2) + 2 := by nlinarith only [hKzt1, hB]
        positivity
      have h1 : Cbig * CmainI ≤ Cmin := by
        dsimp [Cmin]
        have h2 : Cbig * CmainI ≤ Cbig * max CmainI CmainII :=
          mul_le_mul_of_nonneg_left hmax hCbig_nonneg
        have h3 : 0 ≤ Csmall := by
          dsimp [Csmall]
          have h1 : 0 ≤ 2 * (Kres + 1) * (B + 2) + 4 := by nlinarith only [hKres1, hB]
          positivity
        linarith only [h2, h3]
      exact h1.trans hC_ge
    have hCmin_ge_II : Cbig * CmainII ≤ C := by
      have hmax : CmainII ≤ max CmainI CmainII := le_max_right _ _
      have hCbig_nonneg : 0 ≤ Cbig := by
        dsimp [Cbig]
        have h1 : 0 ≤ 8 * Kzt * (B + 2) + 2 := by nlinarith only [hKzt1, hB]
        positivity
      have h1 : Cbig * CmainII ≤ Cmin := by
        dsimp [Cmin]
        have h2 : Cbig * CmainII ≤ Cbig * max CmainI CmainII :=
          mul_le_mul_of_nonneg_left hmax hCbig_nonneg
        have h3 : 0 ≤ Csmall := by
          dsimp [Csmall]
          have h1 : 0 ≤ 2 * (Kres + 1) * (B + 2) + 4 := by nlinarith only [hKres1, hB]
          positivity
        linarith only [h2, h3]
      exact h1.trans hC_ge
    have hC_ge_small : Csmall ≤ C := by
      have h1 : Csmall ≤ Cmin := by
        dsimp [Cmin]
        have hCbig_nonneg : 0 ≤ Cbig := by
          dsimp [Cbig]
          have h1 : 0 ≤ 8 * Kzt * (B + 2) + 2 := by nlinarith only [hKzt1, hB]
          positivity
        have hmax_nonneg : 0 ≤ max CmainI CmainII := by
          have hI : 0 ≤ CmainI := by
            dsimp [CmainI]
            have hJ1 : 0 ≤ J1c := by dsimp [J1c]; positivity
            have hK : 0 ≤ Klog := by dsimp [Klog]; positivity
            have hB0 : 0 ≤ B := by linarith only [hB]
            positivity
          exact le_trans hI (le_max_left _ _)
        exact le_add_of_nonneg_left (mul_nonneg hCbig_nonneg hmax_nonneg)
      exact h1.trans hC_ge
    have hA_nonneg : 0 ≤ Y ^ (2 - 2 * σ) * L ^ (6 : ℕ) := by
      have h1 : 0 ≤ Y ^ (2 - 2 * σ) := Real.rpow_nonneg hYpos.le _
      positivity
    have hB_nonneg : 0 ≤ X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) := by
      have h1 : 0 ≤ X ^ (2 - 2 * α) := Real.rpow_nonneg (by linarith only [hX1]) _
      have h2 : 0 ≤ Y ^ (2 * α - 2 * σ) := Real.rpow_nonneg hYpos.le _
      have h3 : 0 ≤ M ^ 2 := sq_nonneg _
      have h4 : 0 ≤ L ^ 5 := pow_nonneg hL0.le 5
      positivity
    have htot : (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        C * (Y ^ (2 - 2 * σ) * L ^ (8 : ℕ) +
          X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (7 : ℕ)) +
          L ^ (2 : ℕ)) := by
      rw [hsplitS]
      have hlow_term : (∑ ρ ∈ S_low, w ρ) ≤ Csmall * L ^ 2 := by
        simpa [w] using hlow_bound
      have hhigh_term : (∑ ρ ∈ S_high, w ρ) ≤
          Cbig * (CmainI * Y ^ (2 - 2 * σ) * L ^ (8 : ℕ) +
            CmainII * X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ (2 : ℕ) * L ^ (7 : ℕ)) := by
        simpa [w] using hhigh_bound
      have hIterm : Cbig * CmainI * Y ^ (2 - 2 * σ) * L ^ (8 : ℕ) =
          Cbig * (CmainI * Y ^ (2 - 2 * σ) * L ^ (8 : ℕ)) := by ring
      have hIIterm : Cbig * CmainII * X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) *
          M ^ (2 : ℕ) * L ^ (7 : ℕ) =
          Cbig * (CmainII * X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ (2 : ℕ) * L ^ (7 : ℕ)) := by ring
      calc (∑ ρ ∈ S_low, w ρ) + ∑ ρ ∈ S_high, w ρ
          ≤ Csmall * L ^ 2 +
              Cbig * (CmainI * Y ^ (2 - 2 * σ) * L ^ (8 : ℕ) +
                CmainII * X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ (2 : ℕ) * L ^ (7 : ℕ)) :=
            add_le_add hlow_term hhigh_term
        _ ≤ C * (Y ^ (2 - 2 * σ) * L ^ (8 : ℕ) +
              X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (7 : ℕ)) +
              L ^ (2 : ℕ)) := by
            have h1 : Csmall * L ^ 2 ≤ C * L ^ 2 :=
              mul_le_mul_of_nonneg_right hC_ge_small (sq_nonneg L)
            have h2 : Cbig * CmainI * (Y ^ (2 - 2 * σ) * L ^ (8 : ℕ)) ≤
                C * (Y ^ (2 - 2 * σ) * L ^ (8 : ℕ)) :=
              mul_le_mul_of_nonneg_right hCmin_ge_I (by
                have h1 : 0 ≤ Y ^ (2 - 2 * σ) := Real.rpow_nonneg hYpos.le _
                positivity)
            have h3 : Cbig * CmainII * (X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) *
                  (M ^ (2 : ℕ) * L ^ (7 : ℕ))) ≤
                C * (X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (7 : ℕ))) :=
              mul_le_mul_of_nonneg_right hCmin_ge_II (by
                have h1 : 0 ≤ X ^ (2 - 2 * α) := Real.rpow_nonneg (by linarith only [hX1]) _
                have h2 : 0 ≤ Y ^ (2 * α - 2 * σ) := Real.rpow_nonneg hYpos.le _
                have h3 : 0 ≤ M ^ 2 := sq_nonneg _
                have h4 : 0 ≤ L ^ 7 := pow_nonneg hL0.le 7
                positivity)
            have hrew1 : Cbig * (CmainI * Y ^ (2 - 2 * σ) * L ^ (8 : ℕ)) =
                Cbig * CmainI * (Y ^ (2 - 2 * σ) * L ^ (8 : ℕ)) := by ring
            have hrew2 : Cbig * (CmainII * X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) *
                M ^ (2 : ℕ) * L ^ (7 : ℕ)) =
                Cbig * CmainII * (X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) *
                  (M ^ (2 : ℕ) * L ^ (7 : ℕ))) := by ring
            rw [mul_add, hrew1, hrew2]
            nlinarith only [h1, h2, h3]
    -- target normalization
    have hRHS_eq : C * (Y ^ (2 - 2 * σ) * Real.log T ^ (6 : ℕ) +
          X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * Real.log T ^ (5 : ℕ)) + 1) *
          Real.log T ^ (2 : ℕ) =
        C * (Y ^ (2 - 2 * σ) * L ^ (8 : ℕ) +
          X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (7 : ℕ)) +
          L ^ (2 : ℕ)) := by
      dsimp [L]
      ring
    rw [hRHS_eq]
    exact htot
  · -- small T
    have hTlt : T < T0 := lt_of_not_ge hTlarge
    have hTbig2 : 2 ≤ 2 * T0 + 10 := by linarith only [hT02]
    have hδ1 : (1 : ℝ) ≤ T := by linarith only [hT2]
    have hheight : |(0 : ℝ)| + 3 * T + 10 ≤ 2 * (2 * T0 + 10) := by
      rw [abs_zero]
      have h1 : T ≤ T0 := le_of_lt hTlt
      linarith only [h1, hT02]
    have hzeros : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 1 / 2 ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im - 0| ≤ T := by
      intro ρ hρ
      obtain ⟨hζ, hre, hre1, him⟩ := hSbasic ρ hρ
      refine ⟨hζ, hre, hre1, ?_⟩
      simpa using him
    have hsmallapp := hC0b (2 * T0 + 10) 0 T S hTbig2 hδ1 hheight hzeros
    have hlogpos : 0 ≤ Real.log (2 * T0 + 10) := by
      apply Real.log_nonneg
      linarith only [hT02]
    have hLge : Real.log 2 ≤ L := by
      dsimp [L]
      apply Real.log_le_log (by norm_num)
      linarith only [hT2]
    have hlog2pos : 0 < Real.log 2 := hl2
    have hL2ge : (Real.log 2) ^ 2 ≤ L ^ 2 := by
      have := pow_le_pow_left₀ hlog2pos.le hLge 2
      exact this
    have hfinal : (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ CsmallT * L ^ 2 := by
      have h1 : C0 * (2 * T + 2) ≤ C0 * (2 * T0 + 2) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        linarith only [hTlt]
      calc (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ))
          ≤ (C0 * (2 * T + 2)) * Real.log (2 * T0 + 10) := hsmallapp
        _ ≤ (C0 * (2 * T0 + 2)) * Real.log (2 * T0 + 10) :=
            mul_le_mul_of_nonneg_right h1 hlogpos
        _ ≤ (C0 * (2 * T0 + 2)) * ((Real.log (2 * T0 + 10) / (Real.log 2) ^ 2) * L ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg hC0 (by linarith only [hT02]))
            have hratio : 0 ≤ Real.log (2 * T0 + 10) / (Real.log 2) ^ 2 :=
              div_nonneg hlogpos (sq_nonneg _)
            have h2 : Real.log (2 * T0 + 10) ≤
                (Real.log (2 * T0 + 10) / (Real.log 2) ^ 2) * L ^ 2 := by
              rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hlog2pos)]
              have := mul_le_mul_of_nonneg_left hL2ge hlogpos
              simpa [mul_comm, mul_left_comm, mul_assoc] using this
            exact h2
        _ = CsmallT * L ^ 2 := by dsimp [CsmallT]; ring
    have hC_ge_smallT : CsmallT ≤ C := by
      have h1 : CsmallT ≤ max Cmin CsmallT := le_max_right _ _
      exact h1.trans (le_max_right _ _)
    have hbracket_ge1 : 1 ≤ Y ^ (2 - 2 * σ) * Real.log T ^ (6 : ℕ) +
        X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * Real.log T ^ (5 : ℕ)) + 1 := by
      have h1 : 0 ≤ Y ^ (2 - 2 * σ) * Real.log T ^ (6 : ℕ) := by
        have hYp : 0 ≤ Y ^ (2 - 2 * σ) := Real.rpow_nonneg hYpos.le _
        have hLp : 0 ≤ Real.log T ^ (6 : ℕ) := pow_nonneg hL0.le 6
        positivity
      have h2 : 0 ≤ X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) *
          (M ^ (2 : ℕ) * Real.log T ^ (5 : ℕ)) := by
        have hXp : 0 ≤ X ^ (2 - 2 * α) := Real.rpow_nonneg (by linarith only [hX1]) _
        have hYp : 0 ≤ Y ^ (2 * α - 2 * σ) := Real.rpow_nonneg hYpos.le _
        have hMp : 0 ≤ M ^ (2 : ℕ) := sq_nonneg _
        have hLp : 0 ≤ Real.log T ^ (5 : ℕ) := pow_nonneg hL0.le 5
        positivity
      linarith only [h1, h2]
    have hRHS_ge : CsmallT * L ^ 2 ≤
        C * (Y ^ (2 - 2 * σ) * Real.log T ^ (6 : ℕ) +
          X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * Real.log T ^ (5 : ℕ)) + 1) *
          Real.log T ^ (2 : ℕ) := by
      have h1 : CsmallT * L ^ 2 ≤ C * 1 * L ^ 2 := by
        have hCL : CsmallT ≤ C := hC_ge_smallT
        calc CsmallT * L ^ 2 ≤ C * L ^ 2 := mul_le_mul_of_nonneg_right hCL (sq_nonneg L)
          _ = C * 1 * L ^ 2 := by ring
      have h2 : C * 1 * L ^ 2 ≤
          C * (Y ^ (2 - 2 * σ) * Real.log T ^ (6 : ℕ) +
            X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * Real.log T ^ (5 : ℕ)) + 1) *
            Real.log T ^ (2 : ℕ) := by
        have hCnon : 0 ≤ C := by
          dsimp [C]
          exact le_trans zero_le_one (le_max_left _ _)
        have hL2 : 0 ≤ Real.log T ^ (2 : ℕ) := sq_nonneg L
        have hbr := mul_le_mul_of_nonneg_left hbracket_ge1 hCnon
        have hthis := mul_le_mul_of_nonneg_right hbr hL2
        simpa [L, mul_assoc] using hthis
      exact h1.trans h2
    exact hfinal.trans hRHS_ge

/-- LEAF: Montgomery, LNM 227, printed page 110, "We may assume that σ is near enough to 1 to
ensure that the bound (12.16) is ≤ T log T, for otherwise the bound is trivial", and printed
page 111, "We may assume that σ < 1 - (log T)^(-1)": display 12.16 in the range that these two
reductions and the unstated step `log Y ≪ log T` leave out, namely `1 - 1/log T ≤ σ < 1`, or
`A M (log T)^5 > T^(2σ-1-α)`, where the `X` of printed page 112 exceeds `T`. A restriction of
the statement of Montgomery's Theorem 12.3 to this range, for every large enough `A`; the print
gives no argument for it, see the QUESTION in the notes. Class HARD. CITED: Montgomery 1971
chapter 12, pages 100, 110 and 111. -/
theorem leaf_montgomery_thm12_3_corner_zeta1129 :
    ∃ A₀ C : ℝ, 1 ≤ A₀ ∧ 0 ≤ C ∧ ∀ A α σ T M : ℝ, A₀ ≤ A → 1 / 2 ≤ α → α ≤ 1 →
      (1 + α) / 2 < σ → σ < 1 → 2 ≤ T →
      (∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      (1 - 1 / Real.log T ≤ σ ∨
        (2 * σ - 1 - α) * Real.log T < Real.log (A * M * Real.log T ^ (5 : ℕ))) →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * (A * M * Real.log T ^ (5 : ℕ)) ^
              (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) *
            Real.log T ^ (8 : ℕ) := by
  -- The corner range is a restriction of the imported leaf `leaf_montgomery_thm12_3_zeta1129`,
  -- which has the same exponent and the same logarithm power over the whole range
  -- `(1 + α)/2 < σ`; the extra `σ < 1` and the disjunctive hypothesis are discarded, and the
  -- constant `A` may only be enlarged, the exponent being nonnegative.
  obtain ⟨Ap, Cp, hAp, hCp, hmain⟩ := leaf_montgomery_thm12_3_zeta1129
  refine ⟨Ap, Cp, hAp, hCp, ?_⟩
  intro A α σ T M hA hα hα1 hσ hσ1 hT hM _hdeg S hS
  have hL0 : 0 < Real.log T := Real.log_pos (by linarith)
  have hM0 : 0 ≤ M := by
    refine le_trans (norm_nonneg (riemannZeta 2)) (hM 2 ?_ ?_ ?_)
    · simp; linarith
    · simp; linarith
    · norm_num
  have ha : 0 < 2 * σ - 1 - α := by linarith
  have hb : 0 < σ - α := by linarith
  have hE : 0 ≤ 2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)) := by
    have h1 : 0 < 1 - σ := by linarith
    have h2 : 0 < 3 * σ - 1 - 2 * α := by linarith
    have h3 : 0 < (2 * σ - 1 - α) * (σ - α) := mul_pos ha hb
    positivity
  have hbase0 : 0 ≤ Ap * M * Real.log T ^ (5 : ℕ) := by positivity
  have hbase : Ap * M * Real.log T ^ (5 : ℕ) ≤ A * M * Real.log T ^ (5 : ℕ) := by
    have h1 : Ap * M ≤ A * M := mul_le_mul_of_nonneg_right hA hM0
    have h2 : Ap * M * Real.log T ^ (5 : ℕ) = (Ap * M) * Real.log T ^ (5 : ℕ) := by ring
    have h3 : A * M * Real.log T ^ (5 : ℕ) = (A * M) * Real.log T ^ (5 : ℕ) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg hL0.le 5)
  have hpow : (Ap * M * Real.log T ^ (5 : ℕ)) ^
        (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) ≤
      (A * M * Real.log T ^ (5 : ℕ)) ^
        (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) :=
    Real.rpow_le_rpow hbase0 hbase hE
  have hL8 : 0 ≤ Real.log T ^ (8 : ℕ) := pow_nonneg hL0.le 8
  calc (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ))
      ≤ Cp * (Ap * M * Real.log T ^ (5 : ℕ)) ^
            (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) *
          Real.log T ^ (8 : ℕ) := hmain α σ T M hα hα1 hσ hT hM S hS
    _ ≤ Cp * (A * M * Real.log T ^ (5 : ℕ)) ^
            (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) *
          Real.log T ^ (8 : ℕ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCp) hL8

/-- Montgomery, LNM 227, printed page 112: "We take X so equality holds in (12.40) and Y so
equality holds in (12.42)". With `P` in the place of `A M (log T)^5`, `X = P^(1/(2σ-1-α))` and
`Y = P^((3σ-1-2α)/((2σ-1-α)(σ-α)))`: then `X^(2σ-1-α) = P`, `Y^(2σ-2α) = P³ X^(1-α)`,
`Y^(2-2σ)` is `P` to the exponent of display 12.16, and the `R₂` term of display 12.43 is
smaller, as printed. No `sorry`. -/
theorem montgomery_thm12_3_choice1129 (α σ P : ℝ) (hα : 1 / 2 ≤ α) (hσ : (1 + α) / 2 < σ)
    (hσ1 : σ < 1) (hP : 1 ≤ P) :
    1 ≤ P ^ (1 / (2 * σ - 1 - α)) ∧
    P ^ (1 / (2 * σ - 1 - α)) ≤ P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) ∧
    P ≤ P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) ∧
    (P ^ (1 / (2 * σ - 1 - α))) ^ (2 * σ - 1 - α) = P ∧
    (P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)))) ^ (2 * σ - 2 * α) =
      P ^ (3 : ℝ) * (P ^ (1 / (2 * σ - 1 - α))) ^ (1 - α) ∧
    (P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)))) ^ (2 - 2 * σ) =
      P ^ (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) ∧
    (P ^ (1 / (2 * σ - 1 - α))) ^ (2 - 2 * α) *
        (P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)))) ^ (2 * α - 2 * σ) * P ^ (2 : ℝ) ≤
      P ^ (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) ∧
    Real.log (P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)))) ≤
      2 / (2 * σ - 1 - α) * Real.log P := by
  have ha : 0 < 2 * σ - 1 - α := by linarith
  have hb : 0 < σ - α := by linarith
  have hb1 : σ - α < 1 := by linarith
  have hs : 0 < 1 - σ := by linarith
  have hab : 0 < (2 * σ - 1 - α) * (σ - α) := mul_pos ha hb
  have hP0 : 0 < P := by linarith
  have haa := mul_pos ha ha
  have hsa := mul_pos hs ha
  have hab1 := mul_lt_mul_of_pos_left hb1 ha
  have hane : (2 * σ - 1 - α) ≠ 0 := ha.ne'
  have hbne : (σ - α) ≠ 0 := hb.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.one_le_rpow hP (one_div_pos.mpr ha).le
  · refine Real.rpow_le_rpow_of_exponent_le hP ?_
    rw [div_le_div_iff₀ ha hab]
    nlinarith
  · have h1 : (1 : ℝ) ≤ (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)) := by
      rw [le_div_iff₀ hab]
      nlinarith
    calc P = P ^ (1 : ℝ) := (Real.rpow_one P).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hP h1
  · rw [← Real.rpow_mul hP0.le, one_div_mul_cancel hane, Real.rpow_one]
  · rw [← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le, ← Real.rpow_add hP0]
    have e5 : (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)) * (2 * σ - 2 * α) =
        2 * (3 * σ - 1 - 2 * α) / (2 * σ - 1 - α) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hab.ne' hane]
      ring
    have e5' : 3 + 1 / (2 * σ - 1 - α) * (1 - α) =
        2 * (3 * σ - 1 - 2 * α) / (2 * σ - 1 - α) := by
      rw [eq_div_iff hane, add_mul, mul_right_comm, one_div_mul_cancel hane]
      ring
    rw [e5, e5']
  · rw [← Real.rpow_mul hP0.le]
    congr 1
    ring
  · rw [← Real.rpow_mul hP0.le, ← Real.rpow_mul hP0.le, ← Real.rpow_add hP0,
      ← Real.rpow_add hP0]
    refine Real.rpow_le_rpow_of_exponent_le hP ?_
    have e : 1 / (2 * σ - 1 - α) * (2 - 2 * α) +
        (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)) * (2 * α - 2 * σ) + 2 =
        (2 - 2 * σ) / (2 * σ - 1 - α) := by
      field_simp
      ring
    rw [e, div_le_div_iff₀ ha hab]
    nlinarith
  · rw [Real.log_rpow hP0]
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_nonneg hP)
    rw [div_le_div_iff₀ hab ha]
    nlinarith

/-- Zeta at two has absolute value at least one. -/
theorem one_le_norm_zeta_two1129 : 1 ≤ ‖riemannZeta 2‖ := by
  rw [riemannZeta_two]
  have h : ((Real.pi : ℂ) ^ 2 / 6) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [Real.pi_gt_three]

set_option maxHeartbeats 1000000 in
/-- Montgomery, LNM 227, printed page 100, Montgomery's Theorem 12.3, display 12.16, with the
statement of `leaf_montgomery_thm12_3_zeta1129`. The parameter choice of printed page 112 is
machine checked. CONDITIONAL ON `leaf_montgomery_12_41_12_43_zeta1129` and
`leaf_montgomery_thm12_3_corner_zeta1129`. No `sorry` in this proof. -/
theorem leaf_montgomery_thm12_3_zeta1129_split :
    ∃ A C : ℝ, 1 ≤ A ∧ 0 ≤ C ∧ ∀ α σ T M : ℝ, 1 / 2 ≤ α → α ≤ 1 → (1 + α) / 2 < σ → 2 ≤ T →
      (∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * (A * M * Real.log T ^ (5 : ℕ)) ^
              (2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) *
            Real.log T ^ (8 : ℕ) := by
  obtain ⟨A₁, A₂, Y₀, C₁, hA₁, hA₂, hY₀, hC₁, hmain⟩ :=
    leaf_montgomery_12_41_12_43_zeta1129 2 (by norm_num)
  obtain ⟨A₀, C₂, hA₀, hC₂, hcorner⟩ := leaf_montgomery_thm12_3_corner_zeta1129
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log 2 := ⟨_, rfl⟩
  rw [← hl] at hl2 hl21
  have hl11 : 0 < l ^ (11 : ℕ) := by positivity
  have hl11le : l ^ (11 : ℕ) ≤ 1 := pow_le_one₀ hl2.le hl21
  have hl6 : 0 < l ^ (6 : ℕ) := by positivity
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = A₀ + A₁ + A₂ + Y₀ := ⟨_, rfl⟩
  have hS₀1 : 1 ≤ S₀ := by rw [hS₀]; linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = S₀ / l ^ (11 : ℕ) := ⟨_, rfl⟩
  have hAl : A * l ^ (11 : ℕ) = S₀ := by rw [hAdef]; field_simp
  have hSA : S₀ ≤ A := by
    rw [hAdef, le_div_iff₀ hl11]
    nlinarith
  have hA1 : 1 ≤ A := by linarith
  have hA0 : 0 ≤ A := by linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = C₁ * (1 + 2 / l ^ (6 : ℕ)) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  refine ⟨A, C₂ + K, hA1, by linarith, ?_⟩
  intro α σ T M hα hα1 hσ hT hM S hS
  have hT0 : 0 < T := by linarith
  have hlT : l ≤ Real.log T := by rw [hl]; exact Real.log_le_log (by norm_num) hT
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log T := ⟨_, rfl⟩
  rw [← hL] at hlT
  have hL0 : 0 < L := by linarith
  have hM1 : 1 ≤ M := by
    refine le_trans one_le_norm_zeta_two1129 (hM 2 ?_ ?_ ?_)
    · simp; linarith
    · simp; linarith
    · norm_num
  have hM0 : 0 ≤ M := by linarith
  have hL5 : l ^ (11 : ℕ) ≤ L ^ (5 : ℕ) :=
    le_trans (pow_le_pow_of_le_one hl2.le hl21 (by norm_num : 5 ≤ 11))
      (pow_le_pow_left₀ hl2.le hlT 5)
  have hL11 : l ^ (11 : ℕ) ≤ L ^ (11 : ℕ) := pow_le_pow_left₀ hl2.le hlT 11
  have hAL5 : S₀ ≤ A * L ^ (5 : ℕ) := by
    rw [← hAl]; exact mul_le_mul_of_nonneg_left hL5 hA0
  have hAL11 : S₀ ≤ A * L ^ (11 : ℕ) := by
    rw [← hAl]; exact mul_le_mul_of_nonneg_left hL11 hA0
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = A * M * L ^ (5 : ℕ) := ⟨_, rfl⟩
  have hPS : S₀ ≤ P := by
    rw [hPdef]
    have : A * M * L ^ (5 : ℕ) = (A * L ^ (5 : ℕ)) * M := by ring
    rw [this]
    nlinarith
  have hP1 : 1 ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  obtain ⟨E, hE⟩ : ∃ E : ℝ,
      E = 2 * (1 - σ) * (3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α)) := ⟨_, rfl⟩
  rw [← hL, ← hPdef, ← hE]
  have hG0 : 0 ≤ P ^ E * L ^ (8 : ℕ) := mul_nonneg (Real.rpow_nonneg hP0.le _) (by positivity)
  by_cases h1 : 1 ≤ σ
  · rw [Finset.sum_eq_zero fun ρ hρ =>
      absurd (hS ρ hρ).1 (riemannZeta_ne_zero_of_one_le_re (le_trans h1 (hS ρ hρ).2.1))]
    calc (0 : ℝ) ≤ (C₂ + K) * (P ^ E * L ^ (8 : ℕ)) := mul_nonneg (by linarith) hG0
      _ = _ := by ring
  rw [not_le] at h1
  by_cases hc : 1 - 1 / L ≤ σ ∨ (2 * σ - 1 - α) * L < Real.log P
  · have h := hcorner A α σ T M (by linarith) hα hα1 hσ h1 hT hM
      (by rw [← hL, ← hPdef]; exact hc) S hS
    rw [← hL, ← hPdef, ← hE] at h
    calc _ ≤ C₂ * P ^ E * L ^ (8 : ℕ) := h
      _ = C₂ * (P ^ E * L ^ (8 : ℕ)) := by ring
      _ ≤ (C₂ + K) * (P ^ E * L ^ (8 : ℕ)) :=
        mul_le_mul_of_nonneg_right (by linarith) hG0
      _ = _ := by ring
  · rw [not_or, not_le, not_lt] at hc
    obtain ⟨hσL, hlogP⟩ := hc
    have hσ1 : σ < 1 := h1
    have ha : 0 < 2 * σ - 1 - α := by linarith
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := montgomery_thm12_3_choice1129 α σ P hα hσ hσ1 hP1
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = P ^ (1 / (2 * σ - 1 - α)) := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ,
        Y = P ^ ((3 * σ - 1 - 2 * α) / ((2 * σ - 1 - α) * (σ - α))) := ⟨_, rfl⟩
    rw [← hX] at c1 c2 c4 c5 c7
    rw [← hY] at c2 c3 c5 c6 c7 c8
    rw [← hE] at c6 c7
    have hX0 : 0 < X := by linarith
    have hY0 : 0 < Y := by linarith
    have hlogY : Real.log Y ≤ 2 * Real.log T := by
      rw [← hL]
      refine le_trans c8 ?_
      calc 2 / (2 * σ - 1 - α) * Real.log P
          ≤ 2 / (2 * σ - 1 - α) * ((2 * σ - 1 - α) * L) :=
            mul_le_mul_of_nonneg_left hlogP (by positivity)
        _ = 2 * L := by field_simp
    have hcond1 : A₁ * M * Real.log T ^ (5 : ℕ) ≤ X ^ (2 * σ - 1 - α) := by
      rw [c4, hPdef, ← hL]
      have : A₁ ≤ A := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hM0) (by positivity)
    have hX1α : 0 ≤ X ^ (1 - α) := Real.rpow_nonneg hX0.le _
    have hcond2 : A₂ * M ^ (3 : ℕ) * X ^ (1 - α) * Real.log T ^ (4 : ℕ) ≤
        Y ^ (2 * σ - 2 * α) := by
      rw [c5, ← hL]
      have e3 : P ^ (3 : ℝ) = P ^ (3 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [e3, hPdef]
      have key : A₂ * L ^ (4 : ℕ) ≤ A ^ (3 : ℕ) * L ^ (15 : ℕ) := by
        have h1 : A₂ ≤ A * L ^ (11 : ℕ) := by linarith
        have h2 : (1 : ℝ) ≤ A ^ (2 : ℕ) := one_le_pow₀ hA1
        have h3 : 0 ≤ A * L ^ (11 : ℕ) := by positivity
        calc A₂ * L ^ (4 : ℕ) ≤ (A * L ^ (11 : ℕ)) * L ^ (4 : ℕ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 1 * ((A * L ^ (11 : ℕ)) * L ^ (4 : ℕ)) := by ring
          _ ≤ A ^ (2 : ℕ) * ((A * L ^ (11 : ℕ)) * L ^ (4 : ℕ)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = _ := by ring
      calc A₂ * M ^ (3 : ℕ) * X ^ (1 - α) * L ^ (4 : ℕ)
          = (A₂ * L ^ (4 : ℕ)) * (M ^ (3 : ℕ) * X ^ (1 - α)) := by ring
        _ ≤ (A ^ (3 : ℕ) * L ^ (15 : ℕ)) * (M ^ (3 : ℕ) * X ^ (1 - α)) :=
            mul_le_mul_of_nonneg_right key (by positivity)
        _ = _ := by ring
    have h := hmain α σ T M X Y hα hα1 hσ (by rw [← hL]; exact hσL) hT hM c1 c2
      (by linarith) hlogY hcond1 hcond2 S hS
    rw [← hL, c6] at h
    have hG1 : 1 ≤ P ^ E := by
      rw [← c6]
      exact Real.one_le_rpow (le_trans c1 c2) (by linarith)
    have hXY0 : 0 ≤ X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) :=
      mul_nonneg (Real.rpow_nonneg hX0.le _) (Real.rpow_nonneg hY0.le _)
    have hML : M ^ (2 : ℕ) * L ^ (5 : ℕ) ≤ P ^ (2 : ℝ) := by
      have e2 : P ^ (2 : ℝ) = P ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast]; norm_num
      rw [e2, hPdef]
      have h1 : (1 : ℝ) ≤ A * (A * L ^ (5 : ℕ)) := by nlinarith
      calc M ^ (2 : ℕ) * L ^ (5 : ℕ) = 1 * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) := by ring
        _ ≤ (A * (A * L ^ (5 : ℕ))) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by ring
    have hR2 : X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) ≤ P ^ E :=
      le_trans (mul_le_mul_of_nonneg_left hML hXY0) c7
    have hL6 : 1 ≤ L ^ (6 : ℕ) / l ^ (6 : ℕ) := by
      rw [le_div_iff₀ hl6, one_mul]
      exact pow_le_pow_left₀ hl2.le hlT 6
    have hL2 : 0 ≤ L ^ (2 : ℕ) := by positivity
    have hsum : P ^ E * L ^ (6 : ℕ) +
        X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) + 1 ≤
        (1 + 2 / l ^ (6 : ℕ)) * (P ^ E * L ^ (6 : ℕ)) := by
      have h2 : 2 * P ^ E ≤ 2 / l ^ (6 : ℕ) * (P ^ E * L ^ (6 : ℕ)) := by
        have : 2 / l ^ (6 : ℕ) * (P ^ E * L ^ (6 : ℕ)) =
            2 * P ^ E * (L ^ (6 : ℕ) / l ^ (6 : ℕ)) := by ring
        rw [this]
        exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (Real.rpow_nonneg hP0.le _)) hL6
      have h3 : X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) + 1 ≤
          2 / l ^ (6 : ℕ) * (P ^ E * L ^ (6 : ℕ)) := by linarith only [hR2, hG1, h2]
      calc _ = P ^ E * L ^ (6 : ℕ) +
            (X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) + 1) := by ring
        _ ≤ P ^ E * L ^ (6 : ℕ) + 2 / l ^ (6 : ℕ) * (P ^ E * L ^ (6 : ℕ)) :=
            add_le_add le_rfl h3
        _ = _ := by ring
    calc _ ≤ C₁ * (P ^ E * L ^ (6 : ℕ) +
            X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * (M ^ (2 : ℕ) * L ^ (5 : ℕ)) + 1) *
            L ^ (2 : ℕ) := h
      _ ≤ C₁ * ((1 + 2 / l ^ (6 : ℕ)) * (P ^ E * L ^ (6 : ℕ))) * L ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC₁) hL2
      _ = K * (P ^ E * L ^ (8 : ℕ)) := by rw [hKdef]; ring
      _ ≤ (C₂ + K) * (P ^ E * L ^ (8 : ℕ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hG0
      _ = _ := by ring

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.leaf_montgomery_thm12_3_zeta1129_split
#print axioms LeanLab.LPZ2007.montgomery_thm12_3_choice1129
#print axioms LeanLab.LPZ2007.one_le_norm_zeta_two1129
