import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_medium_facts1122
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_display16_17_1122
import LeanLab.LanguascoPintzZaccagnini2007.ElazThm10Bridge1762

/-!
P0045 page 6, Iwaniec 1974 page 103, Lemma 11 step (i). WIRING of the split Iwaniec chain, S14,
FABLE RESET BURST fable-20261129.

The assembly `iwaniecStatement481_steps1122` of `SPLIT_iwaniec_no_zero_open_strip481_steps` still
calls the sealed leaves `iwaniec_display16_1122` and `iwaniec_display17_1122`, and the proved splits
`iwaniec_display16_1122_split` and `iwaniec_display17_1122_split` still call the sealed leaves
`iwaniec_lemma9_circle16_1122` and `iwaniec_lemma9_circle17_1122`, which are proved from Lemma 8 by
`iwaniec_lemma9_circle16_1122_split` and `iwaniec_lemma9_circle17_1122_split`. The imports run the
other way, so none of these can be filled in place. This file repeats the three assembly proofs with
every sealed leaf replaced by its proved split. No statement changes; the theorems below carry the
statements of the originals under new names.

Leaves of `repaired_mainJ131_wired1129`: the hypotheses `ElazTheorem10Statement1762` and
`JutilaStatement481`, both CITED, and the sorry leaves `iwaniec_lemma8_circle16_1122`,
`iwaniec_lemma8_circle17_1122`, `iwaniec_zeta_real_upper1122`, `iwaniec_squarefree_saving1122`.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real Metric Filter
open scoped Topology

noncomputable section

theorem iwaniec_display16_wired1129 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hnonreal : ∃ a, (χ a).im ≠ 0) (s : ℂ) (l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|s.im| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))))
    (hzero : Lfun481 χ s = 0) (hreg : 1 - θ < s.re) (hlt : s.re < 1) :
    -(4 / η) * Real.log (M / (5 * θ)) + 1 / (1 + 5 * θ - s.re) ≤
      (logDeriv (Lfun481 χ) (((1 + 5 * θ : ℝ) : ℂ) + (s.im : ℂ) * Complex.I)).re := by
  obtain ⟨hθpos, hθle, hηpos, h12⟩ := iwaniec_params1122 q hq s.im l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hχ := iwaniec_ne_one_of_nonreal1122 χ hnonreal
  obtain ⟨hdiff, hre⟩ := iwaniec_Lfun_facts1122 hq0 χ hχ
  set s₀ : ℂ := ((1 + 5 * θ : ℝ) : ℂ) + (s.im : ℂ) * Complex.I with hs₀
  have hc := iwaniec_centre_lower1122 q (by omega) χ (1 + 5 * θ) s.im (by linarith)
    (by linarith)
  have hc' : 5 * θ ≤ ‖Lfun481 χ s₀‖ := by
    have : (1 + 5 * θ) - 1 = 5 * θ := by ring
    rw [this] at hc; exact hc
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  have hF0 : Lfun481 χ s₀ ≠ 0 := by
    intro h; rw [h, norm_zero] at hc'; linarith
  have hB : ∀ z ∈ Metric.ball s₀ η, ‖Lfun481 χ z‖ ≤ M / (5 * θ) * ‖Lfun481 χ s₀‖ := by
    intro z hz
    have h1 := iwaniec_lemma9_circle16_1122_split q hq χ hχ s.im l η M θ hl hη hM hθ z hz
    have h2 : M ≤ M / (5 * θ) * ‖Lfun481 χ s₀‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hc' hMnn
    linarith
  have hdiffS : s₀ - s = (((1 + 5 * θ - s.re : ℝ)) : ℂ) := by
    apply Complex.ext <;> simp [hs₀]
  have hsball : s ∈ Metric.ball s₀ (η / 2) := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, hdiffS, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith)]
    linarith
  have hzeros : ∀ z ∈ Metric.ball s₀ (η / 2), Lfun481 χ z = 0 → z.re ≤ s₀.re := by
    intro z _ hz
    have := hre z hz
    have : s₀.re = 1 + 5 * θ := by simp [hs₀]
    linarith
  have key := iwaniec_lemma10_1122 (Lfun481 χ) s₀ η (M / (5 * θ)) hηpos
    hdiff.differentiableOn hF0 hB hzeros {s} (by
      intro ρ hρ
      rw [Finset.mem_singleton] at hρ
      subst hρ
      exact ⟨hsball, hzero⟩)
  rw [Finset.sum_singleton, hdiffS] at key
  have hre1 : (1 / (((1 + 5 * θ - s.re : ℝ)) : ℂ)).re = 1 / (1 + 5 * θ - s.re) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hre1] at key
  exact key

/-- Display (17) of page 103, the exact statement of `iwaniec_display17_1122`, from Lemma 9 in
the circle about `s₁` for `χ²`, the bound at the centre, and Lemma 10 with no zero. -/
theorem iwaniec_display17_wired1129 (q : ℕ) (hq : 3 ≤ q) (χ : DirichletCharacter ℂ q)
    (hnonreal : ∃ a, (χ a).im ≠ 0) (γ l η M θ : ℝ)
    (hl : l = Real.log ((q : ℝ) * (|γ| + 3)))
    (hη : η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹)
    (hM : M = (((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) ^ η * Real.exp (l ^ (1 / 4 : ℝ))) ^ 100)
    (hθ : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ q.primeFactors, p : ℕ) : ℝ) +
      (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))) :
    -(8 / η) * Real.log (2 * M / (5 * θ)) ≤
      (logDeriv (Lfun481 (χ ^ 2)) (((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I)).re := by
  obtain ⟨hθpos, hθle, hηpos, _⟩ := iwaniec_params1122 q hq γ l η θ hl hη hθ
  have hq0 : q ≠ 0 := by omega
  have hψ := iwaniec_sq_ne_one_of_nonreal1122 χ hnonreal
  obtain ⟨hdiff, hre⟩ := iwaniec_Lfun_facts1122 hq0 (χ ^ 2) hψ
  set s₁ : ℂ := ((1 + 5 * θ : ℝ) : ℂ) + ((2 * γ : ℝ) : ℂ) * Complex.I with hs₁
  have hc := iwaniec_centre_lower1122 q (by omega) (χ ^ 2) (1 + 5 * θ) (2 * γ) (by linarith)
    (by linarith)
  have hc' : 5 * θ ≤ ‖Lfun481 (χ ^ 2) s₁‖ := by
    have : (1 + 5 * θ) - 1 = 5 * θ := by ring
    rw [this] at hc; exact hc
  have hMnn : 0 ≤ M := by rw [hM]; positivity
  have hF0 : Lfun481 (χ ^ 2) s₁ ≠ 0 := by
    intro h; rw [h, norm_zero] at hc'; linarith
  have hB : ∀ z ∈ Metric.ball s₁ (η / 2),
      ‖Lfun481 (χ ^ 2) z‖ ≤ 2 * M / (5 * θ) * ‖Lfun481 (χ ^ 2) s₁‖ := by
    intro z hz
    have h1 := iwaniec_lemma9_circle17_1122_split q hq (χ ^ 2) hψ γ l η M θ hl hη hM hθ z hz
    have h2 : 2 * M ≤ 2 * M / (5 * θ) * ‖Lfun481 (χ ^ 2) s₁‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hc' (by linarith)
    linarith
  have hzeros : ∀ z ∈ Metric.ball s₁ (η / 2 / 2), Lfun481 (χ ^ 2) z = 0 → z.re ≤ s₁.re := by
    intro z _ hz
    have := hre z hz
    have : s₁.re = 1 + 5 * θ := by simp [hs₁]
    linarith
  have key := iwaniec_lemma10_1122 (Lfun481 (χ ^ 2)) s₁ (η / 2) (2 * M / (5 * θ))
    (by linarith) hdiff.differentiableOn hF0 hB hzeros ∅ (by simp)
  rw [Finset.sum_empty, add_zero] at key
  have h48 : 4 / (η / 2) = 8 / η := by field_simp; ring
  rw [h48] at key
  exact key



/-- The printed Theorem 2 of page 97 for characters with a nonreal value, assembled from the
four steps of Lemma 11 step (i): displays (16), (17), (14) with (15), and the closing
numerical inequality. -/
theorem iwaniec_printed_nonreal_wired1129 (r : ℕ) (hr : 3 ≤ r) (χ : DirichletCharacter ℂ r)
    (hnonreal : ∃ a, (χ a).im ≠ 0) (s : ℂ)
    (hs : 1 - 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) +
        (Real.log ((r : ℝ) * (|s.im| + 3)) *
          Real.log (2 * Real.log ((r : ℝ) * (|s.im| + 3)))) ^ (3 / 4 : ℝ))) < s.re) :
    Lfun481 χ s ≠ 0 := by
  have hr0 : r ≠ 0 := by omega
  rcases le_or_gt 1 s.re with hge | hlt
  · haveI : NeZero r := ⟨hr0⟩
    have hne : χ ≠ 1 := by
      rintro rfl
      obtain ⟨a, ha⟩ := hnonreal
      apply ha
      by_cases hu : IsUnit a
      · simp [MulChar.one_apply hu]
      · simp [MulChar.map_nonunit _ hu]
    have hL : Lfun481 χ s = DirichletCharacter.LFunction χ s := by
      simp only [Lfun481, dif_neg hr0]
    rw [hL]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hne) hge
  · intro hzero
    have hθpos := iwaniec_printed_theta_pos1122 r hr s.im
    obtain ⟨l, hl⟩ : ∃ l, l = Real.log ((r : ℝ) * (|s.im| + 3)) := ⟨_, rfl⟩
    obtain ⟨η, hη⟩ : ∃ η, η = (Real.sqrt l * Real.log (2 * l) ^ (3 / 4 : ℝ))⁻¹ := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) ^ η *
        Real.exp (l ^ (1 / 4 : ℝ))) ^ 100 := ⟨_, rfl⟩
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) +
        (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))) := ⟨_, rfl⟩
    have hθ' : θ = 1 / (4 * 10 ^ 4 * (Real.log ((∏ p ∈ r.primeFactors, p : ℕ) : ℝ) +
        (Real.log ((r : ℝ) * (|s.im| + 3)) *
          Real.log (2 * Real.log ((r : ℝ) * (|s.im| + 3)))) ^ (3 / 4 : ℝ))) := by
      rw [hθ, hl]
    rw [← hθ'] at hs hθpos
    have hA := iwaniec_display16_wired1129 r hr χ hnonreal s l η M θ hl hη hM hθ hzero hs hlt
    have hB := iwaniec_display17_wired1129 r hr χ hnonreal s.im l η M θ hl hη hM hθ
    have hC := iwaniec_display14_15_1122 r hr χ s.im l (1 + 5 * θ) hl (by linarith)
    have hD := iwaniec_closing_numeric1122 r hr s.im l η M θ hl hη hM hθ
    have hC' : 4 * (logDeriv (Lfun481 χ) (((1 + 5 * θ : ℝ) : ℂ) + (s.im : ℂ) * Complex.I)).re +
        (logDeriv (Lfun481 (χ ^ 2))
          (((1 + 5 * θ : ℝ) : ℂ) + ((2 * s.im : ℝ) : ℂ) * Complex.I)).re ≤
        3 / (5 * θ) + 6 * Real.log (5 * l) := by
      have h5 : (1 + 5 * θ) - 1 = 5 * θ := by ring
      rw [h5] at hC
      exact hC
    set x := 1 + 5 * θ - s.re with hx
    have hxpos : 0 < x := by rw [hx]; linarith
    have hkey : 4 / x ≤ 3 / (5 * θ) + 1 / (15 * θ) := by
      have h4 : 4 * (1 / x) = 4 / x := by ring
      have hm : 4 * ((4 / η) * Real.log (M / (5 * θ))) =
          (16 / η) * Real.log (M / (5 * θ)) := by ring
      linarith [hA, hB, hC', hD, hm, h4]
    have hsum : 3 / (5 * θ) + 1 / (15 * θ) = 2 / (3 * θ) := by
      field_simp
      ring
    rw [hsum, div_le_div_iff₀ hxpos (by positivity)] at hkey
    have : 6 * θ ≤ x := by linarith
    rw [hx] at this
    linarith

/-- `IwaniecStatement481` from the split chain, the statement of `iwaniec_zero_free481`. -/
theorem iwaniecStatement481_wired1129 : IwaniecStatement481 :=
  iwaniecStatement481_of_printed1122 (fun r hr χ hnonreal s hs =>
    iwaniec_printed_nonreal_wired1129 r hr χ hnonreal s hs)

/-- The repaired main statement of P0045 on J of X, `RepairedMainJ131`, CONDITIONAL ON the printed
Pintz ELAZ Theorem 10 and the Jutila density bound, both CITED, with the real zero bound PROVED as
`real_zero_bound481` and the Iwaniec region from the split chain above. -/
theorem repaired_mainJ131_wired1129 (hE : ElazTheorem10Statement1762)
    (hjut : JutilaStatement481) : RepairedMainJ131 :=
  repaired_mainJ131_of_elaz1762 hE hjut real_zero_bound481 iwaniecStatement481_wired1129

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.iwaniec_display16_wired1129
#print axioms LeanLab.LPZ2007.iwaniec_display17_wired1129
#print axioms LeanLab.LPZ2007.iwaniec_printed_nonreal_wired1129
#print axioms LeanLab.LPZ2007.iwaniecStatement481_wired1129
#print axioms LeanLab.LPZ2007.repaired_mainJ131_wired1129
