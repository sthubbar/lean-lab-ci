/-
Split of the centred region R estimate from page 48. The new file records five leaves for the
angle range, exponent checks, common window construction, size estimates, and the mean value
input. The assembly has no open proof step. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Burst1129Lemma33ShiftSplit
import LeanLab.BHP1997.Burst1129Lemma33RFromThm4

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Step 1 checks the strict angle range used by the centred region R estimate. -/
theorem leaf_R_theta {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    1 / 2 + ε / 16 < 1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16 ∧
    1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16 < 7 / 12 := by
  sorry
/-- LEAF: Step 2 checks the two exponent inequalities for the three products in region R. -/
theorem leaf_R_exponents {ε β₁ β₂ : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (_h1 : β₂ ≤ β₁) (h2 : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂)
    (h3 : 2*β₂-(2*(1/16-1/10^5))+ε ≤ β₁) (h4 : β₁ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε) :
    |(1 + β₂ - β₁) / 2 - (1 - β₂) / 2| <
        2 * (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) - 1 - ε / 16 ∧
    1 - ((1 + β₂ - β₁) / 2 + (1 - β₂) / 2) <
        Thm4.gam (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) - ε / 16 := by
  sorry
/-- LEAF: Step 3 constructs the common window and the three convolution polynomials for region R. -/
theorem leaf_R_window (B c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ < c₂) :
    ∃ B' c₁' c₂' : ℝ, 0 < c₁' ∧ c₁' < c₂' ∧
      ∀ FL FM FN : ℝ, 0 < FL → 0 < FM → 0 < FN →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
      ∃ a b e : ℕ → ℂ, Thm4.CoeffBound a B' ∧ Thm4.CoeffBound b B' ∧ Thm4.CoeffBound e B' ∧
        ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
          Thm4.dirPoly a c₁' c₂' (FN ^ 2 * FL) χ s =
            Thm4.dirPoly eN c₁ c₂ FN χ s ^ 2 * Thm4.dirPoly eL c₁ c₂ FL χ s ∧
          Thm4.dirPoly b c₁' c₂' (FL * FM) χ s =
            Thm4.dirPoly eL c₁ c₂ FL χ s * Thm4.dirPoly eM c₁ c₂ FM χ s ∧
          Thm4.dirPoly e c₁' c₂' FM χ s = Thm4.dirPoly eM c₁ c₂ FM χ s := by
  sorry
/-- LEAF: Step 4 checks the length, modulus, and interval size estimates for region R. -/
theorem leaf_R_sizes {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C₀ : ℝ, ∀ x : ℝ, C₀ ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ β₁ β₂ : ℝ, β₂ ≤ β₁ → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        2*β₂-(2*(1/16-1/10^5))+ε ≤ β₁ → β₁ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
      1 < x ∧ 0 < x ^ (11 / 20 + ε) ∧ 2 ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      (q : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      2 < ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q ≤
        (x ^ (11 / 20 + ε)) ^ 2 / 4 ∧
      2 ≤ ((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 + β₂ - β₁) / 2) ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 + β₂ - β₁) / 2) ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      2 ≤ ((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 - β₂) / 2) ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 - β₂) / 2) ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      2 ≤ ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2) ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2) ≤
        (x ^ (11 / 20 + ε)) ^ 2 ∧
      x ^ (11 / 20 + ε) / (q * sieveQ ε x) ≤
        2 * (((x ^ (11 / 20 + ε)) ^ 2) ^
          (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q) := by
  sorry
/-- LEAF: Step 5 extracts the mean value input at the exponent selected in Step 1. -/
theorem leaf_R_apply (h4 : Thm4.Theorem4Paper) (B : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → Thm4.Theorem4 ε B := by
  sorry

theorem kept52_lemma33_R_centred_F6398 (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ h : ℝ, 0 ≤ h → 2 * h ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ h) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, β₂ ≤ β₁ → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        2*β₂-(2*(1/16-1/10^5))+ε ≤ β₁ → β₁ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro h4 ε hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨B', c₁', c₂', hc₁', hc₂', hwin⟩ := leaf_R_window B c₁ c₂ hc₁ hc₂
  obtain ⟨ε₀, hε₀, h4'⟩ := leaf_R_apply h4 B'
  have hε'pos : 0 < min (ε / 16) (ε₀ / 2) := lt_min (by linarith) (by linarith)
  have hε'lt : min (ε / 16) (ε₀ / 2) < ε₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hε'le : min (ε / 16) (ε₀ / 2) ≤ ε / 16 := min_le_left _ _
  have hc1 : (1 : ℝ) ≤ 2 * (11 / 20 + ε) := by linarith
  have hcpos : (0 : ℝ) < 2 * (11 / 20 + ε) := by linarith
  obtain ⟨C, hC⟩ := h4' _ hε'pos hε'lt c₁' c₂' hc₁' hc₂'
    (fun A' => K A' * (2 * (11 / 20 + ε)) ^ A') A hA
  obtain ⟨C₀, hsz⟩ := leaf_R_sizes hε hε8
  refine ⟨max |C| C₀, ?_⟩
  intro x hx q hq hqQ h hh0 hh S hS hsp β₁ β₂ h1 h2 h3 h5 eL eM eN hL hM hN h32
  obtain ⟨hx1, hY, hX2, hqX, hT2, hTX, ha1, ha1', ha2, ha2', ha3, ha3', hhT⟩ :=
    hsz x (le_trans (le_max_right _ _) hx) q hq hqQ β₁ β₂ h1 h2 h3 h5
  obtain ⟨hθ1, hθ2⟩ := leaf_R_theta hε hε8
  obtain ⟨h36, h37⟩ := leaf_R_exponents hε hε8 h1 h2 h3 h5
  have hlog : Real.log ((x ^ (11 / 20 + ε)) ^ 2) = 2 * (11 / 20 + ε) * Real.log x := by
    rw [Real.log_pow, Real.log_rpow (by linarith)]
    push_cast
    ring
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  obtain ⟨a, b, e, hab, hbb, heb, hpoly⟩ :=
    hwin ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂)) ((x ^ (11 / 20 + ε)) ^ β₁)
      ((x ^ (11 / 20 + ε)) ^ β₂) (Real.rpow_pos_of_pos hY _) (Real.rpow_pos_of_pos hY _)
      (Real.rpow_pos_of_pos hY _) eL eM eN hL hM hN
  have h32' : ∀ A' : ℝ, 0 < A' → ∀ p ∈ S.map
      ⟨fun t : ℝ => (t, (1 : DirichletCharacter ℂ q)), fun _ _ h => (Prod.mk.inj h).1⟩,
      ‖Thm4.dirPoly e c₁' c₂'
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2)) p.2
          (Thm4.half p.1)‖ ≤
        (fun A' => K A' * (2 * (11 / 20 + ε)) ^ A') A' *
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2)) ^ (1 / 2 : ℝ) *
          Real.log ((x ^ (11 / 20 + ε)) ^ 2) ^ (-A') := by
    intro A' hA' p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp
    have h0 := h32 A' hA' t ht
    have hcc : (2 * (11 / 20 + ε)) ^ A' * (2 * (11 / 20 + ε)) ^ (-A') = 1 := by
      rw [← Real.rpow_add hcpos]
      simp
    show ‖Thm4.dirPoly e c₁' c₂'
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2))
          (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
        K A' * (2 * (11 / 20 + ε)) ^ A' *
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2)) ^ (1 / 2 : ℝ) *
          Real.log ((x ^ (11 / 20 + ε)) ^ 2) ^ (-A')
    rw [lemma33c_len_M hY, (hpoly q 1 _).2.2, hlog, Real.mul_rpow hcpos.le hlogx]
    refine h0.trans (le_of_eq ?_)
    linear_combination
      (-(K A' * ((x ^ (11 / 20 + ε)) ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))) * hcc
  have key := hC (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) ((1 + β₂ - β₁) / 2)
    ((1 - β₂) / 2) ((x ^ (11 / 20 + ε)) ^ 2) ((x ^ (11 / 20 + ε)) ^ 2)
    (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q) q
    (S.map ⟨fun t : ℝ => (t, (1 : DirichletCharacter ℂ q)), fun _ _ h => (Prod.mk.inj h).1⟩)
    a b e (by linarith) hθ2 (by linarith) (by linarith) hX2 (Or.inl rfl) hq hqX hT2 hTX
    (by field_simp) ha1 ha1' ha2 ha2' ha3 ha3'
    (by
      intro p hp p' hp' hne _
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp hp'
      exact hsp t ht t' ht' (fun h => hne (by rw [h])))
    (by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp
      have := hS t ht
      show |t| ≤ _
      linarith)
    hab hbb heb h32'
  rw [Finset.sum_map] at key
  have hsum : ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 =
      ∑ t ∈ S, ‖Thm4.dirPoly a c₁' c₂' (((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 + β₂ - β₁) / 2))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly b c₁' c₂' (((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 - β₂) / 2))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly e c₁' c₂'
              (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2))
              (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [lemma33c_len_NNL hY, lemma33c_len_LM hY, lemma33c_len_M hY, (hpoly q 1 _).1,
      (hpoly q 1 _).2.1, (hpoly q 1 _).2.2, ← norm_pow]
    congr 1
    ring
  rw [hsum]
  refine le_trans key ?_
  have hsqrt : ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 / 2 : ℝ) = x ^ (11 / 20 + ε) := by
    rw [← Real.rpow_natCast (x ^ (11 / 20 + ε)) 2, ← Real.rpow_mul hY.le]
    norm_num
  rw [hsqrt, hlog, Real.mul_rpow hcpos.le hlogx]
  have hLg : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx _
  have hcA : (2 * (11 / 20 + ε)) ^ (-A) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith)
  have hcA0 : 0 ≤ (2 * (11 / 20 + ε)) ^ (-A) := Real.rpow_nonneg hcpos.le _
  have e1 : (2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A) ≤ Real.log x ^ (-A) :=
    mul_le_of_le_one_left hLg hcA
  have e0 : 0 ≤ (2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A) := mul_nonneg hcA0 hLg
  have hCle : C ≤ max |C| C₀ := le_trans (le_abs_self C) (le_max_left _ _)
  have hC0 : 0 ≤ max |C| C₀ := le_trans (abs_nonneg C) (le_max_left _ _)
  calc C * x ^ (11 / 20 + ε) * ((2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A))
      ≤ max |C| C₀ * x ^ (11 / 20 + ε) * ((2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hY.le) e0
    _ ≤ max |C| C₀ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_left e1 (mul_nonneg hC0 hY.le)

end LeanLab.BHP1997.DecompC165d
