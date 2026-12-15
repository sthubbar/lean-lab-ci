/-
Pintz 2018 pages 32 to 34, displays 10.2 to 10.6.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.LPZ2007.SPLIT_Eq25_major_to_R3
import LeanLab.LPZ2007.DensityCount373

namespace LeanLab.LPZ2007

/-- A count for the upper zero box yields both gaps at one major-arc
parameter for every pole or zero retained at that parameter. -/
theorem eq25_tall_gap_of_count839 (H : ℝ) (M X₁ : ℕ)
    (hTallCount : ∀ X : ℕ, X₁ ≤ X →
      (EZero X H (√(X : ℝ)) ((X : ℝ) ^ (0.41 : ℝ))).ncard ≤ M) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      ∃ P : ℝ, ((X : ℝ) + 1) ^ (0.4 : ℝ) ≤ P ∧ P ≤ (X : ℝ) ^ (0.41 : ℝ) ∧
        ∀ (K : ℕ) (r : Fin (K + 1) → ℕ)
          (χ : (i : Fin (K + 1)) → DirichletCharacter ℂ (r i))
          (ρ : Fin (K + 1) → ℂ), r 0 = 1 → ρ 0 = 1 →
          (∀ i, i ≠ 0 → (⟨r i, χ i, ρ i⟩ : Σ q : ℕ, DirichletCharacter ℂ q × ℂ) ∈
            EZero X H (√(X : ℝ)) P) →
          (∀ i j, (Nat.lcm (r i) (r j) : ℝ) ≤ P →
            (Nat.lcm (r i) (r j) : ℝ) ≤ P * (X : ℝ) ^ (-κ)) ∧
          ∀ i, |(ρ i).im| ≤ P / r i * (X : ℝ) ^ κ →
            |(ρ i).im| ≤ P / r i * (X : ℝ) ^ (-4 * κ) := by
  classical
  obtain ⟨N, hparam⟩ := eq25_integer_parameter_with_gaps
  let κ : ℝ := (1 / 200 : ℝ) / (10 * ((M : ℝ) + 1) ^ 2)
  refine ⟨κ, by positivity, max X₁ N, fun X hX => ?_⟩
  let Q := (X : ℝ) ^ (0.41 : ℝ)
  let Z := EZero X H (√(X : ℝ)) Q
  have hZ : Z.Finite := ZeroFamily373.EZero_finite X H (√(X : ℝ)) Q
  let _ := hZ.fintype
  have hcard : Fintype.card (Option Z) ≤ M + 1 := by
    rw [Fintype.card_option, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card' Z]
    exact Nat.succ_le_succ (hTallCount X ((le_max_left _ _).trans hX))
  let R (i : Option Z) : ℕ := i.elim 1 fun w => w.val.1
  let g (i : Option Z) : ℝ := i.elim 0 fun w => w.val.2.2.im
  have hR (i : Option Z) : 0 < R i := by
    cases i with
    | none => exact Nat.one_pos
    | some w => exact w.property.1
  obtain ⟨P, hPlo, hPhi, hpair, hheight⟩ := hparam X ((le_max_right _ _).trans hX) M hcard R hR g
  refine ⟨P, hPlo, hPhi, ?_⟩
  intro K r χ ρ hr0 hρ0 hsmall
  have hcopy (i : Fin (K + 1)) : ∃ j : Option Z, r i = R j ∧ (ρ i).im = g j := by
    by_cases hi : i = 0
    · exact ⟨none, by simp [hi, hr0, R], by simp [hi, hρ0, g]⟩
    · have hz := hsmall i hi
      exact ⟨some ⟨⟨r i, χ i, ρ i⟩, hz.1, hz.2.1.trans hPhi, hz.2.2⟩, rfl, rfl⟩
  constructor
  · intro i j hij
    obtain ⟨i', hi', _⟩ := hcopy i
    obtain ⟨j', hj', _⟩ := hcopy j
    rw [hi', hj'] at hij ⊢
    exact hpair i' j' hij
  · intro i hi
    obtain ⟨j, hr, hγ⟩ := hcopy i
    rw [hr, hγ] at hi ⊢
    exact hheight j hi


open Finset in
/-- A log-free count in a square of conductor and height gives a uniform
cardinal bound for the tall zero box at the LPZ major arc exponent. -/
theorem eq25_tall_count_of_square_density839 {H : ℝ} (hH : 0 ≤ H)
    (hSquareDensity : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ α T : ℝ, 1 / 2 ≤ α → α ≤ 1 → 2 ≤ T →
        ((∑ r ∈ Icc 1 ⌊T⌋₊,
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => χ.IsPrimitive),
            {ρ : ℂ | Lfun χ ρ = 0 ∧ α ≤ ρ.re ∧ |ρ.im| ≤ T}.ncard : ℕ) : ℝ) ≤
          C * T ^ (c * (1 - α))) :
    ∃ M X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (EZero X H (√(X : ℝ)) ((X : ℝ) ^ (0.41 : ℝ))).ncard ≤ M := by
  classical
  obtain ⟨c, C, hc, hC, hd⟩ := hSquareDensity
  refine ⟨⌈C * Real.exp (c * H / 2)⌉₊, max 4 ⌈Real.exp (2 * H)⌉₊, fun X hX => ?_⟩
  have hX4 : (4 : ℝ) ≤ X := by exact_mod_cast (le_max_left 4 _).trans hX
  have hX1 : (1 : ℝ) ≤ X := by linarith
  have hX0 : 0 < (X : ℝ) := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hex : Real.exp (2 * H) ≤ (X : ℝ) := (Nat.le_ceil _).trans
    (by exact_mod_cast (le_max_right 4 ⌈Real.exp (2 * H)⌉₊).trans hX)
  have hlog : 2 * H ≤ Real.log X := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hex
  let α := 1 - H / Real.log X
  have hα : 1 / 2 ≤ α := by
    dsimp [α]
    have h := (div_le_iff₀ hl).mpr (show H ≤ 1 / 2 * Real.log X by linarith)
    linarith
  have hα1 : α ≤ 1 := sub_le_self _ (div_nonneg hH hl.le)
  have hT2 : 2 ≤ √(X : ℝ) := by
    have hroot : √(4 : ℝ) = 2 := by norm_num
    rw [← hroot]
    exact Real.sqrt_le_sqrt hX4
  have hP : (X : ℝ) ^ (0.41 : ℝ) ≤ √(X : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
  have hs : EZero X H (√(X : ℝ)) ((X : ℝ) ^ (0.41 : ℝ)) ⊆
      EZero X H (√(X : ℝ)) (√(X : ℝ)) := by
    intro z hz
    exact ⟨hz.1, hz.2.1.trans hP, hz.2.2⟩
  have hcompare := Set.ncard_le_ncard hs (ZeroFamily373.EZero_finite X H (√(X : ℝ)) (√(X : ℝ)))
  have hbox := hd α (√(X : ℝ)) hα hα1 hT2
  have hreal : (√(X : ℝ)) ^ (c * (1 - α)) = Real.exp (c * H / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hX0.le, Real.rpow_def_of_pos hX0]
    congr 1
    dsimp [α]
    field_simp [hl.ne']
    ring
  rw [hreal] at hbox
  refine hcompare.trans ?_
  rw [DensityCount373.EZero_ncard_eq_sum]
  exact_mod_cast hbox.trans (Nat.le_ceil _)

end LeanLab.LPZ2007
