import LeanLab.ExceptionalSet.PrimeProductZeroStrip751
import LeanLab.Linnik.ExplicitFormula.Assembly

/-!
Gallagher 1970, page 338, the density estimate after display 30.
The lab's zero-sum estimate for Gallagher 1975, page 131, display 14
supplies the density bound for P0082 case ii b.
Sources https://doi.org/10.1007/BF01403187 and https://doi.org/10.1007/BF01390190
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.PrimeProduct751

open Real Finset
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.Linnik.ExplicitFormula

set_option maxHeartbeats 500000 in
/-- Sum the corrected zero weights on the fixed strip and bound the
left-half zeros and explicit formula remainder. This gives exponential
decay in the reciprocal of the arc exponent after subtracting one
copy of the selected simple zero. Gallagher 1970, p. 338, after display 30. -/
theorem fixed_strip_zero_mass :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∃ c C θ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ₀ ∧
        ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ P : ℝ, 2 ≤ P → P ≤ (N : ℝ) ^ θ →
          ∀ {r : ℕ} [NeZero r] (χ : DirichletCharacter ℂ r) (β : ℝ),
            (r : ℝ) ≤ P → χ.IsPrimitive → r ≠ 1 → 0 < β →
            1 - b / Real.log P ≤ β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            SelectedRealZero b P r →
            let Q := (N : ℝ) ^ θ
            ∑ k ∈ range ⌊P⌋₊,
              ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
                (asmZ k ψ r β N Q + Q⁻¹ ^ 3) ≤ C * Real.exp (-(c / θ)) := by
  classical
  obtain ⟨b₀, hb₀, hgap⟩ := selected_simple_and_strip
  refine ⟨b₀, hb₀, fun b hb hbb => ?_⟩
  obtain ⟨c, CD, θD, hc, hCD, hθD, hdens⟩ := zero_sum_density_layer (b / 4) (by positivity)
  refine ⟨c, CD + 2, min θD (1 / 11), hc, by positivity, lt_min hθD (by norm_num), ?_⟩
  intro θ hθ hθ₀
  obtain ⟨N₁, hN₁⟩ := hdens θ hθ (hθ₀.le.trans (min_le_left _ _))
  have hθ11 : θ ≤ 1 / 11 := hθ₀.le.trans (min_le_right _ _)
  refine ⟨max N₁ (max 2 ⌈Real.exp (c / θ ^ 2)⌉₊), ?_⟩
  intro N hN P hP hPQ r _ χ β hrP hp hrne hβ0 hβcut hβ1 hzero hsel Q
  obtain ⟨hN₁', hN2, hceil⟩ := by simpa only [max_le_iff] using hN
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hQ : 2 ≤ Q := hP.trans hPQ
  have hQ1 : 1 ≤ Q := by linarith
  have hT : Q ≤ Q ^ 10 := le_self_pow₀ hQ1 (by norm_num)
  have hlogT : Real.log (Q ^ 10) = 2 * Real.log (Q ^ 5) := by
    rw [Real.log_pow, Real.log_pow]
    norm_num
    ring
  have hlogTpos : 0 < Real.log (Q ^ 5) := Real.log_pos
    (lt_of_lt_of_le (by linarith) (le_self_pow₀ hQ1 (by norm_num)))
  have hwidth : b / 4 / Real.log (Q ^ 5) < b / Real.log (Q ^ 10) := by
    rw [div_div, hlogT]
    exact div_lt_div_of_pos_left hb (by positivity) (by linarith)
  obtain ⟨hsimple, hstrip⟩ := hgap b hb hbb hP (hPQ.trans hT)
    χ β hrP hp hrne hβcut hβ1 hzero hsel
  let Y := (N : ℝ) / Q ^ 8
  have hY0 : 0 < Y := by dsimp [Y]; positivity
  have hQ11 : Q ^ 11 ≤ (N : ℝ) := by
    dsimp [Q]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    calc (N : ℝ) ^ (θ * (11 : ℕ)) ≤ (N : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          norm_num
          linarith
      _ = (N : ℝ) := Real.rpow_one _
  have hY : Q ^ 3 ≤ Y := by
    apply (le_div_iff₀ (by positivity : 0 < Q ^ 8)).2
    simpa only [← pow_add] using hQ11
  have hYi : Y⁻¹ ≤ Q⁻¹ ^ 3 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) hY
  let S : (k : ℕ) → DirichletCharacter ℂ (k + 1) → Finset ℂ := fun k ψ =>
    if k < ⌊P⌋₊ ∧ ψ.IsPrimitive then
      ((zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re)).filter
        (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)))
    else ∅
  have hS : ∀ k ψ ρ, ρ ∈ S k ψ → ψ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      |ρ.im| ≤ Q ^ 10 ∧ (|ρ.im| ≤ Q ^ 5 → ρ.re < 1 - b / 4 / Real.log (Q ^ 5)) := by
    intro k ψ ρ hρ
    simp only [S] at hρ
    split_ifs at hρ with hcnd
    · obtain ⟨hρ', hnot⟩ := mem_filter.mp hρ
      obtain ⟨hρz, hρpos⟩ := mem_filter.mp hρ'
      obtain ⟨⟨hzero', _, hne'⟩, hheight⟩ := asm_mem_zerosTo hρz
      have hq : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hcnd.1)).trans (Nat.floor_le (by linarith))
      have hρ1 : ρ.re < 1 := by
        by_contra! hge
        exact DirichletCharacter.LFunction_ne_zero_of_one_le_re ψ (Or.inr hne') hge hzero'
      refine ⟨hzero', hρpos, hρ1, hheight, fun _ => ?_⟩
      exact (hstrip (k + 1) ψ hq hcnd.2 ρ hzero' hheight hρ1 hnot).trans_lt
        (sub_lt_sub_left hwidth 1)
    · simp at hρ
  have hmass' := hN₁ N hN₁' S hS
  have hfloor : ⌊P⌋₊ ≤ ⌊Q⌋₊ := Nat.floor_le_floor hPQ
  have hsub : range ⌊P⌋₊ ⊆ range ⌊Q⌋₊ := range_mono hfloor
  have hnonneg : ∀ k (ψ : DirichletCharacter ℂ (k + 1)),
      0 ≤ ∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) := by
    intro k ψ
    exact sum_nonneg fun ρ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hY0.le _)
  have hmassP : ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        ∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) ≤
          CD * Real.exp (-c / θ) :=
    (sum_le_sum_of_subset_of_nonneg hsub
      fun k _ _ => sum_nonneg (fun ψ _ => hnonneg k ψ)).trans hmass'
  have hstep : ∀ k ∈ range ⌊P⌋₊, ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive →
      asmZ k ψ r β N Q + Q⁻¹ ^ 3 ≤
        (∑ ρ ∈ S k ψ, (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1)) + 2 * Q⁻¹ ^ 3 := by
    intro k hk ψ hψ
    have hS' : S k ψ = ((zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re)).filter
        (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ))) := by
      simp [S, mem_range.mp hk, hψ]
    rw [hS']
    have hγ : k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0 → 0 < β ∧ β < 1 := fun _ => ⟨hβ0, hβ1⟩
    let w : ℂ → ℝ := fun ρ => (mult ψ ρ : ℝ) -
      (if k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0 ∧ ρ = (β : ℂ) then 1 else 0)
    have hw0 : ∀ ρ, 0 ≤ w ρ := asm_weight_nonneg k ψ r β hγ
    have hwle : ∀ ρ, w ρ ≤ mult ψ ρ := by
      intro ρ
      dsimp [w]
      split_ifs <;> linarith
    have h := asm_zsum_split hψ (Q ^ 10) Y hY0 w hw0 hwle
    have hle : ∑ ρ ∈ (zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re), w ρ * Y ^ (ρ.re - 1) ≤
        ∑ ρ ∈ ((zerosTo ψ (Q ^ 10)).filter (fun ρ => 0 < ρ.re)).filter
          (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ))), (mult ψ ρ : ℝ) * Y ^ (ρ.re - 1) := by
      rw [Finset.sum_filter (fun ρ => ¬ (k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)))]
      apply sum_le_sum
      intro ρ _
      have hy : 0 ≤ Y ^ (ρ.re - 1) := Real.rpow_nonneg hY0.le _
      by_cases hcond : k + 1 = r ∧ HEq ψ χ ∧ ρ = (β : ℂ)
      · split_ifs
        obtain ⟨hkr, hh, hρ⟩ := hcond
        subst hkr
        obtain rfl : ψ = χ := eq_of_heq hh
        have hw : w ρ = 0 := by
          rw [hρ]
          simp [w, hzero, hsimple]
        rw [hw, zero_mul]
      · split_ifs
        exact mul_le_mul_of_nonneg_right (hwle ρ) hy
    simp only [asmZ]
    change (∑ ρ ∈ zerosTo ψ (Q ^ 10), w ρ * Y ^ (ρ.re - 1)) + _ ≤ _
    linarith
  have hcount : ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        (2 * Q⁻¹ ^ 3) ≤ 2 * Q⁻¹ := by
    have hfloor' := (Nat.floor_le (by linarith : 0 ≤ P)).trans hPQ
    calc _ = ∑ k ∈ range ⌊P⌋₊,
          (((univ : Finset (DirichletCharacter ℂ (k + 1))).filter
            (fun ψ => ψ.IsPrimitive)).card : ℝ) * (2 * Q⁻¹ ^ 3) := by
          apply sum_congr rfl
          intro k _
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range ⌊P⌋₊, Q * (2 * Q⁻¹ ^ 3) := by
          apply sum_le_sum
          intro k hk
          have hcard := (asm_card_prim_le k).trans (Nat.succ_le_of_lt (mem_range.mp hk))
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard).trans hfloor') (by positivity)
      _ = (⌊P⌋₊ : ℝ) * (Q * (2 * Q⁻¹ ^ 3)) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ Q * (Q * (2 * Q⁻¹ ^ 3)) := mul_le_mul_of_nonneg_right hfloor' (by positivity)
      _ = 2 * Q⁻¹ := by field_simp
  have hQinv : Q⁻¹ ≤ Real.exp (-(c / θ)) := by
    have hNX : Real.exp (c / θ ^ 2) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hlog := (Real.le_log_iff_exp_le hN0).mpr hNX
    have hmul := mul_le_mul_of_nonneg_left hlog hθ.le
    have heq : θ * (c / θ ^ 2) = c / θ := by field_simp
    rw [heq] at hmul
    change ((N : ℝ) ^ θ)⁻¹ ≤ _
    rw [Real.rpow_def_of_pos hN0, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  refine (sum_le_sum fun k hk => sum_le_sum fun ψ hψ =>
    hstep k hk ψ (mem_filter.mp hψ).2).trans ?_
  simp_rw [sum_add_distrib]
  rw [neg_div] at hmassP
  calc _
      ≤ CD * Real.exp (-(c / θ)) + 2 * Real.exp (-(c / θ)) :=
        add_le_add hmassP (hcount.trans (mul_le_mul_of_nonneg_left hQinv (by norm_num)))
    _ = _ := by ring

end LeanLab.ExceptionalSet.PrimeProduct751
