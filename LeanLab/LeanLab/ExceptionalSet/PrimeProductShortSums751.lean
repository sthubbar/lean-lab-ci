import LeanLab.ExceptionalSet.PrimeProductZeroMass751
import LeanLab.ExceptionalSet.SPLIT_short_sums_exceptional1129

/-!
Montgomery and Vaughan 1975, page 366, section 7.
Use Gallagher's inequality with the fixed strip bound.
Source https://doi.org/10.4064/aa-27-1-353-370
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.PrimeProduct751

open Real Finset
open LeanLab.ExceptionalSet.U1539 (eC)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit (mvWtilde)
open LeanLab.ExceptionalSet.UpJ200.PrimeProduct731
open LeanLab.ExceptionalSet.UpJ200.ShortSumsExceptional1129 (exceptional_prime_window1129)
open LeanLab.PNTPort.Gallagher (win)
open LeanLab.Linnik.ExplicitFormula

set_option maxHeartbeats 500000 in
/-- Montgomery and Vaughan 1975, p. 366, first display of section 7.
A fixed zero-free strip bounds the corrected aggregate Fourier remainder
by a constant times `√X exp(-c / (6δ))` for sufficiently small `δ > 0`.
This is the bound used for a nonempty prime product in P0082 case ii b. -/
theorem fixed_strip_fourier_remainder :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b : ℝ, 0 < b → b ≤ b₀ →
      ∃ B c δ₀ : ℝ, 0 < B ∧ 0 < c ∧ 0 < δ₀ ∧
        ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 16 ≤ X →
          ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ (6 * δ) →
            SelectedRealZero b (X ^ (6 * δ)) r →
            ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
              χ.IsPrimitive → 0 < β → 1 - b / Real.log (X ^ (6 * δ)) ≤ β → β < 1 →
              χ.LFunction (β : ℂ) = 0 →
              |mvWtilde β (X ^ (6 * δ)) X χ| ≤ B * Real.sqrt X * Real.exp (-(c / (6 * δ))) := by
  classical
  obtain ⟨C₁, θ₁, hC₁, hθ₁, hwindow⟩ := exceptional_prime_window1129
  obtain ⟨b₀, hb₀, hmass⟩ := fixed_strip_zero_mass
  refine ⟨b₀, hb₀, fun b hb hbb₀ => ?_⟩
  obtain ⟨c, C₃, θ₃, hc, hC₃, hθ₃, hmass⟩ := hmass b hb hbb₀
  refine ⟨10 * Real.pi * (C₁ + 1) * C₃, c, min (min θ₁ θ₃) (1 / 2) / 6,
    by positivity, hc, div_pos (lt_min (lt_min hθ₁ hθ₃) (by norm_num)) (by norm_num), ?_⟩
  intro δ hδ hδ₀
  have hθ : 0 < 6 * δ := by positivity
  have hθ' : 6 * δ < min (min θ₁ θ₃) (1 / 2) := by linarith
  have hθhalf : 6 * δ ≤ 1 / 2 := (hθ'.trans_le (min_le_right _ _)).le
  obtain ⟨X₁, hX₁⟩ := hwindow (6 * δ) hθ
    (hθ'.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨N₂, hN₂⟩ := hmass (6 * δ) hθ
    (hθ'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨max (max X₁ (N₂ : ℝ)) (Real.exp (Real.log 2 / (6 * δ))), ?_⟩
  intro X hX hX16 r hr hrne hrP hsel hrz χ β hp hβ0 hβcut hβ1 hzero
  let _ : NeZero r := hrz
  let P := X ^ (6 * δ)
  let L := ⌊X / (2 * P)⌋₊
  have hX0 : 0 < X := by linarith
  let N := ⌈X⌉₊
  let Q := (N : ℝ) ^ (6 * δ)
  have hP : (2 : ℝ) ≤ P := by
    rw [show (2 : ℝ) = Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      show P = X ^ (6 * δ) by rfl,
      Real.rpow_def_of_pos hX0, Real.exp_le_exp]
    have hXexp : Real.exp (Real.log 2 / (6 * δ)) ≤ X := (le_max_right _ _).trans hX
    have hlog := (Real.le_log_iff_exp_le hX0).2 hXexp
    exact (div_le_iff₀ hθ).1 hlog
  have hP0 : 0 < P := by linarith
  have hXN : X ≤ N := Nat.le_ceil X
  have hPQ : P ≤ Q := Real.rpow_le_rpow hX0.le hXN hθ.le
  have hQ0 : 0 < Q := hP0.trans_le hPQ
  have hX₁' : X₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hN₂' : N₂ ≤ N := by
    exact_mod_cast ((le_max_right X₁ (N₂ : ℝ)).trans (le_max_left _ _)).trans (hX.trans hXN)
  have hw := hX₁ X hX₁' hP
  have hm := hN₂ N hN₂' P hP hPQ χ β hrP hp hrne hβ0 hβcut hβ1 hzero hsel
  -- the selected character is the only one with a real zero in the strip
  have huniq : ∀ k : ℕ, k < ⌊P⌋₊ → ∀ ψ : DirichletCharacter ℂ (k + 1), ψ.IsPrimitive →
      ((k + 1 = r ∧ HEq ψ χ) ↔ (k + 1 = r ∧ ψ.LFunction (β : ℂ) = 0)) := by
    intro k hk ψ hψ
    rcases hsel with ⟨h1, _⟩ | ⟨hz', χ', β', hp', -, -, -, -, -, -, huq⟩
    · exact absurd h1 hrne
    · have hχeq := huq r hrz χ hr hrP hp β hβcut hβ1 hzero
      have hkP : ((k + 1 : ℕ) : ℝ) ≤ P :=
        (Nat.cast_le.mpr (Nat.succ_le_of_lt hk)).trans (Nat.floor_le hP0.le)
      constructor
      · rintro ⟨hkr, hh⟩
        refine ⟨hkr, ?_⟩
        subst hkr
        have : ψ = χ := eq_of_heq hh
        rw [this]
        exact hzero
      · rintro ⟨hkr, hz⟩
        refine ⟨hkr, ?_⟩
        have h2 := huq (k + 1) inferInstance ψ (by omega) hkP hψ β hβcut hβ1 hz
        exact h2.2.1.trans hχeq.2.1.symm
  let M : (q : ℕ) → DirichletCharacter ℂ q → ℝ
    | 0 => fun _ => 0
    | k + 1 => fun ψ => C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3)
  have hM : ∀ q ∈ Icc 1 ⌊P⌋₊, ∀ ψ : DirichletCharacter ℂ q, ψ.IsPrimitive →
      0 ≤ M q ψ ∧ ∀ m ∈ range (⌊X⌋₊ + 1 + L),
        ‖win (selectedShortCoefficient731 P X β χ q ψ) (⌊X⌋₊ + 1) L m‖ ≤
          M q ψ * ((L : ℝ) + X / P) := by
    intro q hq ψ hψ
    obtain ⟨hq1, hqP⟩ := mem_Icc.mp hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    have hkP : k < ⌊P⌋₊ := Nat.lt_of_succ_le hqP
    have hW : 0 ≤ asmZ k ψ r β N Q + Q⁻¹ ^ 3 := by
      have hY : (0 : ℝ) < (N : ℝ) / Q ^ 8 := by
        have : (0 : ℝ) < N := hX0.trans_le hXN
        positivity
      have := asmZ_nonneg k ψ r β (fun _ => ⟨hβ0, hβ1⟩) hY
      exact add_nonneg this (by positivity)
    refine ⟨mul_nonneg hC₁ hW, ?_⟩
    intro m _
    let f : ℕ → ℂ := fun n => corrCoef ψ r β n * (Real.log n : ℂ)
    let l := max ⌊P⌋₊ (m - L)
    let u := min ⌊X⌋₊ m
    have hfloor1 : 1 ≤ ⌊P⌋₊ := Nat.le_floor (by norm_num; linarith)
    have hψ1 : ψ = 1 ↔ k + 1 = 1 := by
      have hcond : ψ.conductor = k + 1 := hψ
      rw [DirichletCharacter.eq_one_iff_conductor_eq_one, hcond]
    have hwin : win (selectedShortCoefficient731 P X β χ (k + 1) ψ) (⌊X⌋₊ + 1) L m =
        ∑ n ∈ Ioc l u, f n := by
      unfold win
      have hsub : Ioc l u ⊆ (range (⌊X⌋₊ + 1)).filter (fun n => n ≤ m ∧ m < n + L) := by
        intro n hn
        simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at hn
        simp only [mem_filter, mem_range]
        omega
      rw [← sum_subset hsub]
      · apply sum_congr rfl
        intro n hn
        have hn' := hn
        simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at hn'
        have hnS : n ∈ Ioc ⌊P⌋₊ ⌊X⌋₊ := mem_Ioc.mpr ⟨hn'.1.1, hn'.2.1⟩
        have hn1 : 1 < n := by omega
        have hln : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
        have hmul : (1 / (Real.log n : ℂ)) * (Real.log n : ℂ) = 1 :=
          one_div_mul_cancel (Complex.ofReal_ne_zero.mpr hln.ne')
        have h3 : ((((n : ℝ) ^ (β - 1) / Real.log n : ℝ)) : ℂ) * (Real.log n : ℂ) =
            ((((n : ℝ) ^ (β - 1) : ℝ)) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          field_simp
        simp only [selectedShortCoefficient731, hnS, ↓reduceIte, f, corrCoef, hψ1, huniq k hkP ψ hψ,
          hn1, add_mul, sub_mul, ite_mul, zero_mul, hmul, h3]
        split_ifs <;> ring
      · intro n hn hnot
        simp only [mem_filter, mem_range] at hn
        have hnS : n ∉ Ioc ⌊P⌋₊ ⌊X⌋₊ := by
          intro h
          apply hnot
          simp only [mem_Ioc, l, u, max_lt_iff, le_min_iff] at h ⊢
          omega
        simp only [selectedShortCoefficient731, hnS, ↓reduceIte]
    rw [hwin]
    have hLX : (0 : ℝ) ≤ (L : ℝ) + X / P := by positivity
    by_cases hlu : l ≤ u
    · have hu : u ≤ N := (min_le_left _ _).trans (Nat.floor_le_ceil X)
      have hb := hw k hkP ψ hψ r β hβ0 hβ1 l u hlu hu
      have hlen : (u : ℝ) - l ≤ L := by
        have h1 : u ≤ l + L := by
          have : u ≤ m := min_le_right _ _
          have : m - L ≤ l := le_max_right _ _
          omega
        have : (u : ℝ) ≤ (l : ℝ) + L := by exact_mod_cast h1
        linarith
      calc ‖∑ n ∈ Ioc l u, f n‖
          ≤ C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3) * ((u : ℝ) - l + X / P) := hb
        _ ≤ C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3) * ((L : ℝ) + X / P) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₁ hW)
    · rw [Finset.Ioc_eq_empty_of_le (le_of_not_ge hlu), sum_empty, norm_zero]
      exact mul_nonneg (mul_nonneg hC₁ hW) hLX
  let g := fun q => ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, M q ψ.1
  have hreindex : (∑ q ∈ Icc 1 ⌊P⌋₊, g q) = ∑ k ∈ range ⌊P⌋₊, g (k + 1) := by
    have hf : Icc 1 ⌊P⌋₊ = Ico (0 + 1) (⌊P⌋₊ + 1) := by
      ext n
      simp only [mem_Icc, mem_Ico, zero_add]
      omega
    rw [hf, ← sum_Ico_add', Nat.Ico_zero_eq_range]
  have heq : ∑ k ∈ range ⌊P⌋₊, g (k + 1) = C₁ * ∑ k ∈ range ⌊P⌋₊,
      ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ (k + 1))).filter (fun ψ => ψ.IsPrimitive),
        (asmZ k ψ r β N Q + Q⁻¹ ^ 3) := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [g, finsum_eq_sum_of_fintype, M, mul_sum]
    exact (Finset.sum_subtype _ (by simp)
      (fun ψ : DirichletCharacter ℂ (k + 1) => C₁ * (asmZ k ψ r β N Q + Q⁻¹ ^ 3))).symm
  have hsum : ∑ q ∈ Icc 1 ⌊P⌋₊, g q ≤ C₁ * (C₃ * Real.exp (-(c / (6 * δ)))) := by
    rw [hreindex, heq]
    exact mul_le_mul_of_nonneg_left hm hC₁
  have hPX : P ^ 2 ≤ X := by
    change (X ^ (6 * δ)) ^ (2 : ℕ) ≤ X
    rw [← Real.rpow_mul_natCast hX0.le]
    calc
      _ ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
      _ = _ := Real.rpow_one X
  let A := fun (q : ℕ) (ψ : DirichletCharacter ℂ q) =>
    Real.sqrt (∫ η in (-(P / (q * X)))..(P / (q * X)),
      ‖∑ n ∈ range (⌊X⌋₊ + 1), selectedShortCoefficient731 P X β χ q ψ n * eC (η * n)‖ ^ 2)
  have hW := selected_remainder_sum731 χ hp (X := X) (β := β) hP0.le hr hrP
  change (∑ q ∈ Icc 1 ⌊P⌋₊, ∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, A q ψ.1) =
    mvWtilde β P X χ at hW
  rw [← hW, abs_of_nonneg (sum_nonneg fun _ _ => finsum_nonneg fun _ => Real.sqrt_nonneg _)]
  let K := 10 * Real.pi * Real.sqrt X
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hrows (q : ℕ) (hq : q ∈ Icc 1 ⌊P⌋₊) :
      (∑ᶠ ψ : {ψ : DirichletCharacter ℂ q // ψ.IsPrimitive}, A q ψ.1) ≤ K * g q := by
    have hq1 := (mem_Icc.mp hq).1
    let _ : NeZero q := ⟨by omega⟩
    dsimp [g]
    rw [mul_finsum]
    refine finsum_le_finsum (Set.toFinite _) (Set.toFinite _) fun ψ => ?_
    obtain ⟨hM₀, hMwin⟩ := hM q hq ψ.1 ψ.2
    exact gallagher_short_window731 hX16 (by linarith) hPX q hq1 _ _ hM₀ hMwin
  calc
    _ ≤ ∑ q ∈ Icc 1 ⌊P⌋₊, K * g q := sum_le_sum hrows
    _ = K * ∑ q ∈ Icc 1 ⌊P⌋₊, g q := (mul_sum _ _ _).symm
    _ ≤ K * (C₁ * (C₃ * Real.exp (-(c / (6 * δ))))) :=
      mul_le_mul_of_nonneg_left hsum hK
    _ ≤ K * ((C₁ + 1) * (C₃ * Real.exp (-(c / (6 * δ))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hK
    _ = _ := by dsimp [K]; ring

end LeanLab.ExceptionalSet.PrimeProduct751
