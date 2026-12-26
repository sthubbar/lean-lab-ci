import LeanLab.Cai2002.SPLIT_leaf_wu_R2_ricci_tail_j1_bound

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma rpow_1024_eq_r7m4 (a : ℝ) (n : ℕ) (h : a = (n : ℝ) / 10) :
    (1024 : ℝ) ^ a = (2 : ℝ) ^ n := by
  rw [h]
  have hx : (1024 : ℝ) = (2 : ℝ) ^ ((10 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    norm_num
  rw [hx, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : ((10 : ℕ) : ℝ) * ((n : ℝ) / 10) = (n : ℝ) := by
    have h10 : ((10 : ℕ) : ℝ) = (10 : ℝ) := by norm_num
    rw [h10]
    field_simp
  rw [hexp]
  exact Real.rpow_natCast 2 n

open Classical in
private lemma lsum_reduce_r7m4 (f : ℕ) (χ : DirichletCharacter ℂ f)
    (Q : ℕ → Prop) [DecidablePred Q] :
    (∑ l ∈ (Icc 1 (128 : ℕ)).filter (fun l : ℕ => l.Coprime (1 : ℕ)),
        ((if l = 1 then (1 : ℝ) else 0 : ℝ) : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range 5).filter (fun n : ℕ =>
          (1 : ℝ) < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ (1 : ℝ) + 3 ∧
            n.Coprime (1 : ℕ) ∧ Q n),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
    = ∑ n ∈ (range 5).filter (fun n : ℕ =>
          (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
            n.Coprime (1 : ℕ) ∧ Q n),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
  rw [Finset.sum_eq_single 1]
  · simp
  · intro l _ hne
    simp [hne]
  · intro hnot
    exfalso
    apply hnot
    simp

open Classical in
private lemma inner_eval_two_r7m4 (χ : DirichletCharacter ℂ 3)
    (hχ2 : χ (2 : ZMod 3) = -1) :
    (∑ n ∈ (range 5).filter (fun n : ℕ =>
        (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
          n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 2),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod 3))
    = (Real.log 2 : ℂ) * (-1) := by
  have hfilt : (range 5).filter (fun n : ℕ =>
        (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
          n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 2) = {2} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton,
      Nat.coprime_one_right, and_true]
    constructor
    · rintro ⟨h5, h1, h2, h3⟩
      rcases h3 with ⟨_, h3⟩
      have h1' : 1 < n := by exact_mod_cast h1
      have h3' : n ≤ 2 := by exact_mod_cast h3
      omega
    · rintro rfl
      norm_num
  rw [hfilt, Finset.sum_singleton]
  have h2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have hc2 : χ ((2 : ℕ) : ZMod 3) = -1 := by simpa using hχ2
  rw [h2, hc2]

open Classical in
private lemma inner_eval_four_r7m4 (χ : DirichletCharacter ℂ 3)
    (hχ2 : χ (2 : ZMod 3) = -1)
    (hχ3 : χ (3 : ZMod 3) = 0)
    (hχ4 : χ (4 : ZMod 3) = 1) :
    (∑ n ∈ (range 5).filter (fun n : ℕ =>
        (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
          n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 4),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod 3)) = 0 := by
  have hfilt : (range 5).filter (fun n : ℕ =>
        (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
          n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 4) = {2, 3, 4} := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      Nat.coprime_one_right, and_true]
    constructor
    · rintro ⟨h5, h1, h2, h3⟩
      rcases h3 with ⟨_, h3⟩
      have h1' : 1 < n := by exact_mod_cast h1
      have h3' : n ≤ 4 := by exact_mod_cast h3
      omega
    · intro h
      rcases h with rfl | rfl | rfl <;> norm_num
  rw [hfilt]
  rw [Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4} : Finset ℕ)),
    Finset.sum_singleton]
  have hΛ2 : ArithmeticFunction.vonMangoldt 2 = Real.log 2 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have hΛ3 : ArithmeticFunction.vonMangoldt 3 = Real.log 3 :=
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
  have hΛ4 : ArithmeticFunction.vonMangoldt 4 = Real.log 2 := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4, ArithmeticFunction.vonMangoldt_apply_pow (by norm_num : 2 ≠ 0)]
    exact ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have hc2 : χ ((2 : ℕ) : ZMod 3) = -1 := by simpa using hχ2
  have hc3 : χ ((3 : ℕ) : ZMod 3) = 0 := by simpa using hχ3
  have hc4 : χ ((4 : ℕ) : ZMod 3) = 1 := by simpa using hχ4
  rw [hΛ2, hΛ3, hΛ4, hc2, hc3, hc4]
  ring

open Classical in
private lemma inner_high_zero_r7m4 (χ : DirichletCharacter ℂ 3) :
    (∑ n ∈ (range 5).filter (fun n : ℕ =>
        (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
          n.Coprime (1 : ℕ) ∧ (4 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ 2),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod 3)) = 0 := by
  apply Finset.sum_eq_zero
  intro n hn
  simp only [Finset.mem_filter] at hn
  exfalso
  linarith [hn.2.2.2.2.1, hn.2.2.2.2.2]

open Classical in
theorem not_leaf_wu_R2_ricci_tail_j1_n_cut :
    ¬ (type_of% @leaf_wu_R2_ricci_tail_j1_n_cut) := by
  intro h
  let g : ℕ → ℝ := fun l : ℕ => if l = 1 then 1 else 0
  let M : (f : ℕ) → DirichletCharacter ℂ f → ℕ := fun _ _ => 1
  let H : (f : ℕ) → DirichletCharacter ℂ f → ℝ := fun _ _ => 3
  let Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ := fun _ _ => 1
  let chi3z : MulChar (ZMod 3) ℤ :=
    { toFun := fun a => match a with
        | 0 => 0
        | 1 => 1
        | 2 => -1
      map_one' := rfl
      map_mul' := by decide
      map_nonunit' := by decide }
  let chi3 : DirichletCharacter ℂ 3 := chi3z.ringHomComp (Int.castRingHom ℂ)
  have hc2 : chi3 (2 : ZMod 3) = -1 := by norm_num [chi3, chi3z, MulChar.ringHomComp_apply]
  have hc3 : chi3 (3 : ZMod 3) = 0 := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    rw [h3]
    norm_num [chi3, chi3z, MulChar.ringHomComp_apply]
  have hc4 : chi3 (4 : ZMod 3) = 1 := by
    have h4 : (4 : ZMod 3) = 1 := by decide
    rw [h4]
    norm_num [chi3, chi3z, MulChar.ringHomComp_apply]
  have hc0 : chi3 (0 : ZMod 3) = 0 := by norm_num [chi3, chi3z, MulChar.ringHomComp_apply]
  have hc1 : chi3 (1 : ZMod 3) = 1 := by norm_num [chi3, chi3z, MulChar.ringHomComp_apply]
  have hchi3_p : chi3.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    have hdvd : chi3.conductor ∣ 3 := DirichletCharacter.conductor_dvd_level chi3
    have hne1 : chi3.conductor ≠ 1 := by
      intro hcond
      have heq1 : chi3 = 1 := (DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hcond
      have h2r : (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) = 1 := by
        have := MulChar.one_apply_coe (R := ZMod 3) (R' := ℂ)
          (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 3))
        simpa [ZMod.coe_unitOfCoprime] using this
      have := congrArg (fun ψ : DirichletCharacter ℂ 3 => ψ (2 : ZMod 3)) heq1
      rw [hc2, h2r] at this
      norm_num at this
    rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with hh | hh
    · exact absurd hh hne1
    · exact hh
  have hchi3_unique : ∀ χ : DirichletCharacter ℂ 3, χ.IsPrimitive → χ = chi3 := by
    intro χ hχ
    have hχ0 : χ (0 : ZMod 3) = 0 := χ.map_zero' (by norm_num)
    have h10 : (1 : DirichletCharacter ℂ 3) (0 : ZMod 3) = 0 :=
      (1 : DirichletCharacter ℂ 3).map_zero' (by norm_num)
    have hχ2sq : (χ (2 : ZMod 3)) ^ 2 = 1 := by
      have h22 : (2 : ZMod 3) * 2 = 1 := by decide
      rw [sq, ← map_mul, h22, map_one]
    have hcases : χ (2 : ZMod 3) = 1 ∨ χ (2 : ZMod 3) = -1 :=
      sq_eq_one_iff.mp hχ2sq
    have h1u : (1 : DirichletCharacter ℂ 3) (1 : ZMod 3) = 1 := by
      have := MulChar.one_apply_coe (R := ZMod 3) (R' := ℂ) (1 : (ZMod 3)ˣ)
      simpa using this
    have h2u : (1 : DirichletCharacter ℂ 3) (2 : ZMod 3) = 1 := by
      have := MulChar.one_apply_coe (R := ZMod 3) (R' := ℂ)
        (ZMod.unitOfCoprime 2 (by norm_num : Nat.Coprime 2 3))
      simpa [ZMod.coe_unitOfCoprime] using this
    rcases hcases with h2 | h2
    · exfalso
      have heq1 : χ = 1 := by
        apply MulChar.ext'
        intro x
        have hx : x = ((x.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val x).symm
        rw [hx]
        have hv : x.val < 3 := ZMod.val_lt x
        interval_cases x.val
        · simp only [Nat.cast_zero]
          rw [hχ0, h10]
        · simp only [Nat.cast_one]
          rw [map_one, h1u]
        · simp only [Nat.cast_ofNat]
          rw [h2, h2u]
      rw [heq1] at hχ
      have hcond := (DirichletCharacter.isPrimitive_def _).mp hχ
      have h1c : (1 : DirichletCharacter ℂ 3).conductor = 1 := DirichletCharacter.conductor_one
      rw [h1c] at hcond
      norm_num at hcond
    · apply MulChar.ext'
      intro x
      have hx : x = ((x.val : ℕ) : ZMod 3) := (ZMod.natCast_zmod_val x).symm
      rw [hx]
      have hv : x.val < 3 := ZMod.val_lt x
      interval_cases x.val
      · simp only [Nat.cast_zero]
        rw [hχ0, hc0]
      · simp only [Nat.cast_one]
        rw [map_one, hc1]
      · simp only [Nat.cast_ofNat]
        rw [h2, hc2]
  have hnonprim2 : ∀ χ : DirichletCharacter ℂ 2, ¬ χ.IsPrimitive := by
    intro χ hχ
    have hχ0 : χ (0 : ZMod 2) = 0 := χ.map_zero' (by norm_num)
    have h10 : (1 : DirichletCharacter ℂ 2) (0 : ZMod 2) = 0 :=
      (1 : DirichletCharacter ℂ 2).map_zero' (by norm_num)
    have h1u : (1 : DirichletCharacter ℂ 2) (1 : ZMod 2) = 1 := by
      have := MulChar.one_apply_coe (R := ZMod 2) (R' := ℂ) (1 : (ZMod 2)ˣ)
      simpa using this
    have heq1 : χ = 1 := by
      apply MulChar.ext'
      intro x
      have hx : x = ((x.val : ℕ) : ZMod 2) := (ZMod.natCast_zmod_val x).symm
      rw [hx]
      have hv : x.val < 2 := ZMod.val_lt x
      interval_cases x.val
      · simp only [Nat.cast_zero]
        rw [hχ0, h10]
      · simp only [Nat.cast_one]
        rw [map_one, h1u]
    rw [heq1] at hχ
    have hcond := (DirichletCharacter.isPrimitive_def _).mp hχ
    have h1c : (1 : DirichletCharacter ℂ 2).conductor = 1 := DirichletCharacter.conductor_one
    rw [h1c] at hcond
    norm_num at hcond
  have hspec := h (4/5) (-1/5) 1024 g M H Z (3/2)
  simp only [g, M, H, Z] at hspec
  have hfloorQ : ⌊2 * (3/2 : ℝ)⌋₊ = 3 := by norm_num
  have hLb : (5 * (4/5 : ℝ) - 3) / 2 - (-1/5) = (7:ℝ)/10 := by norm_num
  have hTb : (5 - 5 * (4/5 : ℝ)) / 2 + 2 * (-1/5) = (1:ℝ)/10 := by norm_num
  have hMb : (5 - 5 * (4/5 : ℝ)) / 2 + 3 * (-1/5) / 2 = (1/5:ℝ) := by norm_num
  have hpL : (1024:ℝ) ^ ((7:ℝ)/10) = 128 := by
    exact (rpow_1024_eq_r7m4 ((7:ℝ)/10) 7 (by norm_num)).trans (by norm_num)
  have hpT : (1024:ℝ) ^ ((1:ℝ)/10) = 2 := by
    exact (rpow_1024_eq_r7m4 ((1:ℝ)/10) 1 (by norm_num)).trans (by norm_num)
  have hpM : (1024:ℝ) ^ ((1/5:ℝ)) = 4 := by
    exact (rpow_1024_eq_r7m4 ((1/5:ℝ)) 2 (by norm_num)).trans (by norm_num)
  have hfl128 : ⌊(128:ℝ)⌋₊ = 128 := by norm_num
  have hfl4 : ⌊(1:ℝ) + 3⌋₊ = 4 := by norm_num
  rw [hfloorQ, hLb, hTb, hMb, hpL, hpT, hpM, hfl128, hfl4] at hspec
  rw [show (4 : ℕ) + 1 = 5 by norm_num] at hspec
  simp only [lsum_reduce_r7m4] at hspec
  let Fset : Finset ℕ := (Icc 2 3).filter (fun f : ℕ => (3/2 : ℝ) < (f : ℝ))
  have hFsetUnfold : (Icc 2 3).filter (fun f : ℕ => (3/2 : ℝ) < (f : ℝ)) = Fset := rfl
  rw [hFsetUnfold] at hspec
  have hLowZero : (∑ f ∈ Fset,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range 5).filter (fun n : ℕ =>
              (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
                n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 4),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    simp only [Fset, Finset.mem_filter, Finset.mem_Icc] at hf
    have hf23 : f = 2 ∨ f = 3 := by omega
    rcases hf23 with rfl | rfl
    · have hC2 : (univ : Finset (DirichletCharacter ℂ 2)).filter (fun χ => χ.IsPrimitive) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro χ _ hχ
        exact hnonprim2 χ hχ
      rw [hC2]
      simp
    · apply Finset.sum_eq_zero
      intro χ hχ
      have hχeq : χ = chi3 := by
        apply hchi3_unique
        exact (Finset.mem_filter.mp hχ).2
      rw [hχeq]
      rw [norm_eq_zero]
      rw [inner_eval_four_r7m4 chi3 hc2 hc3 hc4]
  have hHighZero : (∑ f ∈ Fset,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range 5).filter (fun n : ℕ =>
              (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
                n.Coprime (1 : ℕ) ∧ (4 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ 2),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    simp only [Fset, Finset.mem_filter, Finset.mem_Icc] at hf
    have hf23 : f = 2 ∨ f = 3 := by omega
    rcases hf23 with rfl | rfl
    · have hC2 : (univ : Finset (DirichletCharacter ℂ 2)).filter (fun χ => χ.IsPrimitive) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro χ _ hχ
        exact hnonprim2 χ hχ
      rw [hC2]
      simp
    · apply Finset.sum_eq_zero
      intro χ hχ
      have hχeq : χ = chi3 := by
        apply hchi3_unique
        exact (Finset.mem_filter.mp hχ).2
      rw [hχeq]
      rw [norm_eq_zero]
      rw [inner_high_zero_r7m4 chi3]
  have hLHSge : Real.log 2 ≤
      (∑ f ∈ Fset,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range 5).filter (fun n : ℕ =>
              (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
                n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 2),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
    have hmemF : (3 : ℕ) ∈ Fset := by
      simp only [Fset, Finset.mem_filter, Finset.mem_Icc]
      norm_num
    have hmemC : chi3 ∈ (univ : Finset (DirichletCharacter ℂ 3)).filter (fun χ => χ.IsPrimitive) := by
      simp [hchi3_p]
    have hnonneg_outer : ∀ f ∈ Fset,
        0 ≤ (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range 5).filter (fun n : ℕ =>
              (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
                n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 2),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) := by
      intro f hf
      exact Finset.sum_nonneg (fun χ _ => norm_nonneg _)
    have houter := Finset.single_le_sum hnonneg_outer hmemF
    have hterm : ‖∑ n ∈ (range 5).filter (fun n : ℕ =>
              (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
                n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 2),
              (ArithmeticFunction.vonMangoldt n : ℂ) * chi3 (n : ZMod 3)‖ = Real.log 2 := by
      rw [inner_eval_two_r7m4 chi3 hc2]
      rw [Complex.norm_mul]
      have h1 : ‖(-1 : ℂ)‖ = 1 := by norm_num
      rw [h1, mul_one]
      rw [Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.log_pos (by norm_num : (1:ℝ) < 2))]
    have hinner : ‖∑ n ∈ (range 5).filter (fun n : ℕ =>
              (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
                n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 2),
              (ArithmeticFunction.vonMangoldt n : ℂ) * chi3 (n : ZMod 3)‖
        ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ 3)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range 5).filter (fun n : ℕ =>
              (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
                n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 2),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod 3)‖ := by
      exact Finset.single_le_sum
        (f := fun χ : DirichletCharacter ℂ 3 =>
          ‖∑ n ∈ (range 5).filter (fun n : ℕ =>
              (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
                n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 2),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod 3)‖)
        (fun χ _ => norm_nonneg _) hmemC
    exact hterm ▸ le_trans hinner houter
  -- Apply hspec: need align low/high expressions
  have hRHS0 : (∑ f ∈ Fset,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range 5).filter (fun n : ℕ =>
              (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
                n.Coprime (1 : ℕ) ∧ (n : ℝ) ≤ 4),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
      (∑ f ∈ Fset,
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ‖∑ n ∈ (range 5).filter (fun n : ℕ =>
              (1 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ (1 : ℝ) + 3 ∧
                n.Coprime (1 : ℕ) ∧ (4 : ℝ) < (n : ℝ) ∧ (n : ℝ) ≤ 2),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) ≤ 0 := by
    rw [hLowZero, hHighZero]
    norm_num
  have hle : Real.log 2 ≤ 0 := le_trans hLHSge (by
    -- hspec has exactly the LHS/RHS
    exact le_trans hspec hRHS0)
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  linarith

#print axioms not_leaf_wu_R2_ricci_tail_j1_n_cut

end LeanLab.Cai2002
