import LeanLab.BHP1997.SPLIT_leaf_bounded_height_nonprincipal

open Classical Complex Finset
open scoped ComplexConjugate

namespace LeanLab.BHP1997.UnitWindow918

private theorem chi4_ne_one_k7q2 :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) ≠ 1 := by
  intro h
  have hval : (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4)
      ((3 : ℕ) : ZMod 4) = -1 := by
    change ((ZMod.χ₄ ((3 : ℕ) : ZMod 4) : ℤ) : ℂ) = -1
    rw [ZMod.χ₄_nat_three_mod_four (by norm_num)]
    norm_num
  rw [h] at hval
  have hu : IsUnit (((3 : ℕ) : ZMod 4)) := by
    rw [ZMod.isUnit_iff_coprime]; norm_num
  rw [MulChar.one_apply hu] at hval
  norm_num at hval

private theorem chi4_val_k7q2 (n : ℕ) :
    (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (n : ZMod 4) =
      ((if n % 2 = 0 then (0 : ℤ) else if n % 4 = 1 then 1 else -1 : ℤ) : ℂ) := by
  change ((ZMod.χ₄ ((n : ℕ) : ZMod 4) : ℤ) : ℂ) = _
  rw [ZMod.χ₄_nat_eq_if_mod_four]

private theorem chi4_sq_val_k7q2 (n : ℕ) :
    ((ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (n : ZMod 4)) ^ 2 =
      if n % 2 = 1 then (1 : ℂ) else 0 := by
  rw [chi4_val_k7q2]
  by_cases h2 : n % 2 = 0
  · simp [h2]
  · have h2' : n % 2 = 1 := by
      have := Nat.mod_lt n (by norm_num : 0 < 2)
      omega
    rw [if_neg h2]
    by_cases h4 : n % 4 = 1
    · rw [if_pos h4]; simp [h2']
    · rw [if_neg h4]; simp [h2']

private theorem dirPoly_chi4_half_zero_eq_k7q2 (N : ℕ) :
    Thm4.dirPoly
      (fun n : ℕ => (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (n : ZMod 4))
      1 2 (N : ℝ) (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (Thm4.half 0)
    = (((∑ n ∈ (Finset.range (2 * N + 1)).filter (fun n : ℕ => N < n ∧ n < 2 * N),
        if n % 2 = 1 then (1 : ℝ) / Real.sqrt (n : ℝ) else 0) : ℝ) : ℂ) := by
  set χ4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hfloor : ⌊(2 : ℝ) * (N : ℝ)⌋₊ = 2 * N := by
    rw [show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast (2 * N)
  unfold Thm4.dirPoly
  have hfilt : (Finset.range (⌊(2 : ℝ) * (N : ℝ)⌋₊ + 1)).filter
      (fun n : ℕ => (1 : ℝ) * (N : ℝ) < (n : ℝ) ∧ (n : ℝ) < (2 : ℝ) * (N : ℝ))
      = (Finset.range (2 * N + 1)).filter (fun n : ℕ => N < n ∧ n < 2 * N) := by
    rw [hfloor]
    apply Finset.filter_congr
    intro n _
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast (by simpa using h1), by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by simp only [one_mul]; exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [hfilt]
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hNn : N < n := (Finset.mem_filter.mp hn).2.1
  have hnpos : 0 < (n : ℝ) := by
    exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le N) hNn)
  have hsqrt : (n : ℂ) ^ ((1 / 2 : ℝ) : ℂ) = (Real.sqrt (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast n]
    rw [← Complex.ofReal_cpow (Nat.cast_nonneg n)]
    congr 1
    exact (Real.sqrt_eq_rpow (n : ℝ)).symm
  change (χ4 (n : ZMod 4)) * (χ4 (n : ZMod 4)) / (n : ℂ) ^ (Thm4.half 0) = _
  rw [← Decomp513a.critical_line_term n hnpos (χ4 (n : ZMod 4)) (χ4 (n : ZMod 4)) 0]
  have hhalf0 : (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hexp : Complex.exp (-((Real.log (n : ℝ) * (0 : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by simp
  rw [hhalf0]
  rw [hsqrt]
  simp only [hexp, mul_one]
  calc (χ4 (n : ZMod 4) / (Real.sqrt (n : ℝ) : ℂ)) * χ4 (n : ZMod 4)
      = (χ4 (n : ZMod 4)) ^ 2 / (Real.sqrt (n : ℝ) : ℂ) := by ring
    _ = (if n % 2 = 1 then (1 : ℂ) else 0) / (Real.sqrt (n : ℝ) : ℂ) := by
        rw [chi4_sq_val_k7q2 n]
    _ = ((if n % 2 = 1 then (1 : ℝ) / Real.sqrt (n : ℝ) else 0 : ℝ) : ℂ) := by
        by_cases h : n % 2 = 1
        · rw [if_pos h, if_pos h]
          push_cast
          simp
        · rw [if_neg h, if_neg h]
          simp

private theorem energy_filter_eq_k7q2 (N : ℕ) :
    (Finset.range (⌊(2 : ℝ) * (N : ℝ)⌋₊ + 1)).filter
      (fun n : ℕ => (1 : ℝ) * (N : ℝ) < (n : ℝ) ∧ (n : ℝ) < (2 : ℝ) * (N : ℝ))
      = (Finset.range (2 * N + 1)).filter (fun n : ℕ => N < n ∧ n < 2 * N) := by
  have hfloor : ⌊(2 : ℝ) * (N : ℝ)⌋₊ = 2 * N := by
    rw [show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast (2 * N)
  rw [hfloor]
  apply Finset.filter_congr
  intro n _
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast (by simpa using h1), by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simp only [one_mul]; exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem energy_chi4_le_three_k7q2 (N : ℕ) (hN : 1 ≤ N) :
    MeanSquareC165.energy
      (fun n : ℕ => (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (n : ZMod 4))
      1 2 (N : ℝ) ≤ 3 := by
  set χ4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  unfold MeanSquareC165.energy
  rw [energy_filter_eq_k7q2]
  let A := (Finset.range (2 * N + 1)).filter (fun n : ℕ => N < n ∧ n < 2 * N)
  have hterm : ∀ n ∈ A, ‖χ4 (n : ZMod 4)‖ ^ 2 / (n : ℝ) ≤ (1 : ℝ) / N := by
    intro n hn
    have hNn : N < n := (Finset.mem_filter.mp hn).2.1
    have hnpos : 0 < (n : ℝ) := by
      exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le N) hNn)
    have hnorm : ‖χ4 (n : ZMod 4)‖ ≤ 1 := DirichletCharacter.norm_le_one χ4 _
    have hsq : ‖χ4 (n : ZMod 4)‖ ^ 2 ≤ 1 := by
      nlinarith [norm_nonneg (χ4 (n : ZMod 4))]
    have hgrowth : (1 : ℝ) / (n : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by
      apply one_div_le_one_div_of_le
      · exact_mod_cast (show 0 < N by omega)
      · exact_mod_cast le_of_lt hNn
    calc ‖χ4 (n : ZMod 4)‖ ^ 2 / (n : ℝ) ≤ 1 / (n : ℝ) :=
          div_le_div_of_nonneg_right hsq hnpos.le
      _ ≤ 1 / (N : ℝ) := hgrowth
  have hsum : (∑ n ∈ A, ‖χ4 (n : ZMod 4)‖ ^ 2 / (n : ℝ)) ≤ ∑ n ∈ A, (1 : ℝ) / N :=
    Finset.sum_le_sum hterm
  have hconst : (∑ n ∈ A, (1 : ℝ) / N) = (A.card : ℝ) * ((1 : ℝ) / N) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcardA : A.card ≤ 2 * N + 1 := by
    calc A.card ≤ (Finset.range (2 * N + 1)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 * N + 1 := Finset.card_range _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hcardR : (A.card : ℝ) ≤ 2 * N + 1 := by exact_mod_cast hcardA
  have hbound : (A.card : ℝ) * ((1 : ℝ) / N) ≤ 3 := by
    have h1 : (A.card : ℝ) * ((1 : ℝ) / N) ≤ (2 * N + 1 : ℝ) * ((1 : ℝ) / N) :=
      mul_le_mul_of_nonneg_right hcardR (by positivity)
    have h2 : (2 * N + 1 : ℝ) * ((1 : ℝ) / N) = 2 + (1 : ℝ) / N := by
      field_simp [hNpos.ne']
    have h3 : (1 : ℝ) / N ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast hN
    linarith
  exact hsum.trans (hconst.trans_le hbound)

private theorem energy_chi4_pos_k7q2 (m : ℕ) (hm : 1 ≤ m) :
    0 < MeanSquareC165.energy
      (fun n : ℕ => (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (n : ZMod 4))
      1 2 ((4 * m : ℕ) : ℝ) := by
  set N : ℕ := 4 * m
  set χ4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  unfold MeanSquareC165.energy
  rw [energy_filter_eq_k7q2]
  let A := (Finset.range (2 * N + 1)).filter (fun n : ℕ => N < n ∧ n < 2 * N)
  have hmem : N + 1 ∈ A := by
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_range]; dsimp [N]; omega
    · constructor <;> dsimp [N] <;> omega
  have hnonneg : ∀ n ∈ A, 0 ≤ ‖χ4 (n : ZMod 4)‖ ^ 2 / (n : ℝ) := by
    intro n hn; positivity
  have htermpos : 0 < ‖χ4 (((N + 1 : ℕ) : ZMod 4))‖ ^ 2 / ((N + 1 : ℕ) : ℝ) := by
    have hval : χ4 (((N + 1 : ℕ) : ZMod 4)) = 1 := by
      dsimp [N, χ4]
      rw [chi4_val_k7q2]
      have hmod : (4 * m + 1) % 4 = 1 := by omega
      have hmod2 : (4 * m + 1) % 2 = 1 := by omega
      simp [hmod, hmod2]
    have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [hval]
    simp only [norm_one, one_pow]
    exact div_pos one_pos hpos
  have hle := Finset.single_le_sum hnonneg hmem
  linarith

private theorem D_lower_k7q2 (m : ℕ) (hm : 1 ≤ m) :
    Real.sqrt ((4 * m : ℕ) : ℝ) / 8 ≤
      ∑ n ∈ (Finset.range (2 * (4 * m) + 1)).filter (fun n : ℕ => 4 * m < n ∧ n < 2 * (4 * m)),
        if n % 2 = 1 then (1 : ℝ) / Real.sqrt (n : ℝ) else 0 := by
  set N : ℕ := 4 * m
  let A := (Finset.range (2 * N + 1)).filter (fun n : ℕ => N < n ∧ n < 2 * N)
  let B := (Finset.range m).image (fun k : ℕ => N + 1 + 2 * k)
  let f : ℕ → ℝ := fun n => if n % 2 = 1 then (1 : ℝ) / Real.sqrt (n : ℝ) else 0
  have hBsub : B ⊆ A := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    have hkm : k < m := Finset.mem_range.mp hk
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_range]; dsimp [N]; omega
    · constructor <;> dsimp [N] <;> omega
  have hnonneg : ∀ n ∈ A, n ∉ B → 0 ≤ f n := by
    intro n _ _; dsimp [f]; split_ifs <;> positivity
  have hA_ge_B : (∑ n ∈ B, f n) ≤ ∑ n ∈ A, f n :=
    Finset.sum_le_sum_of_subset_of_nonneg hBsub hnonneg
  have hBcard : B.card = m := by
    have hinj : Function.Injective (fun k : ℕ => N + 1 + 2 * k) := by
      intro a b h
      change N + 1 + 2 * a = N + 1 + 2 * b at h
      omega
    rw [show B = (Finset.range m).image (fun k : ℕ => N + 1 + 2 * k) from rfl,
      Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hBterm : ∀ n ∈ B, (1 : ℝ) / Real.sqrt (2 * (N : ℝ)) ≤ f n := by
    intro n hn
    rw [Finset.mem_image] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    have hkm : k < m := Finset.mem_range.mp hk
    have hodd : (N + 1 + 2 * k) % 2 = 1 := by dsimp [N]; omega
    have hlt : ((N + 1 + 2 * k : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
      have hnat : N + 1 + 2 * k < 2 * N := by dsimp [N]; omega
      exact_mod_cast le_of_lt hnat
    have hpos2 : (0 : ℝ) < 2 * (N : ℝ) := by
      have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp [N]; omega)
      positivity
    have hsqrtle : Real.sqrt ((N + 1 + 2 * k : ℕ) : ℝ) ≤ Real.sqrt (2 * (N : ℝ)) :=
      Real.sqrt_le_sqrt hlt
    have hposn : 0 < Real.sqrt ((N + 1 + 2 * k : ℕ) : ℝ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast (show 0 < N + 1 + 2 * k by omega)
    dsimp [f]
    rw [if_pos hodd]
    exact one_div_le_one_div_of_le hposn hsqrtle
  have hBsum : (∑ n ∈ B, (1 : ℝ) / Real.sqrt (2 * (N : ℝ))) ≤ ∑ n ∈ B, f n :=
    Finset.sum_le_sum hBterm
  have hBsum_eq : (∑ n ∈ B, (1 : ℝ) / Real.sqrt (2 * (N : ℝ))) =
      (B.card : ℝ) * ((1 : ℝ) / Real.sqrt (2 * (N : ℝ))) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hlower1 : (m : ℝ) * ((1 : ℝ) / Real.sqrt (2 * (N : ℝ))) ≤ ∑ n ∈ A, f n := by
    have := hBsum.trans hA_ge_B
    rw [hBcard] at hBsum_eq
    rwa [hBsum_eq] at this
  have hNcast : (N : ℝ) = 4 * (m : ℝ) := by dsimp [N]; push_cast; ring
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsqineq : Real.sqrt (N : ℝ) / 8 ≤ (m : ℝ) / Real.sqrt (2 * (N : ℝ)) := by
    have hleft0 : 0 ≤ Real.sqrt (N : ℝ) / 8 := by positivity
    have hright0 : 0 ≤ (m : ℝ) / Real.sqrt (2 * (N : ℝ)) := by positivity
    apply (sq_le_sq₀ hleft0 hright0).mp
    rw [div_pow, div_pow]
    rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (N : ℝ)),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ))]
    rw [hNcast]
    field_simp
    ring_nf
    nlinarith [hmpos]
  calc Real.sqrt (N : ℝ) / 8 ≤ (m : ℝ) / Real.sqrt (2 * (N : ℝ)) := hsqineq
    _ = (m : ℝ) * ((1 : ℝ) / Real.sqrt (2 * (N : ℝ))) := by ring
    _ ≤ ∑ n ∈ A, f n := hlower1

theorem not_leaf_nonprincipal_high_amplitude : ¬ (type_of% @leaf_nonprincipal_high_amplitude) := by
  intro h
  obtain ⟨C0, hC0pos, hmain⟩ := h (c1 := (1 : ℝ)) (c2 := (2 : ℝ)) (by norm_num) (by norm_num)
  set χ4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
  have hχne : χ4 ≠ 1 := chi4_ne_one_k7q2
  let Kconst : ℝ := 432 * (256 : ℝ) ^ 3
  have hKnonneg : 0 ≤ Kconst := by dsimp [Kconst]; positivity
  let m : ℕ := ⌊C0 * Kconst⌋₊ + 1
  let N : ℕ := 4 * m
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hmpos : 0 < m := by omega
  have hNge4 : 4 ≤ N := by dsimp [N]; omega
  have hNpos : 0 < N := by omega
  let F : ℝ := (N : ℝ)
  have hFpos : 0 < F := by dsimp [F]; exact_mod_cast hNpos
  have hFge4 : (4 : ℝ) ≤ F := by dsimp [F]; exact_mod_cast hNge4
  let a : ℕ → ℂ := fun n => χ4 (n : ZMod 4)
  let G : ℝ := MeanSquareC165.energy a 1 2 F
  let D : ℝ := ∑ n ∈ (Finset.range (2 * N + 1)).filter (fun n : ℕ => N < n ∧ n < 2 * N),
        if n % 2 = 1 then (1 : ℝ) / Real.sqrt (n : ℝ) else 0
  have hD_low : Real.sqrt (N : ℝ) / 8 ≤ D := D_lower_k7q2 m hm1
  have hD_nonneg : 0 ≤ D := by
    have := Real.sqrt_nonneg (N : ℝ); linarith
  have hDpos : 0 < D := by
    have hsqrtN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hNpos)
    linarith
  let V : ℝ := D / 2
  have hVpos : 0 < V := by dsimp [V]; linarith
  have hdir_norm : ‖Thm4.dirPoly a 1 2 F χ4 (Thm4.half 0)‖ = D := by
    have heq := dirPoly_chi4_half_zero_eq_k7q2 N
    have heq' : Thm4.dirPoly a 1 2 F χ4 (Thm4.half 0) = ((D : ℝ) : ℂ) := by
      simpa [a, F, χ4, D] using heq
    rw [heq', Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD_nonneg]
  have hlarge_dir : V ≤ ‖Thm4.dirPoly a 1 2 F χ4 (Thm4.half 0)‖ := by
    rw [hdir_norm]; dsimp [V]; linarith
  have hG_le : G ≤ 3 := by
    dsimp [G, a, F]
    exact energy_chi4_le_three_k7q2 N (by omega)
  have hG_nonneg : 0 ≤ G := by
    dsimp [G]
    unfold MeanSquareC165.energy
    exact Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hG_pos : 0 < G := by
    dsimp [G, a, F]
    exact energy_chi4_pos_k7q2 m hm1
  let M : ℝ := V ^ 2 / (4 * G) + 1
  have hM1 : 1 ≤ M := by
    dsimp [M]
    have : 0 ≤ V ^ 2 / (4 * G) := by positivity
    linarith
  have hcond : V ^ 2 < 2 * M * G * Real.sqrt (4 : ℝ) := by
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsqrt4]
    have hGne : G ≠ 0 := ne_of_gt hG_pos
    have hMval : 4 * M * G = V ^ 2 + 4 * G := by
      dsimp [M]
      field_simp [hGne]
    calc V ^ 2 < V ^ 2 + 4 * G := by linarith
      _ = 2 * M * G * 2 := by linarith
  let S : Finset (ℝ × DirichletCharacter ℂ 4) := {((0 : ℝ), χ4)}
  have hS_card : S.card = 1 := by simp [S]
  have hS_ws : Thm4.WellSpaced S := by
    intro p hp p' hp' hne _
    simp [S] at hp hp'
    rw [hp, hp'] at hne
    exact absurd rfl hne
  have hS_heights : ∀ p ∈ S, |p.1| ≤ 1 := by
    intro p hp; simp [S] at hp; rw [hp]; norm_num
  have hS_np : ∀ p ∈ S, p.2 ≠ 1 := by
    intro p hp; simp [S] at hp; rw [hp]; exact hχne
  have hS_large : ∀ p ∈ S, V ≤ ‖Thm4.dirPoly a 1 2 F p.2 (Thm4.half p.1)‖ := by
    intro p hp; simp [S] at hp; rw [hp]; exact hlarge_dir
  have hcoeff : Thm4.CoeffBound a 1 := by
    intro n
    dsimp [a, χ4]
    by_cases hn : n = 0
    · subst hn
      simp [MulChar.map_zero]
    · have hnorm : ‖(ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (n : ZMod 4)‖ ≤ 1 :=
        DirichletCharacter.norm_le_one _ _
      have hcard : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨n, Nat.mem_divisors.mpr ⟨dvd_refl n, hn⟩⟩
      calc ‖(ZMod.χ₄.ringHomComp (Int.castRingHom ℂ) : DirichletCharacter ℂ 4) (n : ZMod 4)‖ ≤ 1 := hnorm
        _ ≤ ((n.divisors.card : ℕ) : ℝ) ^ (1 : ℝ) := by simpa using hcard
  have hconcl := hmain M hM1 1 F F V 4 S a hcoeff
    (le_trans (by norm_num : (2 : ℝ) ≤ 4) hFge4) (le_trans (by norm_num : (2 : ℝ) ≤ 4) hFge4)
    le_rfl (by norm_num) (by dsimp [F]; exact_mod_cast hNge4) hVpos hS_ws hS_heights hS_np hS_large hcond
  rw [show (S.card : ℝ) = 1 by rw [hS_card]; norm_num] at hconcl
  -- now hconcl : (1 : ℝ) ≤ C0 * log F ^2 * (G^3 * F * 4 / V^6)
  have hlog_sq : Real.log F ^ 2 ≤ 4 * F := by
    have hsqrtpos : 0 < Real.sqrt F := Real.sqrt_pos.mpr hFpos
    have hbound := Real.log_le_sub_one_of_pos hsqrtpos
    rw [Real.log_sqrt (le_of_lt hFpos)] at hbound
    have hlog_nonneg : 0 ≤ Real.log F := Real.log_nonneg (by linarith)
    have hlog_le : Real.log F ≤ 2 * Real.sqrt F := by linarith
    have hsqrt_sq : Real.sqrt F ^ 2 = F := Real.sq_sqrt (le_of_lt hFpos)
    nlinarith [Real.sqrt_nonneg F, hlog_le, hlog_nonneg]
  have hV2 : F / 256 ≤ V ^ 2 := by
    have hleft0 : 0 ≤ Real.sqrt F / 8 := by positivity
    have hsq := pow_le_pow_left₀ hleft0 hD_low 2
    have hleftsq : (Real.sqrt F / 8) ^ 2 = F / 64 := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hFpos)]; norm_num
    rw [hleftsq] at hsq
    dsimp [V]
    nlinarith [hsq]
  have hV6 : F ^ 3 / (256 : ℝ) ^ 3 ≤ V ^ 6 := by
    have hbase : (0 : ℝ) ≤ F / 256 := by positivity
    have hcube := pow_le_pow_left₀ hbase hV2 3
    calc F ^ 3 / (256 : ℝ) ^ 3 = (F / 256) ^ 3 := by ring
      _ ≤ (V ^ 2) ^ 3 := hcube
      _ = V ^ 6 := by ring
  have hG3 : G ^ 3 ≤ 27 := by
    have h := pow_le_pow_left₀ hG_nonneg hG_le 3
    norm_num at h
    exact h
  have hquot_bound : G ^ 3 * F * 4 / V ^ 6 ≤ (108 * (256 : ℝ) ^ 3) / F ^ 2 := by
    have hnum : G ^ 3 * F * 4 ≤ 27 * F * 4 := by
      have : G ^ 3 * F ≤ 27 * F := mul_le_mul_of_nonneg_right hG3 hFpos.le
      linarith
    have hV6pos : 0 < V ^ 6 := pow_pos hVpos 6
    have hstep1 : G ^ 3 * F * 4 / V ^ 6 ≤ (27 * F * 4) / V ^ 6 :=
      div_le_div_of_nonneg_right hnum hV6pos.le
    have hstep2 : (27 * F * 4) / V ^ 6 ≤ (27 * F * 4) / (F ^ 3 / (256 : ℝ) ^ 3) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity) hV6
    have heq : (27 * F * 4) / (F ^ 3 / (256 : ℝ) ^ 3) = (108 * (256 : ℝ) ^ 3) / F ^ 2 := by
      field_simp [hFpos.ne']
      ring
    exact (hstep1.trans hstep2).trans_eq heq
  have hRHS_bound : C0 * Real.log F ^ 2 * (G ^ 3 * F * 4 / V ^ 6) ≤ C0 * Kconst / F := by
    have h1 : 0 ≤ Real.log F ^ 2 := sq_nonneg _
    have h2 : C0 * Real.log F ^ 2 * (G ^ 3 * F * 4 / V ^ 6) ≤
        C0 * Real.log F ^ 2 * ((108 * (256 : ℝ) ^ 3) / F ^ 2) :=
      mul_le_mul_of_nonneg_left hquot_bound (by positivity)
    have h3 : C0 * Real.log F ^ 2 * ((108 * (256 : ℝ) ^ 3) / F ^ 2) ≤
        C0 * (4 * F) * ((108 * (256 : ℝ) ^ 3) / F ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hlog_sq hC0pos.le
    have h4 : C0 * (4 * F) * ((108 * (256 : ℝ) ^ 3) / F ^ 2) = C0 * Kconst / F := by
      dsimp [Kconst]
      field_simp [hFpos.ne']
      ring
    exact h2.trans (h3.trans_eq h4)
  have hlt1 : C0 * Kconst / F < 1 := by
    rw [div_lt_one hFpos]
    have hm_gt : C0 * Kconst < (m : ℝ) := by
      dsimp [m]
      have h := Nat.lt_floor_add_one (C0 * Kconst)
      simpa [Nat.cast_add, Nat.cast_one] using h
    have hmN : (m : ℝ) ≤ F := by
      dsimp [F, N]
      exact_mod_cast (show m ≤ 4 * m by omega)
    linarith
  linarith

end LeanLab.BHP1997.UnitWindow918
