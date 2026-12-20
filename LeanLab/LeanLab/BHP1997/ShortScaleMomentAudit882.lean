/-
P0069 page 11 display 3.4. A scalar test of the centered moment approach.
The moments below assume unit energy at every order. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.CriticalLine605

namespace LeanLab.BHP1997

/-- The scalar moment bounds for all positive integral powers do not jointly imply
the residual count in display 3.4, even when the powered coefficient energies are one.
This tests the moment argument using real count parameters. -/
theorem short_scale_three_moments_insufficient (C : ℝ) :
    ∃ (x F V R : ℝ) (q : ℕ),
      12 ≤ x ∧ 2 ≤ F ∧ F ≤ x ∧ 0 < V ∧ 1 ≤ q ∧ (q : ℝ) ≤ x ∧
      F < (q : ℝ) ∧ F * Real.log x ^ 2 < (q : ℝ) * 3 ∧
      (q : ℝ) * 3 < F ^ (9 / 4 : ℝ) ∧
      8 * F * Real.log x ^ 2 < V ^ 4 ∧ V ^ 4 < 8 * (q : ℝ) * Real.log x ^ 2 ∧
      V ^ 2 ≤ F ∧
      (∀ k : ℕ, 1 ≤ k → R * V ^ (2 * k) ≤ (q : ℝ) * 3 + F ^ k) ∧
      C * Real.log x ^ 2 * (F / V ^ 2 + F * (q : ℝ) * 3 / V ^ 6) < R := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 12801 (6400 * (|C| + 1)))
  let y : ℝ := n
  have hybig : 12801 < y := (le_max_left _ _).trans_lt hn
  have hyC : 6400 * (|C| + 1) < y := (le_max_right _ _).trans_lt hn
  have hy : 1 ≤ y := by linarith
  have hypos : 0 < y := by linarith
  have hnpos : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) from hy)
  let L := Real.log (y ^ 20)
  have hL : 1 ≤ L := by
    have hx : (12 : ℝ) ≤ y ^ 20 :=
      (show (12 : ℝ) ≤ y by linarith).trans (le_self_pow₀ hy (by decide))
    have := Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ y ^ 20 by linarith [Real.exp_one_lt_three])
    simpa only [L, Real.log_exp] using this
  have hLlow : 1 ≤ L ^ 2 := by
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hL 2
  have hLup : L ^ 2 ≤ 1600 * y := by
    have h := Real.log_le_rpow_div hypos.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    have h' : L ≤ 40 * Real.sqrt y := by
      dsimp [L]
      rw [Real.log_pow]
      push_cast
      linarith
    have hsq := pow_le_pow_left₀ (show 0 ≤ L by linarith) h' 2
    rwa [mul_pow, Real.sq_sqrt hypos.le, show (40 : ℝ) ^ 2 = 1600 by norm_num] at hsq
  have h12800 : (12800 : ℝ) < y ^ 3 :=
    (show (12800 : ℝ) < y by linarith).trans_le (le_self_pow₀ hy (by decide))
  have hstrong : 8 * y ^ 16 * L ^ 2 < y ^ 20 := by
    calc
      _ ≤ 8 * y ^ 16 * (1600 * y) := mul_le_mul_of_nonneg_left hLup (by positivity)
      _ = 12800 * y ^ 17 := by ring
      _ < y ^ 3 * y ^ 17 := mul_lt_mul_of_pos_right h12800 (by positivity)
      _ = _ := by ring
  have hcast : ((n ^ 20 : ℕ) : ℝ) = y ^ 20 := by push_cast; rfl
  have hpow : (y ^ 16) ^ (9 / 4 : ℝ) = y ^ 36 := by
    rw [← Real.rpow_natCast_mul hypos.le 16 (9 / 4)]
    norm_num only [Nat.cast_ofNat, show (16 : ℝ) * (9 / 4) = 36 by norm_num]
    exact Real.rpow_natCast y 36
  refine ⟨y ^ 20, y ^ 16, y ^ 5, y ^ 10, n ^ 20, ?_, ?_, ?_, by positivity,
    one_le_pow₀ hnpos, hcast.le, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (show (12 : ℝ) ≤ y by linarith).trans (le_self_pow₀ hy (by decide))
  · exact (show (2 : ℝ) ≤ y by linarith).trans (le_self_pow₀ hy (by decide))
  · exact pow_le_pow_right₀ hy (by decide)
  · rw [hcast]
    exact pow_lt_pow_right₀ (by linarith : 1 < y) (by decide)
  · rw [hcast]
    change y ^ 16 * L ^ 2 < y ^ 20 * 3
    linarith [show 0 ≤ y ^ 20 by positivity, show 0 ≤ y ^ 16 * L ^ 2 by positivity]
  · rw [hcast, hpow]
    have h3 : (3 : ℝ) < y ^ 16 :=
      (show (3 : ℝ) < y by linarith).trans_le (le_self_pow₀ hy (by decide))
    exact (mul_lt_mul_of_pos_left h3 (by positivity : 0 < y ^ 20)).trans_eq (by ring)
  · change 8 * y ^ 16 * L ^ 2 < (y ^ 5) ^ 4
    simpa only [← pow_mul] using hstrong
  · rw [hcast, show (y ^ 5) ^ 4 = y ^ 20 by ring]
    change y ^ 20 < 8 * y ^ 20 * L ^ 2
    have := mul_le_mul_of_nonneg_left hLlow (show 0 ≤ 8 * y ^ 20 by positivity)
    linarith [show 0 < y ^ 20 by positivity]
  · rw [← pow_mul]
    exact pow_le_pow_right₀ hy (by decide)
  · intro k hk
    rw [hcast, ← pow_mul, ← pow_add, ← pow_mul]
    by_cases h : k = 1
    · subst k
      simp only [Nat.reduceMul, Nat.reduceAdd]
      linarith [show 0 ≤ y ^ 20 by positivity, show 0 ≤ y ^ 16 by positivity]
    · exact (pow_le_pow_right₀ hy (by omega)).trans
        (le_add_of_nonneg_left (by positivity))
  · rw [hcast]
    have hterms : y ^ 16 / (y ^ 5) ^ 2 + y ^ 16 * y ^ 20 * 3 / (y ^ 5) ^ 6 =
        4 * y ^ 6 := by
      field_simp
      ring
    rw [hterms]
    change C * L ^ 2 * (4 * y ^ 6) < y ^ 10
    calc
      _ ≤ |C| * L ^ 2 * (4 * y ^ 6) := by gcongr; exact le_abs_self C
      _ ≤ |C| * (1600 * y) * (4 * y ^ 6) := by gcongr
      _ = (6400 * |C|) * y ^ 7 := by ring
      _ < y ^ 3 * y ^ 7 :=
        mul_lt_mul_of_pos_right
          ((show 6400 * |C| < y by linarith).trans_le (le_self_pow₀ hy (by decide)))
          (by positivity)
      _ = _ := by ring

/-- Two characters at height zero meet the residual hypotheses of display 3.4.
The coefficients are supported on 4096 integers congruent to one modulo six. -/
theorem short_scale_two_character_instance :
    ∃ (S : Finset (ℝ × DirichletCharacter ℂ 196608)) (a : ℕ → ℂ),
      Thm4.CoeffBound a 0 ∧ Thm4.WellSpaced S ∧
      (∀ p ∈ S, |p.1| ≤ 64) ∧
      (∀ p ∈ S, 16 ≤ ‖Thm4.dirPoly a 1 2 24576 p.2 (Thm4.half p.1)‖) ∧
      (∃ p ∈ S, ∃ r ∈ S, p.2 ≠ r.2 ∧ |p.1 - r.1| < 1) ∧
      MeanSquareC165.energy a 1 2 24576 = 1 / 16 ∧
      2 ≤ Real.exp 16 ∧ (24576 : ℝ) ≤ Real.exp 16 ∧ (64 : ℝ) ≤ Real.exp 16 / 4 ∧
      (196608 : ℝ) ≤ Real.exp 16 ∧ (24576 : ℝ) < 196608 ∧
      24576 * Real.log (Real.exp 16) ^ 2 < (196608 : ℝ) * 64 ∧
      (196608 : ℝ) * 64 < (24576 : ℝ) ^ (9 / 4 : ℝ) ∧
      max 1 (8 * (1 / 2 : ℝ) ^ 2) * MeanSquareC165.energy a 1 2 24576 ^ 2 *
        24576 * Real.log (Real.exp 16) ^ 2 < (16 : ℝ) ^ 4 ∧
      (16 : ℝ) ^ 4 < 8 * (1 / 2 : ℝ) ^ 2 * MeanSquareC165.energy a 1 2 24576 ^ 2 *
        196608 * Real.log (Real.exp 16) ^ 2 := by
  classical
  let q : ℕ := 196608
  let : NeZero q := ⟨by decide⟩
  have hdiv : 3 ∣ q := ⟨65536, rfl⟩
  have hcard : Fintype.card (DirichletCharacter ℂ 3) = 2 := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ 3]
    decide
  have : Nontrivial (DirichletCharacter ℂ 3) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  obtain ⟨ψ, hψ⟩ := exists_ne (1 : DirichletCharacter ℂ 3)
  let χ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hdiv ψ
  have hχ : χ ≠ 1 := fun h => hψ ((DirichletCharacter.changeLevel_eq_one_iff hdiv).mp h)
  let S : Finset (ℝ × DirichletCharacter ℂ q) := {(0, 1), (0, χ)}
  let f (j : ℕ) := 6 * (4096 + j) + 1
  let U := (Finset.range 4096).image f
  let a (n : ℕ) : ℂ := if n ∈ U then (n : ℂ) ^ (1 / 2 : ℂ) / 256 else 0
  have hUcard : U.card = 4096 := by
    rw [Finset.card_image_of_injective _ (show Function.Injective f by
      intro i j h
      dsimp [f] at h
      omega), Finset.card_range]
  have hUn (n : ℕ) (hn : n ∈ U) : 24576 < n ∧ n < 49152 := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have := Finset.mem_range.mp hj
    dsimp [f]
    omega
  have hsub : U ⊆ (Finset.range (⌊(2 : ℝ) * 24576⌋₊ + 1)).filter
      (fun n : ℕ => (1 : ℝ) * 24576 < (n : ℝ) ∧ (n : ℝ) < 2 * 24576) := by
    intro n hn
    obtain ⟨hlo, hhi⟩ := hUn n hn
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · apply Finset.mem_range.mpr
      norm_num
      omega
    · norm_num
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hcoef (n : ℕ) (hn : n ∈ U) : a n / (n : ℂ) ^ (1 / 2 : ℂ) = 1 / 256 := by
    have hn0 : (n : ℂ) ≠ 0 := by
      exact_mod_cast (show n ≠ 0 by have := (hUn n hn).1; omega)
    simp only [a, ite_eq_left hn]
    field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)]
  have ha : Thm4.CoeffBound a 0 := by
    intro n
    rw [Real.rpow_zero]
    by_cases hn : n ∈ U
    · have hb : (n : ℝ) ≤ 65536 := by
        exact_mod_cast (show n ≤ 65536 by have := (hUn n hn).2; omega)
      simp only [a, ite_eq_left hn, norm_div, Complex.norm_ofNat,
        Complex.norm_natCast_cpow_of_re_ne_zero n (by norm_num : (1 / 2 : ℂ).re ≠ 0),
        show (1 / 2 : ℂ).re = (1 : ℝ) / 2 by norm_num, ← Real.sqrt_eq_rpow]
      exact (div_le_one (by norm_num)).mpr ((Real.sqrt_le_sqrt hb).trans (by norm_num))
    · simp [a, hn]
  have hu (j : ℕ) : Nat.Coprime (f j) q := by
    have htwo : Nat.Coprime (f j) 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)]
      dsimp [f]
      omega
    have hthree : Nat.Coprime (f j) 3 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)]
      dsimp [f]
      omega
    change Nat.Coprime (f j) (3 * 2 ^ 16)
    exact hthree.mul_right (htwo.pow_right 16)
  have hprincipal (n : ℕ) (hn : n ∈ U) : (1 : DirichletCharacter ℂ q) (n : ZMod q) = 1 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr (hu j))
  have hinduced (n : ℕ) (hn : n ∈ U) : χ (n : ZMod q) = 1 := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
    have hh : IsCoprime (f j : ℤ) (q : ℤ) := (hu j).isCoprime
    have hreduce := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdiv hh
    push_cast at hreduce
    change _ = 1
    rw [show χ (f j : ZMod q) = ψ (f j : ZMod 3) from hreduce]
    have hf : (f j : ZMod 3) = 1 := by
      have h6 : (6 : ZMod 3) = 0 := by decide
      push_cast [f]
      rw [h6, zero_mul, zero_add]
    rw [hf, map_one]
  have hpoly (φ : DirichletCharacter ℂ q) (hφ : ∀ n ∈ U, φ (n : ZMod q) = 1) :
      Thm4.dirPoly a 1 2 24576 φ (Thm4.half 0) = 16 := by
    unfold Thm4.dirPoly
    rw [← Finset.sum_subset hsub (by intro n _ hn; simp [a, hn])]
    calc
      _ = ∑ n ∈ U, (1 / 256 : ℂ) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [hφ n hn, mul_one, show Thm4.half 0 = 1 / 2 by simp [Thm4.half]]
        exact hcoef n hn
      _ = 16 := by simp [hUcard]; norm_num
  have henergy : MeanSquareC165.energy a 1 2 24576 = 1 / 16 := by
    unfold MeanSquareC165.energy
    rw [← Finset.sum_subset hsub (by intro n _ hn; simp [a, hn])]
    calc
      _ = ∑ n ∈ U, ((1 / 256 : ℝ) ^ 2) := by
        apply Finset.sum_congr rfl
        intro n hn
        have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (hUn n hn).1; omega)
        rw [← Decomp513a.critical_line_coefficient_norm_sq n hp, hcoef n hn]
        norm_num
      _ = 1 / 16 := by simp [hUcard]; norm_num
  have hX : (196608 : ℝ) ≤ Real.exp 16 := by
    have hbase : (5 / 2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5 / 2) hbase 16
    rw [← Real.exp_nat_mul, show (16 : ℕ) * (1 : ℝ) = 16 by norm_num] at hpow
    exact (by norm_num : (196608 : ℝ) ≤ (5 / 2 : ℝ) ^ 16).trans hpow
  refine ⟨S, a, ha, ?_, ?_, ?_, ?_, henergy, by linarith, by linarith, by linarith,
    hX, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro p hp r hr hne he
    have hp0 : p.1 = 0 := by
      rcases Finset.mem_insert.mp hp with h | h <;> simp_all
    have hr0 : r.1 = 0 := by
      rcases Finset.mem_insert.mp hr with h | h <;> simp_all
    exact (hne (Prod.ext (hp0.trans hr0.symm) he)).elim
  · intro p hp
    rcases Finset.mem_insert.mp hp with h | h <;> simp_all
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · rw [hpoly 1 hprincipal]
      norm_num
    · have hp' := Finset.mem_singleton.mp hp
      rw [hp', hpoly χ hinduced]
      norm_num
  · exact ⟨(0, χ), by simp [S], (0, 1), by simp [S], hχ, by norm_num⟩
  · norm_num [Real.log_exp]
  · apply lt_of_lt_of_le (show (196608 : ℝ) * 64 < (24576 : ℝ) ^ (2 : ℕ) by norm_num)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  · norm_num [henergy, Real.log_exp, max_def]
  · norm_num [henergy, Real.log_exp]

end LeanLab.BHP1997
