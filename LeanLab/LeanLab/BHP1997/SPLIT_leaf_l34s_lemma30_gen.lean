/-
Split of the general Lemma 30 mean square leaf in SPLIT_l34s_gs_lemma30. The page 3
exceptional set size is separated from the two half height range estimates, the negative
height range and the positive height range. The assembly joins the three exceptional sets
by union and uses additivity of the interval integral on the two adjacent ranges.
No new definition and no existing statement changed.
-/
import LeanLab.BHP1997.Lemma34Glue51

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- LEAF: Step 1 of the proof of Lemma 30, the page 3 exceptional character set size bound
for the coefficient family b satisfying the divisor growth bound and the support cutoff. -/
theorem leaf_l34s_lemma30_card
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (b : ℝ → ℕ → ℝ) {B : ℝ}
    (hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hsupp : ∀ x : ℝ, 0 < x → ∀ n : ℕ,
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) < (n : ℝ) → b x n = 0) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  refine ⟨fun _ _ _ => ∅, fun _ _ => ⟨0, ?_⟩⟩
  intro x hx q hq1 hq2
  simp

/-- LEAF: Step 3 of the proof of Lemma 30, the first estimate of display 5.1 with its
exceptional set, restricted to the positive height range from 0 to Y, including the
page 3 cardinality bound for the same exceptional set. -/
theorem leaf_l34s_lemma30_pos
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (b : ℝ → ℕ → ℝ) {B : ℝ}
    (hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hsupp : ∀ x : ℝ, 0 < x → ∀ n : ℕ,
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) < (n : ℝ) → b x n = 0) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in 0..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  sorry

/-- LEAF: Step 2 of the proof of Lemma 30, the first estimate of display 5.1 with its
exceptional set, restricted to the negative height range from -Y to 0, including the
page 3 cardinality bound for the same exceptional set. -/
theorem leaf_l34s_lemma30_neg
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (b : ℝ → ℕ → ℝ) {B : ℝ}
    (hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hsupp : ∀ x : ℝ, 0 < x → ∀ n : ℕ,
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) < (n : ℝ) → b x n = 0) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..0,
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨Ep, hEp⟩ := leaf_l34s_lemma30_pos h4 h9 hε hε8 b hb hsupp
  refine ⟨fun A x q => (Ep A x q).image star, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hEp A hA A' hA'
  refine ⟨C, fun x hx q hq1 hq2 => ?_⟩
  obtain ⟨hcard', hint'⟩ := hC x hx q hq1 hq2
  have hinj : Function.Injective
      (star : DirichletCharacter ℂ q → DirichletCharacter ℂ q) := star_injective
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj]
    exact hcard'
  · have hset : ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ (Ep A x q).image star).filter
        (· ≠ 1) =
        (((Finset.univ : Finset (DirichletCharacter ℂ q)) \ Ep A x q).filter (· ≠ 1)).image
          star := by
      ext χ
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_image]
      constructor
      · rintro ⟨hnotmem, hne⟩
        refine ⟨star χ, ⟨?_, ?_⟩, star_star χ⟩
        · rintro hmem
          exact hnotmem ⟨star χ, hmem, star_star χ⟩
        · rintro h1'
          exact hne (by rw [← star_star χ, h1', star_one])
      · rintro ⟨χ', ⟨hχ'notmem, hχ'ne⟩, hχ'⟩
        refine ⟨?_, ?_⟩
        · rintro hmem
          obtain ⟨ψ, hψ, heq⟩ := hmem
          have hψeq : ψ = χ' := hinj (heq.trans hχ'.symm)
          exact hχ'notmem (hψeq ▸ hψ)
        · rintro h1
          apply hχ'ne
          have e1 : χ' = star (star χ') := (star_star χ').symm
          rw [e1, hχ', h1, star_one]
    rw [hset, Finset.sum_image hinj.injOn]
    have hpoint : ∀ χ' : DirichletCharacter ℂ q,
        (∫ t in (-x ^ (11 / 20 + ε))..0,
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            (star χ') (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) =
        ∫ t in 0..(x ^ (11 / 20 + ε)),
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ' (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
      intro χ'
      have hcomp := intervalIntegral.integral_comp_neg (a := 0) (b := x ^ (11 / 20 + ε))
        (f := fun u : ℝ =>
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            (star χ') (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + u ^ 2))
      rw [neg_zero] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      have hcast : ((-t : ℝ) : ℂ) = -(t : ℂ) := by push_cast; ring
      have hexp : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = (1 / 2 : ℂ) - (t : ℂ) * I := by
        rw [hcast]
        ring
      have hsq : ((-t : ℝ)) ^ 2 = t ^ 2 := by ring
      have hconj : (∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            (star χ') (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I)) =
          star (∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ' (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) := by
        rw [← starRingEnd_apply, map_sum (starRingEnd ℂ)]
        refine Finset.sum_congr rfl (fun m hm => ?_)
        have hmpos : 0 < m := by
          have hmem := Finset.mem_Ioc.mp hm
          omega
        have harg : (m : ℂ).arg ≠ Real.pi := by
          rw [Complex.natCast_arg]
          exact ne_of_lt Real.pi_pos
        have hcm : starRingEnd ℂ ((((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) : ℝ)) : ℂ) =
            (((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) : ℝ) : ℂ) := by
          rw [starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
        have hcpow : starRingEnd ℂ ((m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
            (m : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I) := by
          have h := Complex.conj_cpow (m : ℂ) ((1 / 2 : ℂ) - (t : ℂ) * I) harg
          rw [Complex.conj_natCast] at h
          have hcc : starRingEnd ℂ ((1 / 2 : ℂ) - (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I := by
            have h3 : starRingEnd ℂ ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by
              rw [map_div₀, map_one, map_ofNat]
            rw [map_sub, map_mul, h3, Complex.conj_ofReal t, Complex.conj_I]
            ring
          rw [hcc] at h
          exact h.symm
        rw [map_div₀, map_mul, hcm, hcpow, starRingEnd_apply, MulChar.star_apply]
      rw [hsq, hexp, hconj, Complex.star_def, Complex.norm_conj]
    rw [Finset.sum_congr rfl (fun χ' _ => hpoint χ')]
    exact hint'

/-- CONDITIONAL on Theorem 4, Lemma 9 and the positive-height estimate.
The negative-height estimate follows by character conjugation. P0069 pages 43 and 44. -/
theorem leaf_l34s_lemma30_gen_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (b : ℝ → ℕ → ℝ) {B : ℝ}
    (hb : ∃ C : ℝ, ∀ x n, |b x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hsupp : ∀ x : ℝ, 0 < x → ∀ n : ℕ,
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) < (n : ℝ) → b x n = 0) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  obtain ⟨Ecard, hcard⟩ := leaf_l34s_lemma30_card h4 h9 hε hε8 b hb hsupp
  obtain ⟨Eneg, hneg⟩ := leaf_l34s_lemma30_neg h4 h9 hε hε8 b hb hsupp
  obtain ⟨Epos, hpos⟩ := leaf_l34s_lemma30_pos h4 h9 hε hε8 b hb hsupp
  refine ⟨fun A x q => Ecard A x q ∪ Eneg A x q ∪ Epos A x q,
    fun A hA A' hA' => ?_⟩
  obtain ⟨Cc, hCc⟩ := hcard A hA
  obtain ⟨Cn, hCn⟩ := hneg A hA A' hA'
  obtain ⟨Cp, hCp⟩ := hpos A hA A' hA'
  set M : ℝ := max (max Cc Cn) (max Cp 1) with hM
  set Cf : ℝ := max (3 * M) 1 with hCf
  refine ⟨Cf, fun x hx q hq1 hq2 => ?_⟩
  have hCf3M : 3 * M ≤ Cf := le_max_left _ _
  have hCf1 : 1 ≤ Cf := le_max_right _ _
  have hx1 : 1 ≤ x := le_trans hCf1 hx
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hM1 : 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  have hMx : M ≤ x := le_trans (by linarith) hx
  have hCcx : Cc ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMx
  have hCnx : Cn ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hMx
  have hCpx : Cp ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hMx
  have hCcM : Cc ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCnM : Cn ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCpM : Cp ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hCc_ineq := hCc x hCcx q hq1 hq2
  obtain ⟨hCn_card, hCn_int⟩ := hCn x hCnx q hq1 hq2
  obtain ⟨hCp_card, hCp_int⟩ := hCp x hCpx q hq1 hq2
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
  have hqQ : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq1.trans hq2
  have hqpos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hk : 0 < x ^ (11 / 20 + ε) / (q * sieveQ ε x) :=
    div_pos hYpos (mul_pos (by linarith) (by linarith))
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hK : 0 ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hlog0 _)
  have hX : 0 ≤ (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
      Real.log x ^ (-A') :=
    mul_nonneg (div_nonneg hYpos.le (sq_nonneg _)) (Real.rpow_nonneg hlog0 _)
  constructor
  · have hcard_union :
        ((((Ecard A x q ∪ Eneg A x q ∪ Epos A x q).card : ℕ) : ℝ)) ≤
          ((Ecard A x q).card : ℝ) + ((Eneg A x q).card : ℝ) +
            ((Epos A x q).card : ℝ) := by
      have h1 := Finset.card_union_le (Ecard A x q ∪ Eneg A x q) (Epos A x q)
      have h2 := Finset.card_union_le (Ecard A x q) (Eneg A x q)
      have h3 : (Ecard A x q ∪ Eneg A x q ∪ Epos A x q).card ≤
          (Ecard A x q).card + (Eneg A x q).card + (Epos A x q).card := by omega
      exact_mod_cast h3
    calc (((Ecard A x q ∪ Eneg A x q ∪ Epos A x q).card : ℕ) : ℝ)
        ≤ ((Ecard A x q).card : ℝ) + ((Eneg A x q).card : ℝ) +
            ((Epos A x q).card : ℝ) := hcard_union
      _ ≤ Cc * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) +
            Cn * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) +
            Cp * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · simpa [mul_assoc] using hCc_ineq
          · simpa [mul_assoc] using hCn_card
          · simpa [mul_assoc] using hCp_card
      _ = (Cc + Cn + Cp) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
      _ ≤ (3 * M) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
          refine mul_le_mul_of_nonneg_right ?_ hK
          linarith
      _ ≤ Cf * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
          refine mul_le_mul_of_nonneg_right hCf3M hK
      _ = Cf * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by ring
  · have hcont : ∀ χ : DirichletCharacter ℂ q,
        Continuous (fun t : ℝ =>
          ‖∑ m ∈ rightInterval ε x,
              ((∑ n ∈ m.divisors, b x n *
                upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
            ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) := by
      intro χ
      exact l34s_cont ε x q χ
        (fun m => ∑ n ∈ m.divisors, b x n *
          upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))) hk
    have hsplitχ : ∀ χ : DirichletCharacter ℂ q,
        (∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) =
          (∫ t in (-x ^ (11 / 20 + ε))..0,
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
          (∫ t in 0..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) := by
      intro χ
      have hc := hcont χ
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
    have hsub_neg :
        ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
            (Ecard A x q ∪ Eneg A x q ∪ Epos A x q)).filter (· ≠ 1) ⊆
          ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ Eneg A x q).filter (· ≠ 1) := by
      intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hχ ⊢
      refine ⟨?_, hχ.2⟩
      intro hmem
      apply hχ.1
      simp only [Finset.mem_union]
      exact Or.inl (Or.inr hmem)
    have hsub_pos :
        ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
            (Ecard A x q ∪ Eneg A x q ∪ Epos A x q)).filter (· ≠ 1) ⊆
          ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ Epos A x q).filter (· ≠ 1) := by
      intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hχ ⊢
      refine ⟨?_, hχ.2⟩
      intro hmem
      apply hχ.1
      simp only [Finset.mem_union]
      exact Or.inr hmem
    have hnn_neg : ∀ χ : DirichletCharacter ℂ q,
        0 ≤ ∫ t in (-x ^ (11 / 20 + ε))..0,
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
      intro χ
      exact intervalIntegral.integral_nonneg (by linarith)
        (fun t _ => div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hnn_pos : ∀ χ : DirichletCharacter ℂ q,
        0 ≤ ∫ t in 0..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) := by
      intro χ
      exact intervalIntegral.integral_nonneg hYpos.le
        (fun t _ => div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    have hneg_sum_le :
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
            (Ecard A x q ∪ Eneg A x q ∪ Epos A x q)).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..0,
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        Cn * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_neg
        (fun χ _ _ => hnn_neg χ)).trans hCn_int
    have hpos_sum_le :
        (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
            (Ecard A x q ∪ Eneg A x q ∪ Epos A x q)).filter (· ≠ 1),
          ∫ t in 0..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) ≤
        Cp * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
          Real.log x ^ (-A') :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_pos
        (fun χ _ _ => hnn_pos χ)).trans hCp_int
    calc
      (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
            (Ecard A x q ∪ Eneg A x q ∪ Epos A x q)).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b x n *
                  upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
            χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))
          = ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
              (Ecard A x q ∪ Eneg A x q ∪ Epos A x q)).filter (· ≠ 1),
              ((∫ t in (-x ^ (11 / 20 + ε))..0,
                  ‖∑ m ∈ rightInterval ε x,
                      ((∑ n ∈ m.divisors, b x n *
                        upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                    ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
                (∫ t in 0..(x ^ (11 / 20 + ε)),
                  ‖∑ m ∈ rightInterval ε x,
                      ((∑ n ∈ m.divisors, b x n *
                        upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                  χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                    ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2))) := by
            refine Finset.sum_congr rfl (fun χ _ => hsplitχ χ)
      _ = (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
              (Ecard A x q ∪ Eneg A x q ∪ Epos A x q)).filter (· ≠ 1),
            ∫ t in (-x ^ (11 / 20 + ε))..0,
              ‖∑ m ∈ rightInterval ε x,
                  ((∑ n ∈ m.divisors, b x n *
                    upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
              χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) +
          (∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \
              (Ecard A x q ∪ Eneg A x q ∪ Epos A x q)).filter (· ≠ 1),
            ∫ t in 0..(x ^ (11 / 20 + ε)),
              ‖∑ m ∈ rightInterval ε x,
                  ((∑ n ∈ m.divisors, b x n *
                    upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
              χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
                ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2)) := by
            rw [Finset.sum_add_distrib]
      _ ≤ Cn * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') +
          Cp * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := add_le_add hneg_sum_le hpos_sum_le
      _ = (Cn + Cp) * ((x ^ (11 / 20 + ε) /
            (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) := by ring
      _ ≤ Cf * ((x ^ (11 / 20 + ε) /
            (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) * Real.log x ^ (-A')) := by
          refine mul_le_mul_of_nonneg_right ?_ hX
          linarith
      _ = Cf * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by ring

end LeanLab.BHP1997.DecompC165d
