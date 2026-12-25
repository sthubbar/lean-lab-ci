/-
Split of `LeanLab.BHP1997.LowerShortC165.leaf_mean_square_mid_z`, the mean square of display 1.9 on windows of medium length,
into its principal character part and its non-principal part, as one NEW file.

P0069, Baker Harman Pintz 1997, page 52: display 5.18 is Lemma 29 applied to the short weight
for every character; for a non-principal character the main term vanishes, since the factor
delta is zero, and 5.18 is already the bound wanted. For the principal character the paper
needs 5.17, 5.19 to 5.23 to replace the contour main term W by the constant centre v0 over log Y.
The two leaves below are those two halves. The assembly also shows that for a modulus q above
a power of log x the principal character can be put into the exceptional family at no cost,
since the count of page 3 already allows one character there; so the principal leaf is only
asked for moduli up to that power of log x, the range of condition iii of Theorem 2.

The leaves are open; the glue and the assembly are complete and use no `sorry`.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.SPLIT_lower_exceptional_mean_square

namespace LeanLab.BHP1997.LowerShortC165
open Classical Complex Decomp132 DecompC165b DecompC165d
open scoped BigOperators
set_option maxHeartbeats 400000

/-! ### Glue, fully proved -/

/-- Splitting a sum over the kept characters into the principal term and the rest. -/
theorem leaf_mean_square_mid_z_glue_sum {q : ℕ} (E : Finset (DirichletCharacter ℂ q))
    (f : DirichletCharacter ℂ q → ℝ) (hf : ∀ χ, 0 ≤ f χ) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E, f χ ≤
      f 1 + ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).filter
        (fun χ => χ ≠ 1), f χ := by
  rw [← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E)
    (fun χ => χ = 1)]
  gcongr
  calc ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).filter (fun χ => χ = 1), f χ
      ≤ ∑ χ ∈ ({1} : Finset (DirichletCharacter ℂ q)), f χ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro χ hχ
          simp only [Finset.mem_filter] at hχ
          simp [hχ.2]
        · intro χ _ _; exact hf χ
    _ = f 1 := by simp

/-- Dropping the principal character from the sum when it lies in the family. -/
theorem leaf_mean_square_mid_z_glue_sum_mem {q : ℕ} (E : Finset (DirichletCharacter ℂ q))
    (f : DirichletCharacter ℂ q → ℝ) (h1 : (1 : DirichletCharacter ℂ q) ∈ E) :
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E, f χ =
      ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).filter
        (fun χ => χ ≠ 1), f χ := by
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun χ hχ => ?_)
  have : χ ≠ 1 := by
    intro h; subst h; simp [h1] at hχ
  simp [this]

/-- For a modulus at least `Real.log x ^ (4 * A)` one extra character costs nothing in the count
of page 3. -/
theorem leaf_mean_square_mid_z_glue_one_le {A x : ℝ} {q : ℕ} (hx : 1 < x)
    (hq : Real.log x ^ (4 * A) < (q : ℝ)) :
    (1 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hL4 : 0 ≤ Real.log x ^ (4 * A) := Real.rpow_nonneg hL.le _
  have h1 : (Real.log x ^ (4 * A)) ^ (1 / 2 : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hL4 hq.le (by norm_num)
  have h2 : (Real.log x ^ (4 * A)) ^ (1 / 2 : ℝ) = Real.log x ^ (2 * A) := by
    rw [← Real.rpow_mul hL.le]; ring_nf
  have h3 : Real.log x ^ (2 * A) * Real.log x ^ (-2 * A) = 1 := by
    rw [← Real.rpow_add hL]; simp
  have h4 : 0 ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hL.le _
  calc (1 : ℝ) = Real.log x ^ (2 * A) * Real.log x ^ (-2 * A) := h3.symm
    _ ≤ (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) :=
        mul_le_mul_of_nonneg_right (h2 ▸ h1) h4

/-- Two bounds with constants `C1` and `C2` give one with any constant `C` at least
`C1 + C2`, for a nonnegative product of three factors. -/
theorem leaf_mean_square_mid_z_glue_add {a b C1 C2 C r s t : ℝ} (ha : a ≤ C1 * r * s * t)
    (hb : b ≤ C2 * r * s * t) (hC : C1 + C2 ≤ C) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    a + b ≤ C * r * s * t := by
  have hR : 0 ≤ r * s * t := mul_nonneg (mul_nonneg hr hs) ht
  have : (C1 + C2) * (r * s * t) ≤ C * (r * s * t) := mul_le_mul_of_nonneg_right hC hR
  nlinarith

/-! ### Leaves -/

/-- LEAF: the principal character part of display 1.9 on windows of medium length, for moduli up to a power
of log x. P0069 page 52, displays 5.18, 5.22 and 5.23: Lemma 29 gives 5.18 with the contour main
term W, the prime number theorem form 5.17 with 5.19 and 5.20 gives 5.22, and 5.21 gives 5.23;
together they replace W by the constant centre v0 over log Y of condition iii, page 3 display 1.8.
Class: HARD -/
theorem leaf_mean_square_mid_z_principal (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
                  Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨E, hE⟩ := lower_exceptional_mean_square h4 h9 ω hω hz hε hε8
  set A' : ℝ := A + 1 with hA'
  have hA'pos : 0 < A' := by linarith
  obtain ⟨C0, hC0⟩ := hE A' hA'pos
  set C : ℝ := max C0 (Real.exp (|C0| + 2)) with hC
  refine ⟨C, fun x hx q hq hqQ hqLog z hz1 hz2 => ?_⟩
  have hxC0 : C0 ≤ x := (le_max_left _ _).trans hx
  have hxCexp : Real.exp (|C0| + 2) ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxCexp
  have hxone : 1 < x := by
    have : 1 < Real.exp (|C0| + 2) := by
      have h := Real.add_one_le_exp (|C0| + 2)
      have h0 := abs_nonneg C0
      linarith
    linarith
  set L : ℝ := Real.log x with hL
  have hL0 : 0 < L := Real.log_pos hxone
  have hLge : |C0| + 2 ≤ L := by
    rw [hL, ← Real.log_exp (|C0| + 2)]
    exact Real.log_le_log (Real.exp_pos _) hxCexp
  have hLone : 1 ≤ L := by linarith [abs_nonneg C0]
  have hqCast0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqHalf0 : 0 < (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hqCast0 _
  have hLneg0 : 0 ≤ L ^ (-2 * A') := Real.rpow_nonneg hL0.le _
  obtain ⟨hcard, hsum⟩ := hC0 x hxC0 q hq hqQ
  have hC0nonneg : 0 ≤ C0 := by
    have hcard0 : 0 ≤ ((E A' x q).card : ℝ) := Nat.cast_nonneg _
    have hprod0 : 0 ≤ C0 * ((q : ℝ) ^ (1 / 2 : ℝ) * L ^ (-2 * A')) := by
      have := hcard.trans' hcard0
      simpa [mul_assoc] using this
    have hp : 0 < (q : ℝ) ^ (1 / 2 : ℝ) * L ^ (-2 * A') := by
      nlinarith [Real.rpow_pos_of_pos hL0 (-2 * A')]
    by_contra hneg
    have hC0lt : C0 < 0 := lt_of_not_ge hneg
    have : C0 * ((q : ℝ) ^ (1 / 2 : ℝ) * L ^ (-2 * A')) < 0 :=
      mul_neg_of_neg_of_pos hC0lt hp
    linarith
  have hqHalf_le : (q : ℝ) ^ (1 / 2 : ℝ) ≤ L ^ (2 * A) := by
    have h1 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (L ^ (4 * A)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hqCast0.le hqLog (by norm_num)
    have h2 : (L ^ (4 * A)) ^ (1 / 2 : ℝ) = L ^ (2 * A) := by
      rw [← Real.rpow_mul hL0.le]
      congr 1
      ring
    rwa [h2] at h1
  have hprod_le : (q : ℝ) ^ (1 / 2 : ℝ) * L ^ (-2 * A') ≤ L ^ (-2 : ℝ) := by
    calc (q : ℝ) ^ (1 / 2 : ℝ) * L ^ (-2 * A')
        ≤ L ^ (2 * A) * L ^ (-2 * A') :=
          mul_le_mul_of_nonneg_right hqHalf_le hLneg0
      _ = L ^ (2 * A + (-2 * A')) := by
          rw [← Real.rpow_add hL0]
      _ = L ^ (-2 : ℝ) := by
          congr 1
          rw [hA']
          ring
  have hcard_lt : ((E A' x q).card : ℝ) < 1 := by
    have h1 : C0 * ((q : ℝ) ^ (1 / 2 : ℝ) * L ^ (-2 * A')) ≤ C0 * L ^ (-2 : ℝ) :=
      mul_le_mul_of_nonneg_left hprod_le hC0nonneg
    have h2 : C0 * L ^ (-2 : ℝ) ≤ C0 * L ^ (-1 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hC0nonneg
      apply Real.rpow_le_rpow_of_exponent_le hLone
      norm_num
    have h3 : C0 * L ^ (-1 : ℝ) < 1 := by
      have hLrpow : L ^ (-1 : ℝ) = 1 / L := by
        rw [Real.rpow_neg hL0.le, Real.rpow_one, inv_eq_one_div]
      rw [hLrpow, mul_one_div, div_lt_one hL0]
      have := le_abs_self C0
      linarith
    have hcard' : ((E A' x q).card : ℝ) ≤ C0 * ((q : ℝ) ^ (1 / 2 : ℝ) * L ^ (-2 * A')) := by
      simpa [mul_assoc] using hcard
    exact lt_of_le_of_lt (hcard'.trans h1) (h2.trans_lt h3)
  have hEempty : E A' x q = ∅ := by
    apply Finset.card_eq_zero.mp
    by_contra hne
    have hpos : 0 < (E A' x q).card := Nat.pos_of_ne_zero hne
    have hge : (1 : ℝ) ≤ ((E A' x q).card : ℝ) := by exact_mod_cast hpos
    linarith
  have hz1' : (q : ℝ) * (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z := by
    have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    have hnum0 : 0 ≤ (q : ℝ) * (sieveQ ε x : ℝ) := by positivity
    have hfrac : (q : ℝ) * (sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤
        (q : ℝ) * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) := by
      apply div_le_div_of_nonneg_left hnum0 hY0
      linarith
    exact hfrac.trans hz1
  have hz2' : z ≤ 6 * (q : ℝ) * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) := by
    have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    have hnum0 : 0 ≤ (q : ℝ) * (sieveQ ε x : ℝ) := by positivity
    have h2le6 : 2 * (q : ℝ) * (sieveQ ε x : ℝ) ≤
        6 * (q : ℝ) * (sieveQ ε x : ℝ) := by nlinarith
    have hdiv : 2 * (q : ℝ) * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤
        6 * (q : ℝ) * (sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) :=
      div_le_div_of_nonneg_right h2le6 hY0.le
    exact hz2.trans hdiv
  have hsum' : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
      C0 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A') := by
    have h := hsum z hz1' hz2'
    simpa [hEempty] using h
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by
    have hY0 : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hx0 _
    linarith
  have hnonneg : ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)),
      0 ≤ ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 :=
    fun χ _ => intervalIntegral.integral_nonneg hab (fun u _ => by positivity)
  have hle_sum : ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
        ‖∑ m ∈ (rightInterval ε x).filter
            (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
          ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
            Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
      ∑ χ : DirichletCharacter ℂ q,
        ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
          ‖∑ m ∈ (rightInterval ε x).filter
              (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
            ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
              Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 :=
    Finset.single_le_sum hnonneg (Finset.mem_univ (1 : DirichletCharacter ℂ q))
  have hA_le : Real.log x ^ (-A') ≤ Real.log x ^ (-A) := by
    apply Real.rpow_le_rpow_of_exponent_le hLone
    rw [hA']
    linarith
  have hR0 : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) :=
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hx0.le _)
  have hnegA0 : 0 ≤ Real.log x ^ (-A') := Real.rpow_nonneg hL0.le _
  have hnegA0' : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0.le _
  have hCnonneg : 0 ≤ C := hC0nonneg.trans (le_max_left _ _)
  have hexp : C0 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A') ≤
      C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hB0 : 0 ≤ ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) := hR0
    calc C0 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A')
        = C0 * ((((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)) *
            Real.log x ^ (-A')) := by ring
      _ ≤ C * ((((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)) *
            Real.log x ^ (-A')) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hB0 hnegA0)
      _ ≤ C * ((((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε)) *
            Real.log x ^ (-A)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_le hB0) hCnonneg
      _ = C * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
  exact (hle_sum.trans hsum').trans hexp

/-- LEAF: the non-principal characters of display 1.9 on windows of medium length, outside an exceptional
family with the count of page 3. P0069 page 52, display 5.18, Lemma 29 applied to the short
weight b0, for which conditions 5.1 and 5.2 were proved on pages 50 and 51; for a non-principal
character the factor delta is zero, so 5.18 is the bound itself.
Class: HARD -/
theorem leaf_mean_square_mid_z_nonprincipal (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter
              (fun χ => χ ≠ 1),
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-! ### Assembly -/

theorem leaf_mean_square_mid_z_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) ≤ z →
          z ≤ 2 * q * sieveQ ε x / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E1, hE1⟩ := leaf_mean_square_mid_z_nonprincipal h4 h9 ω hω hz hε hε8
  have hP := leaf_mean_square_mid_z_principal h4 h9 ω hω hz hε hε8
  refine ⟨fun A x q => if Real.log x ^ (4 * A) < (q : ℝ) then insert 1 (E1 A x q) else E1 A x q,
    fun A hA => ?_⟩
  obtain ⟨C1, hC1⟩ := hE1 A hA
  obtain ⟨C2, hC2⟩ := hP A hA
  set K : ℝ := |C1| + |C2| + 2 with hK
  refine ⟨K, fun x hx q hq hqQ => ?_⟩
  have hx1 : C1 ≤ x := by linarith [le_abs_self C1, abs_nonneg C2]
  have hx2 : C2 ≤ x := by linarith [le_abs_self C2, abs_nonneg C1]
  have hxg : 1 < x := by linarith [abs_nonneg C1, abs_nonneg C2]
  obtain ⟨hcard, hsum⟩ := hC1 x hx1 q hq hqQ
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg hxg.le
  have hqh : (0:ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hl2 : (0:ℝ) ≤ Real.log x ^ (-2 * A) := Real.rpow_nonneg hL0 _
  have hY : (0:ℝ) ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hq2 : (0:ℝ) ≤ ((q : ℝ) * sieveQ ε x) ^ 2 := sq_nonneg _
  have hLA : (0:ℝ) ≤ Real.log x ^ (-A) := Real.rpow_nonneg hL0 _
  have hab : x ^ (11 / 20 + ε) / 2 ≤ 3 * x ^ (11 / 20 + ε) := by linarith
  refine ⟨?_, fun z hzlo hzhi => ?_⟩
  · have hc1 : ((E1 A x q).card : ℝ) ≤ |C1| * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by
      have := mul_le_mul_of_nonneg_right (le_abs_self C1) (mul_nonneg hqh hl2)
      calc ((E1 A x q).card : ℝ) ≤ C1 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) := hcard
        _ = C1 * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) := by ring
        _ ≤ _ := this
    have hKq : (|C1| + 1) * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) ≤
        K * ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)) :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg C2]) (mul_nonneg hqh hl2)
    dsimp only
    split_ifs with hbig
    · have hone := leaf_mean_square_mid_z_glue_one_le (A := A) hxg hbig
      have hc : ((insert 1 (E1 A x q)).card : ℝ) ≤ ((E1 A x q).card : ℝ) + 1 := by
        exact_mod_cast Finset.card_insert_le _ _
      nlinarith
    · nlinarith
  · dsimp only
    have hint : ∀ χ : DirichletCharacter ℂ q, 0 ≤ ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 := fun χ =>
      intervalIntegral.integral_nonneg hab (fun u _ => by positivity)
    have hs1 : ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E1 A x q).filter
              (fun χ => χ ≠ 1), ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          |C1| * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      refine (hsum z hzlo hzhi).trans ?_
      have := mul_le_mul_of_nonneg_right (le_abs_self C1) (mul_nonneg (mul_nonneg hq2 hY) hLA)
      linarith [this, show C1 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = C1 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) by ring,
        show |C1| * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
        = |C1| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) by ring]
    have hKR : 0 ≤ K * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) -
        |C1| * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
      have : 0 ≤ (K - |C1|) * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
        mul_nonneg (by linarith [abs_nonneg C2]) (mul_nonneg (mul_nonneg hq2 hY) hLA)
      linarith [this, show (K - |C1|) * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
        = K * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) -
        |C1| * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) by ring]
    by_cases hbig : Real.log x ^ (4 * A) < (q : ℝ)
    · have hmem : (1 : DirichletCharacter ℂ q) ∈
          (if Real.log x ^ (4 * A) < (q : ℝ) then insert 1 (E1 A x q) else E1 A x q) := by
        rw [if_pos hbig]; exact Finset.mem_insert_self _ _
      rw [leaf_mean_square_mid_z_glue_sum_mem _ _ hmem]
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun χ _ _ => hint χ)) (by linarith)
      intro χ hχ
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at hχ ⊢
      rw [if_pos hbig] at hχ
      exact ⟨fun h => hχ.1 (Finset.mem_insert_of_mem h), hχ.2⟩
    · push_neg at hbig
      have hp := hC2 x hx2 q hq hqQ hbig z hzlo hzhi
      have hp' : ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
                  Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
          |C2| * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        refine hp.trans ?_
        have := mul_le_mul_of_nonneg_right (le_abs_self C2) (mul_nonneg (mul_nonneg hq2 hY) hLA)
        linarith [this, show C2 * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
          = C2 * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) by ring,
          show |C2| * ((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
          = |C2| * (((q : ℝ) * sieveQ ε x) ^ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) by ring]
      have hE : (if Real.log x ^ (4 * A) < (q : ℝ) then insert 1 (E1 A x q) else E1 A x q) =
          E1 A x q := if_neg (not_lt.mpr hbig)
      rw [hE]
      refine ((leaf_mean_square_mid_z_glue_sum (E1 A x q) _ hint)).trans ?_
      exact leaf_mean_square_mid_z_glue_add hp' hs1 (by linarith) hq2 hY hLA

end LeanLab.BHP1997.LowerShortC165
