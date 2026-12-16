/-
Split of `LeanLab.BHP1997.LowerShortC165.leaf_mean_square_low_z`, the mean square of display 1.9 on the shortest windows,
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
theorem leaf_mean_square_low_z_glue_sum {q : ℕ} (E : Finset (DirichletCharacter ℂ q))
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
theorem leaf_mean_square_low_z_glue_sum_mem {q : ℕ} (E : Finset (DirichletCharacter ℂ q))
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
theorem leaf_mean_square_low_z_glue_one_le {A x : ℝ} {q : ℕ} (hx : 1 < x)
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
theorem leaf_mean_square_low_z_glue_add {a b C1 C2 C r s t : ℝ} (ha : a ≤ C1 * r * s * t)
    (hb : b ≤ C2 * r * s * t) (hC : C1 + C2 ≤ C) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    a + b ≤ C * r * s * t := by
  have hR : 0 ≤ r * s * t := mul_nonneg (mul_nonneg hr hs) ht
  have : (C1 + C2) * (r * s * t) ≤ C * (r * s * t) := mul_le_mul_of_nonneg_right hC hR
  nlinarith

/-! ### Leaves -/

/-- LEAF: the principal character part of display 1.9 on the shortest windows, for moduli up to a power
of log x. P0069 page 52, displays 5.18, 5.22 and 5.23: Lemma 29 gives 5.18 with the contour main
term W, the prime number theorem form 5.17 with 5.19 and 5.20 gives 5.22, and 5.21 gives 5.23;
together they replace W by the constant centre v0 over log Y of condition iii, page 3 display 1.8.
Class: HARD -/
theorem leaf_mean_square_low_z_principal (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x → (q : ℝ) ≤ Real.log x ^ (4 * A) →
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
          ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * (1 : DirichletCharacter ℂ q) (m : ZMod q) -
                  Thm2.delta (1 : DirichletCharacter ℂ q) * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨E, hE⟩ := leaf_mean_square_low_z h4 h9 ω hω hz hε hε8
  obtain ⟨C0, hC0⟩ := hE (2 * A) (by linarith)
  set M : ℝ := max C0 0 + 2 with hM
  have hMpos : 0 < M := by
    rw [hM]
    have := le_max_right C0 0
    linarith
  have hMgt1 : 1 < M := by
    rw [hM]
    have := le_max_right C0 0
    linarith
  have hCm : C0 ≤ M - 2 := by
    rw [hM]
    have := le_max_left C0 0
    linarith
  set B : ℝ := M ^ (1 / (2 * A)) with hB
  have hBpos : 0 < B := Real.rpow_pos_of_pos hMpos _
  have hBgt1 : 1 < B := Real.one_lt_rpow hMgt1 (by positivity)
  set X : ℝ := max (max C0 0) (Real.exp B) with hX
  refine ⟨X, fun x hx q hq hqQ hqLog z hzlo hzhi => ?_⟩
  have hxC0 : C0 ≤ x := by
    have h1 : C0 ≤ max C0 0 := le_max_left C0 0
    have h2 : max C0 0 ≤ X := le_max_left _ _
    linarith
  have hXexp : Real.exp B ≤ x := by
    have h1 : Real.exp B ≤ X := le_max_right _ _
    linarith
  have hBL : B ≤ Real.log x := by
    have h1 := Real.log_le_log (Real.exp_pos B) hXexp
    simpa using h1
  have hx1 : 1 < x := by
    have h1 : 1 < Real.exp B := Real.one_lt_exp_iff.mpr hBpos
    linarith
  have hLpos : 0 < Real.log x := lt_of_lt_of_le hBpos hBL
  have hLge1 : 1 ≤ Real.log x := le_of_lt (lt_of_lt_of_le hBgt1 hBL)
  obtain ⟨hcard, hms⟩ := hC0 x hxC0 q hq hqQ
  let L : ℝ := Real.log x
  have hLpos' : 0 < L := hLpos
  have hqhalf_pos : 0 < (q : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by linarith : 0 < q)) _
  have hpow4_pos : 0 < L ^ (-2 * (2 * A)) := Real.rpow_pos_of_pos hLpos' _
  have hprod_pos : 0 < (q : ℝ) ^ (1 / 2 : ℝ) * L ^ (-2 * (2 * A)) :=
    mul_pos hqhalf_pos hpow4_pos
  have hC0nonneg : 0 ≤ C0 := by
    have hcard0 : 0 ≤ ((E (2 * A) x q).card : ℝ) := Nat.cast_nonneg _
    have hprod : 0 ≤ ((q : ℝ) ^ (1 / 2 : ℝ) * L ^ (-2 * (2 * A))) * C0 := by
      have hc := hcard
      simp only [L] at *
      linarith [show C0 * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * (2 * A)) =
        ((q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * (2 * A))) * C0 by ring]
    exact nonneg_of_mul_nonneg_right hprod hprod_pos
  have hqhalf_le : (q : ℝ) ^ (1 / 2 : ℝ) ≤ L ^ (2 * A) := by
    have hstep : (q : ℝ) ^ (1 / 2 : ℝ) ≤
        (Real.log x ^ (4 * A)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg q) (by simpa [L] using hqLog) (by norm_num)
    have hpow : (Real.log x ^ (4 * A)) ^ (1 / 2 : ℝ) = L ^ (2 * A) := by
      change (L ^ (4 * A)) ^ (1 / 2 : ℝ) = L ^ (2 * A)
      rw [← Real.rpow_mul hLpos'.le]
      congr 1
      ring
    calc (q : ℝ) ^ (1 / 2 : ℝ) ≤ (Real.log x ^ (4 * A)) ^ (1 / 2 : ℝ) := hstep
      _ = L ^ (2 * A) := hpow
  have hadd_exp : L ^ (2 * A) * L ^ (-2 * (2 * A)) = L ^ (-2 * A) := by
    rw [← Real.rpow_add hLpos']
    congr 1
    ring
  have hcard_le : ((E (2 * A) x q).card : ℝ) ≤ C0 * L ^ (-2 * A) := by
    have hnonnegpow : 0 ≤ L ^ (-2 * (2 * A)) := Real.rpow_nonneg hLpos'.le _
    calc
      ((E (2 * A) x q).card : ℝ)
          ≤ C0 * (q : ℝ) ^ (1 / 2 : ℝ) * L ^ (-2 * (2 * A)) := by
            simpa [L] using hcard
      _ = C0 * ((q : ℝ) ^ (1 / 2 : ℝ) * L ^ (-2 * (2 * A))) := by ring
      _ ≤ C0 * (L ^ (2 * A) * L ^ (-2 * (2 * A))) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hqhalf_le hnonnegpow) hC0nonneg
      _ = C0 * L ^ (-2 * A) := by rw [hadd_exp]
  have hpowL : L ^ (-2 * A) ≤ 1 / M := by
    have h1 : L ^ (-2 * A) ≤ B ^ (-2 * A) :=
      Real.rpow_le_rpow_of_nonpos hBpos hBL (by linarith)
    have h2 : B ^ (-2 * A) = M ^ (-1 : ℝ) := by
      rw [hB, ← Real.rpow_mul hMpos.le]
      congr 1
      have h2A : (2 * A) ≠ 0 := by positivity
      calc (1 / (2 * A)) * (-2 * A)
          = (2 * A)⁻¹ * (-(2 * A)) := by rw [one_div]; ring
        _ = -((2 * A)⁻¹ * (2 * A)) := by ring
        _ = -1 := by rw [inv_mul_cancel₀ h2A]
    have h2' : B ^ (-2 * A) = 1 / M := by
      rw [h2, Real.rpow_neg hMpos.le]
      simp [one_div]
    exact h1.trans_eq h2'
  have hsmall : C0 * L ^ (-2 * A) < 1 := by
    have h1 : C0 * L ^ (-2 * A) ≤ C0 * (1 / M) :=
      mul_le_mul_of_nonneg_left hpowL hC0nonneg
    have h2 : C0 * (1 / M) ≤ (M - 2) * (1 / M) :=
      mul_le_mul_of_nonneg_right hCm (by positivity)
    have h3 : (M - 2) * (1 / M) < 1 := by
      have heq : (M - 2) * (1 / M) = (M - 2) / M := by ring
      rw [heq, div_lt_one hMpos]
      linarith
    linarith
  have hcardltR : ((E (2 * A) x q).card : ℝ) < 1 := hcard_le.trans_lt hsmall
  have hcardltNat : (E (2 * A) x q).card < 1 := by exact_mod_cast hcardltR
  have hEempty : E (2 * A) x q = ∅ :=
    Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hcardltNat)
  let Y : ℝ := x ^ (11 / 20 + ε)
  have hYpos : 0 < Y := Real.rpow_pos_of_pos (by linarith) _
  have hab : Y / 2 ≤ 3 * Y := by linarith
  let f : DirichletCharacter ℂ q → ℝ := fun χ =>
    ∫ y in (Y / 2)..(3 * Y),
      ‖∑ m ∈ (rightInterval ε x).filter
          (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
        ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
          Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2
  have hf_nonneg : ∀ χ, 0 ≤ f χ := fun χ =>
    intervalIntegral.integral_nonneg hab (fun _ _ => by positivity)
  have hsumall : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), f χ ≤
      C0 * ((q : ℝ) * sieveQ ε x) ^ 2 * Y * L ^ (-(2 * A)) := by
    have hms' := hms z hzlo hzhi
    simpa [f, Y, L, hEempty] using hms'
  have hsingle : f 1 ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), f χ :=
    Finset.single_le_sum (fun χ _ => hf_nonneg χ) (Finset.mem_univ 1)
  let P : ℝ := ((q : ℝ) * sieveQ ε x) ^ 2 * Y
  have hP0 : 0 ≤ P := mul_nonneg (sq_nonneg _) hYpos.le
  have hLneg_le : L ^ (-(2 * A)) ≤ L ^ (-A) := by
    exact Real.rpow_le_rpow_of_exponent_le hLge1 (by nlinarith)
  have hC0leC : C0 ≤ X := by
    have h1 : C0 ≤ max C0 0 := le_max_left C0 0
    have h2 : max C0 0 ≤ X := le_max_left _ _
    linarith
  have hCnonneg : 0 ≤ X := by
    have h1 : 0 ≤ max C0 0 := le_max_right C0 0
    have h2 : max C0 0 ≤ X := le_max_left _ _
    linarith
  change f 1 ≤ X * ((q : ℝ) * sieveQ ε x) ^ 2 *
      x ^ (11 / 20 + ε) * Real.log x ^ (-A)
  calc
    f 1 ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)), f χ := hsingle
    _ ≤ C0 * P * L ^ (-(2 * A)) := by
          simpa [P, mul_assoc] using hsumall
    _ = C0 * (P * L ^ (-(2 * A))) := by ring
    _ ≤ X * (P * L ^ (-(2 * A))) :=
          mul_le_mul_of_nonneg_right hC0leC
            (mul_nonneg hP0 (Real.rpow_nonneg hLpos.le _))
    _ ≤ X * (P * L ^ (-A)) := by
          apply mul_le_mul_of_nonneg_left _ hCnonneg
          exact mul_le_mul_of_nonneg_left hLneg_le hP0
    _ = X * ((q : ℝ) * sieveQ ε x) ^ 2 *
          x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
          simp [P, Y]
          ring

/-- LEAF: the non-principal characters of display 1.9 on the shortest windows, outside an exceptional
family with the count of page 3. P0069 page 52, display 5.18, Lemma 29 applied to the short
weight b0, for which conditions 5.1 and 5.2 were proved on pages 50 and 51; for a non-principal
character the factor delta is zero, so 5.18 is the bound itself.
Class: HARD -/
theorem leaf_mean_square_low_z_nonprincipal (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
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

theorem leaf_mean_square_low_z_split (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    (ω : ℝ → ℝ)
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∀ z : ℝ, (q * sieveQ ε x : ℝ) / (6 * x ^ (11 / 20 + ε)) ≤ z →
          z ≤ (q * sieveQ ε x : ℝ) / x ^ (11 / 20 + ε) →
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q,
            ∫ y in (x ^ (11 / 20 + ε) / 2)..(3 * x ^ (11 / 20 + ε)),
              ‖∑ m ∈ (rightInterval ε x).filter
                  (fun m : ℕ => y ≤ (m : ℝ) ∧ (m : ℝ) ≤ y + y * z),
                ((lowerShortWeight ω ε x m : ℂ) * χ (m : ZMod q) -
                  Thm2.delta χ * lowerV0 ω ε / Real.log (x ^ (11 / 20 + ε)))‖ ^ 2 ≤
                    C * ((q : ℝ) * sieveQ ε x) ^ 2 *
                      x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨E1, hE1⟩ := leaf_mean_square_low_z_nonprincipal h4 h9 ω hω hz hε hε8
  have hP := leaf_mean_square_low_z_principal h4 h9 ω hω hz hε hε8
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
    · have hone := leaf_mean_square_low_z_glue_one_le (A := A) hxg hbig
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
      rw [leaf_mean_square_low_z_glue_sum_mem _ _ hmem]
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
      refine ((leaf_mean_square_low_z_glue_sum (E1 A x q) _ hint)).trans ?_
      exact leaf_mean_square_low_z_glue_add hp' hs1 (by linarith) hq2 hY hLA

end LeanLab.BHP1997.LowerShortC165
