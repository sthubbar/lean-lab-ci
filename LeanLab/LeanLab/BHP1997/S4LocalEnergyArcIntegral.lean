/-
P0069 Baker Harman Pintz 1997, Section 2, pages 9 and 10, displays 2.11 to 2.15.
ROUTE BURST fable-20261129 session S4: split of the HARD leaf
S130CoprimeLocalEnergy.leaf_local_energy_from_characters_coprime along the paper.
This file: displays 2.12, 2.13 and 2.15 integrated over a subset of one rational arc.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.S4LocalEnergyExpansion

namespace LeanLab.BHP1997.S4LocalEnergy
open Classical Complex Thm2 MeasureTheory Set
open LeanLab.BHP1997.Section2MS

/-- P0069 page 10 display 2.15: the integral of a nonnegative continuous function over a
measurable subset A of the arc of half width 1/T is at most its integral over the whole arc. -/
theorem s4_set_le_arc {f : ℝ → ℝ} (hf : Continuous f) (hf0 : ∀ t, 0 ≤ f t) {T : ℝ}
    (hT : 2 ≤ T) {A : Set ℝ} (hAT : A ⊆ Icc (-1 / T) (1 / T)) :
    ∫ η in A, f η ≤ ∫ t in (-1 / T)..(1 / T), f t := by
  have hT0 : (0 : ℝ) < T := by linarith
  have hle : -1 / T ≤ 1 / T := by
    have : 0 ≤ 1 / T := by positivity
    have h2 : -1 / T = -(1 / T) := by ring
    linarith
  rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_mono_set hf.integrableOn_Icc
    (Filter.Eventually.of_forall fun t => hf0 t) hAT.eventuallyLE

/-- P0069 page 10, the display after 2.15: Parseval over a full period bounds the energy of
one centred character polynomial over the arc of half width 1/T, T at least 2. -/
theorem s4_exceptional_arc (Y T v : ℝ) (hT : 2 ≤ T) (b : ℕ → ℂ) {q : ℕ}
    (χ : DirichletCharacter ℂ q) :
    ∫ t in (-1 / T)..(1 / T),
        ‖polynomial512 (Decomp561d.support561 Y) (Decomp561d.centered561 Y b v χ) t‖ ^ 2 ≤
      2 * ∑ m ∈ Decomp561d.support561 Y, ‖b m‖ ^ 2 +
        2 * ((Decomp561d.support561 Y).card : ℝ) * ‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 := by
  have hT0 : (0 : ℝ) < T := by linarith
  have h1 : 1 / T ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hT
  have h2 : -1 / T = -(1 / T) := by ring
  have hpos : 0 ≤ 1 / T := by positivity
  have hc : ‖delta χ * (v : ℂ) / (Real.log Y : ℂ)‖ ≤ ‖(v : ℂ) / (Real.log Y : ℂ)‖ := by
    rw [mul_div_assoc, norm_mul]
    have : ‖delta χ‖ ≤ 1 := by
      unfold delta; split_ifs <;> simp
    exact mul_le_of_le_one_left (norm_nonneg _) this
  have hmono := intervalIntegral.integral_mono_interval (μ := volume)
    (f := fun t => ‖polynomial512 (Decomp561d.support561 Y)
      (Decomp561d.centered561 Y b v χ) t‖ ^ 2)
    (a := -1 / T) (b := 1 / T) (c := -1 / 2) (d := -1 / 2 + 1)
    (by linarith) (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun t => by positivity)
    (((continuous_polynomial512 _ _).norm.pow 2).intervalIntegrable _ _)
  have hpar := centered_character_parseval512 (Decomp561d.support561 Y) b q χ
    (delta χ * (v : ℂ) / (Real.log Y : ℂ)) (-1 / 2)
  have hsq : ‖delta χ * (v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 ≤ ‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hc 2
  have hcard : (0 : ℝ) ≤ 2 * ((Decomp561d.support561 Y).card : ℝ) := by positivity
  calc _ ≤ _ := hmono
    _ ≤ _ := hpar
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hsq hcard]

/-- P0069 page 9 displays 2.12 and 2.13 and page 10 display 2.15: the energy of S2 over
a measurable subset r/q + A of the arc of half width 1/T, T at least 2, is at most the
principal energy of 2.12, plus the exceptional character part bounded by Parseval as in the
display after 2.15, plus q/φ(q) times the complementary character energy of 2.15, which is
Decomp561d.characterEnergy561. Class MEDIUM.
PROVED fable-20261129 S4. -/
theorem s4_arc_integral (Y T v : ℝ) (hT : 2 ≤ T) (b : ℕ → ℂ) {q : ℕ} [NeZero q] (r : ℤ)
    (hr : IsUnit (r : ZMod q))
    (hsupp : ∀ m ∈ Decomp561d.support561 Y, b m ≠ 0 → IsUnit (m : ZMod q))
    (E : Finset (DirichletCharacter ℂ q))
    (A : Set ℝ) (hA : MeasurableSet A) (hAT : A ⊆ Icc (-1 / T) (1 / T)) :
    ∫ η in A, ‖polynomial512 (Decomp561d.support561 Y) b ((r : ℝ) / q + η)‖ ^ 2 ≤
      2 * (‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) *
          (∫ η in A, ‖polynomial512 (Decomp561d.support561 Y) (fun _ => 1) η‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) * (E.card : ℝ) ^ 2 *
          (2 * ∑ m ∈ Decomp561d.support561 Y, ‖b m‖ ^ 2 +
            2 * ((Decomp561d.support561 Y).card : ℝ) *
              ‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2) +
        4 * ((q : ℝ) / (q.totient : ℝ)) * Decomp561d.characterEnergy561 Y T b v q E := by
  set S := Decomp561d.support561 Y with hS
  set P : DirichletCharacter ℂ q → ℝ → ℝ := fun χ η =>
    ‖polynomial512 S (Decomp561d.centered561 Y b v χ) η‖ ^ 2 with hP
  have hPc : ∀ χ, Continuous (P χ) := fun χ => (continuous_polynomial512 _ _).norm.pow 2
  have hP0 : ∀ χ t, 0 ≤ P χ t := fun χ t => by positivity
  have hT0 : (0 : ℝ) < T := by linarith
  have hAfin : volume A ≠ ⊤ :=
    ((measure_mono hAT).trans_lt (by simp)).ne
  have hint : ∀ {f : ℝ → ℝ}, Continuous f → IntegrableOn f A := fun hf =>
    hf.integrableOn_Icc.mono_set hAT
  have hGc : Continuous fun η : ℝ => ‖polynomial512 S (fun _ => 1) η‖ ^ 2 :=
    (continuous_polynomial512 _ _).norm.pow 2
  have hFc : Continuous fun η : ℝ => ‖polynomial512 S b ((r : ℝ) / q + η)‖ ^ 2 :=
    (((continuous_polynomial512 S b).comp (continuous_const.add continuous_id)).norm.pow 2)
  set c1 : ℝ := 2 * (‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2) with hc1
  set c2 : ℝ := 4 * ((q : ℝ) / (q.totient : ℝ) ^ 2) with hc2
  have hc2nn : 0 ≤ c2 := by positivity
  set B : ℝ := 2 * ∑ m ∈ S, ‖b m‖ ^ 2 + 2 * (S.card : ℝ) * ‖(v : ℂ) / (Real.log Y : ℂ)‖ ^ 2
    with hB
  -- integrate the pointwise bound
  have hstep : ∫ η in A, ‖polynomial512 S b ((r : ℝ) / q + η)‖ ^ 2 ≤
      c1 * (∫ η in A, ‖polynomial512 S (fun _ => 1) η‖ ^ 2) +
        c2 * ((E.card : ℝ) * (∑ χ ∈ E, ∫ η in A, P χ η) +
          ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η) := by
    have hEi : IntegrableOn (fun η => (E.card : ℝ) * ∑ χ ∈ E, P χ η) A :=
      hint (continuous_const.mul (continuous_finsetSum _ fun χ _ => hPc χ))
    have hCi : IntegrableOn (fun η => ((Finset.univ \ E).card : ℝ) *
        ∑ χ ∈ Finset.univ \ E, P χ η) A :=
      hint (continuous_const.mul (continuous_finsetSum _ fun χ _ => hPc χ))
    have hGi : IntegrableOn (fun η => c1 * ‖polynomial512 S (fun _ => 1) η‖ ^ 2) A :=
      hint (continuous_const.mul hGc)
    have hECi : IntegrableOn (fun η => c2 * ((E.card : ℝ) * ∑ χ ∈ E, P χ η +
        ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E, P χ η)) A :=
      hint (continuous_const.mul
        ((continuous_const.mul (continuous_finsetSum _ fun χ _ => hPc χ)).add
          (continuous_const.mul (continuous_finsetSum _ fun χ _ => hPc χ))))
    have hsE : ∫ η in A, ∑ χ ∈ E, P χ η = ∑ χ ∈ E, ∫ η in A, P χ η :=
      integral_finsetSum _ fun χ _ => hint (hPc χ)
    have hsC : ∫ η in A, ∑ χ ∈ Finset.univ \ E, P χ η =
        ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η :=
      integral_finsetSum _ fun χ _ => hint (hPc χ)
    have hrhs : c1 * (∫ η in A, ‖polynomial512 S (fun _ => 1) η‖ ^ 2) +
        c2 * ((E.card : ℝ) * (∑ χ ∈ E, ∫ η in A, P χ η) +
          ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η) =
        ∫ η in A, (c1 * ‖polynomial512 S (fun _ => 1) η‖ ^ 2 +
          c2 * ((E.card : ℝ) * ∑ χ ∈ E, P χ η +
            ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E, P χ η)) := by
      rw [integral_add hGi hECi, integral_const_mul,
        integral_const_mul, integral_add hEi hCi, integral_const_mul, integral_const_mul,
        hsE, hsC]
    rw [hrhs]
    apply setIntegral_mono_on (hint hFc) _ hA
    · intro η _
      exact s4_arc_pointwise Y v b r hr η hsupp E
    · exact hGi.add hECi
  -- the exceptional characters
  have hE : ∑ χ ∈ E, ∫ η in A, P χ η ≤ (E.card : ℝ) * B := by
    calc ∑ χ ∈ E, ∫ η in A, P χ η ≤ ∑ _χ ∈ E, B := by
          apply Finset.sum_le_sum
          intro χ _
          exact (s4_set_le_arc (hPc χ) (hP0 χ) hT hAT).trans
            (s4_exceptional_arc Y T v hT b χ)
      _ = (E.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the complementary characters
  have hC : ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η ≤
      Decomp561d.characterEnergy561 Y T b v q E := by
    have h := Finset.sum_le_sum (s := Finset.univ \ E)
      (fun χ _ => s4_set_le_arc (hPc χ) (hP0 χ) hT hAT)
    unfold Decomp561d.characterEnergy561
    convert h using 2 <;> congr!
  have hCnn : 0 ≤ ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η :=
    Finset.sum_nonneg fun χ _ => setIntegral_nonneg hA fun t _ => hP0 χ t
  have hcard : ((Finset.univ \ E).card : ℝ) ≤ (q.totient : ℝ) := by
    have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).card ≤
        (Finset.univ : Finset (DirichletCharacter ℂ q)).card :=
      Finset.card_le_card Finset.sdiff_subset
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q] at h1
    exact_mod_cast h1
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hcomp : ((Finset.univ \ E).card : ℝ) * ∑ χ ∈ Finset.univ \ E, ∫ η in A, P χ η ≤
      (q.totient : ℝ) * Decomp561d.characterEnergy561 Y T b v q E :=
    mul_le_mul hcard hC hCnn hφ.le
  have hexc : (E.card : ℝ) * ∑ χ ∈ E, ∫ η in A, P χ η ≤ (E.card : ℝ) * ((E.card : ℝ) * B) :=
    mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg _)
  have hfin : c2 * ((E.card : ℝ) * ((E.card : ℝ) * B) +
      (q.totient : ℝ) * Decomp561d.characterEnergy561 Y T b v q E) =
      c2 * (E.card : ℝ) ^ 2 * B +
        4 * ((q : ℝ) / (q.totient : ℝ)) * Decomp561d.characterEnergy561 Y T b v q E := by
    rw [hc2]; field_simp
  calc _ ≤ _ := hstep
    _ ≤ c1 * (∫ η in A, ‖polynomial512 S (fun _ => 1) η‖ ^ 2) +
        c2 * ((E.card : ℝ) * ((E.card : ℝ) * B) +
          (q.totient : ℝ) * Decomp561d.characterEnergy561 Y T b v q E) := by
      have := mul_le_mul_of_nonneg_left (add_le_add hexc hcomp) hc2nn
      linarith
    _ = _ := by rw [hfin]; ring

end LeanLab.BHP1997.S4LocalEnergy
