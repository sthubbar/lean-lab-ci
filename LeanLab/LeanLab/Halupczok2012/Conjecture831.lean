import LeanLab.Halupczok2012.Decomp329e
import LeanLab.Halupczok2012.Fourier398

/-!
The Goldbach case of Halupczok journal Conjecture 1.1, pages 334 to 335.
The statement below tests the q = 1 consequence with the endpoint conditions of the displayed
conjecture. The major arc remark on page 336 includes an additional ordering of the endpoints.
https://doi.org/10.5802/jtnb.839
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.Conjecture831

open Finset Filter
open scoped Classical

/-- Halupczok page 335 displays 1.1 and 1.2.
For an even argument the singular series at modulus one is bounded below by twice the twin prime constant. -/
theorem singular_modulus_one_lower (r : ℕ) (hr : Even r) : 2 * twinC ≤ Sqa r 1 0 := by
  unfold Sqa
  rw [ite_eq_left ⟨hr, by simp, by simp⟩, Nat.totient_one, Nat.cast_one, div_one, mul_one]
  unfold S
  rw [ite_eq_left hr]
  have ht := Decomp329e.twinC_pos
  apply le_mul_of_one_le_right (by positivity)
  apply one_le_prod₀
  intro p hp
  obtain ⟨hpr, hp2⟩ := mem_filter.mp hp
  have hpP := Nat.prime_of_mem_primeFactors hpr
  have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hpP.two_le; omega)
  apply (le_div_iff₀ (by linarith)).mpr
  linarith

/-- Halupczok pages 334 to 335, Conjecture 1.1 at A = 1 and q = 1 with comparison constants one.
The printed endpoint conditions permit the p2 window to lie entirely above the r window.
The displayed mean bound therefore fails in this specialization of the literal conditions. -/
theorem conjecture11_endpoint_obstruction :
    ¬ ∃ θ θ1 θ2 : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < θ1 ∧ θ1 < 1 ∧ 0 < θ2 ∧ θ2 < 1 ∧
      ∃ B : ℝ, 0 < B ∧ ∃ K Y0 : ℝ,
      ∀ X1 X2 R Y : ℝ, Y0 ≤ X1 → Y0 ≤ Y → 1 ≤ R → 1 ≤ Y → X1 ^ θ1 ≤ R → R ≤ X1 →
        X2 ^ θ2 ≤ Y → Y ≤ X2 → R ≤ Y ^ θ →
        1 ≤ Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
        (∑ r ∈ (kRange X1 R).filter Even,
          |binSumAP X2 Y 1 0 r - Sqa r 1 0 * Y|) ≤ K * R * Y / Real.log Y := by
  rintro ⟨θ, θ1, θ2, hθ, hθ1, hθ1', hθ1'', hθ2', hθ2'', B, hB, K, Y0, hbound⟩
  have htw : 0 < twinC := Decomp329e.twinC_pos
  have hsmall := (isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1)
  obtain ⟨Y1, hY1⟩ := eventually_atTop.mp hsmall
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 (max Y0 (max Y1 (Real.exp (1 + |K| / twinC)))))
  let X : ℝ := 2 * m
  let Y : ℝ := (2 * X) ^ (1 / θ)
  have hm1 : 1 < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hXm : (m : ℝ) ≤ X := by dsimp [X]; linarith
  have hX1 : 1 ≤ X := hm1.le.trans hXm
  have hX0 : 0 < X := by linarith
  have h2X : 1 < 2 * X := by linarith
  have hθinv : 1 < 1 / θ := (lt_div_iff₀ hθ).mpr (by linarith)
  have hXY' : 2 * X < Y := by
    dsimp [Y]
    exact (Real.rpow_one _).symm.trans_lt (Real.rpow_lt_rpow_of_exponent_lt h2X hθinv)
  have hXY := hXY'.le
  have hmY : (m : ℝ) ≤ Y := hXm.trans ((show X ≤ 2 * X by linarith).trans hXY)
  have hY1' : 1 ≤ Y := hm1.le.trans hmY
  have hYp : 0 < Y := by linarith
  have hmCut := (le_max_right _ _).trans hm.le
  have hmY0 := (le_max_left Y0 _).trans hmCut
  have hmTail := (le_max_right Y0 _).trans hmCut
  have hYY1 : Y1 ≤ Y := ((le_max_left Y1 _).trans hmTail).trans hmY
  have hYY2 : Real.exp (1 + |K| / twinC) ≤ Y := ((le_max_right Y1 _).trans hmTail).trans hmY
  have hL1 : 1 + |K| / twinC ≤ Real.log Y := by
    simpa using Real.log_le_log (Real.exp_pos (1 + |K| / twinC)) hYY2
  have hL : 0 < Real.log Y := by linarith [div_nonneg (abs_nonneg K) htw.le]
  have hKL : K < twinC * Real.log Y := by
    have h := mul_le_mul_of_nonneg_right hL1 htw.le
    rw [add_mul, div_mul_cancel₀ _ htw.ne', one_mul] at h
    nlinarith [le_abs_self K]
  have hXR : X ^ θ1 ≤ X := by
    exact (Real.rpow_le_rpow_of_exponent_le hX1 hθ1''.le).trans_eq (Real.rpow_one _)
  have hYY : Y ^ θ2 ≤ Y :=
    (Real.rpow_le_rpow_of_exponent_le hY1' hθ2''.le).trans_eq (Real.rpow_one _)
  have hθX : X ≤ Y ^ θ := by
    dsimp [Y]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ.ne', Real.rpow_one]
    linarith
  have hcut : 1 ≤ Y * Y ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) := by
    have hs : Real.log Y ^ B ≤ Y ^ (1 / 2 : ℝ) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hL.le _),
        abs_of_nonneg (Real.rpow_nonneg hYp.le _), one_mul] using hY1 Y hYY1
    have hprod : Y * Y ^ (-(1 / 2) : ℝ) = Y ^ (1 / 2 : ℝ) := by
      calc
        _ = Y ^ (1 : ℝ) * Y ^ (-(1 / 2) : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hYp]; norm_num
    rw [hprod, Real.rpow_neg hL.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hL _), one_mul]
    exact hs
  have hu := hbound X Y X Y (hmY0.trans hXm) (hmY0.trans hmY) hX1 hY1' hXR le_rfl hYY le_rfl hθX hcut
  let W := (kRange X X).filter Even
  have hW (r : ℕ) (hr : r ∈ W) : 2 * twinC * Y ≤ |binSumAP Y Y 1 0 r - Sqa r 1 0 * Y| := by
    have hw := (Fourier398.window_mem X X r).mp (mem_filter.mp hr).1
    have hz : binSumAP Y Y 1 0 r = 0 := by
      unfold binSumAP
      apply sum_eq_zero
      intro p hp
      obtain ⟨hpr, _, _, hpY, _, _⟩ := mem_filter.mp hp
      have hpr' : (p : ℝ) ≤ r := by
        exact_mod_cast (show p ≤ r by simpa using mem_range.mp hpr)
      linarith [hw.2]
    have hs := singular_modulus_one_lower r (mem_filter.mp hr).2
    rw [hz, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hYp.le)]
    exact mul_le_mul_of_nonneg_right hs hYp.le
  have hcard : m ≤ W.card := by
    let f := fun j : ℕ => 2 * j
    have hi : Set.InjOn f (Ioc m (2 * m)) := by
      intro j _ j' _ he
      change 2 * j = 2 * j' at he
      omega
    have hsub : (Ioc m (2 * m)).image f ⊆ W := by
      intro r hr
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hr
      obtain ⟨hjm, hjm'⟩ := mem_Ioc.mp hj
      refine mem_filter.mpr ⟨(Fourier398.window_mem X X _).mpr ⟨?_, ?_⟩, ⟨j, by dsimp [f]; omega⟩⟩
      · dsimp [f, X]
        push_cast
        gcongr
      · dsimp [f, X]
        push_cast
        have : (j : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hjm'
        linarith
    have hh := card_le_card hsub
    rw [card_image_of_injOn hi, Nat.card_Ioc] at hh
    omega
  have hlower : twinC * X * Y ≤ ∑ r ∈ W, |binSumAP Y Y 1 0 r - Sqa r 1 0 * Y| := by
    calc
      _ = (m : ℝ) * (2 * twinC * Y) := by dsimp [X]; ring
      _ ≤ (W.card : ℝ) * (2 * twinC * Y) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = ∑ _r ∈ W, 2 * twinC * Y := by simp
      _ ≤ _ := sum_le_sum hW
  have hbad : K * X * Y / Real.log Y < twinC * X * Y := by
    rw [div_lt_iff₀ hL]
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hKL hX0) hYp
    convert this using 1; ring
  exact hbad.not_ge (hlower.trans hu)

/-- Halupczok journal pages 334 to 335, Goldbach form of Conjecture 1.1 with the printed
endpoint conditions and the lab's right closed intervals. The bound on every residue choice
is equivalent to the finite maximum over the eligible residues at each argument and modulus. -/
theorem conjecture11_goldbach_literal :
    ¬ ∃ θ θ1 θ2 : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < θ1 ∧ θ1 < 1 ∧ 0 < θ2 ∧ θ2 < 1 ∧
      ∀ A : ℝ, 0 < A → ∃ B : ℝ, 0 < B ∧
      ∀ c1 c2 c3 cQ : ℝ, 0 < c1 → 0 < c2 → 0 < c3 → 0 < cQ → ∃ K Y0 : ℝ,
      ∀ X1 X2 R Y Q : ℝ, Y0 ≤ X1 → Y0 ≤ Y → 1 ≤ R → 1 ≤ Y → c1 * X1 ^ θ1 ≤ R → R ≤ X1 →
        c2 * X2 ^ θ2 ≤ Y → Y ≤ X2 → R ≤ c3 * Y ^ θ →
        1 ≤ Q → Q ≤ cQ * Y * X2 ^ (-(1 / 2) : ℝ) * Real.log Y ^ (-B) →
        ∀ a : ℕ → ℕ → ℤ,
          (∑ r ∈ (kRange X1 R).filter Even, ∑ q ∈ Icc 1 ⌊Q⌋₊,
            if Int.gcd (a r q) q = 1 ∧ Int.gcd (a r q - r) q = 1 then
              |binSumAP X2 Y q (a r q) r - Sqa r q (a r q) * Y|
            else 0) ≤ K * R * Y * Real.log Y ^ (-A) := by
  rintro ⟨θ, θ1, θ2, hp, hθ, h1p, h1, h2p, h2, h⟩
  obtain ⟨B, hB, h⟩ := h 1 (by norm_num)
  obtain ⟨K, Y0, h⟩ := h 1 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  apply conjecture11_endpoint_obstruction
  refine ⟨θ, θ1, θ2, hp, hθ, h1p, h1, h2p, h2, B, hB, K, Y0, ?_⟩
  intro X1 X2 R Y hX0 hY0 hR hY hX1 hXR hX2 hXY hθY hQ
  have h := h X1 X2 R Y 1 hX0 hY0 hR hY (by simpa using hX1) hXR
    (by simpa using hX2) hXY (by simpa using hθY) le_rfl (by simpa using hQ) (fun _ _ => 0)
  simpa [Real.rpow_neg_one, div_eq_mul_inv] using h

end LeanLab.Halupczok2012.Conjecture831
