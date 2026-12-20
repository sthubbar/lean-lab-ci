import LeanLab.KumchevLiu2007.PrimeCharacterCorrections874
import LeanLab.KumchevLiu2007.PrimitivePsiShortLeaf870

/-!
P0088 page 15. Reduction of the nonprincipal character estimate to a
primitive nonprincipal character. AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.Task556a

open scoped Classical
open LeanLab.KumchevLiu2007.Split1122A12Corr
  (primitive_reduction_tail primitiveCharacter_ne_one)

/-- The primitive short interval estimate suffices for the nonprincipal
von Mangoldt form of A1.2. The conductor does not increase and the
difference of the two sums is the proved prime-power correction. -/
theorem psc_leaf_siegel_walfisz_short_of_primitive
    (hprimitive : type_of% @_root_.LeanLab.Task5823.primitive_psi_short_leaf) :
    type_of% @psc_leaf_siegel_walfisz_short := by
  intro B ε hB hε hε'
  let A : ℝ := 5 * B
  have hA : 0 < A := by positivity
  have hcap : ε ≤ 7 / 18 := by linarith
  obtain ⟨C, U, hC, hprim⟩ := hprimitive A hA B hB ε hε hcap
  obtain ⟨D, V, hD, htail⟩ := primitive_reduction_tail A hA B hB ε hε hcap
  obtain ⟨W, hW, hwindow⟩ := psc_window_facts B ε hB hε hε'
  refine ⟨C + D, max W (max U V), by positivity,
    (by norm_num : (2 : ℝ) ≤ 6).trans (hW.trans (le_max_left _ _)), ?_⟩
  intro X hX q hq hqB χ hχ u v hu huv hv
  obtain ⟨hXW, hXUV⟩ := max_le_iff.mp hX
  obtain ⟨hXU, hXV⟩ := max_le_iff.mp hXUV
  obtain ⟨hY1, hY4, hL, -, -⟩ := hwindow X hXW
  haveI : NeZero q := ⟨by omega⟩
  have hd1 : 1 ≤ χ.conductor := Nat.one_le_iff_ne_zero.mpr χ.conductor_ne_zero
  have hdq : χ.conductor ≤ q := Nat.le_of_dvd (by omega) χ.conductor_dvd_level
  have hdB : (χ.conductor : ℝ) ≤ Real.log X ^ B := (by exact_mod_cast hdq : _ ≤ (q : ℝ)).trans hqB
  have hp := hprim X hXU χ.conductor hd1 hdB χ.primitiveCharacter
    χ.primitiveCharacter_isPrimitive (primitiveCharacter_ne_one χ hχ) u v hu huv hv
  have ht := htail X hXV q hq hqB χ u v hu huv hv
  let S := (Finset.range (⌊X⌋₊ + 1)).filter (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) < v)
  have hset : (primeWindow X (windowY X ε)).filter
      (fun n : ℕ => u ≤ (n : ℝ) ∧ (n : ℝ) < v) = S := by
    ext n
    simp only [primeWindow, S, Finset.mem_filter]
    exact ⟨fun ⟨⟨hn, _, _⟩, hnu, hnv⟩ => ⟨hn, hnu, hnv⟩,
      fun ⟨hn, hnu, hnv⟩ => ⟨⟨hn, hu.trans hnu, hnv.trans_le hv⟩, hnu, hnv⟩⟩
  rw [hset, ← Real.rpow_mul_intCast (by linarith : 0 ≤ Real.log X),
    show B * ((-5 : ℤ) : ℝ) = -A by norm_num [A]; ring]
  let f (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℝ)
  have hsum : (∑ n ∈ S, f n * χ n) =
      (∑ n ∈ S, f n * χ.primitiveCharacter n) +
      (∑ n ∈ S, f n * (χ n - χ.primitiveCharacter n)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => by ring)
  change ‖∑ n ∈ S, f n * χ n‖ ≤ _
  rw [hsum]
  exact (norm_add_le _ _).trans ((add_le_add hp ht).trans_eq (by ring))

end LeanLab.KumchevLiu2007.Task556a
