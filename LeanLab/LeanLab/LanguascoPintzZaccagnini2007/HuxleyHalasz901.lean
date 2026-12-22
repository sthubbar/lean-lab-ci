import LeanLab.LPZ2007.Halasz373
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/-!
Huxley 1972 display 2.5. Finite weighted Halasz for Dirichlet polynomials.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Complex

/-- Huxley 1972 page 165, display 2.5. The finite weighted Halasz inequality
bounds the number of large evaluations of a Dirichlet polynomial. -/
theorem huxley_display25_901 {ι : Type*} (S : Finset ι) (s : ι → ℂ) (N : ℕ)
    (a : ℕ → ℂ) (b : ℕ → ℝ) (V : ℝ) (hV : 0 ≤ V)
    (hb : ∀ n ∈ Icc 1 N, 1 ≤ b n)
    (hvalue : ∀ j ∈ S, V ≤ ‖∑ n ∈ Icc 1 N, a n * (n : ℂ) ^ (-s j)‖) :
    (S.card : ℝ) ^ 2 * V ^ 2 ≤
      (∑ n ∈ Icc 1 N, ‖a n‖ ^ 2) *
        (∑ j ∈ S, ∑ k ∈ S, ‖∑ n ∈ Icc 1 N, (b n : ℂ) * (n : ℂ) ^
          (-s j - star (s k))‖) := by
  let z : ι → ℕ → ℂ := fun j n => (n : ℂ) ^ (-s j)
  have hpos : ∀ n ∈ Icc 1 N, 0 < b n := fun n hn => zero_lt_one.trans_le (hb n hn)
  obtain ⟨η, hη, hg⟩ := Halasz373.finite_halasz_gram (Icc 1 N) S a z b
    (fun n hn => (hpos n hn).le) (fun n hn _ => hpos n hn)
  have hz (j k : ι) (n : ℕ) (hn : n ∈ Icc 1 N) :
      (b n : ℂ) * z j n * star (z k n) = (b n : ℂ) * (n : ℂ) ^ (-s j - star (s k)) := by
    have hn1 := (mem_Icc.mp hn).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have harg : (n : ℂ).arg ≠ Real.pi := by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
    rw [show star (z k n) = (n : ℂ) ^ (-star (s k)) by
      dsimp [z]
      simpa only [map_natCast, map_neg] using (Complex.cpow_conj (n : ℂ) (-s k) harg).symm]
    rw [mul_assoc, ← Complex.cpow_add _ _ hn0, ← sub_eq_add_neg]
  have hmain :
      (∑ j ∈ S, ∑ k ∈ S, η j * star (η k) *
          (∑ n ∈ Icc 1 N, (b n : ℂ) * z j n * star (z k n))).re ≤
        ∑ j ∈ S, ∑ k ∈ S, ‖∑ n ∈ Icc 1 N, (b n : ℂ) * (n : ℂ) ^
          (-s j - star (s k))‖ := by
    simp only [Complex.re_sum]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_mul, norm_mul, norm_star, hη, hη, one_mul, one_mul]
    congr 1
    exact Finset.sum_congr rfl (hz j k)
  have henergy : (∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 / b n) ≤ ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 :=
    Finset.sum_le_sum fun n hn => div_le_self (sq_nonneg _) (hb n hn)
  have hS : (S.card : ℝ) * V ≤ ∑ j ∈ S, ‖∑ n ∈ Icc 1 N, a n * z j n‖ := by
    simpa using Finset.sum_le_sum hvalue
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) hS 2).trans (hg.trans
    ((mul_le_mul_of_nonneg_left hmain (by
      exact Finset.sum_nonneg fun n hn => div_nonneg (sq_nonneg _) (hpos n hn).le)).trans
        (mul_le_mul_of_nonneg_right henergy (by positivity))))

#print axioms huxley_display25_901

/-- Huxley 1972 page 166, the short interval partition before display 2.9.
A uniform bound on each part controls the total count. -/
theorem huxley_interval_partition901 {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (a T δ B : ℝ) (hT : 0 ≤ T) (hδ : 0 < δ) (hB : 0 ≤ B)
    (ht : ∀ j ∈ S, a ≤ t j ∧ t j ≤ a + T)
    (hlocal : ∀ U : Finset ι, U ⊆ S →
      (∀ j ∈ U, ∀ k ∈ U, |t j - t k| ≤ δ) → (U.card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ (T / δ + 1) * B := by
  classical
  let ix (j : ι) := ⌊(t j - a) / δ⌋₊
  let L := ⌊T / δ⌋₊
  have hix (j : ι) (hj : j ∈ S) : ix j ∈ range (L + 1) := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (by
      apply div_le_div_of_nonneg_right _ hδ.le
      linarith [(ht j hj).2]))
  have hcard := card_eq_sum_card_fiberwise hix
  have hinterval (j : ι) (hj : j ∈ S) (k : ℕ) (hk : ix j = k) :
      (k : ℝ) * δ ≤ t j - a ∧ t j - a < (k + 1 : ℝ) * δ := by
    have hfloor := Nat.floor_le
      (div_nonneg (sub_nonneg.mpr (ht j hj).1) hδ.le)
    have hlt := Nat.lt_floor_add_one ((t j - a) / δ)
    change (ix j : ℝ) ≤ (t j - a) / δ at hfloor
    change (t j - a) / δ < (ix j : ℝ) + 1 at hlt
    rw [hk] at hfloor hlt
    exact ⟨(le_div_iff₀ hδ).1 hfloor, (div_lt_iff₀ hδ).1 hlt⟩
  have hfib (k : ℕ) : ((S.filter fun j => ix j = k).card : ℝ) ≤ B := by
    apply hlocal _ (filter_subset _ _)
    intro j hj i hi
    obtain ⟨hjS, hjk⟩ := mem_filter.mp hj
    obtain ⟨hiS, hik⟩ := mem_filter.mp hi
    obtain ⟨hjlo, hjhi⟩ := hinterval j hjS k hjk
    obtain ⟨hilo, hihi⟩ := hinterval i hiS k hik
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    (S.card : ℝ) = ∑ k ∈ range (L + 1), ((S.filter fun j => ix j = k).card : ℝ) := by
      exact_mod_cast hcard
    _ ≤ ∑ _k ∈ range (L + 1), B := sum_le_sum fun k _ => hfib k
    _ = ((L : ℝ) + 1) * B := by simp [nsmul_eq_mul]
    _ ≤ (T / δ + 1) * B := by
      have hfloor : (L : ℝ) ≤ T / δ := Nat.floor_le (div_nonneg hT hδ.le)
      exact mul_le_mul_of_nonneg_right (by linarith) hB

#print axioms huxley_interval_partition901

/-- Huxley 1972 page 166, display 2.9. Applying the Halasz row bound on short
intervals gives the stated dependence on the height range.
CONDITIONAL ON the large values row estimate of display 2.6. -/
theorem huxley_display29_of_rows901 {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (a T G N L V : ℝ) (hT : 0 ≤ T) (hG : 0 < G) (hN : 0 ≤ N) (hL : 0 < L)
    (hV : 0 < V) (ht : ∀ j ∈ S, a ≤ t j ∧ t j ≤ a + T)
    (hrow : ∀ D : ℝ, 0 < D → ∀ U : Finset ι, U ⊆ S →
      (∀ j ∈ U, ∀ k ∈ U, |t j - t k| ≤ D) →
      (U.card : ℝ) ^ 2 * V ^ 2 ≤
        G * (U.card : ℝ) * (N + (U.card : ℝ) * L * Real.sqrt D)) :
    (S.card : ℝ) ≤ 2 * G * N / V ^ 2 + 8 * G ^ 3 * N * T * L ^ 2 / V ^ 6 := by
  let d := V ^ 2 / (2 * G * L)
  let D := d ^ 2
  let B := 2 * G * N / V ^ 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hD : 0 < D := sq_pos_of_pos hd
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have habsorb : G * L * Real.sqrt D = V ^ 2 / 2 := by
    rw [show D = d ^ 2 from rfl, Real.sqrt_sq hd.le]
    dsimp [d]
    field_simp
  have hlocal (U : Finset ι) (hU : U ⊆ S)
      (hpair : ∀ j ∈ U, ∀ k ∈ U, |t j - t k| ≤ D) : (U.card : ℝ) ≤ B := by
    let R : ℝ := U.card
    by_cases hR : R = 0
    · change R ≤ B
      rwa [hR]
    have hRpos : 0 < R := lt_of_le_of_ne (by dsimp [R]; positivity) (fun h => hR h.symm)
    have hrow' := hrow D hD U hU hpair
    change R ^ 2 * V ^ 2 ≤ G * R * (N + R * L * Real.sqrt D) at hrow'
    have hcancel : R * V ^ 2 ≤ G * N + R * (G * L * Real.sqrt D) := by
      refine le_of_mul_le_mul_right ?_ hRpos
      nlinarith only [hrow']
    rw [habsorb] at hcancel
    change R ≤ 2 * G * N / V ^ 2
    apply (le_div_iff₀ (sq_pos_of_pos hV)).2
    linarith
  refine (huxley_interval_partition901 S t a T D B hT hD hB ht hlocal).trans_eq ?_
  dsimp [D, d, B]
  field_simp
  ring

#print axioms huxley_display29_of_rows901

end LeanLab.LPZ2007
