/-
Baker, Harman and Pintz 1997, page 43, display 5.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.LargeSieve.Multiplicative

namespace LeanLab.BHP1997
open Classical

/-- The nonprincipal character energy of a finite coefficient window is the
totient times the variance of its sums over the reduced residue classes.
This applies to the short multiplicative windows used to bound display 5.1 on page 43. -/
theorem lemma34_nonprincipal_residue_variance {q : ℕ} [NeZero q]
    (S : Finset ℕ) (a : ℕ → ℂ) :
    let mass (r : ZMod q) := ∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), a n
    let mean := (∑ r : ZMod q, (1 : DirichletCharacter ℂ q) r * mass r) / (q.totient : ℂ)
    (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
      ‖∑ n ∈ S, a n * χ (n : ZMod q)‖ ^ 2) =
      (q.totient : ℝ) * ∑ r : ZMod q, if IsUnit r then ‖mass r - mean‖ ^ 2 else 0 := by
  classical
  dsimp only
  let mass (r : ZMod q) := ∑ n ∈ S.filter (fun n : ℕ => (n : ZMod q) = r), a n
  let mean := (∑ r : ZMod q, (1 : DirichletCharacter ℂ q) r * mass r) / (q.totient : ℂ)
  let centered (r : ZMod q) := mass r - mean
  change _ = (q.totient : ℝ) * ∑ r : ZMod q, if IsUnit r then ‖centered r‖ ^ 2 else 0
  have hsum (χ : DirichletCharacter ℂ q) :
      (∑ n ∈ S, a n * χ (n : ZMod q)) = ∑ r : ZMod q, χ r * mass r := by
    rw [← Finset.sum_fiberwise S (fun n => (n : ZMod q)) (fun n => a n * χ (n : ZMod q))]
    apply Finset.sum_congr rfl
    intro r _
    dsimp [mass]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [(Finset.mem_filter.mp hn).2, mul_comm]
  have hcenter (χ : DirichletCharacter ℂ q) :
      (∑ r : ZMod q, χ r * centered r) =
        (∑ r : ZMod q, χ r * mass r) - (∑ r : ZMod q, χ r) * mean := by
    simp only [centered, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hprincipal : (∑ r : ZMod q, (1 : DirichletCharacter ℂ q) r * centered r) = 0 := by
    have hq : (q.totient : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
    have hone : (∑ r : ZMod q, (1 : DirichletCharacter ℂ q) r) = (q.totient : ℂ) := by
      simpa only [ZMod.card_units_eq_totient] using
        (MulChar.sum_one_eq_card_units (R := ZMod q) (R' := ℂ))
    rw [hcenter, hone]
    dsimp [mean]
    field_simp [hq]
    simp
  rw [← LeanLab.PNTPort.LargeSieve.sum_chars_normSq centered, Finset.filter_ne']
  calc
    _ = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          ‖∑ r : ZMod q, χ r * centered r‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro χ hχ
        rw [hcenter, MulChar.sum_eq_zero_of_ne_one (Finset.mem_erase.mp hχ).1,
          zero_mul, sub_zero, hsum]
    _ = _ := by
      have h := Finset.sum_erase_add (Finset.univ : Finset (DirichletCharacter ℂ q))
        (fun χ => ‖∑ r : ZMod q, χ r * centered r‖ ^ 2) (Finset.mem_univ 1)
      simpa only [hprincipal, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using h

end LeanLab.BHP1997
