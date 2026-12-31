/-
Teräväinen, arXiv:1611.08585v2, displays 10.1 and 10.12.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06SemilinearMinor
import LeanLab.Teravainen2016.Display71MinorArc

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace LeanLab.Teravainen2016.P06

/-- The exact shifted prime interval and the two residue conditions in display 10.1. -/
theorem semArcPrime_eq_affine_sum {K b X d : ℕ} (hK : 0 < K) (ξ : ℝ) :
    semArcPrime K b X (fun n => eC (ξ * n)) d =
      eC (-(ξ / (K : ℝ)) * b) *
      ∑ p ∈ (Ico (K * X + b) (K * (2 * X) + b)).filter
        (fun p => (p ≡ b [MOD K] ∧ p ≡ 1 [MOD d]) ∧ p.Prime),
        eC (ξ / (K : ℝ) * p) := by
  classical
  let f : ℕ ↪ ℕ := ⟨fun n => K * n + b, fun n m h =>
    Nat.eq_of_mul_eq_mul_left hK (Nat.add_right_cancel h)⟩
  have hf (n : ℕ) : f n = K * n + b := rfl
  have hdiv (p : ℕ) : ((d : ℤ) ∣ (p : ℤ) - 1) ↔ p ≡ 1 [MOD d] :=
    (Nat.modEq_iff_dvd (a := 1) (b := p) (n := d)).symm.trans Nat.ModEq.comm
  let S := (win X).filter (fun n => (f n).Prime ∧ f n ≡ 1 [MOD d])
  let T := (Ico (K * X + b) (K * (2 * X) + b)).filter
    (fun p => (p ≡ b [MOD K] ∧ p ≡ 1 [MOD d]) ∧ p.Prime)
  have hmap : S.map f = T := by
    ext p
    simp only [S, T, win, mem_map, mem_filter, mem_Ico]
    constructor
    · rintro ⟨n, ⟨⟨hnX, hnU⟩, hp, hnd⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, hnd⟩, hp⟩
      · rw [hf]
        exact Nat.add_le_add_right (Nat.mul_le_mul_left K hnX) b
      · rw [hf]
        exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hnU hK) b
      · simp [hf, Nat.ModEq]
    · rintro ⟨⟨hpL, hpU⟩, ⟨hpK, hpd⟩, hp⟩
      have hbp : b ≤ p := by omega
      have hsub : p - b ≡ 0 [MOD K] := by
        apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl b)
        simpa only [Nat.sub_add_cancel hbp, zero_add] using hpK
      obtain ⟨n, hn⟩ := Nat.modEq_zero_iff_dvd.mp hsub
      have hfp : f n = p := by rw [hf]; omega
      refine ⟨n, ⟨⟨?_, ?_⟩, hfp.symm ▸ hp, hfp.symm ▸ hpd⟩, hfp⟩
      · rw [← hfp, hf] at hpL
        exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hpL) hK
      · rw [← hfp, hf] at hpU
        exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right hpU)
  have hS : (win X).filter (fun n : ℕ =>
      ((K : ℤ) * (n : ℤ) + (b : ℤ)).toNat.Prime ∧
        (d : ℤ) ∣ (K : ℤ) * (n : ℤ) + (b : ℤ) - 1) = S := by
    simp only [S, hf, ← Nat.cast_mul, ← Nat.cast_add, Int.toNat_natCast, hdiv]
  unfold semArcPrime
  rw [hS]
  change _ = eC (-(ξ / (K : ℝ)) * b) * ∑ p ∈ T, eC (ξ / (K : ℝ) * p)
  rw [← hmap, sum_map, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [← efs_eC_add, hf]
  apply congrArg eC
  have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  push_cast
  field_simp
  ring

/-- A von Mangoldt prefix estimate in the two residue classes controls the semilinear prime term. -/
theorem semArcPrime_norm_le_of_prefix {K b X d : ℕ} (hK : 0 < K) (hL : 2 ≤ K * X + b)
    (ξ Δ : ℝ) :
    let L := K * X + b
    let U := K * (2 * X) + b
    let S := (Ico L U).filter (fun n => n ≡ b [MOD K] ∧ n ≡ 1 [MOD d])
    (∀ t : ℕ, L ≤ t → t ≤ U →
      ‖∑ n ∈ (Ico L t).filter (· ∈ S), (Λ n : ℂ) * eC (ξ / (K : ℝ) * n)‖ ≤ Δ) →
      ‖semArcPrime K b X (fun n => eC (ξ * n)) d‖ ≤
        (Δ + 2 * Real.sqrt U * Real.log U) / Real.log L := by
  classical
  intro L U S hprefix
  have hLU : L ≤ U := by
    dsimp only [L, U]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left K (by omega)) b
  have hS : (Ico L U).filter (fun n => n ∈ S ∧ n.Prime) =
      (Ico L U).filter (fun n => (n ≡ b [MOD K] ∧ n ≡ 1 [MOD d]) ∧ n.Prime) := by
    ext n
    simp only [S, mem_filter]
    tauto
  have hbound := norm_prime_sum_of_vonMangoldt_prefix hL hLU S
    (fun n => eC (ξ / (K : ℝ) * n)) (fun n _ => (eC_norm _).le) Δ hprefix
  rw [hS] at hbound
  rw [semArcPrime_eq_affine_sum hK, norm_mul, eC_norm, one_mul]
  exact hbound

end LeanLab.Teravainen2016.P06
