/-
Teräväinen, Lemma 8.2, page 32, and the Matomäki and Shao square expansion on page 37.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.Display71MinorArc
import LeanLab.PNTPort.Vinogradov.Basic

open Finset LeanLab.PNTPort.Vinogradov
open LeanLab.PNTPort.LargeSieve (e e_add norm_e)

namespace LeanLab.Teravainen2016

/-- A sum on a positive-step residue class reindexes by the two
quotients of the interval endpoints after subtracting the residue. -/
theorem sum_affine_residue_reindex {V : Type*} [AddCommMonoid V]
    {A B L m₀ : ℤ} (hL : 0 < L) (w : ℤ → V) :
    ∑ m ∈ (Ioc A B).filter (fun m => m ≡ m₀ [ZMOD L]), w m =
      ∑ j ∈ Ioc ((A - m₀) / L) ((B - m₀) / L), w (m₀ + j * L) := by
  let f : ℤ ↪ ℤ := ⟨fun j => m₀ + j * L, by
    intro x y h
    exact mul_right_cancel₀ hL.ne' (add_left_cancel h)⟩
  have hf (j : ℤ) : f j = m₀ + j * L := rfl
  have hmap :
      (Ioc A B).filter (fun m => m ≡ m₀ [ZMOD L]) = (Ioc ((A - m₀) / L) ((B - m₀) / L)).map f := by
    ext m
    simp only [mem_filter, mem_map, mem_Ioc]
    constructor
    · rintro ⟨⟨hmA, hmB⟩, hmod⟩
      obtain ⟨j, hj⟩ := hmod.symm.dvd
      rw [mul_comm L] at hj
      refine ⟨j, ⟨(Int.ediv_lt_iff_lt_mul hL).mpr (by omega),
        (Int.le_ediv_iff_mul_le hL).mpr (by omega)⟩, ?_⟩
      rw [hf]
      omega
    · rintro ⟨j, ⟨hjA, hjB⟩, rfl⟩
      have hA := (Int.ediv_lt_iff_lt_mul hL).mp hjA
      have hB := (Int.le_ediv_iff_mul_le hL).mp hjB
      simp only [hf]
      refine ⟨⟨by omega, by omega⟩, Int.modEq_of_dvd ⟨-j, ?_⟩⟩
      ring
  rw [hmap, sum_map]
  simp only [hf]

/-- A Type II residue class cut by the product interval gives one
geometric kernel at the phase multiplied by the progression step. -/
theorem typeII_residue_geometric_bound {A B L m₀ : ℤ} (hL : 0 < L) (θ : ℝ) :
    let k := ((B - m₀) / L - (A - m₀) / L).toNat
    ‖∑ m ∈ (Ioc A B).filter (fun m => m ≡ m₀ [ZMOD L]), e ((m : ℝ) * θ)‖ ≤
      G k ((L : ℝ) * θ) := by
  let l := (A - m₀) / L
  let u := (B - m₀) / L
  let k := (u - l).toNat
  change _ ≤ G k ((L : ℝ) * θ)
  rw [sum_affine_residue_reindex hL, Int.Ioc_eq_finset_map, sum_map]

  let φ := (L : ℝ) * θ
  let ψ := ((m₀ : ℝ) + ((l : ℝ) + 1) * L) * θ
  have hsum :
      (∑ j ∈ range k, e (((m₀ + ((Nat.castEmbedding.trans (addLeftEmbedding (l + 1))) j) * L : ℤ) : ℝ) * θ)) =
        e ψ * ∑ j ∈ range k, e ((j : ℝ) * φ) := by
    rw [mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    rw [← e_add]
    congr 1
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply,
      addLeftEmbedding_apply, ψ, φ, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_natCast]
    ring
  rw [hsum, norm_mul, norm_e, one_mul]
  have h := norm_sum_Ioc_e_le 0 k φ
  rw [sum_Ioc_e_eq] at h
  simpa only [zero_add, norm_mul, norm_e, one_mul] using h



/-- A residue-filtered interval has geometric length at most its
length divided by the positive step plus one. -/
theorem norm_additive_residue_le {A B L m₀ : ℤ} (hAB : A ≤ B) (hL : 0 < L) (θ : ℝ) :
    ‖∑ m ∈ (Ioc A B).filter (fun m => m ≡ m₀ [ZMOD L]), e ((m : ℝ) * θ)‖ ≤
      G (1 + ((B : ℝ) - A) / (L : ℝ)) ((L : ℝ) * θ) := by
  have hLreal : (0 : ℝ) < L := by exact_mod_cast hL
  refine (typeII_residue_geometric_bound (m₀ := m₀) hL θ).trans (G_mono ?_ _)
  let l := (A - m₀) / L
  let u := (B - m₀) / L
  let k := (u - l).toNat
  change (k : ℝ) ≤ 1 + ((B : ℝ) - A) / (L : ℝ)
  have hk : (k : ℤ) = u - l :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (Int.ediv_le_ediv hL (sub_le_sub_right hAB _)))
  have hl : l * L + (A - m₀) % L = A - m₀ := Int.ediv_mul_add_emod _ _
  have hu : u * L + (B - m₀) % L = B - m₀ := Int.ediv_mul_add_emod _ _
  have hrA := Int.emod_lt_of_pos (A - m₀) hL
  have hrB := Int.emod_nonneg (B - m₀) hL.ne'
  have hInt : (k : ℤ) * L ≤ L + B - A := by
    rw [hk, sub_mul]
    omega
  have hReal : (k : ℝ) * L ≤ (L : ℝ) + B - A := by exact_mod_cast hInt
  calc
    (k : ℝ) ≤ ((L : ℝ) + B - A) / L := (le_div_iff₀ hLreal).mpr hReal
    _ = _ := by rw [add_sub_assoc, add_div, div_self hLreal.ne']

/-- The inner sum after the Type II square expansion has geometric
length at most one plus the interval length divided by the step. -/
theorem typeII_pair_inner_sum_le {A B D r s c c' n₁ n₂ : ℤ} (hAB : A ≤ B)
    (hStep : 0 < D * (Int.lcm r s : ℤ)) (hDr : IsCoprime D r) (hDs : IsCoprime D s)
    (hc : IsCoprime c D) (hcr : IsCoprime c' r) (hcs : IsCoprime c' s) (θ : ℝ) :
    let L := D * (Int.lcm r s : ℤ)
    ‖∑ m ∈ (Ioc A B).filter (fun m =>
      m * n₁ ≡ c [ZMOD D] ∧ m * n₂ ≡ c [ZMOD D] ∧
      m * n₁ ≡ c' [ZMOD r] ∧ m * n₂ ≡ c' [ZMOD s]), e ((m : ℝ) * θ)‖ ≤
      G (1 + ((B : ℝ) - A) / (L : ℝ)) ((L : ℝ) * θ) := by
  let L := D * (Int.lcm r s : ℤ)
  change _ ≤ G (1 + ((B : ℝ) - A) / (L : ℝ)) ((L : ℝ) * θ)
  have hL : 0 < L := hStep
  have hLreal : 0 < (L : ℝ) := by exact_mod_cast hL
  let P (m : ℤ) := m * n₁ ≡ c [ZMOD D] ∧ m * n₂ ≡ c [ZMOD D] ∧
    m * n₁ ≡ c' [ZMOD r] ∧ m * n₂ ≡ c' [ZMOD s]
  change ‖∑ m ∈ (Ioc A B).filter P, e ((m : ℝ) * θ)‖ ≤ _
  by_cases hex : ∃ m, P m
  · obtain ⟨m₀, hm₀⟩ := hex
    have hclass : (Ioc A B).filter P = (Ioc A B).filter (fun m => m ≡ m₀ [ZMOD L]) := by
      ext m
      simp only [mem_filter]
      exact and_congr_right (fun _ => typeII_pair_solution_class hDr hDs hc hcr hcs hm₀)
    rw [hclass]
    exact norm_additive_residue_le hAB hL θ
  · have hempty : (Ioc A B).filter P = ∅ := filter_eq_empty_iff.mpr (fun m _ hm => hex ⟨m, hm⟩)
    rw [hempty, sum_empty, norm_zero]
    exact G_nonneg (add_nonneg zero_le_one
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hAB)) hLreal.le)) _

#print axioms sum_affine_residue_reindex
#print axioms typeII_residue_geometric_bound
#print axioms norm_additive_residue_le
#print axioms typeII_pair_inner_sum_le

end LeanLab.Teravainen2016
