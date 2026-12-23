/-
Teräväinen, Lemma 8.2, page 32, and Section 10.4, pages 41 to 43.
Matomäki and Shao, arXiv 1512.03213, Lemma 8.4 proof, page 37.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.TypeIIProgression

open Finset LeanLab.PNTPort.LargeSieve LeanLab.PNTPort.Vinogradov
open scoped Classical

namespace LeanLab.Teravainen2016

/-- Cauchy Schwarz in the outer variable leaves one complete phase sum
for each pair of inner indices. The two copies of the sieve conditions
remain inside that sum. -/
theorem typeII_cauchy_pair_bound {ι κ : Type*} (M : Finset ι) (N : Finset κ)
    (a : ι → ℂ) (b : κ → ℂ) (P : ι → κ → Prop) [∀ m, DecidablePred (P m)] (θ : ι → κ → ℝ) :
    ‖∑ m ∈ M, a m * ∑ n ∈ N.filter (P m), b n * e (θ m n)‖ ^ 2 ≤
      (∑ m ∈ M, ‖a m‖ ^ 2) *
        ∑ n₁ ∈ N, ∑ n₂ ∈ N, ‖b n₁‖ * ‖b n₂‖ *
          ‖∑ m ∈ M.filter (fun m => P m n₁ ∧ P m n₂), e (θ m n₁ - θ m n₂)‖ := by
  let f (m : ι) (n : κ) := if P m n then b n * e (θ m n) else 0
  let z (m : ι) := ∑ n ∈ N, f m n
  have hz (m : ι) : (∑ n ∈ N.filter (P m), b n * e (θ m n)) = z m :=
    Finset.sum_filter (P m) (fun n => b n * e (θ m n))
  simp only [hz]
  let S := ∑ m ∈ M, z m * (starRingEnd ℂ) (z m)
  have hnormS : ‖S‖ = ∑ m ∈ M, ‖z m‖ ^ 2 := by
    have heq : S = ((∑ m ∈ M, ‖z m‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      simp only [S, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact sum_nonneg (fun _ _ => sq_nonneg _)
  have hexpand : S = ∑ n₁ ∈ N, ∑ n₂ ∈ N,
      (b n₁ * (starRingEnd ℂ) (b n₂)) *
        ∑ m ∈ M.filter (fun m => P m n₁ ∧ P m n₂), e (θ m n₁ - θ m n₂) := by
    calc
      S = ∑ m ∈ M, ∑ n₁ ∈ N, ∑ n₂ ∈ N, f m n₁ * (starRingEnd ℂ) (f m n₂) := by
        simp only [S, z, map_sum, sum_mul_sum]
      _ = ∑ n₁ ∈ N, ∑ n₂ ∈ N, ∑ m ∈ M, f m n₁ * (starRingEnd ℂ) (f m n₂) := by
        rw [Finset.sum_comm]
        exact sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := by
        refine sum_congr rfl (fun n₁ _ => sum_congr rfl (fun n₂ _ => ?_))
        rw [mul_sum, Finset.sum_filter]
        refine sum_congr rfl (fun m _ => ?_)
        by_cases h₁ : P m n₁ <;> by_cases h₂ : P m n₂ <;> simp [f, h₁, h₂]
        rw [← e_neg, mul_mul_mul_comm, ← e_add, sub_eq_add_neg]
  have hpair : ‖S‖ ≤ ∑ n₁ ∈ N, ∑ n₂ ∈ N, ‖b n₁‖ * ‖b n₂‖ *
      ‖∑ m ∈ M.filter (fun m => P m n₁ ∧ P m n₂), e (θ m n₁ - θ m n₂)‖ := by
    rw [hexpand]
    refine (norm_sum_le _ _).trans (sum_le_sum (fun n₁ _ => ?_))
    refine (norm_sum_le _ _).trans (sum_le_sum (fun n₂ _ => ?_))
    rw [norm_mul, norm_mul, Complex.norm_conj]
  have htri : ‖∑ m ∈ M, a m * z m‖ ≤ ∑ m ∈ M, ‖a m‖ * ‖z m‖ := by
    simpa only [norm_mul] using norm_sum_le M (fun m => a m * z m)
  calc
    _ ≤ (∑ m ∈ M, ‖a m‖ * ‖z m‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    _ ≤ (∑ m ∈ M, ‖a m‖ ^ 2) * ∑ m ∈ M, ‖z m‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := by
      rw [← hnormS]
      exact mul_le_mul_of_nonneg_left hpair (sum_nonneg (fun _ _ => sq_nonneg _))


/-- Lemma 8.2. For two inner indices, intersect their individual product
ranges and combine their sieve congruences. Compatible pairs are bounded
by the corresponding geometric kernel. -/
theorem typeII_cauchy_geometric_box_bound {κ : Type*}
    {A B D c c' : ℤ} (hAB : A ≤ B) (hD : 0 < D) (hc : IsCoprime c D)
    (N : Finset κ) (l u n r : κ → ℤ)
    (hr : ∀ k ∈ N, 0 < r k) (hDr : ∀ k ∈ N, IsCoprime D (r k))
    (hcr : ∀ k ∈ N, IsCoprime c' (r k)) (a : ℤ → ℂ) (b : κ → ℂ) (ξ : ℝ) :
    let P (m : ℤ) (k : κ) := l k < m ∧ m ≤ u k ∧
      m * n k ≡ c [ZMOD D] ∧ m * n k ≡ c' [ZMOD r k]
    let θ (m : ℤ) (k : κ) := (m : ℝ) * ((n k : ℝ) * ξ)
    ‖∑ m ∈ Ioc A B, a m * ∑ k ∈ N.filter (P m), b k * e (θ m k)‖ ^ 2 ≤
      (∑ m ∈ Ioc A B, ‖a m‖ ^ 2) *
        ∑ k₁ ∈ N, ∑ k₂ ∈ N, ‖b k₁‖ * ‖b k₂‖ *
          let L := D * (Int.lcm (r k₁) (r k₂) : ℤ)
          if IsCoprime (n k₁) (D * r k₁) ∧ IsCoprime (n k₂) (D * r k₂) ∧
              n k₁ ≡ n k₂ [ZMOD D * (Int.gcd (r k₁) (r k₂) : ℤ)] then
            G (1 + ((B : ℝ) - A) / (L : ℝ)) ((L : ℝ) * (((n k₁ : ℝ) - n k₂) * ξ))
          else 0 := by
  intro P θ
  refine (typeII_cauchy_pair_bound (Ioc A B) N a b P θ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg (fun _ _ => sq_nonneg _))
  refine sum_le_sum (fun k₁ h₁ => sum_le_sum (fun k₂ h₂ => ?_))
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  let L := D * (Int.lcm (r k₁) (r k₂) : ℤ)
  let A' := max A (max (l k₁) (l k₂))
  let B' := min B (min (u k₁) (u k₂))
  let ψ := ((n k₁ : ℝ) - n k₂) * ξ
  have hL : 0 < L := mul_pos hD (by exact_mod_cast Int.lcm_pos (hr k₁ h₁).ne' (hr k₂ h₂).ne')
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hset : ((Ioc A B).filter (fun m => P m k₁ ∧ P m k₂)) =
      (Ioc A' B').filter (fun m =>
        m * n k₁ ≡ c [ZMOD D] ∧ m * n k₂ ≡ c [ZMOD D] ∧
        m * n k₁ ≡ c' [ZMOD r k₁] ∧ m * n k₂ ≡ c' [ZMOD r k₂]) := by
    ext m
    simp only [P, A', B', mem_filter, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  have hphase (m : ℤ) : θ m k₁ - θ m k₂ = (m : ℝ) * ψ := by dsimp [θ, ψ]; ring
  let compatible : Prop := IsCoprime (n k₁) (D * r k₁) ∧ IsCoprime (n k₂) (D * r k₂) ∧
    n k₁ ≡ n k₂ [ZMOD D * (Int.gcd (r k₁) (r k₂) : ℤ)]
  change _ ≤ if compatible then G (1 + ((B : ℝ) - A) / (L : ℝ)) ((L : ℝ) * ψ) else 0
  simp_rw [hset, hphase]
  by_cases hcompat : compatible
  · rw [ite_eq_left hcompat]
    by_cases hAB' : A' ≤ B'
    · refine (typeII_pair_inner_sum_le hAB' hL (hDr _ h₁) (hDr _ h₂) hc
        (hcr _ h₁) (hcr _ h₂) ψ).trans ?_
      apply G_mono
      have hA : A ≤ A' := le_max_left _ _
      have hB : B' ≤ B := min_le_left _ _
      have hlen : ((B' : ℝ) - A') ≤ (B : ℝ) - A := by
        exact sub_le_sub (by exact_mod_cast hB) (by exact_mod_cast hA)
      exact add_le_add_right (div_le_div_of_nonneg_right hlen hLr.le) 1
    · rw [Ioc_eq_empty_of_le (le_of_not_ge hAB'), filter_empty, sum_empty, norm_zero]
      exact G_nonneg (add_nonneg zero_le_one
        (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hAB)) hLr.le)) _
  · rw [ite_eq_right hcompat]
    have hempty : (Ioc A' B').filter (fun m =>
        m * n k₁ ≡ c [ZMOD D] ∧ m * n k₂ ≡ c [ZMOD D] ∧
        m * n k₁ ≡ c' [ZMOD r k₁] ∧ m * n k₂ ≡ c' [ZMOD r k₂]) = ∅ := by
      refine filter_eq_empty_iff.mpr (fun m _ hm => hcompat ?_)
      exact (typeII_pair_congruences (hDr _ h₁) (hDr _ h₂) hc (hcr _ h₁) (hcr _ h₂)).mp ⟨m, hm⟩
    rw [hempty, sum_empty, norm_zero]


/-- Display 8.4. Grouping compatible pairs by their
difference costs at most the squared norm of the inner coefficients
times the geometric kernel summed over the admissible differences. -/
theorem typeII_pair_difference_bound (N H : Finset ℤ) (b : ℤ → ℂ) (K : ℤ → ℝ)
    (hK : ∀ h ∈ H, 0 ≤ K h) :
    (∑ n₁ ∈ N, ∑ n₂ ∈ N,
      if n₁ - n₂ ∈ H then ‖b n₁‖ * ‖b n₂‖ * K (n₁ - n₂) else 0) ≤
      (∑ n ∈ N, ‖b n‖ ^ 2) * ∑ h ∈ H, K h := by
  let W (n₁ n₂ : ℤ) := if n₁ - n₂ ∈ H then K (n₁ - n₂) else 0
  have hW (n₁ n₂ : ℤ) : 0 ≤ W n₁ n₂ := by
    dsimp [W]
    split_ifs with h
    · exact hK _ h
    · exact le_rfl
  have hrow (f : ℤ → ℤ) (hf : Function.Injective f) :
      (∑ m ∈ N, if f m ∈ H then K (f m) else 0) ≤ ∑ h ∈ H, K h := by
    rw [← Finset.sum_filter, ← Finset.sum_image hf.injOn]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun h hh _ => hK h hh)
    intro h hh
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hh
    exact (mem_filter.mp hm).2
  have htwo (x y : ℝ) : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
  have hfirst : (∑ n₁ ∈ N, ‖b n₁‖ ^ 2 * ∑ n₂ ∈ N, W n₁ n₂) ≤
      (∑ n ∈ N, ‖b n‖ ^ 2) * ∑ h ∈ H, K h := by
    rw [sum_mul]
    exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
      (hrow (n - ·) (fun m m' hm => by
        change n - m = n - m' at hm
        omega)) (sq_nonneg _))
  have hsecond : (∑ n₂ ∈ N, ‖b n₂‖ ^ 2 * ∑ n₁ ∈ N, W n₁ n₂) ≤
      (∑ n ∈ N, ‖b n‖ ^ 2) * ∑ h ∈ H, K h := by
    rw [sum_mul]
    exact sum_le_sum (fun n _ => mul_le_mul_of_nonneg_left
      (hrow (· - n) (fun m m' hm => by
        change m - n = m' - n at hm
        omega)) (sq_nonneg _))
  calc
    _ = ∑ n₁ ∈ N, ∑ n₂ ∈ N, ‖b n₁‖ * ‖b n₂‖ * W n₁ n₂ := by
      refine sum_congr rfl (fun n₁ _ => sum_congr rfl (fun n₂ _ => ?_))
      by_cases h : n₁ - n₂ ∈ H <;> simp [W, h]
    _ ≤ ∑ n₁ ∈ N, ∑ n₂ ∈ N,
        (‖b n₁‖ ^ 2 * W n₁ n₂ + ‖b n₂‖ ^ 2 * W n₁ n₂) / 2 := by
      refine sum_le_sum (fun n₁ _ => sum_le_sum (fun n₂ _ => ?_))
      have h := mul_le_mul_of_nonneg_right (htwo ‖b n₁‖ ‖b n₂‖) (hW n₁ n₂)
      simpa only [add_mul, div_mul_eq_mul_div] using h
    _ = ((∑ n₁ ∈ N, ‖b n₁‖ ^ 2 * ∑ n₂ ∈ N, W n₁ n₂) +
        (∑ n₂ ∈ N, ‖b n₂‖ ^ 2 * ∑ n₁ ∈ N, W n₁ n₂)) / 2 := by
      simp only [div_eq_mul_inv, add_mul, sum_add_distrib, sum_mul, mul_sum]
      rw [Finset.sum_comm (s := N) (t := N)
        (f := fun n₁ n₂ => ‖b n₂‖ ^ 2 * W n₁ n₂ * (2 : ℝ)⁻¹)]
    _ ≤ _ := by linarith

/-- Display 8.4 with one progression modulus. The off-diagonal pairs
contribute only differences in the progression. The set H may include
zero to keep the diagonal in the same bound. -/
theorem typeII_single_modulus_difference_bound {A B D c : ℤ} (hAB : A ≤ B)
    (hD : 0 < D) (hc : IsCoprime c D) (N H : Finset ℤ) (l u : ℤ → ℤ)
    (hH : ∀ n₁ ∈ N, ∀ n₂ ∈ N, n₁ ≡ n₂ [ZMOD D] → n₁ - n₂ ∈ H)
    (a b : ℤ → ℂ) (ξ : ℝ) :
    ‖∑ m ∈ Ioc A B, a m *
      ∑ n ∈ N.filter (fun n => l n < m ∧ m ≤ u n ∧ m * n ≡ c [ZMOD D]),
        b n * e ((m : ℝ) * ((n : ℝ) * ξ))‖ ^ 2 ≤
      (∑ m ∈ Ioc A B, ‖a m‖ ^ 2) * ((∑ n ∈ N, ‖b n‖ ^ 2) *
        ∑ h ∈ H, G (1 + ((B : ℝ) - A) / D) ((D : ℝ) * ((h : ℝ) * ξ))) := by
  have hbox := typeII_cauchy_geometric_box_bound hAB hD hc N l u id
    (fun _ => 1) (fun _ _ => Int.one_pos) (fun _ _ => isCoprime_one_right)
    (c' := 0) (fun _ _ => isCoprime_one_right) a b ξ
  simp only [id_eq, Int.modEq_one, and_true, show Int.gcd 1 1 = 1 by decide,
    show Int.lcm 1 1 = 1 by decide, Nat.cast_one, mul_one] at hbox
  refine hbox.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  let K (h : ℤ) := G (1 + ((B : ℝ) - A) / D) ((D : ℝ) * ((h : ℝ) * ξ))
  have hK (h : ℤ) : 0 ≤ K h := by
    have hlen : 0 ≤ (B : ℝ) - A := sub_nonneg.mpr (by exact_mod_cast hAB)
    have hDr : (0 : ℝ) ≤ D := by exact_mod_cast hD.le
    exact G_nonneg (add_nonneg zero_le_one (div_nonneg hlen hDr)) _
  refine (sum_le_sum (fun n₁ h₁ => sum_le_sum (fun n₂ h₂ => ?_))).trans
    (typeII_pair_difference_bound N H b K (fun h _ => hK h))
  by_cases h : IsCoprime n₁ D ∧ IsCoprime n₂ D ∧ n₁ ≡ n₂ [ZMOD D]
  · have hh := hH n₁ h₁ n₂ h₂ h.2.2
    simp only [ite_eq_left h, ite_eq_left hh, K, Int.cast_sub]
    exact le_rfl
  · rw [ite_eq_right h, mul_zero]
    split_ifs
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hK _)
    · exact le_rfl


#print axioms typeII_single_modulus_difference_bound
#print axioms typeII_pair_difference_bound
#print axioms typeII_cauchy_geometric_box_bound
#print axioms typeII_cauchy_pair_bound

end LeanLab.Teravainen2016
