/-
Matomäki and Shao, arXiv:1512.03213v2, Lemma B.4, pages 37 to 38.
Teräväinen, arXiv:1611.08585v2, page 32, display 8.1.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorPairKernel
import LeanLab.Teravainen2016.P06MinorMikawa

open Finset LeanLab.PNTPort.Vinogradov
open LeanLab.PNTPort.LargeSieve (dist0_neg)

namespace LeanLab.Teravainen2016.P06

/-- For two fixed secondary moduli, group the compatible nonzero
differences by their positive quotient and use the inner second moment. -/
theorem typeII_fixed_pair_off_diagonal_le (S : Finset ℤ) (b : ℤ → ℂ)
    {D r s : ℕ} (hD : 0 < D) (hr : 0 < r) (hs : 0 < s)
    {M X : ℝ} (hM : (D : ℝ) * r * s ≤ M)
    (hspan : ∀ n₁ ∈ S, ∀ n₂ ∈ S, |(n₁ : ℝ) - n₂| * M ≤ X)
    (hX : 0 ≤ X) (J : ℕ) (hJ : X * r * s / ((D : ℝ) * M) < J + 1) (α : ℝ) :
    let L := (D : ℝ) * (r.lcm s : ℝ)
    let W (j : ℕ) := G (2 * X / ((D : ℝ) ^ 2 * j)) (((D : ℝ) ^ 2 * α) * j)
    (∑ n₁ ∈ S, ∑ n₂ ∈ S,
      if n₁ ≠ n₂ ∧ n₁ ≡ n₂ [ZMOD (D : ℤ) * (r.gcd s : ℤ)] then
        ‖b n₁‖ * ‖b n₂‖ * G (1 + M / L) (L * (((n₁ : ℝ) - n₂) * α))
      else 0) ≤
      (∑ n ∈ S, ‖b n‖ ^ 2) * (2 * ∑ k ∈ (Icc 1 J).filter (fun k => r * s * k ≤ J), W (r * s * k)) := by
  intro L W
  let E := (D : ℤ) * (r.gcd s : ℤ)
  let U := (Icc 1 J).filter (fun k : ℕ => r * s * k ≤ J)
  let f (k : ℕ) := E * (k : ℤ)
  let F := U.image f
  let B := U.image (fun k => -f k)
  let H := F ∪ B
  let K (h : ℤ) := W (r * s * (h / E).natAbs)
  have hE : 0 < E := mul_pos (by exact_mod_cast hD) (by exact_mod_cast Nat.gcd_pos_of_pos_left s hr)
  have hK (h : ℤ) : 0 ≤ K h := by dsimp [K, W]; exact G_nonneg (by positivity) _
  have hinj : Function.Injective f := by
    intro x y h
    have he : (x : ℤ) = y := mul_left_cancel₀ hE.ne' h
    exact_mod_cast he
  have hpos (k : ℕ) (hk : k ∈ U) : 0 < f k := by
    have hk₀ := (mem_Icc.mp (mem_filter.mp hk).1).1
    exact mul_pos hE (by exact_mod_cast hk₀)
  have hdisj : Disjoint F B := by
    rw [disjoint_left]
    intro h hf hb
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hf
    obtain ⟨l, hl, he⟩ := mem_image.mp hb
    have hfk := hpos k hk
    have hfl := hpos l hl
    omega
  have hright :
      (∑ h ∈ H, K h) = 2 * ∑ k ∈ U, W (r * s * k) := by
    have hke (k : ℤ) : K (E * k) = W (r * s * k.natAbs) := by
      dsimp [K]
      rw [Int.mul_ediv_cancel_left _ hE.ne']
    have hF : (∑ h ∈ F, K h) = ∑ k ∈ U, W (r * s * k) := by
      rw [sum_image (fun x _ y _ h => hinj h)]
      exact sum_congr rfl fun k _ => by simpa [f] using hke (k : ℤ)
    have hB : (∑ h ∈ B, K h) = ∑ k ∈ U, W (r * s * k) := by
      rw [sum_image (fun x _ y _ h => hinj (neg_inj.mp h))]
      refine sum_congr rfl fun k _ => ?_
      simpa only [f, mul_neg, Int.natAbs_neg, Int.natAbs_natCast] using hke (-(k : ℤ))
    rw [sum_union hdisj, hF, hB, two_mul]
  have hpoint (n₁ : ℤ) (hn₁ : n₁ ∈ S) (n₂ : ℤ) (hn₂ : n₂ ∈ S)
      (hne : n₁ ≠ n₂) (hc : n₁ ≡ n₂ [ZMOD E]) :
      n₁ - n₂ ∈ H ∧ G (1 + M / L) (L * (((n₁ : ℝ) - n₂) * α)) ≤ K (n₁ - n₂) := by
    obtain ⟨k, hk, hj, hcap, hkern⟩ := typeII_pair_kernel_to_quadratic hD hr hs hne hc hM (hspan _ hn₁ _ hn₂) α
    let j : ℤ := k * (r : ℤ) * s
    change j ≠ 0 at hj
    change |(j : ℝ)| ≤ X * r * s / ((D : ℝ) * M) at hcap
    change _ ≤ G (2 * X / ((D : ℝ) ^ 2 * |(j : ℝ)|)) (((D : ℝ) ^ 2 * α) * (j : ℝ)) at hkern
    have hjs : j.natAbs = r * s * k.natAbs := by
      simp only [j, Int.natAbs_mul, Int.natAbs_natCast]
      ring
    have hjJ : j.natAbs < J + 1 := by
      have he : (j.natAbs : ℝ) = |(j : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have ht := (he.le.trans hcap).trans_lt hJ
      exact_mod_cast ht
    have hkmem : k.natAbs ∈ U := by
      have h₀ : 0 < k.natAbs := by
        have hk₀ : k ≠ 0 := by intro h; simp [j, h] at hj
        exact Int.natAbs_pos.mpr hk₀
      have h₁ : r * s * k.natAbs ≤ J := by rw [← hjs]; omega
      have h₂ := (Nat.le_mul_of_pos_left k.natAbs (Nat.mul_pos hr hs)).trans h₁
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₀, h₂⟩, h₁⟩
    refine ⟨?_, ?_⟩
    · change n₁ - n₂ = E * k at hk
      by_cases hk₀ : 0 ≤ k
      · apply mem_union_left B
        refine mem_image.mpr ⟨k.natAbs, hkmem, ?_⟩
        dsimp [f]
        rw [Int.natAbs_of_nonneg hk₀, hk]
      · apply mem_union_right F
        refine mem_image.mpr ⟨k.natAbs, hkmem, ?_⟩
        have hk₀' : 0 ≤ -k := by omega
        simp only [← Int.natAbs_neg k, f, Int.natAbs_of_nonneg hk₀', mul_neg, neg_neg, hk]
    · refine hkern.trans_eq ?_
      have he : (j.natAbs : ℝ) = |(j : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      change n₁ - n₂ = E * k at hk
      rw [hk]
      change _ = W (r * s * ((E * k) / E).natAbs)
      rw [Int.mul_ediv_cancel_left _ hE.ne', ← hjs, ← he]
      dsimp [W]
      rw [he]
      rcases le_or_gt 0 (j : ℝ) with h | h
      · rw [abs_of_nonneg h]
      · simp only [abs_of_neg h, mul_neg, G, dist0_neg]
  refine (sum_le_sum fun n₁ hn₁ => sum_le_sum fun n₂ hn₂ => ?_).trans
    ((typeII_pair_difference_bound S H b K (fun h _ => hK h)).trans_eq (by rw [hright]))
  by_cases hn : n₁ ≠ n₂ ∧ n₁ ≡ n₂ [ZMOD E]
  · obtain ⟨hm, hk⟩ := hpoint n₁ hn₁ n₂ hn₂ hn.1 hn.2
    rw [ite_eq_left hn, ite_eq_left hm]
    exact mul_le_mul_of_nonneg_left hk (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  · rw [ite_eq_right hn]
    split_ifs
    · exact mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hK _)
    · exact le_rfl

/-- Sum over the two secondary moduli. The off-diagonal square reduces
to one quadratic kernel weighted by the divisor count squared. -/
theorem typeII_off_diagonal_regroup_le (S : Finset ℤ) (b : ℤ → ℂ)
    {D : ℕ} (hD : 0 < D) (R : ℕ)
    {M X : ℝ} (hM : 0 < M) (hMR : (D : ℝ) * R ^ 2 ≤ M)
    (hspan : ∀ n₁ ∈ S, ∀ n₂ ∈ S, |(n₁ : ℝ) - n₂| * M ≤ X)
    (hX : 0 ≤ X) (J : ℕ) (hJ : X * (R : ℝ) ^ 2 / ((D : ℝ) * M) < J + 1) (α : ℝ) :
    let W (j : ℕ) := G (2 * X / ((D : ℝ) ^ 2 * j)) (((D : ℝ) ^ 2 * α) * j)
    (∑ r ∈ Icc 1 R, ∑ s ∈ Icc 1 R, ∑ n₁ ∈ S, ∑ n₂ ∈ S,
      if n₁ ≠ n₂ ∧ n₁ ≡ n₂ [ZMOD (D : ℤ) * (r.gcd s : ℤ)] then
        let L := (D : ℝ) * (r.lcm s : ℝ)
        ‖b n₁‖ * ‖b n₂‖ * G (1 + M / L) (L * (((n₁ : ℝ) - n₂) * α))
      else 0) ≤
      (∑ n ∈ S, ‖b n‖ ^ 2) * (2 * ∑ j ∈ Icc 1 J, (j.divisors.card : ℝ) ^ 2 * W j) := by
  intro W
  let V := Icc 1 R
  let U := (V ×ˢ (V ×ˢ Icc 1 J)).filter fun p => p.1 * p.2.1 * p.2.2 ≤ J
  let C := ∑ n ∈ S, ‖b n‖ ^ 2
  have hC : 0 ≤ C := sum_nonneg fun _ _ => sq_nonneg _
  have hmaps (p : ℕ × ℕ × ℕ) (hp : p ∈ U) : 1 * p.1 * p.2.1 * p.2.2 ∈ Icc 1 J := by
    obtain ⟨hprod, hj⟩ := mem_filter.mp hp
    obtain ⟨hr, hql⟩ := mem_product.mp hprod
    obtain ⟨hs, hk⟩ := mem_product.mp hql
    have hr₀ := (mem_Icc.mp hr).1
    have hs₀ := (mem_Icc.mp hs).1
    have hk₀ := (mem_Icc.mp hk).1
    exact mem_Icc.mpr ⟨Nat.succ_le_of_lt (by positivity), by simpa only [one_mul] using hj⟩
  have hgroup := typeII_sum_triple_product_le U 1 J hmaps W (fun _ => by dsimp [W]; exact G_nonneg (by positivity) _)
  have hcollapse : (∑ r ∈ V, ∑ s ∈ V, ∑ k ∈ (Icc 1 J).filter (fun k => r * s * k ≤ J),
      W (r * s * k)) = ∑ p ∈ U, W (1 * p.1 * p.2.1 * p.2.2) := by
    simp only [U, sum_filter, sum_product, one_mul]
  have hroot (r : ℕ) (hr : r ∈ V) (s : ℕ) (hs : s ∈ V) :
      (D : ℝ) * r * s ≤ M ∧ X * (r : ℝ) * s / ((D : ℝ) * M) < (J : ℝ) + 1 := by
    have hrR : (r : ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hr).2
    have hsR : (s : ℝ) ≤ R := by exact_mod_cast (mem_Icc.mp hs).2
    rw [pow_two] at hMR hJ
    constructor
    · exact (mul_le_mul (mul_le_mul_of_nonneg_left hrR (Nat.cast_nonneg D)) hsR
        (Nat.cast_nonneg _) (by positivity)).trans (by simpa [mul_assoc] using hMR)
    · refine lt_of_le_of_lt ?_ hJ
      apply div_le_div_of_nonneg_right _ (by positivity)
      have he : X * (r : ℝ) * s ≤ X * ((R : ℝ) * R) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hrR hsR (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hX
      exact he
  calc
    _ ≤ ∑ r ∈ V, ∑ s ∈ V, C * (2 * ∑ k ∈ (Icc 1 J).filter (fun k => r * s * k ≤ J), W (r * s * k)) := by
      refine sum_le_sum fun r hr => sum_le_sum fun s hs => ?_
      obtain ⟨hm, hj⟩ := hroot r hr s hs
      exact typeII_fixed_pair_off_diagonal_le S b hD ((mem_Icc.mp hr).1) ((mem_Icc.mp hs).1) hm hspan hX J hj α
    _ = C * (2 * ∑ p ∈ U, W (1 * p.1 * p.2.1 * p.2.2)) := by
      rw [← hcollapse]
      simp only [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgroup (by norm_num)) hC

end LeanLab.Teravainen2016.P06
