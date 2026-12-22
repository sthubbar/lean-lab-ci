import LeanLab.BHP1997.S208BlockPointwise
import LeanLab.BHP1997.S208RootLogHeight
import LeanLab.BHP1997.S208UpD52BlockSplit

namespace LeanLab.BHP1997.DecompC165d

open Complex DecompC165b

/-- P0069 page 20, Lemma 5. The known lower height estimate leaves only
the upper subrange of the exact prime block bound. -/
theorem s208_leaf_prime_block_32_of_high_band {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ b : ℝ, 0 < b ∧ ((∀ A : ℝ, 0 < A → ∃ K C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ ε / 2 ≤ P → P ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (b * Real.sqrt (Real.log x)) < |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) /
              (p : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A)) →
      type_of% (s208_leaf_prime_block_32 hε hε8)) := by
  obtain ⟨b, hb, hlow⟩ := s208_prime_block_32_root_log_height hε hε8
  refine ⟨b, hb, ?_⟩
  intro hHigh A hA
  obtain ⟨K₁, X₁, h₁⟩ := hlow A hA
  obtain ⟨K₂, X₂, h₂⟩ := hHigh A hA
  refine ⟨max K₁ K₂, max 1 (max X₁ X₂), ?_⟩
  intro x hx q hq hqQ P u v hPlo hPhi hPu huv hvP t htlo hthi
  have hx₁ := (le_max_left _ _).trans hx
  have hxX := (le_max_right _ _).trans hx
  have hx₀ : 0 ≤ x := zero_le_one.trans hx₁
  have hP₀ : 0 ≤ P := (div_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hx₀ _) _) (by norm_num)).trans hPlo
  have hnonneg : 0 ≤ P ^ (1 / 2 : ℝ) := Real.rpow_nonneg hP₀ _
  have hlog : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg (Real.log_nonneg hx₁) _
  by_cases ht : |t| ≤ Real.exp (b * Real.sqrt (Real.log x))
  · exact (h₁ x ((le_max_left _ _).trans hxX) q hq hqQ P u v hPlo hPhi hPu huv hvP t htlo ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg) hlog)
  · exact (h₂ x ((le_max_right _ _).trans hxX) q hq hqQ P u v hPlo hPhi hPu huv hvP t
      (lt_of_not_ge ht) hthi).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hnonneg) hlog)

/-- P0069 pages 46 and 49. The one-spaced mean square already holds in the
lower band. A bound for samples above that band gives the full exact result. -/
theorem s208_leaf_block_lemma32_of_high_band (h4 : Thm4.Theorem4Paper)
    (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (c : ℝ → ℕ → ℕ → ℝ)
    (hc : ∀ x P k, c x P k = ∑ n ∈ k.divisors.filter (fun n : ℕ =>
          (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
        a x n * ∑ p ∈ (k / n).primeFactors.filter (fun p : ℕ =>
            ((Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧
              (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε) ∧
            (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ)) ∧ (P ≤ p ∧ p < 2 * P)),
          upperRough (k / n / p) (p : ℝ))
    (H5 : type_of% (s208_leaf_prime_block_32 hε hε8)) :
    ∃ b : ℝ, 0 < b ∧ ((∀ A : ℝ, 0 < A → ∃ K X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ P : ℕ, (x ^ (11 / 20 + ε)) ^ ε < 2 * (P : ℝ) →
        (P : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε →
      ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ u v : ℝ, u ≤ v → v - u ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
        ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ u ∧ v ≤ x ^ (11 / 20 + ε)) ∨
          (-x ^ (11 / 20 + ε) ≤ u ∧ v ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, u ≤ t ∧ t ≤ v) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
        (∀ t ∈ S, Real.exp (b * Real.log x ^ (9 / 20 : ℝ)) < |t|) →
        ∑ t ∈ S, ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
          K * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) →
      type_of% (s208_leaf_block_lemma32 h4 h9 hε hε8 a ha c hc H5)) := by
  classical
  obtain ⟨b, hb, hlow⟩ := s208_block_well_spaced_low_height hε hε8 a ha c hc
  refine ⟨b, hb, ?_⟩
  intro hHigh A hA
  obtain ⟨K₁, X₁, h₁⟩ := hlow A hA
  obtain ⟨K₂, X₂, h₂⟩ := hHigh A hA
  let K := K₁ + K₂
  refine ⟨max K (max 1 (max X₁ X₂)), ?_⟩
  intro x hx P hPlo hPhi q hq hqQ u v huv huvlen hsign S hS hsp
  have hxX := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hx₁ := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx₀ : 0 ≤ x := zero_le_one.trans hx₁
  let Y := x ^ (11 / 20 + ε)
  let L := Real.log x
  let T := Real.exp (b * L ^ (9 / 20 : ℝ))
  let low := S.filter (fun t => |t| ≤ T)
  let high := S.filter (fun t => ¬ |t| ≤ T)
  let f (t : ℝ) := ‖∑ m ∈ rightInterval ε x, (c x P m : ℂ) *
          (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hlow_bound : (∑ t ∈ low, f t) ≤ K₁ * Y * L ^ (-A) := by
    apply h₁ x ((le_max_left _ _).trans hxX) P q hq hqQ low
    · exact fun t ht t' ht' hn => hsp t (Finset.mem_of_mem_filter t ht)
        t' (Finset.mem_of_mem_filter t' ht') hn
    · intro t ht
      have htS := (Finset.mem_filter.mp ht).1
      refine ⟨?_, (Finset.mem_filter.mp ht).2⟩
      rcases hsign with h | h
      · exact h.1.trans ((hS t htS).1.trans (le_abs_self _))
      · have hneg := (hS t htS).2.trans h.2
        exact (by linarith : Real.exp (L ^ (1 / 3 : ℝ)) ≤ -t).trans (neg_le_abs t)
  have hhigh_bound : (∑ t ∈ high, f t) ≤ K₂ * Y * L ^ (-A) := by
    apply h₂ x ((le_max_right _ _).trans hxX) P hPlo hPhi q hq hqQ u v huv huvlen hsign high
    · exact fun t ht => hS t (Finset.mem_of_mem_filter t ht)
    · exact fun t ht t' ht' hn => hsp t (Finset.mem_of_mem_filter t ht)
        t' (Finset.mem_of_mem_filter t' ht') hn
    · exact fun t ht => lt_of_not_ge (Finset.mem_filter.mp ht).2
  change (∑ t ∈ S, f t) ≤ max K (max 1 (max X₁ X₂)) * Y * L ^ (-A)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun t => |t| ≤ T) f]
  calc
    _ ≤ K₁ * Y * L ^ (-A) + K₂ * Y * L ^ (-A) := add_le_add hlow_bound hhigh_bound
    _ = K * Y * L ^ (-A) := by dsimp [K]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx₀ _))
      (Real.rpow_nonneg (Real.log_nonneg hx₁) _)

end LeanLab.BHP1997.DecompC165d
