/-
Teräväinen, arXiv:1611.08585v2, Lemma 8.1 and Section 10.4 on page 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.TypeIKernel

open Finset
open LeanLab.PNTPort.LargeSieve (e)
open LeanLab.PNTPort.Vinogradov (G G_mono)

namespace LeanLab.Teravainen2016.P06

/-- The corrected Type I kernel bounds every prefix, including those shorter
than the largest progression step. -/
theorem typeI_prefix_le_kernel {A B : ℤ} (hAB : A ≤ B)
    (M D v X : ℕ) (hv : 0 < v) (hMD : M * D ≤ X)
    (hwidth : B - A ≤ (X : ℤ) * (v : ℤ))
    (a : ℕ → ℂ) (H : ℝ) (hH : 0 ≤ H)
    (ha : ∀ m ∈ Icc 1 M, ‖a m‖ ≤ H * (m.divisors.card : ℝ) ^ 3)
    (c : ℕ → ℤ) (hc : ∀ d ∈ Icc 1 D, IsCoprime (c d) ((d * v : ℕ) : ℤ)) (ξ : ℝ) :
    (∑ d ∈ Icc 1 D, ‖∑ m ∈ Icc 1 M, a m *
      ∑ n ∈ (Ioc (A / (m : ℤ)) (B / (m : ℤ))).filter (fun n =>
        (m : ℤ) * n ≡ c d [ZMOD ((d * v : ℕ) : ℤ)]),
        e ((((m : ℤ) * n : ℤ) : ℝ) * ξ)‖) ≤
      4 * H * ∑ j ∈ Icc 1 (M * D), (j.divisors.card : ℝ) ^ 5 * G (2 * (X : ℝ) / j) ((v : ℝ) * ξ * j) := by
  let L := A - (X : ℤ) * (v : ℤ)
  let S (L U : ℤ) (d : ℕ) := ∑ m ∈ Icc 1 M, a m *
    ∑ n ∈ (Ioc (L / (m : ℤ)) (U / (m : ℤ))).filter (fun n =>
      (m : ℤ) * n ≡ c d [ZMOD ((d * v : ℕ) : ℤ)]),
      e ((((m : ℤ) * n : ℤ) : ℝ) * ξ)
  let F (Y : ℝ) := ∑ j ∈ Icc 1 (M * D), (j.divisors.card : ℝ) ^ 5 * G (Y / j) ((v : ℝ) * ξ * j)
  have hLA : L ≤ A := sub_le_self _ (by positivity)
  have hvReal : (0 : ℝ) < v := by exact_mod_cast hv
  have hpadding (T : ℤ) (hAT : A ≤ T) (hTB : T ≤ B) :
      ∑ d ∈ Icc 1 D, ‖S L T d‖ ≤ 2 * H * F (2 * X) := by
    have hlenZ : ((M * D * v : ℕ) : ℤ) ≤ (X : ℤ) * (v : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right v hMD
    have hBox : ((M * D * v : ℕ) : ℤ) ≤ T - L := by
      push_cast at hlenZ ⊢
      dsimp [L]
      omega
    have hBound := typeI_weighted_progression_bound (hLA.trans hAT) 1 M D v hv hBox a H hH ha
      (fun _ d => c d) (fun _ _ d hd => hc d hd) ξ
    have hbase : ∑ d ∈ Icc 1 D, ‖S L T d‖ ≤ 2 * H * F (((T : ℝ) - L) / v) := by
      simpa only [S, F, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul, mul_one] using hBound
    refine hbase.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply Finset.sum_le_sum
    intro j _
    have hlen : (T : ℝ) - L ≤ 2 * (X : ℝ) * v := by
      have hTZ : T - L ≤ 2 * (X : ℤ) * (v : ℤ) := by
        dsimp [L]
        nlinarith only [hTB, hwidth]
      exact_mod_cast hTZ
    have hY : ((T : ℝ) - L) / v ≤ 2 * X := (div_le_iff₀ hvReal).mpr hlen
    exact mul_le_mul_of_nonneg_left
      (G_mono (div_le_div_of_nonneg_right hY (Nat.cast_nonneg j)) _) (by positivity)
  have hsplit (d : ℕ) : S A B d = S L B d - S L A d := by
    have hterm (m : ℕ) (hm : m ∈ Icc 1 M) :
        (∑ n ∈ (Ioc (L / (m : ℤ)) (A / (m : ℤ))).filter (fun n =>
          (m : ℤ) * n ≡ c d [ZMOD ((d * v : ℕ) : ℤ)]), e ((((m : ℤ) * n : ℤ) : ℝ) * ξ)) +
        (∑ n ∈ (Ioc (A / (m : ℤ)) (B / (m : ℤ))).filter (fun n =>
          (m : ℤ) * n ≡ c d [ZMOD ((d * v : ℕ) : ℤ)]), e ((((m : ℤ) * n : ℤ) : ℝ) * ξ)) =
        (∑ n ∈ (Ioc (L / (m : ℤ)) (B / (m : ℤ))).filter (fun n =>
          (m : ℤ) * n ≡ c d [ZMOD ((d * v : ℕ) : ℤ)]), e ((((m : ℤ) * n : ℤ) : ℝ) * ξ)) := by
      have hm0 : (0 : ℤ) < m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have h₁ := Int.ediv_le_ediv hm0 hLA
      have h₂ := Int.ediv_le_ediv hm0 hAB
      rw [← Finset.Ioc_union_Ioc_eq_Ioc h₁ h₂, Finset.filter_union,
        Finset.sum_union]
      exact (Finset.Ioc_disjoint_Ioc_of_le (show A / (m : ℤ) ≤ A / m from le_rfl)).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    refine eq_sub_of_add_eq ?_
    rw [add_comm]
    unfold S
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← mul_add, hterm m hm]
  change ∑ d ∈ Icc 1 D, ‖S A B d‖ ≤ 4 * H * F (2 * X)
  calc
    _ ≤ ∑ d ∈ Icc 1 D, (‖S L B d‖ + ‖S L A d‖) := by
      refine Finset.sum_le_sum fun d _ => ?_
      rw [hsplit d]
      exact norm_sub_le _ _
    _ = (∑ d ∈ Icc 1 D, ‖S L B d‖) + (∑ d ∈ Icc 1 D, ‖S L A d‖) := Finset.sum_add_distrib
    _ ≤ _ := by linarith only [hpadding B hAB le_rfl, hpadding A le_rfl hAB]

/-- The squared rational kernel estimate also holds uniformly for
short Type I prefixes. -/
theorem typeI_prefix_rational_sq_le {A B : ℤ} (hAB : A ≤ B)
    (M D v X : ℕ) (hv : 0 < v) (hMD : M * D ≤ X)
    (hwidth : B - A ≤ (X : ℤ) * (v : ℤ))
    (a : ℕ → ℂ) (H : ℝ) (hH : 0 ≤ H)
    (ha : ∀ m ∈ Icc 1 M, ‖a m‖ ≤ H * (m.divisors.card : ℝ) ^ 3)
    (c : ℕ → ℤ) (hc : ∀ d ∈ Icc 1 D, IsCoprime (c d) ((d * v : ℕ) : ℤ))
    {ξ : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hp : IsCoprime p (q : ℤ))
    (hξ : |(v : ℝ) * ξ - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    (∑ d ∈ Icc 1 D, ‖∑ m ∈ Icc 1 M, a m *
      ∑ n ∈ (Ioc (A / (m : ℤ)) (B / (m : ℤ))).filter (fun n =>
        (m : ℤ) * n ≡ c d [ZMOD ((d * v : ℕ) : ℤ)]),
        e ((((m : ℤ) * n : ℤ) : ℝ) * ξ)‖) ^ 2 ≤
      (4 * H) ^ 2 * (12 * (2 * (X : ℝ)) * (1 + Real.log (M * D : ℕ)) ^ ((2 : ℕ) ^ 10) *
        (2 * (X : ℝ) / q + (M * D : ℕ) + q) * (1 + Real.log q + Real.log (M * D : ℕ))) := by
  have h := typeI_prefix_le_kernel hAB M D v X hv hMD hwidth a H hH ha c hc ξ
  have hs := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) h 2
  rw [mul_pow] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (typeI_divisor_kernel_sq_bound (by positivity) hq hp hξ (M * D)) (sq_nonneg _))

/-- Turn the squared Type I kernel bound into any requested logarithmic
saving when the reduced denominator and product cutoff have the required margins. -/
theorem typeI_prefix_log_saving_le {A B : ℤ} (hAB : A ≤ B)
    (M D v X h S : ℕ) (hv : 0 < v) (hMD : M * D ≤ X)
    (hwidth : B - A ≤ (X : ℤ) * (v : ℤ)) (hX : 1 ≤ Real.log X)
    (a : ℕ → ℂ) (H : ℝ) (hH : 0 ≤ H) (hHlog : H ≤ Real.log X ^ h)
    (ha : ∀ m ∈ Icc 1 M, ‖a m‖ ≤ H * (m.divisors.card : ℝ) ^ 3)
    (c : ℕ → ℤ) (hc : ∀ d ∈ Icc 1 D, IsCoprime (c d) ((d * v : ℕ) : ℤ))
    {ξ : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hp : IsCoprime p (q : ℤ))
    (hξ : |(v : ℝ) * ξ - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hqlow : Real.log X ^ (2 * h + 1024 + 1 + 2 * S) ≤ (q : ℝ))
    (hqhigh : (q : ℝ) ≤ X / Real.log X ^ (2 * h + 1024 + 1 + 2 * S))
    (hMDlog : ((M * D : ℕ) : ℝ) ≤ X / Real.log X ^ (2 * h + 1024 + 1 + 2 * S)) :
    (∑ d ∈ Icc 1 D, ‖∑ m ∈ Icc 1 M, a m *
      ∑ n ∈ (Ioc (A / (m : ℤ)) (B / (m : ℤ))).filter (fun n =>
        (m : ℤ) * n ≡ c d [ZMOD ((d * v : ℕ) : ℤ)]),
        e ((((m : ℤ) * n : ℤ) : ℝ) * ξ)‖) ≤
      (2 : ℝ) ^ 520 * (X / Real.log X ^ S) := by
  let L := Real.log X
  let T := 2 * h + 1024 + 1 + 2 * S
  let U := M * D
  have hL : 0 < L := zero_lt_one.trans_le hX
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hUpper : (q : ℝ) ≤ X := hqhigh.trans (div_le_self (Nat.cast_nonneg _) (one_le_pow₀ hX))
  have hlogq : Real.log q ≤ L := Real.log_le_log hq0 hUpper
  have hlogU : Real.log U ≤ L := by
    rcases Nat.eq_zero_or_pos U with hzero | hpos
    · rw [hzero, Nat.cast_zero, Real.log_zero]
      exact hL.le
    · exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hMD)
  have hfactor : 2 * (X : ℝ) / q + U + q ≤ 4 * (X / L ^ T) := by
    have hh := div_le_div_of_nonneg_left (show 0 ≤ 2 * (X : ℝ) by positivity)
      (pow_pos hL T) hqlow
    have hh' : 2 * (X : ℝ) / q ≤ 2 * (X / L ^ T) := by simpa only [mul_div_assoc] using hh
    change (q : ℝ) ≤ X / L ^ T at hqhigh
    change (U : ℝ) ≤ X / L ^ T at hMDlog
    linarith only [hh', hqhigh, hMDlog]
  have hH₂ : (4 * H) ^ 2 ≤ 16 * L ^ (2 * h) := by
    calc
      _ ≤ (4 * L ^ h) ^ 2 := pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left hHlog (by norm_num)) 2
      _ = _ := by rw [mul_pow, ← pow_mul, mul_comm h 2]; norm_num
  have hs := typeI_prefix_rational_sq_le hAB M D v X hv hMD hwidth a H hH ha c hc hq hp hξ
  refine le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity) (hs.trans ?_)
  calc
    _ ≤ (16 * L ^ (2 * h)) * (12 * (2 * (X : ℝ)) * (2 * L) ^ ((2 : ℕ) ^ 10) *
        (4 * (X / L ^ T)) * (3 * L)) := by
      apply mul_le_mul hH₂ _ (by positivity) (by positivity)
      apply mul_le_mul _ (show 1 + Real.log q + Real.log U ≤ 3 * L by linarith only [hlogq, hlogU, hX])
        (by positivity) (by positivity)
      apply mul_le_mul _ hfactor (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith only [hlogU, hX]) _
    _ = (4608 * (2 : ℝ) ^ 1024) * (X / L ^ S) ^ 2 := by
      dsimp only [T]
      norm_num only [Nat.reducePow]
      rw [pow_add L (2 * h + 1024 + 1) (2 * S), pow_add L (2 * h + 1024) 1,
        pow_add L (2 * h) 1024, pow_one, pow_mul L 2 S, mul_pow (2 : ℝ) L]
      field_simp
      ring
    _ ≤ _ := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      calc
        (4608 : ℝ) * 2 ^ 1024 ≤ (2 : ℝ) ^ 16 * 2 ^ 1024 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := by rw [← pow_add, ← pow_mul]

end LeanLab.Teravainen2016.P06
