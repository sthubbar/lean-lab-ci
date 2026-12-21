/-
Teräväinen, Lemma 8.1, page 31, and its application on page 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.PNTPort.Vinogradov.Count
import LeanLab.Akeno2026.DecompJ267
import LeanLab.Teravainen2016.TypeIIProgression

open Finset
open LeanLab.PNTPort.Vinogradov
open LeanLab.Akeno2026.DecompJ267
open LeanLab.PNTPort.LargeSieve (dist0 dist0_nonneg e)

namespace LeanLab.Teravainen2016

/-- Grouping the three outer Type I factors makes at most the
square of the divisor count copies of each product. -/
theorem typeI_group_product (R M D : ℕ) (f : ℕ → ℝ)
    (hf : ∀ j ∈ Icc 1 (R * M * D), 0 ≤ f j) :
    (∑ r ∈ Icc 1 R, ∑ m ∈ Icc 1 M, ∑ d ∈ Icc 1 D,
      (m.divisors.card : ℝ) ^ 3 * f (r * m * d)) ≤
    ∑ j ∈ Icc 1 (R * M * D), (j.divisors.card : ℝ) ^ 5 * f j := by
  let S := Icc 1 R ×ˢ (Icc 1 M ×ˢ Icc 1 D)
  let T := Icc 1 (R * M * D)
  let idx (z : ℕ × ℕ × ℕ) := z.1 * z.2.1 * z.2.2
  let w (z : ℕ × ℕ × ℕ) := (z.2.1.divisors.card : ℝ) ^ 3 * f (idx z)
  have hbox : (∑ r ∈ Icc 1 R, ∑ m ∈ Icc 1 M, ∑ d ∈ Icc 1 D,
      (m.divisors.card : ℝ) ^ 3 * f (r * m * d)) = ∑ z ∈ S, w z := by
    simp only [S, sum_product, w, idx]
  have hmaps : ∀ z ∈ S, idx z ∈ T := by
    intro z hz
    simp only [S, mem_product, mem_Icc] at hz
    exact mem_Icc.mpr ⟨Nat.mul_le_mul (Nat.mul_le_mul hz.1.1 hz.2.1.1) hz.2.2.1,
      Nat.mul_le_mul (Nat.mul_le_mul hz.1.2 hz.2.1.2) hz.2.2.2⟩
  rw [hbox, ← sum_fiberwise_of_maps_to hmaps w]
  apply sum_le_sum
  intro j hj
  let s := S.filter (fun z => idx z = j)
  change (∑ z ∈ s, w z) ≤ _
  have hjpos : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
  have hdiv (z : ℕ × ℕ × ℕ) (hz : z ∈ s) : z.1 ∣ j ∧ z.2.1 ∣ j := by
    rw [← (mem_filter.mp hz).2]
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
  have hCard : s.card ≤ j.divisors.card * j.divisors.card := by
    rw [← card_product]
    refine card_le_card_of_injOn (fun z => (z.1, z.2.1)) ?_ ?_
    · intro z hz
      obtain ⟨hr, hm⟩ := hdiv z (mem_coe.mp hz)
      exact mem_coe.mpr (mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hr, hjpos⟩,
        Nat.mem_divisors.mpr ⟨hm, hjpos⟩⟩)
    · rintro ⟨r, m, d⟩ hz ⟨r', m', d'⟩ hz' h
      change (r, m) = (r', m') at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      have hzS := (mem_filter.mp (mem_coe.mp hz)).1
      simp only [S, mem_product, mem_Icc] at hzS
      have hEq : r * m * d = r * m * d' :=
        ((mem_filter.mp (mem_coe.mp hz)).2.trans (mem_filter.mp (mem_coe.mp hz')).2.symm)
      have : d = d' := Nat.mul_left_cancel (Nat.mul_pos (by omega) (by omega)) hEq
      subst d'
      rfl
  have hCardR : (s.card : ℝ) ≤ (j.divisors.card : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast hCard
  calc
    _ ≤ ∑ _ ∈ s, (j.divisors.card : ℝ) ^ 3 * f j := by
      apply sum_le_sum
      intro z hz
      have hZ : z.2.1.divisors.card ≤ j.divisors.card :=
        card_le_card (Nat.divisors_subset_of_dvd hjpos (hdiv z hz).2)
      dsimp [w]
      rw [(mem_filter.mp hz).2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast hZ) _) (hf j hj)
    _ = (s.card : ℝ) * ((j.divisors.card : ℝ) ^ 3 * f j) := by
      simp [nsmul_eq_mul]
    _ ≤ (j.divisors.card : ℝ) ^ 2 * ((j.divisors.card : ℝ) ^ 3 * f j) :=
      mul_le_mul_of_nonneg_right hCardR (mul_nonneg (by positivity) (hf j hj))
    _ = _ := by ring

#print axioms typeI_group_product

/-- The divisor-weighted geometric kernel in the Type I argument, after
combining the outer factors and reducing the rational approximation to
the frequency of the geometric kernel. -/
theorem typeI_divisor_kernel_sq_bound {X ξ : ℝ} (hX : 0 ≤ X) {a : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hξ : |ξ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (M : ℕ) :
    (∑ j ∈ Icc 1 M, (j.divisors.card : ℝ) ^ 5 * G (X / j) (ξ * j)) ^ 2 ≤
      12 * X * (1 + Real.log M) ^ ((2 : ℕ) ^ 10) *
        (X / q + M + q) * (1 + Real.log q + Real.log M) := by
  let w (j : ℕ) := (j.divisors.card : ℝ)
  let g (j : ℕ) := G (X / j) (ξ * j)
  have hg (j : ℕ) : 0 ≤ g j := G_nonneg (div_nonneg hX (Nat.cast_nonneg j)) _
  have hProduct (j : ℕ) : (w j ^ 5 * g j) ^ 2 ≤ (w j ^ 10 / j) * (X * g j) := by
    calc
      _ = w j ^ 10 * g j ^ 2 := by ring
      _ ≤ w j ^ 10 * (X / j * g j) := by
        rw [pow_two (g j)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (G_le _ _) (hg j))
          (by positivity)
      _ = _ := by ring
  have hCauchy := sum_sq_le_sum_mul_sum_of_sq_le_mul (Icc 1 M)
    (f := fun j => w j ^ 10 / j) (g := fun j => X * g j)
    (fun _ _ => by dsimp [w]; positivity) (fun j _ => mul_nonneg hX (hg j))
    (fun j _ => hProduct j)
  rw [← mul_sum] at hCauchy
  have hMoment := divisorHarmonic_log_bound221 10 M
  change (∑ j ∈ Icc 1 M, w j ^ 10 / j) ≤ _ at hMoment
  have hKernel := sum_G_div_le hq hcop hξ M hX
  change (∑ j ∈ Icc 1 M, g j) ≤ _ at hKernel
  have hLog := Real.log_natCast_nonneg M
  calc
    _ ≤ (∑ j ∈ Icc 1 M, w j ^ 10 / j) * (X * ∑ j ∈ Icc 1 M, g j) := hCauchy
    _ ≤ (1 + Real.log M) ^ ((2 : ℕ) ^ 10) *
        (X * (12 * (X / q + M + q) * (1 + Real.log q + Real.log M))) :=
      mul_le_mul hMoment (mul_le_mul_of_nonneg_left hKernel hX)
        (mul_nonneg hX (sum_nonneg (fun j _ => hg j))) (by positivity)
    _ = _ := by ac_rfl

#print axioms typeI_divisor_kernel_sq_bound

/-- The product variable in the Type I progression sum reindexes the
inner factor bijectively. -/
theorem typeI_progression_product_reindex {A B m K c : ℤ} (hm : 0 < m) (θ : ℝ) :
    (∑ n ∈ (Ioc (A / m) (B / m)).filter (fun n => m * n ≡ c [ZMOD K]),
      e (((m * n : ℤ) : ℝ) * θ)) =
    ∑ t ∈ (Ioc A B).filter (fun t => t ≡ 0 [ZMOD m] ∧ t ≡ c [ZMOD K]),
      e ((t : ℝ) * θ) := by
  have hFilter : (Ioc A B).filter (fun t => t ≡ 0 [ZMOD m] ∧ t ≡ c [ZMOD K]) =
      ((Ioc A B).filter (fun t => t ≡ 0 [ZMOD m])).filter (fun t => t ≡ c [ZMOD K]) := by
    ext t
    simp only [mem_filter]
    tauto
  rw [hFilter, sum_filter (s := (Ioc A B).filter (fun t => t ≡ 0 [ZMOD m])),
    sum_affine_residue_reindex hm, sum_filter]
  simp only [sub_zero, zero_add, mul_comm m]

#print axioms typeI_progression_product_reindex

/-- The Type I exponential sum reduces to the grouped geometric
kernel uniformly in the reduced progression residue for each pair. -/
theorem typeI_weighted_progression_bound {A B : ℤ} (hAB : A ≤ B)
    (R M D v : ℕ) (hv : 0 < v) (hBox : ((M * D * v : ℕ) : ℤ) ≤ B - A)
    (a : ℕ → ℂ) (H : ℝ) (hH : 0 ≤ H)
    (ha : ∀ m ∈ Icc 1 M, ‖a m‖ ≤ H * (m.divisors.card : ℝ) ^ 3)
    (c : ℕ → ℕ → ℤ) (hc : ∀ r ∈ Icc 1 R, ∀ d ∈ Icc 1 D,
      IsCoprime (c r d) ((d * v : ℕ) : ℤ)) (ξ : ℝ) :
    let X := (R : ℝ) * ((B : ℝ) - A) / v
    (∑ r ∈ Icc 1 R, ∑ d ∈ Icc 1 D, ‖∑ m ∈ Icc 1 M, a m *
      ∑ n ∈ (Ioc (A / (m : ℤ)) (B / (m : ℤ))).filter (fun n =>
        (m : ℤ) * n ≡ c r d [ZMOD ((d * v : ℕ) : ℤ)]),
        e ((((m : ℤ) * n : ℤ) : ℝ) * (ξ * r))‖) ≤
      2 * H * ∑ j ∈ Icc 1 (R * M * D),
        (j.divisors.card : ℝ) ^ 5 * G (X / j) (((v : ℝ) * ξ) * j) := by
  let X := (R : ℝ) * ((B : ℝ) - A) / v
  have hABR : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have hXR : 0 ≤ X := by dsimp [X]; positivity
  let T (r m d : ℕ) := (Ioc A B).filter (fun t =>
    t ≡ 0 [ZMOD (m : ℤ)] ∧ t ≡ c r d [ZMOD ((d * v : ℕ) : ℤ)])
  let g (j : ℕ) := G (X / j) (((v : ℝ) * ξ) * j)
  have hg (j : ℕ) : 0 ≤ g j := G_nonneg (div_nonneg hXR (Nat.cast_nonneg j)) _
  change _ ≤ 2 * H * ∑ j ∈ Icc 1 (R * M * D), (j.divisors.card : ℝ) ^ 5 * g j
  have hInner (r m d : ℕ) (hr : r ∈ Icc 1 R) (hm : m ∈ Icc 1 M) (hd : d ∈ Icc 1 D) :
      ‖∑ t ∈ T r m d, e ((t : ℝ) * (ξ * r))‖ ≤ 2 * g (r * m * d) := by
    let K : ℤ := ((d * v : ℕ) : ℤ)
    let L := (m : ℤ) * K
    let Y := X / ((r * m * d : ℕ) : ℝ)
    let φ := ((v : ℝ) * ξ) * ((r * m * d : ℕ) : ℝ)
    have hrPos : (0 : ℝ) < r := by exact_mod_cast (mem_Icc.mp hr).1
    have hmPos : (0 : ℝ) < m := by exact_mod_cast (mem_Icc.mp hm).1
    have hdPos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
    have hLcast : (L : ℝ) = (m : ℝ) * d * v := by simp [L, K, mul_assoc]
    have hLreal : (0 : ℝ) < L := by rw [hLcast]; positivity
    have hL : 0 < L := by exact_mod_cast hLreal
    have hmLe : (m : ℝ) ≤ M := by exact_mod_cast (mem_Icc.mp hm).2
    have hdLe : (d : ℝ) ≤ D := by exact_mod_cast (mem_Icc.mp hd).2
    have hBound : (L : ℝ) ≤ (B : ℝ) - A := by
      rw [hLcast]
      calc
        _ ≤ (M : ℝ) * D * v := by gcongr
        _ ≤ _ := by exact_mod_cast hBox
    have hUnit : (1 : ℝ) ≤ ((B : ℝ) - A) / L := by
      exact (le_div_iff₀ hLreal).mpr (by simpa only [one_mul] using hBound)
    have hY : 1 + ((B : ℝ) - A) / L ≤ 2 * Y := by
      have hRel : ((B : ℝ) - A) / L ≤ Y := by
        have hR : (1 : ℝ) ≤ (R : ℝ) / r :=
          (le_div_iff₀ hrPos).mpr (by simpa only [one_mul] using
            (show (r : ℝ) ≤ R by exact_mod_cast (mem_Icc.mp hr).2))
        calc
          _ ≤ ((R : ℝ) / r) * (((B : ℝ) - A) / L) :=
            le_mul_of_one_le_left (div_nonneg (sub_nonneg.mpr hABR) hLreal.le) hR
          _ = Y := by
            rw [hLcast]
            dsimp [Y, X]
            push_cast
            field_simp
      linarith
    let P (t : ℤ) := t ≡ 0 [ZMOD (m : ℤ)] ∧ t ≡ c r d [ZMOD K]
    change ‖∑ t ∈ (Ioc A B).filter P, e ((t : ℝ) * (ξ * r))‖ ≤ 2 * G Y φ
    by_cases hSol : ∃ t, P t
    · obtain ⟨t₀, ht₀⟩ := hSol
      obtain ⟨k, hk⟩ := ht₀.2.symm.dvd
      have htEq : t₀ = c r d + k * K := by linear_combination hk
      have hC₀ : IsCoprime t₀ K := by
        rw [htEq]
        exact (hc r hr d hd).add_mul_right_left _
      have hDvd : (m : ℤ) ∣ t₀ := by simpa using ht₀.1.symm.dvd
      obtain ⟨j, hj⟩ := hDvd
      have hC : IsCoprime (m : ℤ) K := by
        rw [hj] at hC₀
        exact hC₀.of_mul_left_left
      have hClass : (Ioc A B).filter P = (Ioc A B).filter (fun t => t ≡ t₀ [ZMOD L]) := by
        ext t
        simp only [mem_filter]
        apply and_congr_right
        intro _
        constructor
        · intro ht
          exact Int.modEq_of_dvd (hC.mul_dvd (ht.1.trans ht₀.1.symm).dvd
            (ht.2.trans ht₀.2.symm).dvd)
        · intro ht
          exact ⟨(Int.ModEq.of_mul_right K ht).trans ht₀.1,
            (Int.ModEq.of_mul_left (m : ℤ) ht).trans ht₀.2⟩
      have hPhi : (L : ℝ) * (ξ * r) = φ := by
        rw [hLcast]
        dsimp [φ]
        push_cast
        ring
      rw [hClass]
      refine (norm_additive_residue_le hAB hL (ξ * r)).trans ?_
      rw [hPhi]
      refine (G_mono hY _).trans ?_
      by_cases hφ : dist0 φ = 0
      · simp [G, hφ]
      · simp only [G, ite_eq_right hφ, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
        exact min_le_min le_rfl
          (le_mul_of_one_le_left (div_nonneg zero_le_one (mul_nonneg (by norm_num) (dist0_nonneg _))) (by norm_num))
    · have hempty : (Ioc A B).filter P = ∅ :=
        filter_eq_empty_iff.mpr (fun t _ ht => hSol ⟨t, ht⟩)
      rw [hempty, sum_empty, norm_zero]
      exact mul_nonneg (by norm_num) (hg _)
  calc
    _ ≤ ∑ r ∈ Icc 1 R, ∑ d ∈ Icc 1 D, ∑ m ∈ Icc 1 M,
          2 * H * ((m.divisors.card : ℝ) ^ 3 * g (r * m * d)) := by
      refine sum_le_sum (fun r hr => sum_le_sum (fun d hd =>
        (norm_sum_le _ _).trans (sum_le_sum (fun m hm => ?_))))
      have hmZ : (0 : ℤ) < m := by
        exact_mod_cast (show 0 < m from (mem_Icc.mp hm).1)
      rw [norm_mul, typeI_progression_product_reindex hmZ]
      calc
        _ ≤ (H * (m.divisors.card : ℝ) ^ 3) * (2 * g (r * m * d)) :=
          mul_le_mul (ha m hm) (hInner r m d hr hm hd) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = 2 * H * (∑ r ∈ Icc 1 R, ∑ m ∈ Icc 1 M, ∑ d ∈ Icc 1 D,
          (m.divisors.card : ℝ) ^ 3 * g (r * m * d)) := by
      simp only [mul_sum]
      exact sum_congr rfl (fun r _ => sum_comm)
    _ ≤ _ := mul_le_mul_of_nonneg_left (typeI_group_product R M D g (fun j _ => hg j))
      (by positivity)

#print axioms typeI_weighted_progression_bound

/-- The squared Type I progression bound uses a reduced rational
approximation to the rescaled phase in the geometric kernel. -/
theorem typeI_weighted_progression_sq_bound {A B : ℤ} (hAB : A ≤ B)
    (R M D v : ℕ) (hv : 0 < v) (hBox : ((M * D * v : ℕ) : ℤ) ≤ B - A)
    (a : ℕ → ℂ) (H : ℝ) (hH : 0 ≤ H)
    (ha : ∀ m ∈ Icc 1 M, ‖a m‖ ≤ H * (m.divisors.card : ℝ) ^ 3)
    (c : ℕ → ℕ → ℤ) (hc : ∀ r ∈ Icc 1 R, ∀ d ∈ Icc 1 D,
      IsCoprime (c r d) ((d * v : ℕ) : ℤ)) {ξ : ℝ} {b : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : IsCoprime b (q : ℤ))
    (hξ : |(v : ℝ) * ξ - (b : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    let X := (R : ℝ) * ((B : ℝ) - A) / v
    let U := R * M * D
    (∑ r ∈ Icc 1 R, ∑ d ∈ Icc 1 D, ‖∑ m ∈ Icc 1 M, a m *
      ∑ n ∈ (Ioc (A / (m : ℤ)) (B / (m : ℤ))).filter (fun n =>
        (m : ℤ) * n ≡ c r d [ZMOD ((d * v : ℕ) : ℤ)]),
        e ((((m : ℤ) * n : ℤ) : ℝ) * (ξ * r))‖) ^ 2 ≤
      (2 * H) ^ 2 * (12 * X * (1 + Real.log U) ^ ((2 : ℕ) ^ 10) *
        (X / q + U + q) * (1 + Real.log q + Real.log U)) := by
  let X := (R : ℝ) * ((B : ℝ) - A) / v
  have hABR : (A : ℝ) ≤ B := by exact_mod_cast hAB
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hs := typeI_weighted_progression_bound hAB R M D v hv hBox a H hH ha c hc ξ
  have hKernel := typeI_divisor_kernel_sq_bound hX hq hcop hξ (R * M * D)
  have hSquare := pow_le_pow_left₀
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _))) hs 2
  rw [mul_pow] at hSquare
  exact hSquare.trans (mul_le_mul_of_nonneg_left hKernel (sq_nonneg _))

#print axioms typeI_weighted_progression_sq_bound

end LeanLab.Teravainen2016
