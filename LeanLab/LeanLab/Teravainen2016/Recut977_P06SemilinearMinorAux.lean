/-
Auxiliary Type I estimates for Recut977_P06SemilinearMinor.
No new definitions and sorry-free. All declarations carry the _m8v3q tag.
-/
import LeanLab.Teravainen2016.P06MinorScales
import LeanLab.Teravainen2016.P06MinorVaughan
import LeanLab.PNTPort.Vinogradov.Count

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace LeanLab.Teravainen2016.P06

open LeanLab.PNTPort.Vinogradov
open LeanLab.PNTPort.LargeSieve (dist0 dist0_nonneg e)

private theorem recut977_divisor_moment_convolution_m8v3q (r n : ℕ) :
    (n.divisors.card : ℝ) ^ (r + 1) ≤
      ∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r := by
  classical
  calc
    _ = ∑ d ∈ n.divisors, (n.divisors.card : ℝ) ^ r := by
      simp [pow_succ, mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro d hd
      have hdn := Nat.dvd_of_mem_divisors hd
      have hτ : n.divisors.card ≤ d.divisors.card * (n / d).divisors.card := by
        calc
          _ = (d * (n / d)).divisors.card := by rw [Nat.mul_div_cancel' hdn]
          _ ≤ _ := by rw [Nat.divisors_mul]; exact Finset.card_mul_le
      have hτR : (n.divisors.card : ℝ) ≤ (d.divisors.card : ℝ) * ((n / d).divisors.card : ℝ) := by
        exact_mod_cast hτ
      simpa only [mul_pow] using pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ n.divisors.card) hτR r

private theorem recut977_divisor_moment_recurrence_m8v3q (r M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (r + 1) / n) ≤
      (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 := by
  classical
  let s := (Finset.Icc 1 M).sigma (fun n => n.divisors)
  let t := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)
  let e : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  have hmul : ∀ p ∈ s, p.2 * (p.1 / p.2) = p.1 := by
    intro p hp
    exact Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp).2)
  have hinj : Set.InjOn e (s : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq he
    have hd : p.2 = q.2 := congrArg Prod.fst he
    have hquot : p.1 / p.2 = q.1 / q.2 := congrArg Prod.snd he
    have hn : p.1 = q.1 := by
      calc
        p.1 = p.2 * (p.1 / p.2) := (hmul p hp).symm
        _ = q.2 * (q.1 / q.2) := by rw [hquot, hd]
        _ = q.1 := hmul q hq
    exact Sigma.ext hn (heq_of_eq hd)
  have hmap : Finset.image e s ⊆ t := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    have hn := Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1
    have hd := (Finset.mem_sigma.mp hp).2
    have hqpos : 1 ≤ p.1 / p.2 := by
      apply Nat.one_le_iff_ne_zero.mpr
      intro he
      have hh := hmul p hp
      rw [he, mul_zero] at hh
      omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, (Nat.divisor_le hd).trans hn.2⟩,
      Finset.mem_Icc.mpr ⟨hqpos, (Nat.div_le_self _ _).trans hn.2⟩⟩
  have hsum : (∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1) ≤
      ∑ p ∈ t, ((p.1.divisors.card : ℝ) ^ r / p.1) * ((p.2.divisors.card : ℝ) ^ r / p.2) := by
    apply Finset.sum_le_sum_of_injOn e hinj hmap
    · intro p hp
      dsimp only [e]
      rw [div_mul_div_comm, ← Nat.cast_mul, hmul p hp]
    · intro p hp hn
      positivity
  calc
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ (r + 1) / n)
      ≤ ∑ n ∈ Finset.Icc 1 M,
          (∑ d ∈ n.divisors, (d.divisors.card : ℝ) ^ r * ((n / d).divisors.card : ℝ) ^ r) / n := by
        apply Finset.sum_le_sum
        intro n hn
        exact div_le_div_of_nonneg_right (recut977_divisor_moment_convolution_m8v3q r n)
          (Nat.cast_nonneg _)
    _ = ∑ p ∈ s, (p.2.divisors.card : ℝ) ^ r * ((p.1 / p.2).divisors.card : ℝ) ^ r / p.1 := by
        simp_rw [Finset.sum_div]
        exact Finset.sum_sigma' _ _ _
    _ ≤ _ := hsum
    _ = (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 := by
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        ring

private theorem recut977_divisor_moment_le_m8v3q (r M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ≤
      (1 + Real.log (M : ℝ)) ^ ((2 : ℕ) ^ r) := by
  induction r with
  | zero =>
    simpa only [pow_zero, pow_one, one_div,
      harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log M
  | succ r ih =>
    apply (recut977_divisor_moment_recurrence_m8v3q r M).trans
    calc
      (∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ r / n) ^ 2 ≤
          ((1 + Real.log (M : ℝ)) ^ ((2 : ℕ) ^ r)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) ih 2
      _ = _ := by rw [← pow_mul, pow_succ]


/-- Grouping the three outer Type I factors makes at most the
square of the divisor count copies of each product. -/
private theorem typeI_group_product_m8v3q (R M D : ℕ) (f : ℕ → ℝ)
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


/-- The divisor-weighted geometric kernel in the Type I argument, after
combining the outer factors and reducing the rational approximation to
the frequency of the geometric kernel. -/
private theorem typeI_divisor_kernel_sq_bound_m8v3q {X ξ : ℝ} (hX : 0 ≤ X) {a : ℤ} {q : ℕ}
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
  have hMoment := recut977_divisor_moment_le_m8v3q 10 M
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


/-- The product variable in the Type I progression sum reindexes the
inner factor bijectively. -/
private theorem typeI_progression_product_reindex_m8v3q {A B m K c : ℤ} (hm : 0 < m) (θ : ℝ) :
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


/-- The Type I exponential sum reduces to the grouped geometric
kernel uniformly in the reduced progression residue for each pair. -/
private theorem typeI_weighted_progression_bound_m8v3q {A B : ℤ} (hAB : A ≤ B)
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
      rw [norm_mul, typeI_progression_product_reindex_m8v3q hmZ]
      calc
        _ ≤ (H * (m.divisors.card : ℝ) ^ 3) * (2 * g (r * m * d)) :=
          mul_le_mul (ha m hm) (hInner r m d hr hm hd) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    _ = 2 * H * (∑ r ∈ Icc 1 R, ∑ m ∈ Icc 1 M, ∑ d ∈ Icc 1 D,
          (m.divisors.card : ℝ) ^ 3 * g (r * m * d)) := by
      simp only [mul_sum]
      exact sum_congr rfl (fun r _ => sum_comm)
    _ ≤ _ := mul_le_mul_of_nonneg_left (typeI_group_product_m8v3q R M D g (fun j _ => hg j))
      (by positivity)


/-- The squared Type I progression bound uses a reduced rational
approximation to the rescaled phase in the geometric kernel. -/
private theorem typeI_weighted_progression_sq_bound_m8v3q {A B : ℤ} (hAB : A ≤ B)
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
  have hs := typeI_weighted_progression_bound_m8v3q hAB R M D v hv hBox a H hH ha c hc ξ
  have hKernel := typeI_divisor_kernel_sq_bound_m8v3q hX hq hcop hξ (R * M * D)
  have hSquare := pow_le_pow_left₀
    (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => norm_nonneg _))) hs 2
  rw [mul_pow] at hSquare
  exact hSquare.trans (mul_le_mul_of_nonneg_left hKernel (sq_nonneg _))




/-- The corrected Type I kernel bounds every prefix, including those shorter
than the largest progression step. -/
private theorem typeI_prefix_le_kernel_m8v3q {A B : ℤ} (hAB : A ≤ B)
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
    have hBound := typeI_weighted_progression_bound_m8v3q (hLA.trans hAT) 1 M D v hv hBox a H hH ha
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
private theorem typeI_prefix_rational_sq_le_m8v3q {A B : ℤ} (hAB : A ≤ B)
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
  have h := typeI_prefix_le_kernel_m8v3q hAB M D v X hv hMD hwidth a H hH ha c hc ξ
  have hs := pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) h 2
  rw [mul_pow] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (typeI_divisor_kernel_sq_bound_m8v3q (by positivity) hq hp hξ (M * D)) (sq_nonneg _))

/-- Turn the squared Type I kernel bound into any requested logarithmic
saving when the reduced denominator and product cutoff have the required margins. -/
private theorem typeI_prefix_log_saving_le_m8v3q {A B : ℤ} (hAB : A ≤ B)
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
  have hs := typeI_prefix_rational_sq_le_m8v3q hAB M D v X hv hMD hwidth a H hH ha c hc hq hp hξ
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

theorem recut977_eC_add_m8v3q (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring


theorem recut977_e_eq_eC_m8v3q (x : ℝ) :
    LeanLab.PNTPort.LargeSieve.e x = eC x := by
  unfold LeanLab.PNTPort.LargeSieve.e eC
  congr 1
  push_cast
  ring


theorem recut977_dvd_sub_one_of_modEq_m8v3q {d n : ℤ}
    (h : n ≡ 1 [ZMOD d]) : d ∣ n - 1 := by
  rw [Int.modEq_iff_dvd] at h
  have hneg : d ∣ -(n - 1) := by
    convert h using 1
    ring
  exact (Int.dvd_neg).mp hneg


theorem recut977_modEq_one_of_dvd_sub_m8v3q {d n : ℤ}
    (h : d ∣ n - 1) : n ≡ 1 [ZMOD d] := by
  rw [Int.modEq_iff_dvd]
  have hneg : d ∣ -(n - 1) := (Int.dvd_neg).mpr h
  convert hneg using 1
  ring


theorem recut977_crt_merge_m8v3q {v d b : ℤ} (hdv : IsCoprime d v)
    (hbv : IsCoprime b v) :
    ∃ c : ℤ, IsCoprime c (d * v) ∧ c ≡ b [ZMOD v] ∧ c ≡ 1 [ZMOD d] ∧ ∀ n : ℤ,
      (n ≡ b [ZMOD v] ∧ d ∣ n - 1) ↔ n ≡ c [ZMOD d * v] := by
  obtain ⟨c, hc₁, hcv⟩ := crt2 hdv 1 b
  have hcop {a b m : ℤ} (h : a ≡ b [ZMOD m]) (hb : IsCoprime b m) : IsCoprime a m := by
    obtain ⟨k, hk⟩ := h.symm.dvd
    rw [show a = b + k * m by linear_combination hk]
    exact hb.add_mul_right_left _
  refine ⟨c, (hcop hc₁ isCoprime_one_left).mul_right (hcop hcv hbv), hcv, hc₁, fun n => ?_⟩
  constructor
  · rintro ⟨hnv, hnd⟩
    have hnd' : n ≡ 1 [ZMOD d] := recut977_modEq_one_of_dvd_sub_m8v3q hnd
    exact Int.modEq_of_dvd (hdv.mul_dvd (hnd'.trans hc₁.symm).dvd (hnv.trans hcv.symm).dvd)
  · intro hn
    have hnv : n ≡ b [ZMOD v] := (Int.ModEq.of_mul_left d hn).trans hcv
    have hnd : n ≡ 1 [ZMOD d] := (Int.ModEq.of_mul_right v hn).trans hc₁
    refine ⟨hnv, ?_⟩
    exact recut977_dvd_sub_one_of_modEq_m8v3q hnd


theorem recut977_crt_two_m8v3q {K d₁ d₂ b : ℤ}
    (hdK : IsCoprime d₁ K) (hdd : IsCoprime d₁ d₂) (hbK : IsCoprime b K) :
    ∃ c : ℤ, IsCoprime c (d₁ * K) ∧ ∀ n : ℤ,
      (n ≡ b [ZMOD K] ∧ d₁ * d₂ ∣ n - 1) ↔
        (n ≡ c [ZMOD d₁ * K] ∧ n ≡ 1 [ZMOD d₂]) := by
  obtain ⟨c, hcCop, hcK, hc1, hspec⟩ := recut977_crt_merge_m8v3q (v := K) (d := d₁) hdK hbK
  refine ⟨c, hcCop, fun n => ?_⟩
  constructor
  · rintro ⟨hnK, hnd⟩
    have h1 : d₁ ∣ n - 1 := (dvd_mul_right d₁ d₂).trans hnd
    have h2 : d₂ ∣ n - 1 := (dvd_mul_left d₂ d₁).trans hnd
    refine ⟨(hspec n).mp ⟨hnK, h1⟩, ?_⟩
    exact recut977_modEq_one_of_dvd_sub_m8v3q h2
  · rintro ⟨hnc, hn2⟩
    have hnK : n ≡ b [ZMOD K] :=
      (Int.ModEq.of_mul_left d₁ hnc).trans hcK
    have hnd1 : d₁ ∣ n - 1 := by
      have h1 : n ≡ 1 [ZMOD d₁] := (Int.ModEq.of_mul_right K hnc).trans hc1
      exact recut977_dvd_sub_one_of_modEq_m8v3q h1
    have hnd2 : d₂ ∣ n - 1 := recut977_dvd_sub_one_of_modEq_m8v3q hn2
    exact ⟨hnK, hdd.mul_dvd hnd1 hnd2⟩


theorem recut977_inner_kernel_eq_m8v3q
    {K : ℤ} (hK : 0 < K) {b c : ℤ} {d m t : ℕ} (hm : 0 < m)
    (hspec : ∀ z : ℤ, (z ≡ b [ZMOD K] ∧ (d : ℤ) ∣ z - 1) ↔
      z ≡ c [ZMOD (d : ℤ) * K]) (ξ : ℝ) :
    (∑ n ∈ (Finset.Ioc (0 : ℤ) ((t : ℤ) / (m : ℤ))).filter (fun n : ℤ =>
        (m : ℤ) * n ≡ c [ZMOD ((d : ℤ) * K)]),
      LeanLab.PNTPort.LargeSieve.e ((((m : ℤ) * n : ℤ) : ℝ) * ξ))
    = ∑ n ∈ Finset.Icc 1 (t / m),
        if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
            (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC (ξ * ((m * n : ℕ) : ℝ)) else 0 := by
  have hdiv : ((t : ℤ) / (m : ℤ)) = ((t / m : ℕ) : ℤ) := (Int.natCast_div t m).symm
  let s1 : Finset ℤ := (Finset.Ioc (0 : ℤ) ((t / m : ℕ) : ℤ)).filter (fun n : ℤ =>
        (m : ℤ) * n ≡ c [ZMOD ((d : ℤ) * K)])
  let s2 : Finset ℕ := (Finset.Icc 1 (t / m)).filter (fun n : ℕ =>
        (((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
          (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1))
  have hL : (∑ n ∈ (Finset.Ioc (0 : ℤ) ((t : ℤ) / (m : ℤ))).filter (fun n : ℤ =>
        (m : ℤ) * n ≡ c [ZMOD ((d : ℤ) * K)]),
      LeanLab.PNTPort.LargeSieve.e ((((m : ℤ) * n : ℤ) : ℝ) * ξ))
      = ∑ n ∈ s1, eC (ξ * ((m : ℝ) * (n : ℝ))) := by
    rw [hdiv]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [recut977_e_eq_eC_m8v3q]
    congr 1
    push_cast
    ring
  have hR : (∑ n ∈ Finset.Icc 1 (t / m),
        if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
            (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC (ξ * ((m * n : ℕ) : ℝ)) else 0)
      = ∑ n ∈ s2, eC (ξ * ((m : ℝ) * (n : ℝ))) := by
    have h2 : s2 = (Finset.Icc 1 (t / m)).filter (fun n : ℕ =>
        (((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
          (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1)) := rfl
    rw [h2, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs
    · congr 1
      push_cast
      ring
    · rfl
  rw [hL, hR]
  refine Finset.sum_bij (fun (n : ℤ) _ => n.toNat) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hnI, hnc⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn0, hnle⟩ := Finset.mem_Ioc.mp hnI
    have hcastn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0.le
    have hle : n.toNat ≤ t / m := by
      have : (n.toNat : ℤ) ≤ ((t / m : ℕ) : ℤ) := by simpa [hcastn] using hnle
      exact_mod_cast this
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
    have hmn : (((m * n.toNat : ℕ) : ℤ)) = (m : ℤ) * n := by
      push_cast
      rw [hcastn]
    have hmul := (hspec ((m : ℤ) * n)).mpr hnc
    constructor
    · rw [hmn]; exact hmul.1
    · rw [hmn]; exact hmul.2
  · intro a ha b hb hab
    have ha0 : 0 < a := (Finset.mem_Ioc.mp (Finset.mem_filter.mp ha).1).1
    have hb0 : 0 < b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hb).1).1
    have hcast := congrArg (fun k : ℕ => (k : ℤ)) hab
    simpa only [Int.toNat_of_nonneg ha0.le, Int.toNat_of_nonneg hb0.le] using hcast
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    have hIcc := Finset.mem_Icc.mp hk'.1
    refine ⟨(k : ℤ), ?_, Int.toNat_natCast k⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by exact_mod_cast hIcc.1, ?_⟩, ?_⟩
    · exact_mod_cast hIcc.2
    · have hz := (hspec (((m * k : ℕ) : ℤ))).mp ?_
      · simpa [Nat.cast_mul] using hz
      · constructor
        · simpa [Nat.cast_mul] using hk'.2.1
        · simpa [Nat.cast_mul] using hk'.2.2
  · intro n hn
    have hpos : 0 ≤ n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1.le
    have hcastn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hpos
    have hreal : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hcastn
    congr 1
    rw [hreal]


theorem recut977_pref_bound_m8v3q
    (s : ℕ) {QL : ℕ} (hQL : 1 ≤ QL) {W : ℤ} (hW : 0 < W) {X : ℕ}
    (hX8 : 8 ≤ X) (hlogX2 : 2 ≤ Real.log (X : ℝ))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    {b : ℤ} (hb : 0 ≤ b) (hbK : b < (QL : ℤ) * W)
    (hbKcop : IsCoprime b ((QL : ℤ) * W))
    (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ (((Nat.divisors m).card : ℝ) ^ 2 * (1 + Real.log (m : ℝ))))
    (haU : ∀ m, ⌊((((QL : ℤ) * W : ℤ) : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2⌋₊ < m → a m = 0)
    (hUleX : ⌊((((QL : ℤ) * W : ℤ) : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2⌋₊ ≤ X)
    {ξb : ℝ} {p : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hp : IsCoprime p (q : ℤ))
    (hξ : |ξb - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2)
    (hqlo : Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * s) ≤ (q : ℝ))
    (hqhi : (q : ℝ) ≤ ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * s))
    (hUD : ((⌊((((QL : ℤ) * W : ℤ) : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2⌋₊ *
        ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊ : ℕ) : ℝ) ≤
          ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * s)) :
    ∀ t : ℕ, t ≤ 2 * (QL * W.natAbs) * X →
      ∑ d ∈ semArcModuli ((QL : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
        ‖∑ m ∈ Icc 1 (⌊((((QL : ℤ) * W : ℤ) : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2⌋₊),
            (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
              (if ((m * n : ℕ) : ℤ) ≡ b [ZMOD ((QL : ℤ) * W)] ∧
                  (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / ((QL : ℝ) * (W : ℝ))) * ((m * n : ℕ) : ℝ))
                else 0)‖ ≤
      2 ^ 522 * (X : ℝ) / Real.log (X : ℝ) ^ s := by
  intro t ht
  let K : ℤ := (QL : ℤ) * W
  let v : ℕ := K.toNat
  let D : ℕ := ⌊(X : ℝ) ^ ((3 : ℝ) / 7 - 10 * ε)⌋₊
  let U : ℕ := ⌊(((K : ℤ) : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2⌋₊
  have hKpos : 0 < K := by
    dsimp [K]
    exact mul_pos (by exact_mod_cast hQL) hW
  have hvpos : 0 < v := by
    dsimp [v]
    exact Int.pos_iff_toNat_pos.mp hKpos
  have hvK : (v : ℤ) = K := by
    dsimp [v]
    exact Int.toNat_of_nonneg hKpos.le
  have hKnat : K = ((QL * W.natAbs : ℕ) : ℤ) := by
    dsimp [K]
    have hWabs : (W.natAbs : ℤ) = W := by
      rw [Int.natAbs_of_nonneg hW.le]
    rw [hWabs]
  have hvNat : v = QL * W.natAbs := by
    dsimp [v]
    rw [hKnat, Int.toNat_natCast]
  have hKreal : (K : ℝ) = (QL : ℝ) * (W : ℝ) := by
    dsimp [K]
    push_cast
    ring
  have hbKcopK : IsCoprime b K := by simpa [K] using hbKcop
  have hbKK : b < K := by simpa [K] using hbK
  have haUK : ∀ m, ⌊(((K : ℤ) : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2⌋₊ < m → a m = 0 := by
    simpa [K] using haU
  have hUleXK : ⌊(((K : ℤ) : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2⌋₊ ≤ X := by simpa [K] using hUleX
  have hwidth : (t : ℤ) - 0 ≤ (((2 * X : ℕ) : ℤ)) * (v : ℤ) := by
    have h1 : (t : ℤ) ≤ ((2 * (QL * W.natAbs) * X : ℕ) : ℤ) := by exact_mod_cast ht
    have h2 : (((2 * X : ℕ) : ℤ)) * (v : ℤ) = ((2 * (QL * W.natAbs) * X : ℕ) : ℤ) := by
      rw [hvNat]
      push_cast
      ring
    linarith
  have hlog2X_ge : Real.log (X : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ) := by
    apply Real.log_le_log (by positivity)
    push_cast
    linarith [show (0 : ℝ) ≤ (X : ℝ) by positivity]
  have hlog2X2 : 2 ≤ Real.log ((2 * X : ℕ) : ℝ) := le_trans hlogX2 hlog2X_ge
  have hcoef : ∀ m ∈ Icc 1 U, ‖(a m : ℂ)‖ ≤
      (2 * Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 3 := by
    intro m hm
    have hmI := Finset.mem_Icc.mp hm
    have hmX : m ≤ X := hmI.2.trans hUleXK
    have hm0 : 0 < m := by omega
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hlogm : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hmX)
    have hdiv1 : (1 : ℝ) ≤ (m.divisors.card : ℝ) := by
      have : 0 < m.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd m, (by omega : m ≠ 0)⟩⟩
      exact_mod_cast this
    have hτsq : (m.divisors.card : ℝ) ^ 2 ≤ (m.divisors.card : ℝ) ^ 3 := by
      have hpow := pow_le_pow_right₀ hdiv1 (by decide : 2 ≤ 3)
      simpa using hpow
    have h1log : 1 + Real.log (m : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
    calc
      |a m| ≤ (((Nat.divisors m).card : ℝ) ^ 2 * (1 + Real.log (m : ℝ))) := ha m
      _ = (m.divisors.card : ℝ) ^ 2 * (1 + Real.log (m : ℝ)) := rfl
      _ ≤ (m.divisors.card : ℝ) ^ 2 * (2 * Real.log (X : ℝ)) := by gcongr
      _ = (2 * Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 2 := by ring
      _ ≤ (2 * Real.log (X : ℝ)) * (m.divisors.card : ℝ) ^ 3 := by gcongr
  have hHlog : 2 * Real.log (X : ℝ) ≤ Real.log ((2 * X : ℕ) : ℝ) ^ 2 := by
    have hL2 : 2 ≤ Real.log (X : ℝ) := hlogX2
    have h1 : 2 * Real.log (X : ℝ) ≤ Real.log (X : ℝ) ^ 2 := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ Real.log (X : ℝ))
        (by linarith : (0 : ℝ) ≤ Real.log (X : ℝ) - 2)
      nlinarith
    have h2 : Real.log (X : ℝ) ^ 2 ≤ Real.log ((2 * X : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlog2X_ge 2
    linarith
  have hMD : U * D ≤ 2 * X := by
    have hlogpos : 1 ≤ Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * s) := by
      exact one_le_pow₀ (by linarith)
    have hdivle : ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ (1029 + 2 * s) ≤
        ((2 * X : ℕ) : ℝ) := by
      exact div_le_self (Nat.cast_nonneg _) hlogpos
    have hreal : ((U * D : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) := hUD.trans hdivle
    exact_mod_cast hreal
  have hqlo' : Real.log ((2 * X : ℕ) : ℝ) ^ (2 * 2 + 1024 + 1 + 2 * s) ≤ (q : ℝ) := by
    have heq : 2 * 2 + 1024 + 1 + 2 * s = 1029 + 2 * s := by omega
    rw [heq]; exact hqlo
  have hqhi' : (q : ℝ) ≤ ((2 * X : ℕ) : ℝ) /
      Real.log ((2 * X : ℕ) : ℝ) ^ (2 * 2 + 1024 + 1 + 2 * s) := by
    have heq : 2 * 2 + 1024 + 1 + 2 * s = 1029 + 2 * s := by omega
    rw [heq]; exact hqhi
  have hUD' : ((U * D : ℕ) : ℝ) ≤ ((2 * X : ℕ) : ℝ) /
      Real.log ((2 * X : ℕ) : ℝ) ^ (2 * 2 + 1024 + 1 + 2 * s) := by
    have heq : 2 * 2 + 1024 + 1 + 2 * s = 1029 + 2 * s := by omega
    rw [heq]; exact hUD
  let c : ℕ → ℤ := fun d =>
    if h : IsCoprime (d : ℤ) K then
      Classical.choose (recut977_crt_merge_m8v3q h hbKcopK)
    else 1
  have hc : ∀ d ∈ Icc 1 D, IsCoprime (c d) ((d * v : ℕ) : ℤ) := by
    intro d hd
    dsimp only [c]
    by_cases h : IsCoprime (d : ℤ) K
    · rw [dif_pos h]
      have hspec := Classical.choose_spec (recut977_crt_merge_m8v3q h hbKcopK)
      have hcast : ((d * v : ℕ) : ℤ) = (d : ℤ) * K := by
        rw [Nat.cast_mul, hvK]
      rw [hcast]
      exact hspec.1
    · rw [dif_neg h]
      exact isCoprime_one_left
  have hξKernel : |(v : ℝ) * (ξb / (K : ℝ)) - (p : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
    have hKne : (K : ℝ) ≠ 0 := by exact_mod_cast hKpos.ne'
    have hvR : (v : ℝ) = (K : ℝ) := by exact_mod_cast hvK
    rw [hvR]
    have hmul : (K : ℝ) * (ξb / (K : ℝ)) = ξb := by field_simp
    rw [hmul]
    exact hξ
  have hkernel0 := typeI_prefix_log_saving_le_m8v3q (A := 0) (B := (t : ℤ))
    (by omega) U D v (2 * X) 2 s hvpos hMD hwidth
    (by linarith) (fun m => (a m : ℂ)) (2 * Real.log (X : ℝ)) (by linarith)
    hHlog hcoef c hc (ξ := ξb / (K : ℝ)) hq hp hξKernel hqlo' hqhi' hUD'
  have hsem_subset : semArcModuli K X (3 / 7 - 10 * ε) (3 + ε) ⊆ Icc 1 D := by
    intro d hd
    have hdmem := Finset.mem_filter.mp hd
    have hdlt : d < D + 1 := by
      have := Finset.mem_range.mp hdmem.1
      simpa [D] using this
    have hsem := hdmem.2.1
    have hdpos : 0 < d := by
      obtain ⟨hlevel, ps, hprod, hord, hprime, hprefix⟩ := hsem
      rw [← hprod]
      exact List.prod_pos (fun p hp => (hprime p hp).1.pos)
    exact Finset.mem_Icc.mpr ⟨hdpos, by omega⟩
  let pref : ℕ → ℂ := fun d =>
    ∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
      if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
          (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / ((QL : ℝ) * (W : ℝ))) * ((m * n : ℕ) : ℝ)) else 0
  let kern : ℕ → ℂ := fun d =>
    ∑ m ∈ Icc 1 U, (a m : ℂ) *
      ∑ n ∈ (Finset.Ioc (0 : ℤ) (((t : ℕ) : ℤ) / (m : ℤ))).filter (fun n : ℤ =>
          (m : ℤ) * n ≡ c d [ZMOD ((d * v : ℕ) : ℤ)]),
        LeanLab.PNTPort.LargeSieve.e (((((m : ℤ) * n : ℤ) : ℝ) * (ξb / (K : ℝ))))
  have hpref_eq_kern : ∀ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε),
      pref d = kern d := by
    intro d hd
    have hdmem := Finset.mem_filter.mp hd
    have hcopd : IsCoprime (d : ℤ) K := hdmem.2.2
    have hcval : c d = Classical.choose (recut977_crt_merge_m8v3q hcopd hbKcopK) := by
      dsimp only [c]
      rw [dif_pos hcopd]
    have hspecd : ∀ z : ℤ, (z ≡ b [ZMOD K] ∧ (d : ℤ) ∣ z - 1) ↔
        z ≡ c d [ZMOD (d : ℤ) * K] := by
      intro z
      rw [hcval]
      exact (Classical.choose_spec (recut977_crt_merge_m8v3q hcopd hbKcopK)).2.2.2 z
    have hmodv : ((d * v : ℕ) : ℤ) = (d : ℤ) * K := by rw [Nat.cast_mul, hvK]
    dsimp only [pref, kern]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
    have hinner := recut977_inner_kernel_eq_m8v3q (K := K) hKpos (b := b) (c := c d)
      (d := d) (m := m) (t := t) hm0 hspecd (ξb / (K : ℝ))
    rw [hmodv, hKreal]
    rw [hKreal] at hinner
    rw [hinner]
  have hle1 : (∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε), ‖pref d‖) ≤
      ∑ d ∈ Icc 1 D, ‖kern d‖ := by
    calc
      _ = ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε), ‖kern d‖ :=
        Finset.sum_congr rfl fun d hd => by rw [hpref_eq_kern d hd]
      _ ≤ ∑ d ∈ Icc 1 D, ‖kern d‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsem_subset (fun d _ _ => norm_nonneg _)
  have hkernel : (∑ d ∈ Icc 1 D, ‖kern d‖) ≤
      (2 : ℝ) ^ 520 * (((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ s) := by
    simpa [kern] using hkernel0
  have hgoal : (∑ d ∈ semArcModuli ((QL : ℤ) * W) X (3 / 7 - 10 * ε) (3 + ε),
        ‖∑ m ∈ Icc 1 (⌊((((QL : ℤ) * W : ℤ) : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2⌋₊),
            (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
              (if ((m * n : ℕ) : ℤ) ≡ b [ZMOD ((QL : ℤ) * W)] ∧
                  (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξb / ((QL : ℝ) * (W : ℝ))) * ((m * n : ℕ) : ℝ))
                else 0)‖) =
      ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε), ‖pref d‖ := by
    simp only [pref, K, U]
  have h2Xcast : ((2 * X : ℕ) : ℝ) = 2 * (X : ℝ) := by push_cast; ring
  have hXden : 0 ≤ (X : ℝ) / Real.log (X : ℝ) ^ s := by positivity
  calc
    _ = ∑ d ∈ semArcModuli K X (3 / 7 - 10 * ε) (3 + ε), ‖pref d‖ := hgoal
    _ ≤ ∑ d ∈ Icc 1 D, ‖kern d‖ := hle1
    _ ≤ (2 : ℝ) ^ 520 * (((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ s) := hkernel
    _ ≤ (2 : ℝ) ^ 520 * (2 * ((X : ℝ) / Real.log (X : ℝ) ^ s)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hpowle : Real.log (X : ℝ) ^ s ≤ Real.log ((2 * X : ℕ) : ℝ) ^ s :=
        pow_le_pow_left₀ (by linarith) hlog2X_ge s
      calc
        ((2 * X : ℕ) : ℝ) / Real.log ((2 * X : ℕ) : ℝ) ^ s ≤
            ((2 * X : ℕ) : ℝ) / Real.log (X : ℝ) ^ s :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos (by linarith) s) hpowle
        _ = 2 * ((X : ℝ) / Real.log (X : ℝ) ^ s) := by rw [h2Xcast]; ring
    _ = (2 : ℝ) ^ 521 * ((X : ℝ) / Real.log (X : ℝ) ^ s) := by
      have h2 : (2 : ℝ) ^ 521 = (2 : ℝ) ^ 520 * 2 := by
        rw [show (521 : ℕ) = 520 + 1 by norm_num]
        exact pow_succ (2 : ℝ) 520
      rw [h2]
      ring
    _ ≤ (2 : ℝ) ^ 522 * ((X : ℝ) / Real.log (X : ℝ) ^ s) := by
      apply mul_le_mul_of_nonneg_right _ hXden
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : 521 ≤ 522)
    _ = 2 ^ 522 * (X : ℝ) / Real.log (X : ℝ) ^ s := by ring


theorem recut977_inner_phase_split_m8v3q
    {K b : ℤ} {X j d m : ℕ} (hK : 0 < K) (hX8 : 8 ≤ X) (hj : j ≤ X)
    (hm : 0 < m) (ξ : ℝ) :
    (∑ n ∈ Icc 1 (((K * ((X + j : ℕ) : ℤ) - 1).toNat) / m),
        (if K * (X : ℤ) ≤ ((m * n : ℕ) : ℤ) ∧ ((m * n : ℕ) : ℤ) < K * ((X + j : ℕ) : ℤ) ∧
        ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then
      eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0))
    = (∑ n ∈ Icc 1 (((K * ((X + j : ℕ) : ℤ) - 1).toNat) / m),
          if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
              (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0)
      - (∑ n ∈ Icc 1 (((K * (X : ℤ) - 1).toNat) / m),
          if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
              (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0) := by
  let T1 : ℕ := (K * ((X + j : ℕ) : ℤ) - 1).toNat
  let T0 : ℕ := (K * (X : ℤ) - 1).toNat
  have hX1I : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hK1 : (1 : ℤ) ≤ K := by omega
  have hKXge : (1 : ℤ) ≤ K * (X : ℤ) := by
    calc (1 : ℤ) = 1 * 1 := by ring
      _ ≤ K * (X : ℤ) := mul_le_mul hK1 hX1I (by norm_num) (by omega)
  have hT0nonneg : (0 : ℤ) ≤ K * (X : ℤ) - 1 := by linarith
  have hT0cast : (T0 : ℤ) = K * (X : ℤ) - 1 := by
    dsimp [T0]
    exact Int.toNat_of_nonneg hT0nonneg
  have hT1nonneg : (0 : ℤ) ≤ K * ((X + j : ℕ) : ℤ) - 1 := by
    have hsplit : K * ((X + j : ℕ) : ℤ) = K * (X : ℤ) + K * (j : ℤ) := by
      push_cast; ring
    have hj0 : (0 : ℤ) ≤ K * (j : ℤ) := mul_nonneg hK.le (Int.natCast_nonneg j)
    linarith
  have hT1cast : (T1 : ℤ) = K * ((X + j : ℕ) : ℤ) - 1 := by
    dsimp [T1]
    exact Int.toNat_of_nonneg hT1nonneg
  have hT0leT1 : T0 ≤ T1 := by
    have hZ : (T0 : ℤ) ≤ (T1 : ℤ) := by
      rw [hT0cast, hT1cast]
      push_cast
      have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
      nlinarith only [mul_nonneg hK.le hj0]
    exact_mod_cast hZ
  let s : Finset ℕ := Icc 1 (T1 / m)
  let g : ℕ → ℂ := fun n =>
    if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0
  let h : ℕ → ℂ := fun n => (if K * (X : ℤ) ≤ ((m * n : ℕ) : ℤ) ∧ ((m * n : ℕ) : ℤ) < K * ((X + j : ℕ) : ℤ) ∧
        ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then
      eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0)
  have hfilt : s.filter (fun n => m * n ≤ T0) = Icc 1 (T0 / m) := by
    ext n
    simp only [s, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, _⟩, hnle⟩
      refine ⟨hn1, ?_⟩
      rw [Nat.le_div_iff_mul_le hm, mul_comm]
      exact hnle
    · rintro ⟨hn1, hnle⟩
      have hmul : m * n ≤ T0 := by
        rw [mul_comm m n, ← Nat.le_div_iff_mul_le hm]
        exact hnle
      refine ⟨⟨hn1, ?_⟩, hmul⟩
      rw [Nat.le_div_iff_mul_le hm, mul_comm n m]
      exact hmul.trans hT0leT1
  have hzeroP : ∀ n ∈ s.filter (fun n => m * n ≤ T0), h n = 0 := by
    intro n hn
    have hnP := (Finset.mem_filter.mp hn).2
    have hno : ¬ (K * (X : ℤ) ≤ ((m * n : ℕ) : ℤ)) := by
      have hcast : ((m * n : ℕ) : ℤ) ≤ (T0 : ℤ) := by exact_mod_cast hnP
      rw [hT0cast] at hcast
      linarith
    dsimp only [h]
    simp only [Nat.cast_mul] at hno ⊢
    simp [hno]
  have hnotP : ∀ n ∈ s.filter (fun n => ¬ m * n ≤ T0), h n = g n := by
    intro n hn
    have hnS := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Icc.mp hnS.1
    have hnP : ¬ m * n ≤ T0 := hnS.2
    have hmnT1 : m * n ≤ T1 := by
      have hle := hnI.2
      rw [Nat.le_div_iff_mul_le hm, mul_comm n m] at hle
      exact hle
    have hlow : K * (X : ℤ) ≤ ((m * n : ℕ) : ℤ) := by
      have hgt : T0 < m * n := Nat.lt_of_not_ge hnP
      have hcast : (T0 : ℤ) < ((m * n : ℕ) : ℤ) := by exact_mod_cast hgt
      rw [hT0cast] at hcast
      linarith
    have hhigh : ((m * n : ℕ) : ℤ) < K * ((X + j : ℕ) : ℤ) := by
      have hcast : ((m * n : ℕ) : ℤ) ≤ (T1 : ℤ) := by exact_mod_cast hmnT1
      rw [hT1cast] at hcast
      linarith
    dsimp only [h, g]
    simp only [Nat.cast_mul] at hlow hhigh ⊢
    by_cases hcond : ((m : ℤ) * (n : ℤ) ≡ b [ZMOD K] ∧
        (d : ℤ) ∣ (m : ℤ) * (n : ℤ) - 1)
    · have hcond' : K * (X : ℤ) ≤ (m : ℤ) * (n : ℤ) ∧
          (m : ℤ) * (n : ℤ) < K * ((X : ℤ) + (j : ℤ)) ∧
          (m : ℤ) * (n : ℤ) ≡ b [ZMOD K] ∧
          (d : ℤ) ∣ (m : ℤ) * (n : ℤ) - 1 :=
        ⟨hlow, hhigh, hcond.1, hcond.2⟩
      simp [hcond, hcond']
    · have hcond' : ¬ (K * (X : ℤ) ≤ (m : ℤ) * (n : ℤ) ∧
          (m : ℤ) * (n : ℤ) < K * ((X : ℤ) + (j : ℤ)) ∧
          (m : ℤ) * (n : ℤ) ≡ b [ZMOD K] ∧
          (d : ℤ) ∣ (m : ℤ) * (n : ℤ) - 1) :=
        fun hh => hcond ⟨hh.2.2.1, hh.2.2.2⟩
      simp [hcond, hcond']
  have hprod_eq : (∑ n ∈ s, h n) = ∑ n ∈ s.filter (fun n => ¬ m * n ≤ T0), g n := by
    have hsplit := Finset.sum_filter_add_sum_filter_not s (fun n => m * n ≤ T0) h
    have hz : (∑ n ∈ s.filter (fun n => m * n ≤ T0), h n) = 0 :=
      Finset.sum_eq_zero fun n hn => hzeroP n hn
    rw [hz, zero_add] at hsplit
    rw [← hsplit]
    exact Finset.sum_congr rfl fun n hn => hnotP n hn
  have hsumg : (∑ n ∈ s, g n) =
      (∑ n ∈ Icc 1 (T0 / m), g n) + ∑ n ∈ s, h n := by
    have h1 := Finset.sum_filter_add_sum_filter_not s (fun n => m * n ≤ T0) g
    rw [hfilt, ← hprod_eq] at h1
    exact h1.symm
  change (∑ n ∈ s, h n) = (∑ n ∈ s, g n) - ∑ n ∈ Icc 1 (T0 / m), g n
  rw [eq_sub_iff_add_eq, add_comm]
  exact hsumg.symm


theorem recut977_pref_conv_m8v3q
    {K b : ℤ} {X d : ℕ} (ξ : ℝ) (a : ℕ → ℝ)
    (haU : ∀ m, ⌊(((K : ℤ) : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2⌋₊ < m → a m = 0) (t : ℕ) :
    (∑ m ∈ Icc 1 (⌊(((K : ℤ) : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2⌋₊), (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
        if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
            (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0)
    = ∑ s ∈ Icc 1 t, (∑ m ∈ s.divisors, (a m : ℂ)) *
        (if (s : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ (s : ℤ) - 1 then eC ((ξ / (K : ℝ)) * (s : ℝ)) else 0) := by
  let U : ℕ := ⌊(((K : ℤ) : ℝ) * (X : ℝ)) ^ ((1 : ℝ) / 3) / 2⌋₊
  let H : ℕ → ℂ := fun s =>
    if (s : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ (s : ℤ) - 1 then eC ((ξ / (K : ℝ)) * (s : ℝ)) else 0
  let S : Finset (ℕ × ℕ) := (Icc 1 U ×ˢ Icc 1 t).filter (fun p : ℕ × ℕ => p.1 * p.2 ≤ t)
  have hL : (∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
        if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
            (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0)
      = ∑ p ∈ S, (a p.1 : ℂ) * H (p.1 * p.2) := by
    dsimp only [S]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : 0 < m := (Finset.mem_Icc.mp hm).1
    have hfilter : (Icc 1 t).filter (fun n => m * n ≤ t) = Icc 1 (t / m) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hn1, _⟩, hnle⟩
        exact ⟨hn1, (Nat.le_div_iff_mul_le hm0).mpr (by simpa [mul_comm] using hnle)⟩
      · rintro ⟨hn1, hle⟩
        have hmul : m * n ≤ t := by
          have := (Nat.le_div_iff_mul_le hm0).mp hle
          simpa [mul_comm] using this
        have hnt : n ≤ t := by
          calc n = 1 * n := (one_mul n).symm
            _ ≤ m * n := Nat.mul_le_mul_right n hm0
            _ ≤ t := hmul
        exact ⟨⟨hn1, hnt⟩, hmul⟩
    rw [Finset.mul_sum]
    rw [← hfilter]
    rw [← Finset.sum_filter (M := ℂ)]
  have hmap : ∀ p ∈ S, p.1 * p.2 ∈ Icc 1 t := by
    intro p hp
    obtain ⟨hpI, hpT⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpI
    have h1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hp1).1
    have h2 : 1 ≤ p.2 := (Finset.mem_Icc.mp hp2).1
    exact Finset.mem_Icc.mpr ⟨by simpa using Nat.mul_le_mul h1 h2, hpT⟩
  have hfiber_sum : ∀ s ∈ Icc 1 t,
      (∑ p ∈ S.filter (fun p : ℕ × ℕ => p.1 * p.2 = s), (a p.1 : ℂ))
      = ∑ m ∈ s.divisors, (a m : ℂ) := by
    intro s hs
    have hsI := Finset.mem_Icc.mp hs
    have hs0 : s ≠ 0 := by omega
    let Df : Finset ℕ := s.divisors.filter (fun m => m ≤ U)
    have hbij : (∑ p ∈ S.filter (fun p : ℕ × ℕ => p.1 * p.2 = s), (a p.1 : ℂ))
        = ∑ m ∈ Df, (a m : ℂ) := by
      refine Finset.sum_bij (fun (p : ℕ × ℕ) _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpS := Finset.mem_filter.mp hp'.1
        have hpI := Finset.mem_product.mp hpS.1
        have hp1 : 1 ≤ p.1 := (Finset.mem_Icc.mp hpI.1).1
        have hpU : p.1 ≤ U := (Finset.mem_Icc.mp hpI.1).2
        have hdiv : p.1 ∣ s := ⟨p.2, hp'.2.symm⟩
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, hs0⟩, hpU⟩
      · intro p hp q hq hpq
        have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        have hpS := Finset.mem_filter.mp hp'.1
        have hpI := Finset.mem_product.mp hpS.1
        have hp1pos : 0 < p.1 := (Finset.mem_Icc.mp hpI.1).1
        have heq : p.1 * p.2 = p.1 * q.2 := by rw [hp'.2, hpq, hq'.2]
        exact Prod.ext hpq (Nat.mul_left_cancel hp1pos heq)
      · intro m hm
        have hmf := Finset.mem_filter.mp hm
        have hmd := Nat.mem_divisors.mp hmf.1
        have hmpos : 0 < m := Nat.pos_of_mem_divisors hmf.1
        let n := s / m
        have hmn : m * n = s := Nat.mul_div_cancel' hmd.1
        have hnpos : 0 < n := by
          by_contra hn
          have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
          rw [hn0, mul_zero] at hmn
          exact hs0 hmn.symm
        have hnle : n ≤ t := by
          have hns : n ≤ s := by
            calc n = s / m := rfl
              _ ≤ s := Nat.div_le_self s m
          omega
        refine ⟨(m, n), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨?_, hmn⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmf.2⟩,
          Finset.mem_Icc.mpr ⟨hnpos, hnle⟩⟩, ?_⟩
        simpa [hmn] using hsI.2
      · intro p _
        rfl
    have hext : (∑ m ∈ Df, (a m : ℂ)) = ∑ m ∈ s.divisors, (a m : ℂ) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro m hm hmNot
      have hgt : U < m := by
        by_contra hle
        exact hmNot (Finset.mem_filter.mpr ⟨hm, by omega⟩)
      simp [haU m hgt]
    rw [hbij, hext]
  have hfiber := Finset.sum_fiberwise_of_maps_to (s := S)
    (f := fun p : ℕ × ℕ => (a p.1 : ℂ) * H (p.1 * p.2)) hmap
  rw [show (∑ m ∈ Icc 1 U, (a m : ℂ) * ∑ n ∈ Icc 1 (t / m),
        if ((m * n : ℕ) : ℤ) ≡ b [ZMOD K] ∧
            (d : ℤ) ∣ ((m * n : ℕ) : ℤ) - 1 then eC ((ξ / (K : ℝ)) * ((m * n : ℕ) : ℝ)) else 0)
      = ∑ p ∈ S, (a p.1 : ℂ) * H (p.1 * p.2) from hL]
  rw [← hfiber]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hfs := hfiber_sum s hs
  calc
    ∑ p ∈ S.filter (fun p : ℕ × ℕ => p.1 * p.2 = s), (a p.1 : ℂ) * H (p.1 * p.2)
      = ∑ p ∈ S.filter (fun p : ℕ × ℕ => p.1 * p.2 = s), (a p.1 : ℂ) * H s := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
    _ = (∑ p ∈ S.filter (fun p : ℕ × ℕ => p.1 * p.2 = s), (a p.1 : ℂ)) * H s := by
      rw [Finset.sum_mul]
    _ = (∑ m ∈ s.divisors, (a m : ℂ)) * H s := by rw [hfs]
    _ = (∑ m ∈ s.divisors, (a m : ℂ)) *
        (if (s : ℤ) ≡ b [ZMOD K] ∧ (d : ℤ) ∣ (s : ℤ) - 1 then eC ((ξ / (K : ℝ)) * (s : ℝ)) else 0) := rfl


theorem recut977_abel_identity_m8v3q (w : ℕ → ℂ) {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Icc 1 T, w t * ((Real.log (t : ℝ) : ℝ) : ℂ)) =
      (∑ s ∈ Icc 1 T, w s) * ((Real.log (T : ℝ) : ℝ) : ℂ) -
      ∑ t ∈ Icc 1 (T - 1), (∑ s ∈ Icc 1 t, w s) *
        (((Real.log (((t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (t : ℝ) : ℝ) : ℂ)) := by
  have hIcc_succ : ∀ (f : ℕ → ℂ) (n : ℕ),
      (∑ t ∈ Icc 1 (n + 1), f t) = (∑ t ∈ Icc 1 n, f t) + f (n + 1) := by
    intro f n
    exact Finset.sum_Icc_succ_top (by omega) f
  induction T with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp [Real.log_one]
    · have hn1 : 1 ≤ n := by omega
      have ih' := ih hn1
      let Sfun : ℕ → ℂ := fun t => (∑ s ∈ Icc 1 t, w s) *
        (((Real.log (((t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (t : ℝ) : ℝ) : ℂ))
      have htop_w := hIcc_succ (fun t => w t * ((Real.log (t : ℝ) : ℝ) : ℂ)) n
      have htop_A := hIcc_succ (fun s => w s) n
      have hstepS : (∑ t ∈ Icc 1 n, Sfun t) =
          (∑ t ∈ Icc 1 (n - 1), Sfun t) + Sfun n := by
        have := hIcc_succ Sfun (n - 1)
        rw [show n - 1 + 1 = n by omega] at this
        exact this
      rw [htop_w, ih', htop_A]
      change (∑ s ∈ Icc 1 n, w s) * ((Real.log (n : ℝ) : ℝ) : ℂ) -
          ∑ t ∈ Icc 1 (n - 1), Sfun t + w (n + 1) * ((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) =
        (∑ s ∈ Icc 1 n, w s + w (n + 1)) * ((Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) -
          ∑ t ∈ Icc 1 n, Sfun t
      rw [hstepS]
      dsimp only [Sfun]
      ring


theorem recut977_abel_family_bound_m8v3q {ι : Type*} (s : Finset ι)
    (w : ι → ℕ → ℂ) {T : ℕ} (hT : 1 ≤ T) {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ t, t ≤ T → ∑ i ∈ s, ‖∑ k ∈ Icc 1 t, w i k‖ ≤ M) :
    ∑ i ∈ s, ‖∑ k ∈ Icc 1 T, w i k * ((Real.log (k : ℝ) : ℝ) : ℂ)‖
      ≤ 2 * M * Real.log (T : ℝ) := by
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlogT : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT1
  have hIcc_succ : ∀ (f : ℕ → ℂ) (n : ℕ),
      (∑ t ∈ Icc 1 (n + 1), f t) = (∑ t ∈ Icc 1 n, f t) + f (n + 1) := by
    intro f n
    exact Finset.sum_Icc_succ_top (by omega) f
  have hIcc_succR : ∀ (f : ℕ → ℝ) (n : ℕ),
      (∑ t ∈ Icc 1 (n + 1), f t) = (∑ t ∈ Icc 1 n, f t) + f (n + 1) := by
    intro f n
    exact Finset.sum_Icc_succ_top (by omega) f
  have htel : ∀ n : ℕ, (∑ t ∈ Icc 1 n, (Real.log (((t + 1 : ℕ) : ℝ)) - Real.log (t : ℝ)))
      = Real.log (((n + 1 : ℕ) : ℝ)) - Real.log (1 : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ihk =>
      rw [hIcc_succR (fun t : ℕ => (Real.log (((t + 1 : ℕ) : ℝ)) - Real.log (t : ℝ))) k]
      rw [ihk]
      ring
  have hΔnonneg : ∀ t : ℕ, 1 ≤ t →
      0 ≤ Real.log (((t + 1 : ℕ) : ℝ)) - Real.log (t : ℝ) := by
    intro t ht
    apply sub_nonneg.mpr
    apply Real.log_le_log (by exact_mod_cast (show 0 < t by omega))
    push_cast
    linarith
  have hterm1 : ∑ i ∈ s, ‖(∑ k ∈ Icc 1 T, w i k) * ((Real.log (T : ℝ) : ℝ) : ℂ)‖
      ≤ M * Real.log (T : ℝ) := by
    have h1 : ∀ i ∈ s, ‖(∑ k ∈ Icc 1 T, w i k) * ((Real.log (T : ℝ) : ℝ) : ℂ)‖
        = ‖∑ k ∈ Icc 1 T, w i k‖ * Real.log (T : ℝ) := by
      intro i _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlogT]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hw T le_rfl) hlogT
  have hterm2 : ∑ i ∈ s, ‖∑ t ∈ Icc 1 (T - 1), (∑ k ∈ Icc 1 t, w i k) *
        (((Real.log (((t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (t : ℝ) : ℝ) : ℂ))‖
      ≤ M * Real.log (T : ℝ) := by
    calc
      ∑ i ∈ s, ‖∑ t ∈ Icc 1 (T - 1), (∑ k ∈ Icc 1 t, w i k) *
          (((Real.log (((t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (t : ℝ) : ℝ) : ℂ))‖
        ≤ ∑ i ∈ s, ∑ t ∈ Icc 1 (T - 1), ‖(∑ k ∈ Icc 1 t, w i k) *
          (((Real.log (((t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (t : ℝ) : ℝ) : ℂ))‖ :=
        Finset.sum_le_sum fun i _ => norm_sum_le _ _
      _ = ∑ t ∈ Icc 1 (T - 1), ∑ i ∈ s, ‖(∑ k ∈ Icc 1 t, w i k) *
          (((Real.log (((t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (t : ℝ) : ℝ) : ℂ))‖ :=
        Finset.sum_comm
      _ = ∑ t ∈ Icc 1 (T - 1), (∑ i ∈ s, ‖∑ k ∈ Icc 1 t, w i k‖) *
            (Real.log (((t + 1 : ℕ) : ℝ)) - Real.log (t : ℝ)) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have htI := Finset.mem_Icc.mp ht
        have hΔ := hΔnonneg t htI.1
        have hrewrite : ∀ i ∈ s, ‖(∑ k ∈ Icc 1 t, w i k) *
            (((Real.log (((t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (t : ℝ) : ℝ) : ℂ))‖
            = ‖∑ k ∈ Icc 1 t, w i k‖ *
              (Real.log (((t + 1 : ℕ) : ℝ)) - Real.log (t : ℝ)) := by
          intro i _
          rw [norm_mul]
          have hcast : ((Real.log (((t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) -
              ((Real.log (t : ℝ) : ℝ) : ℂ) =
              ((Real.log (((t + 1 : ℕ) : ℝ)) - Real.log (t : ℝ) : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΔ]
        rw [Finset.sum_congr rfl hrewrite, ← Finset.sum_mul]
      _ ≤ ∑ t ∈ Icc 1 (T - 1), M * (Real.log (((t + 1 : ℕ) : ℝ)) - Real.log (t : ℝ)) := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htI := Finset.mem_Icc.mp ht
        have htT : t ≤ T := by omega
        have hΔ := hΔnonneg t htI.1
        exact mul_le_mul_of_nonneg_right (hw t htT) hΔ
      _ = M * Real.log (T : ℝ) := by
        rw [← Finset.mul_sum]
        have h := htel (T - 1)
        rw [show T - 1 + 1 = T by omega, Real.log_one, sub_zero] at h
        rw [h]
  calc
    ∑ i ∈ s, ‖∑ k ∈ Icc 1 T, w i k * ((Real.log (k : ℝ) : ℝ) : ℂ)‖
      ≤ ∑ i ∈ s, (‖(∑ k ∈ Icc 1 T, w i k) * ((Real.log (T : ℝ) : ℝ) : ℂ)‖ +
          ‖∑ t ∈ Icc 1 (T - 1), (∑ k ∈ Icc 1 t, w i k) *
            (((Real.log (((t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (t : ℝ) : ℝ) : ℂ))‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [recut977_abel_identity_m8v3q (w i) hT]
        exact norm_sub_le _ _
      _ = (∑ i ∈ s, ‖(∑ k ∈ Icc 1 T, w i k) * ((Real.log (T : ℝ) : ℝ) : ℂ)‖) +
          ∑ i ∈ s, ‖∑ t ∈ Icc 1 (T - 1), (∑ k ∈ Icc 1 t, w i k) *
            (((Real.log (((t + 1 : ℕ) : ℝ)) : ℝ) : ℂ) - ((Real.log (t : ℝ) : ℝ) : ℂ))‖ :=
        Finset.sum_add_distrib
      _ ≤ M * Real.log (T : ℝ) + M * Real.log (T : ℝ) := add_le_add hterm1 hterm2
      _ = 2 * M * Real.log (T : ℝ) := by ring


theorem recut977_Icc_sub_Icc_eq_Ioc_m8v3q (f : ℕ → ℂ) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ s ∈ Icc a c, f s) - ∑ s ∈ Icc a b, f s = ∑ s ∈ Ioc b c, f s := by
  have hdisj : Disjoint (Icc a b) (Ioc b c) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_Icc] at hx
    simp only [Finset.mem_Ioc] at hx'
    omega
  have hunion : Icc a c = Icc a b ∪ Ioc b c := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  rw [hunion, Finset.sum_union hdisj]
  ring


theorem recut977_reduced_coprime_m8v3q {a : ℤ} {q v : ℕ} (hq : 0 < q)
    (ha : IsCoprime a (q : ℤ)) :
    IsCoprime (((v / Nat.gcd q v : ℕ) : ℤ) * a) ((q / Nat.gcd q v : ℕ) : ℤ) := by
  let g := Nat.gcd q v
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left v hq
  have hcop_vq_nat : Nat.Coprime (v / g) (q / g) := by
    have h := Nat.coprime_div_gcd_div_gcd (m := v) (n := q)
      (by rw [Nat.gcd_comm]; exact hgpos)
    simpa [g, Nat.gcd_comm] using h
  have hcop_vq : IsCoprime (((v / g : ℕ) : ℤ)) (((q / g : ℕ) : ℤ)) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop_vq_nat
  have hcop_aq_nat : Nat.Coprime a.natAbs (q / g) := by
    have hqnat : Nat.Coprime a.natAbs q := (Int.isCoprime_iff_nat_coprime).mp ha
    have hqdvd : (q / g) ∣ q := by
      refine ⟨g, ?_⟩
      dsimp only [g]
      rw [Nat.div_mul_cancel (Nat.gcd_dvd_left q v)]
    exact hqnat.of_dvd_right hqdvd
  have hcop_aq : IsCoprime a (((q / g : ℕ) : ℤ)) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
    exact hcop_aq_nat
  exact hcop_vq.mul_left hcop_aq


theorem recut977_coeff_mass_le_m8v3q {X U : ℕ} (hX8 : 8 ≤ X)
    (hlogX2 : 2 ≤ Real.log (X : ℝ))
    (hUleX : U ≤ X) (a : ℕ → ℝ) (ha : ∀ m, |a m| ≤ (((Nat.divisors m).card : ℝ) ^ 2 * (1 + Real.log (m : ℝ)))) :
    (∑ m ∈ Icc 1 U, |a m| / (m : ℝ)) ≤
      2 * Real.log (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 4 := by
  have hX0 : (0 : ℝ) < (X : ℝ) := by
    exact_mod_cast (show 0 < X by omega)
  have hlogXpos : 0 < Real.log (X : ℝ) := by linarith
  have hDH := recut977_divisor_moment_le_m8v3q 2 U
  have hDH4 : (∑ n ∈ Icc 1 U, (n.divisors.card : ℝ) ^ 2 / (n : ℝ)) ≤
      (1 + Real.log (U : ℝ)) ^ 4 := by
    simpa using hDH
  have hlogU : Real.log (U : ℝ) ≤ Real.log (X : ℝ) := by
    rcases Nat.eq_zero_or_pos U with rfl | hUpos
    · simp only [Nat.cast_zero, Real.log_zero]
      linarith [hlogX2]
    · apply Real.log_le_log (by exact_mod_cast hUpos)
      exact_mod_cast hUleX
  have hsum_le : (∑ m ∈ Icc 1 U, |a m| / (m : ℝ)) ≤
      ∑ m ∈ Icc 1 U, (2 * Real.log (X : ℝ)) * ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) := by
    refine Finset.sum_le_sum fun m hm => ?_
    have hmI := Finset.mem_Icc.mp hm
    have hmpos : 0 < m := hmI.1
    have hmX : (m : ℝ) ≤ (X : ℝ) := by exact_mod_cast (hmI.2.trans hUleX)
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (X : ℝ) :=
      Real.log_le_log (by exact_mod_cast hmpos) hmX
    have hcoef := ha m
    have h1log : 1 + Real.log (m : ℝ) ≤ 2 * Real.log (X : ℝ) := by linarith
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
    calc
      |a m| / (m : ℝ) ≤ (((Nat.divisors m).card : ℝ) ^ 2 * (1 + Real.log (m : ℝ))) / (m : ℝ) :=
        div_le_div_of_nonneg_right hcoef hmR.le
      _ = ((m.divisors.card : ℝ) ^ 2 * (1 + Real.log (m : ℝ))) / (m : ℝ) := rfl
      _ ≤ ((m.divisors.card : ℝ) ^ 2 * (2 * Real.log (X : ℝ))) / (m : ℝ) := by
        apply div_le_div_of_nonneg_right _ hmR.le
        exact mul_le_mul_of_nonneg_left h1log (sq_nonneg _)
      _ = (2 * Real.log (X : ℝ)) * ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) := by ring
  calc
    ∑ m ∈ Icc 1 U, |a m| / (m : ℝ)
      ≤ ∑ m ∈ Icc 1 U, (2 * Real.log (X : ℝ)) *
          ((m.divisors.card : ℝ) ^ 2 / (m : ℝ)) := hsum_le
    _ = (2 * Real.log (X : ℝ)) *
          ∑ m ∈ Icc 1 U, (m.divisors.card : ℝ) ^ 2 / (m : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (2 * Real.log (X : ℝ)) * (1 + Real.log (U : ℝ)) ^ 4 := by
      exact mul_le_mul_of_nonneg_left hDH4 (by positivity)
    _ ≤ (2 * Real.log (X : ℝ)) * (1 + Real.log (X : ℝ)) ^ 4 := by
      have hpow := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 + Real.log (U : ℝ))
        (by linarith : 1 + Real.log (U : ℝ) ≤ 1 + Real.log (X : ℝ)) 4
      exact mul_le_mul_of_nonneg_left hpow (by positivity)


theorem recut977_adapted_approx_m8v3q {W : ℤ} {N Q X A B : ℕ} {α : ℝ}
    (hW : 0 < W) (hX : 0 < X) (hQX : Q * X ≤ N) (hN : 0 < N)
    (hfreq : FreqAdapted false α W N A B Q) :
    ∃ a : ℤ, ∃ q : ℕ, 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
      (q : ℝ) ≤ N / Real.log N ^ (100 * B) ∧
      |-(Q : ℝ) * α - ((Q : ℝ) * W) * a / q| ≤
        (W : ℝ) * Real.log N ^ (100 * B) / ((q : ℝ) * X) ∧
      Real.log N ^ A / (W : ℝ) ^ 2 ≤
        (q : ℝ) / (q.gcd ((Q * W.natAbs) ^ 2) : ℝ) := by
  obtain ⟨a, q, ε, he, hcop, hq, hqN, hε, hminor⟩ := hfreq
  simp only [Bool.false_eq_true, ite_false] at hminor
  have hWn : 0 < W.natAbs := Int.natAbs_pos.mpr hW.ne'
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  refine ⟨-a, q, hq, (IsCoprime.neg_left_iff a (q : ℤ)).mpr hcop, hqN, ?_, ?_⟩
  · have hphase : -(Q : ℝ) * α - ((Q : ℝ) * W) * ((-a : ℤ) : ℝ) / q = -(Q : ℝ) * ε := by
      rw [he, Int.cast_neg]
      ring
    rw [hphase, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg Q)]
    have hε' : |ε| ≤ Real.log N ^ (100 * B) * (W : ℝ) / ((q : ℝ) * N) := by
      simpa only [Nat.cast_mul] using hε
    refine (mul_le_mul_of_nonneg_left hε' (Nat.cast_nonneg Q)).trans ?_
    have hQXR : (Q : ℝ) * (X : ℝ) ≤ N := by exact_mod_cast hQX
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hQXR (pow_nonneg hlog (100 * B))]
  · have hcast : (W.natAbs : ℝ) = W := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hW.le)
    rw [← hcast]
    exact (div_le_div_of_nonneg_right hminor (by positivity)).trans
      (typeII_reduced_denominator_lower hq hWn)


/-- Outside the tight rational-approximation range of Lemma 8.2,
the additive phase can be replaced by the rational phase with the error from page 42. -/
theorem recut977_rational_phase_or_perturbation_m8v3q {K X L : ℝ} (hK : 0 < K) (hX : 0 < X)
    (hL : 0 ≤ L) {q : ℕ} (hq : 0 < q) (a : ℤ) (ξ : ℝ)
    (hApprox : |ξ - (a : ℝ) / q| ≤ L / ((q : ℝ) * X)) :
    |ξ - (a : ℝ) / q| ≤ 1 / (K * (q : ℝ)) ^ 2 ∨
      ∀ z : ℝ, 0 ≤ z → z ≤ 3 * K * X →
        ‖eC (ξ * z) - eC ((a : ℝ) / q * z)‖ ≤ 6 * Real.pi * K ^ 3 * L ^ 2 / X := by
  by_cases htight : |ξ - (a : ℝ) / q| ≤ 1 / (K * (q : ℝ)) ^ 2
  · exact Or.inl htight
  refine Or.inr fun z hz hzu => ?_
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hbad := (div_lt_div_iff₀ (by positivity : 0 < (K * (q : ℝ)) ^ 2)
    (mul_pos hq' hX)).mp ((lt_of_not_ge htight).trans_le hApprox)
  have hscale : X ≤ K ^ 2 * (q : ℝ) * L := by
    apply le_of_mul_le_mul_right _ hq'
    nlinarith only [hbad]
  have hrecip : 1 / (q : ℝ) ≤ K ^ 2 * L / X := by
    apply (div_le_div_iff₀ hq' hX).mpr
    calc
      1 * X = X := one_mul _
      _ ≤ K ^ 2 * (q : ℝ) * L := hscale
      _ = _ := by ring
  let f := ξ - (a : ℝ) / q
  have hphase : eC (ξ * z) - eC ((a : ℝ) / q * z) =
      eC ((a : ℝ) / q * z) * (eC (f * z) - 1) := by
    rw [mul_sub, mul_one, ← recut977_eC_add_m8v3q]
    congr 1
    apply congrArg eC
    dsimp only [f]
    ring
  have hexp : eC (f * z) =
      Complex.exp (Complex.I * (↑(2 * Real.pi * (f * z)) : ℂ)) := by
    unfold eC
    apply congrArg Complex.exp
    push_cast
    ring
  rw [hphase, norm_mul, eC_norm, one_mul, hexp]
  calc
    _ ≤ |2 * Real.pi * (f * z)| := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * (|f| * z) := by
      rw [abs_mul, abs_mul f, abs_of_nonneg hz, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    _ ≤ 2 * Real.pi * (L / ((q : ℝ) * X) * (3 * K * X)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hApprox hzu hz (by positivity)) (by positivity)
    _ = 6 * Real.pi * K * L * (1 / (q : ℝ)) := by field_simp; ring
    _ ≤ 6 * Real.pi * K * L * (K ^ 2 * L / X) :=
      mul_le_mul_of_nonneg_left hrecip (by positivity)
    _ = _ := by ring

/-- The adapted frequency supplies the same numerator and denominator in both alternatives. -/
theorem recut977_phase_dichotomy_m8v3q {W : ℤ} {N Q X A B : ℕ} {α : ℝ}
    (hW : 0 < W) (hQ : 1 ≤ Q) (hX : 0 < X) (hQX : Q * X ≤ N) (hN : 0 < N)
    (hfreq : FreqAdapted false α W N A B Q) :
    let K : ℝ := (Q : ℝ) * W
    let L : ℝ := Real.log N ^ (100 * B)
    ∃ a : ℤ, ∃ q : ℕ, 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
      (q : ℝ) ≤ N / L ∧
      Real.log N ^ A / (W : ℝ) ^ 2 ≤ (q : ℝ) / (q.gcd ((Q * W.natAbs) ^ 2) : ℝ) ∧
      (|-(α / (W : ℝ)) - (a : ℝ) / q| ≤ 1 / (K * (q : ℝ)) ^ 2 ∨
        ∀ z : ℝ, 0 ≤ z → z ≤ 3 * K * X →
          ‖eC (-(α / (W : ℝ)) * z) - eC ((a : ℝ) / q * z)‖ ≤
            6 * Real.pi * K ^ 3 * L ^ 2 / X) := by
  intro K L
  obtain ⟨a, q, hq, hcop, hqN, hξ, hminor⟩ := recut977_adapted_approx_m8v3q hW hX hQX hN hfreq
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQpos := zero_lt_one.trans_le hQr
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hK : 0 < K := mul_pos hQpos hWr
  have hL : 0 ≤ L := pow_nonneg (Real.log_nonneg (by exact_mod_cast hN)) _
  have hWK : (W : ℝ) ≤ K := by
    exact le_mul_of_one_le_left hWr.le hQr
  have heq : |-(α / (W : ℝ)) - (a : ℝ) / q| =
      |-(Q : ℝ) * α - K * a / q| / K := by
    calc
      _ = |(-(Q : ℝ) * α - K * a / q) / K| := by
        apply congrArg abs
        dsimp only [K]
        field_simp
      _ = _ := by rw [abs_div, abs_of_pos hK]
  refine ⟨a, q, hq, hcop, hqN, hminor, recut977_rational_phase_or_perturbation_m8v3q hK hXr hL hq a
    (-(α / (W : ℝ))) ?_⟩
  rw [heq]
  refine (div_le_div_of_nonneg_right hξ hK.le).trans ?_
  change (W : ℝ) * L / ((q : ℝ) * X) / K ≤ L / ((q : ℝ) * X)
  rw [div_div]
  calc
    _ ≤ K * L / ((q : ℝ) * X * K) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hWK hL) (by positivity)
    _ = _ := by field_simp



end LeanLab.Teravainen2016.P06
