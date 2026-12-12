/-
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.RestrictedFourierEnergy

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- In the main arc the short geometric sum has norm at least half its
length. Squaring gives a nonnegative majorant for the near rational pairs
in Green and Tao, page 157, display 4.5. -/
theorem main_arc_sum_lower (L : ℕ) (x : ℝ) (hx : L * distInt x ≤ 1 / 16) :
    (L : ℝ) / 2 ≤ ‖∑ k ∈ range L, eC (-((k : ℝ) * x))‖ := by
  have hd : 0 ≤ distInt x := abs_nonneg _
  have hterm (k : ℕ) (hk : k ∈ range L) : 1 / 2 ≤ (eC (-((k : ℝ) * x))).re := by
    have hr := round_le ((k : ℝ) * x) ((k : ℤ) * round x)
    have hdist : distInt ((k : ℝ) * x) ≤ 1 / 16 := calc
      _ ≤ |(k : ℝ) * x - ((k : ℤ) * round x : ℤ)| := hr
      _ = k * distInt x := by push_cast; rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; rfl
      _ ≤ L * distInt x := mul_le_mul_of_nonneg_right (by exact_mod_cast (mem_range.mp hk).le) hd
      _ ≤ _ := hx
    have hbound : ‖1 - eC (-((k : ℝ) * x))‖ ≤ 1 / 2 := calc
      _ ≤ 2 * Real.pi * distInt ((k : ℝ) * x) := eC_neg_error _
      _ ≤ 2 * 4 * (1 / 16 : ℝ) := mul_le_mul
        (by linarith [Real.pi_lt_four]) hdist (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
    have h := (Complex.re_le_norm (1 - eC (-((k : ℝ) * x)))).trans hbound
    simp only [Complex.sub_re, Complex.one_re] at h
    linarith
  calc
    _ = ∑ _k ∈ range L, (1 / 2 : ℝ) := by simp; ring
    _ ≤ _ := sum_le_sum hterm
    _ = (∑ k ∈ range L, eC (-((k : ℝ) * x))).re := (Complex.re_sum _ _).symm
    _ ≤ _ := Complex.re_le_norm _

/-- Summing the rational phases over the full numerator range selects exactly
the frequencies divisible by q. The two frequency variables give a squared
norm. Green and Tao, page 157, in the passage to display 4.6. -/
theorem rational_pair_character_identity (M q : ℕ) (hq : q ≠ 0) (B : Finset ℕ) (s j : ℤ) :
    ∑ x ∈ B, ∑ y ∈ B, ∑ a ∈ range q,
      eC ((s : ℝ) * (((y : ℝ) - x - j) / M - a / (q : ℝ))) =
    if (q : ℤ) ∣ s then (q : ℂ) * eC (-((s : ℝ) * j / M)) *
      ((‖∑ x ∈ B, eC ((s : ℝ) * x / M)‖^2 : ℝ) : ℂ) else 0 := by
  let g := fun x : ℕ => eC ((s : ℝ) * x / M)
  let c := eC (-((s : ℝ) * j / M))
  let t := fun a : ℕ => eC ((a : ℝ) * ((-s : ℤ) : ℝ) / q)
  have hterm (x y a : ℕ) :
      eC ((s : ℝ) * (((y : ℝ) - x - j) / M - a / (q : ℝ))) =
        (starRingEnd ℂ (g x) * g y * c) * t a := by
    dsimp [g, c, t]
    rw [lss_eC_conj, ← efs_eC_add, ← efs_eC_add, ← efs_eC_add]
    congr 1
    push_cast
    ring
  have hsum : (∑ x ∈ B, ∑ y ∈ B, ∑ a ∈ range q,
      (starRingEnd ℂ (g x) * g y * c) * t a) =
        (starRingEnd ℂ (∑ x ∈ B, g x) * (∑ y ∈ B, g y) * c) * (∑ a ∈ range q, t a) := by
    rw [map_sum, sum_mul_sum]
    simp only [sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]; arg 2; ext x; rw [sum_comm]
  simp_rw [hterm]
  rw [hsum, show ∑ a ∈ range q, t a = _ from efs_orth q hq (-s)]
  simp only [Int.dvd_neg]
  split_ifs
  · rw [mul_comm (starRingEnd ℂ _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp [c,g]
    ring
  · rw [mul_zero]

/-- Orthogonality bounds the sum of the short geometric kernels at denominator
q by Fourier energies at differences divisible by q. The bound is uniform in
the shift j. Green and Tao, pages 157 and 158, displays 4.5 and 4.6. -/
theorem rational_pair_kernel_bound (M q L : ℕ) (hq : q ≠ 0) (B : Finset ℕ) (j : ℤ) :
    ∑ x ∈ B, ∑ y ∈ B, ∑ a ∈ range q,
      ‖∑ k ∈ range L, eC (-((k : ℝ) * (((y : ℝ) - x - j) / M - a / q)))‖^2 ≤
    ∑ k ∈ range L, ∑ l ∈ range L, if (q : ℤ) ∣ ((l : ℤ) - k) then
      q * ‖∑ x ∈ B, eC ((((l : ℤ) - k : ℤ) : ℝ) * x / M)‖^2 else 0 := by
  let T := fun (x y a : ℕ) => ((y : ℝ) - x - j) / M - a / q
  have square (θ : ℝ) :
      ((‖∑ k ∈ range L, eC (-((k : ℝ) * θ))‖^2 : ℝ) : ℂ) =
        ∑ k ∈ range L, ∑ l ∈ range L, eC ((((l : ℤ) - k : ℤ) : ℝ) * θ) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, sum_mul_sum]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    rw [lss_eC_conj, neg_neg, ← efs_eC_add]
    congr 1
    push_cast
    ring
  have pull (A : Finset ℕ) (f : ℕ → ℕ → ℕ → ℂ) :
      (∑ a ∈ A, ∑ k ∈ range L, ∑ l ∈ range L, f a k l) =
        ∑ k ∈ range L, ∑ l ∈ range L, ∑ a ∈ A, f a k l := by
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
  let V := fun s : ℤ => ((‖∑ x ∈ B, eC ((s : ℝ) * x / M)‖^2 : ℝ) : ℂ)
  let c := fun s : ℤ => eC (-((s : ℝ) * j / M))
  have hsum : ((∑ x ∈ B, ∑ y ∈ B, ∑ a ∈ range q,
      ‖∑ k ∈ range L, eC (-((k : ℝ) * T x y a))‖^2 : ℝ) : ℂ) =
      ∑ k ∈ range L, ∑ l ∈ range L,
        if (q : ℤ) ∣ ((l : ℤ)-k) then (q : ℂ) * c (l-k) * V (l-k) else 0 := by
    simp only [Complex.ofReal_sum, square]
    simp_rw [pull (range q), pull B]
    exact sum_congr rfl (fun k _ => sum_congr rfl (fun l _ =>
      rational_pair_character_identity M q hq B (l-k) j))
  have hr := congrArg Complex.re hsum
  simp only [Complex.ofReal_re, Complex.re_sum] at hr
  rw [show (∑ x ∈ B, ∑ y ∈ B, ∑ a ∈ range q,
    ‖∑ k ∈ range L, eC (-((k : ℝ) * T x y a))‖^2) = _ from hr]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro l _
  split_ifs
  · simpa [V, c, norm_mul, eC_norm, Complex.norm_real, Real.norm_eq_abs] using Complex.re_le_norm ((q : ℂ) * c (l-k) * V (l-k))
  · simp

/-- For each fixed index, a positive distance from it occurs at most twice.
This bounds the repeated differences in the short Fourier kernel of
Green and Tao, display 4.6. -/
theorem short_difference_sum_le {L M : ℕ} (hL : L ≤ M) (G : ℕ → ℝ) (hG : ∀ n, 0 ≤ G n) :
    ∑ k ∈ range L, ∑ l ∈ range L, G (((l : ℤ) - k).natAbs) ≤
      2 * L * (G 0 + ∑ n ∈ range M, G (n+1)) := by
  have row (k : ℕ) (hk : k ∈ range L) : ∑ l ∈ range L, G (((l : ℤ)-k).natAbs) ≤
      2 * ∑ n ∈ range (M+1), G n := by
    let D := fun l : ℕ => ((l : ℤ)-k).natAbs
    have hi {A : Finset ℕ} (hA : A ⊆ range L) (hinj : Set.InjOn D A) :
        ∑ l ∈ A, G (D l) ≤ ∑ n ∈ range (M+1), G n := by
      apply sum_le_sum_of_injOn D hinj
      · intro u hu
        obtain ⟨l, hl, rfl⟩ := mem_image.mp hu
        have := mem_range.mp (hA hl)
        have := mem_range.mp hk
        apply mem_range.mpr
        dsimp [D]
        omega
      · intro l _; exact le_rfl
      · intro n _ _; exact hG n
    rw [← sum_filter_add_sum_filter_not (range L) (fun l => l ≤ k)]
    rw [two_mul]
    apply add_le_add
    · apply hi (filter_subset _ _)
      intro x hx y hy he
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      dsimp [D] at he
      omega
    · apply hi (filter_subset _ _)
      intro x hx y hy he
      have := (mem_filter.mp hx).2
      have := (mem_filter.mp hy).2
      dsimp [D] at he
      omega
  calc
    _ ≤ ∑ _k ∈ range L, 2 * ∑ n ∈ range (M+1), G n := sum_le_sum row
    _ = _ := by rw [sum_range_succ' G]; simp; ring

/-- The small denominator kernel sum is controlled by the restricted divisor
moment, uniformly in the integer shift. Green and Tao, displays 4.5 and 4.6. -/
theorem small_denominator_kernel_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ M L : ℕ, 1 ≤ M → L ≤ M → ∀ B : Finset ℕ,
      B ⊆ range M → B.card^2 ≤ M → ∀ j : ℤ,
      (∑ q ∈ Icc 1 B.card, (q : ℝ)⁻¹ * ∑ x ∈ B, ∑ y ∈ B, ∑ a ∈ range q,
        ‖∑ k ∈ range L, eC (-((k : ℝ) * (((y : ℝ)-x-j) / M - a/q)))‖^2) ≤
          K * L * M * (B.card : ℝ)^(1+ε) := by
  obtain ⟨C, hC, H⟩ := restricted_divisor_fourier_energy hε
  refine ⟨2*(1+C), by positivity, ?_⟩
  intro M L hM hL B hB hsize j
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp [Real.zero_rpow (show 1 + ε ≠ 0 by linarith)]
  let E := fun n : ℕ => ‖∑ x ∈ B, eC (-((x : ℝ) * n / M))‖^2
  let G := fun n : ℕ => (((Icc 1 B.card).filter (fun q => q ∣ n)).card : ℝ) * E n
  have evenE (s : ℤ) : ‖∑ x ∈ B, eC ((s : ℝ) * x / M)‖^2 = E s.natAbs := by
    cases s with
    | ofNat n =>
      have hc : ∑ x ∈ B, eC ((n : ℝ)*x/M) =
          (starRingEnd ℂ) (∑ x ∈ B, eC (-((x : ℝ)*n/M))) := by
        rw [map_sum]
        apply sum_congr rfl
        intro x _
        rw [lss_eC_conj, neg_neg, mul_comm]
      change ‖∑ x ∈ B, eC ((n : ℝ)*x/M)‖^2 = _
      rw [hc, Complex.norm_conj]
      rfl
    | negSucc n =>
      have eq (x : ℕ) : (Int.negSucc n : ℝ)*x/M = -((x : ℝ)*(n+1)/M) := by
        rw [Int.cast_negSucc]; push_cast; ring
      simp only [eq, E, Int.natAbs_negSucc, Nat.cast_succ]
  let F := fun (q k l : ℕ) => if (q : ℤ) ∣ ((l : ℤ)-k) then
    q * ‖∑ x ∈ B, eC ((((l : ℤ)-k : ℤ) : ℝ)*x/M)‖^2 else 0
  have eval (k l : ℕ) : (∑ q ∈ Icc 1 B.card, (q : ℝ)⁻¹ * F q k l) =
      G (((l : ℤ)-k).natAbs) := by
    let s : ℤ := (l : ℤ)-k
    calc
      _ = ∑ q ∈ Icc 1 B.card, if q ∣ s.natAbs then E s.natAbs else 0 := by
        apply sum_congr rfl
        intro q hq
        have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by have := (mem_Icc.mp hq).1; omega)
        have hd : ((q : ℤ) ∣ s) ↔ q ∣ s.natAbs := Int.natCast_dvd
        change (q : ℝ)⁻¹ * (if (q : ℤ) ∣ s then _ else 0) = _
        by_cases h : (q : ℤ) ∣ s
        · rw [ite_eq_left h, ite_eq_left (hd.mp h), ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]
          exact evenE s
        · rw [ite_eq_right h, ite_eq_right (fun h' => h (hd.mpr h')), mul_zero]
      _ = _ := by rw [← sum_filter]; simp [G, s]
  have hn0 (n : ℕ) : 0 ≤ G n := by dsimp [G,E]; positivity
  have hfirst : G 0 ≤ (M : ℝ) * (B.card : ℝ)^(1+ε) := by
    have hs : (B.card : ℝ)^2 ≤ M := by exact_mod_cast hsize
    have hb1 : (1 : ℝ) ≤ B.card := by exact_mod_cast hne.card_pos
    have hbpow : (B.card : ℝ) ≤ (B.card : ℝ)^(1+ε) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hb1 (show 1 ≤ 1+ε by linarith)
    calc
      _ = (B.card : ℝ)^2 * B.card := by simp [G,E,eC]; ring
      _ ≤ _ := mul_le_mul hs hbpow (by positivity) (by positivity)
  have hrest : ∑ n ∈ range M, G (n+1) ≤ C * M * (B.card : ℝ)^(1+ε) := by
    simpa only [G,E,Nat.cast_add,Nat.cast_one,mul_comm] using H M hM B hB
  calc
    _ ≤ ∑ q ∈ Icc 1 B.card, (q : ℝ)⁻¹ * ∑ k ∈ range L, ∑ l ∈ range L, F q k l :=
      sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (rational_pair_kernel_bound M q L
        (Nat.ne_of_gt (mem_Icc.mp hq).1) B j) (by positivity)
    _ = ∑ k ∈ range L, ∑ l ∈ range L, G (((l : ℤ)-k).natAbs) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      exact sum_congr rfl (fun l _ => eval k l)
    _ ≤ _ := (short_difference_sum_le hL G hn0).trans (calc
      _ ≤ 2 * L * ((M : ℝ) * (B.card : ℝ)^(1+ε) + C * M * (B.card : ℝ)^(1+ε)) :=
        mul_le_mul_of_nonneg_left (add_le_add hfirst hrest) (by positivity)
      _ = _ := by ring)

/-- The weighted number of pairs near a rational with small denominator is
bounded uniformly in the shift. This is the finite kernel estimate of Green
and Tao, page 157, display 4.5, with all numerators allowed. -/
theorem small_denominator_near_pairs {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, 32 ≤ M → ∀ B : Finset ℕ,
      B ⊆ range M → B.card^2 ≤ M → ∀ j : ℤ,
      (∑ q ∈ Icc 1 B.card, (q : ℝ)⁻¹ * ∑ x ∈ B, ∑ y ∈ B, ∑ a ∈ range q,
        if distInt (((y : ℝ)-x-j)/M - a/q) ≤ 1/M then (1 : ℝ) else 0) ≤
        K * (B.card : ℝ)^(1+ε) := by
  obtain ⟨K, hK, H⟩ := small_denominator_kernel_sum hε
  refine ⟨128*K, by positivity, ?_⟩
  intro M hM B hB hsize j
  let L := M / 16
  have hL0 : 0 < L := by dsimp [L]; omega
  have hLR : 0 < (L : ℝ) := by exact_mod_cast hL0
  have hMR : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hsmall : 16 * (L : ℝ) ≤ M := by exact_mod_cast (show 16*L ≤ M by dsimp [L]; omega)
  have hbig : (M : ℝ) ≤ 32*L := by exact_mod_cast (show M ≤ 32*L by dsimp [L]; omega)
  let T := fun (x y q a : ℕ) => ((y : ℝ)-x-j)/M - a/q
  let S := fun θ : ℝ => ‖∑ k ∈ range L, eC (-((k : ℝ)*θ))‖^2
  have hpoint (θ : ℝ) : (if distInt θ ≤ 1/M then (1 : ℝ) else 0) ≤
      4/(L : ℝ)^2 * S θ := by
    split_ifs with h
    · have hnear : (L : ℝ)*distInt θ ≤ 1/16 := calc
        _ ≤ L * (1/(M : ℝ)) := mul_le_mul_of_nonneg_left h hLR.le
        _ = (L : ℝ)/M := by ring
        _ ≤ _ := (div_le_iff₀ hMR).mpr (by linarith)
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (L : ℝ)/2)
        (main_arc_sum_lower L θ hnear) 2
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hLR)]
      dsimp [S]
      nlinarith
    · dsimp [S]; positivity
  calc
    _ ≤ ∑ q ∈ Icc 1 B.card, (q : ℝ)⁻¹ * ∑ x ∈ B, ∑ y ∈ B, ∑ a ∈ range q,
          4/(L : ℝ)^2 * S (T x y q a) := by
      apply sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum (fun x _ => sum_le_sum (fun y _ => sum_le_sum (fun a _ => hpoint _)))
    _ = 4/(L : ℝ)^2 * (∑ q ∈ Icc 1 B.card, (q : ℝ)⁻¹ * ∑ x ∈ B, ∑ y ∈ B,
        ∑ a ∈ range q, S (T x y q a)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro q _
      simp_rw [← mul_sum]
      ring
    _ ≤ 4/(L : ℝ)^2 * (K*L*M*(B.card : ℝ)^(1+ε)) :=
      mul_le_mul_of_nonneg_left (H M L (by omega) (by dsimp [L]; omega) B hB hsize j) (by positivity)
    _ = (4*M/L)*(K*(B.card : ℝ)^(1+ε)) := by field_simp
    _ ≤ _ := by
      have h : 4*(M : ℝ)/L ≤ 128 := (div_le_iff₀ hLR).mpr (by linarith)
      calc
        _ ≤ 128 * (K * (B.card : ℝ)^(1+ε)) :=
          mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

/-- A pair within H grid spacings of a rational can be shifted by an integer
of absolute value at most H into the central grid spacing. The geometric
kernel then costs at most two divided by one plus the absolute shift. -/
theorem nearest_grid_shift {M H : ℕ} (hM : 0 < M) (θ : ℝ) (h : M * distInt θ ≤ H) :
    ∃ j ∈ Icc (-(H : ℤ)) (H : ℤ), distInt (θ - (j : ℝ)/M) ≤ 1/M ∧
      1 / max 1 (2 * M * distInt θ) ≤ 2 / (1 + |(j : ℝ)|) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  let v := (M : ℝ) * (θ - round θ)
  let j := round v
  have hv : |v| = M * distInt θ := by simp [v, distInt, abs_mul]
  have hj : |v - j| ≤ 1/2 := abs_sub_round v
  have habs : |(j : ℝ)| ≤ M * distInt θ + 1/2 := by
    calc
      _ = |v - (v-j)| := by ring_nf
      _ ≤ |v| + |v-j| := abs_sub _ _
      _ ≤ _ := by rw [hv]; linarith
  have hlt : |(j : ℝ)| < (H : ℝ) + 1 := by linarith
  have hlt' : |j| < (H : ℤ) + 1 := by exact_mod_cast hlt
  have hmem : j ∈ Icc (-(H : ℤ)) (H : ℤ) := mem_Icc.mpr (abs_le.mp (by omega : |j| ≤ H))
  refine ⟨j, hmem, ?_, ?_⟩
  · calc
      _ ≤ |θ - j/M - round θ| := round_le _ _
      _ = |v-(j : ℝ)|/M := by
        rw [show |v - (j : ℝ)|/M = |(v-j)/M| by rw [abs_div, abs_of_pos hm]]
        congr 1; dsimp [v]; field_simp; ring
      _ ≤ 1/M := div_le_div_of_nonneg_right (by linarith) hm.le
  · have h1 : (1 : ℝ) ≤ max 1 (2*M*distInt θ) := le_max_left _ _
    have h2 : 2*(M : ℝ)*distInt θ ≤ max 1 (2*M*distInt θ) := le_max_right _ _
    rw [div_le_div_iff₀ (by linarith : 0 < max 1 (2*(M : ℝ)*distInt θ)) (by positivity)]
    nlinarith

/-- The harmonic weights of the integer shifts cost arbitrarily little power
of their cutoff. Used to sum the shifted version of display 4.5. -/
theorem shift_harmonic_subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ H : ℕ, 1 ≤ H →
      ∑ j ∈ Icc (-(H : ℤ)) (H : ℤ), 2 / (1 + |(j : ℝ)|) ≤ K * (H : ℝ)^ε := by
  refine ⟨4*(1+2^ε/ε), by positivity, ?_⟩
  intro H hH
  let Z := Icc (-(H : ℤ)) (H : ℤ)
  let W := fun n : ℕ => 2/(1+(n : ℝ))
  have hpos (n : ℕ) : 0 ≤ W n := by dsimp [W]; positivity
  have half {S : Finset ℤ} (hS : S ⊆ Z) (hi : Set.InjOn Int.natAbs S) :
      ∑ j ∈ S, 2/(1+|(j : ℝ)|) ≤ ∑ n ∈ range (H+1), W n := by
    apply sum_le_sum_of_injOn Int.natAbs hi
    · intro n hn
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hS hj)
      apply mem_range.mpr; omega
    · intro j _
      simp [W]
    · intro n _ _; exact hpos n
  have hZ : ∑ j ∈ Z, 2/(1+|(j : ℝ)|) ≤ 2*∑ n ∈ range (H+1), W n := by
    rw [← sum_filter_add_sum_filter_not Z (fun j => 0 ≤ j), two_mul]
    apply add_le_add
    · apply half (filter_subset _ _)
      intro i hi j hj he
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      omega
    · apply half (filter_subset _ _)
      intro i hi j hj he
      have := (mem_filter.mp hi).2
      have := (mem_filter.mp hj).2
      omega
  have hsum : ∑ n ∈ range (H+1), W n = 2 * (harmonic (H+1) : ℝ) := by
    simp [W, harmonic, mul_sum, div_eq_mul_inv, add_comm]
  have hP := Real.one_le_rpow (show (1 : ℝ) ≤ H by exact_mod_cast hH) hε.le
  have hlog : Real.log (H+1 : ℕ) ≤ 2^ε * (H : ℝ)^ε/ε := calc
    _ ≤ ((H+1 : ℕ) : ℝ)^ε/ε := Real.log_le_rpow_div (by positivity) hε
    _ ≤ (2*(H : ℝ))^ε/ε := by gcongr; exact_mod_cast (show H+1 ≤ 2*H by omega)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity)]
  calc
    _ ≤ _ := hZ
    _ = 4*(harmonic (H+1) : ℝ) := by rw [hsum]; ring
    _ ≤ 4*(1+Real.log (H+1 : ℕ)) := by gcongr; exact harmonic_le_one_add_log _
    _ ≤ _ := by
      have h := add_le_add hP hlog
      calc
        _ ≤ 4*((H:ℝ)^ε + 2^ε*(H:ℝ)^ε/ε) := by linarith
        _ = _ := by ring

end LeanLab.Teravainen2016
