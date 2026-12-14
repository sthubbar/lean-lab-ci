import LeanLab.Teravainen2016.EnvelopingWeights
import LeanLab.Teravainen2016.RestrictionSmallSet

/-! Green and Tao, Propositions 4.1 and 4.2, pages 155 to 159.
The finite Fourier and duality steps follow the existing proofs in LevelSetSplit,
GT42SmallSet1122d, LevelSetLarge1122b, LevelSetDuality1122b and EnvelopingRestrictionSplit.
The small set kernel theorem supplies the pair count. AI wrote the Lean code. -/
open Finset
open scoped Classical
namespace LeanLab.Teravainen2016.EnvelopingRestriction

private theorem lss_eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem lss_eC_nat_mul (k : ℕ) (x : ℝ) : eC ((k : ℝ) * x) = (eC x) ^ k := by
  unfold eC
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem lss_eC_int (m : ℤ) : eC ((m : ℝ)) = 1 := by
  rw [show eC ((m : ℝ)) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) from rfl]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((m : ℝ) : ℂ)) =
    (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
  rw [Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private theorem lss_eC_eq_one {y : ℝ} (h : eC y = 1) : ∃ m : ℤ, y = m := by
  unfold eC at h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have : ((y : ℝ) : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ h2
    rw [hn]
    ring
  exact_mod_cast this

private theorem lss_orth (P : ℕ) (hP : P ≠ 0) (x : ℤ) :
    ∑ k ∈ range P, eC ((k : ℝ) * x / P) = if (P : ℤ) ∣ x then (P : ℂ) else 0 := by
  have hPr : (P : ℝ) ≠ 0 := by exact_mod_cast hP
  have hterm : ∀ k : ℕ, eC ((k : ℝ) * x / P) = eC ((x : ℝ) / P) ^ k := by
    intro k
    rw [← lss_eC_nat_mul]
    congr 1
    ring
  rw [sum_congr rfl (fun k _ => hterm k)]
  split_ifs with h
  · obtain ⟨m, hm⟩ := h
    have h1 : eC ((x : ℝ) / P) = 1 := by
      rw [hm]
      push_cast
      rw [show ((P : ℝ) * m / P) = (m : ℝ) by field_simp]
      exact lss_eC_int m
    simp [h1]
  · have hne : eC ((x : ℝ) / P) ≠ 1 := by
      intro h1
      obtain ⟨m, hm⟩ := lss_eC_eq_one h1
      apply h
      refine ⟨m, ?_⟩
      have : (x : ℝ) = (P : ℝ) * m := by
        rw [div_eq_iff hPr] at hm
        rw [hm]
        ring
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have h2 : eC ((x : ℝ) / P) ^ P = 1 := by
      rw [← lss_eC_nat_mul, show (P : ℝ) * ((x : ℝ) / P) = (x : ℝ) by field_simp]
      exact lss_eC_int x
    rw [h2, sub_self, zero_div]

private theorem lss_eC_conj (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private theorem lss_dvd_iff {M n m : ℕ} (hn : n < M) (hm : m < M) :
    (M : ℤ) ∣ ((m : ℤ) - n) ↔ n = m := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := h
    have h1 : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hk' | hk'
      · have : (M : ℤ) * k ≤ -M := by nlinarith
        omega
      · have : (M : ℤ) ≤ (M : ℤ) * k := by nlinarith
        omega
    subst h1
    omega
  · rintro rfl
    simp

private theorem parseval_complexFhat (M : ℕ) (hM : M ≠ 0) (g : ℕ → ℂ) :
    ∑ ξ ∈ range M, ‖complexFhat M g ξ‖ ^ 2 = (M : ℝ)⁻¹ * ∑ n ∈ range M, ‖g n‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hsq : ∀ z : ℂ, (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast [Complex.ofReal_sum]
  simp only [← Complex.ofReal_pow, hsq]
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  have hexp : ∀ ξ ∈ range M, complexFhat M g ξ * (starRingEnd ℂ) (complexFhat M g ξ) =
      (M : ℂ)⁻¹ * (M : ℂ)⁻¹ * ∑ n ∈ range M, ∑ m ∈ range M,
        g n * (starRingEnd ℂ) (g m) * eC ((ξ : ℝ) * (((m : ℤ) - n : ℤ) : ℝ) / M) := by
    intro ξ _
    unfold complexFhat
    simp only [map_mul, map_inv₀, map_natCast, map_sum, lss_eC_conj, neg_neg]
    rw [mul_mul_mul_comm, sum_mul_sum]
    congr 1
    apply sum_congr rfl; intro n _; apply sum_congr rfl; intro m _
    rw [show g n * (starRingEnd ℂ) (g m) * eC ((ξ : ℝ) * (((m : ℤ) - n : ℤ) : ℝ) / M) =
      g n * (starRingEnd ℂ) (g m) * (eC (-((ξ : ℝ) * n / M)) * eC ((ξ : ℝ) * m / M)) by
        rw [← lss_eC_add]; congr 2; push_cast; ring]
    ring
  rw [sum_congr rfl hexp, ← mul_sum, sum_comm]
  have hinner : ∀ n ∈ range M, ∑ ξ ∈ range M, ∑ m ∈ range M,
      g n * (starRingEnd ℂ) (g m) * eC ((ξ : ℝ) * (((m : ℤ) - n : ℤ) : ℝ) / M) =
      (M : ℂ) * (g n * (starRingEnd ℂ) (g n)) := by
    intro n hn
    rw [sum_comm]
    have hm : ∀ m ∈ range M, ∑ ξ ∈ range M,
        g n * (starRingEnd ℂ) (g m) * eC ((ξ : ℝ) * (((m : ℤ) - n : ℤ) : ℝ) / M) =
        if n = m then (M : ℂ) * (g n * (starRingEnd ℂ) (g n)) else 0 := by
      intro m hm'
      rw [← mul_sum, lss_orth M hM]
      have hiff := lss_dvd_iff (mem_range.mp hn) (mem_range.mp hm')
      by_cases h : n = m
      · subst h
        rw [if_pos (hiff.mpr rfl), if_pos rfl]; ring
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
    rw [sum_congr rfl hm, sum_ite_eq]
    simp [hn]
  rw [sum_congr rfl hinner, ← mul_sum]
  field_simp

private theorem gt42d_eC_eq_exp (t : ℝ) : eC t = Complex.exp (Complex.I * ((2 * Real.pi * t : ℝ) : ℂ)) := by
  unfold eC; congr 1; push_cast; ring

private theorem gt42d_norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  rw [gt42d_eC_eq_exp, mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem gt42d_four_le_norm_eC_sub_one {t : ℝ} (ht : |t| ≤ 1 / 2) : 4 * |t| ≤ ‖eC t - 1‖ := by
  rw [gt42d_eC_eq_exp, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hπ := Real.pi_pos
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ⊢
    have hs := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith)
    have he : 2 * Real.pi * t / 2 = Real.pi * t := by ring
    rw [he]
    have : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
    rw [this] at hs
    have := le_abs_self (Real.sin (Real.pi * t))
    linarith
  · rw [abs_of_nonpos h0] at ht ⊢
    have hs := Real.mul_le_sin (x := Real.pi * (-t)) (by nlinarith) (by nlinarith)
    have he : 2 * Real.pi * t / 2 = -(Real.pi * (-t)) := by ring
    rw [he, Real.sin_neg, abs_neg]
    have : 2 / Real.pi * (Real.pi * (-t)) = 2 * (-t) := by field_simp
    rw [this] at hs
    have := le_abs_self (Real.sin (Real.pi * (-t)))
    linarith

private theorem gt42d_geom_norm_le (M : ℕ) (hM : 1 ≤ M) (z : ℂ) (hz : ‖z‖ = 1) (d : ℝ) (hd : 0 ≤ d)
    (hzd : 4 * d ≤ ‖z - 1‖) :
    ‖∑ n ∈ range M, z ^ n‖ ≤ M / max 1 (2 * M * d) := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  rcases le_total (2 * M * d) 1 with h1 | h1
  · rw [max_eq_left h1, div_one]
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hz]
  · rw [max_eq_right h1]
    have hd0 : 0 < d := by
      by_contra hcon
      have : d = 0 := le_antisymm (not_lt.mp hcon) hd
      rw [this] at h1; linarith
    have hz1 : z ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hzd; linarith
    have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz1)
    rw [geom_sum_eq hz1, norm_div]
    have hnum : ‖z ^ M - 1‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow, hz]; norm_num
    have hMp : (0 : ℝ) < M := by linarith
    calc ‖z ^ M - 1‖ / ‖z - 1‖ ≤ 2 / (4 * d) :=
          div_le_div₀ (by norm_num) hnum (by positivity) hzd
      _ = M / (2 * M * d) := by field_simp; norm_num

private theorem kernel_pointwise (M q a : ℕ) (hM : 1 ≤ M) (_hq : 1 ≤ q) (h : ℝ) :
    ‖(M : ℂ)⁻¹ * ∑ n ∈ range M,
        eC (-((a : ℝ) * (if n = 0 then M else n) / q)) * eC (h * n / M)‖ ≤
      1 / max 1 (2 * M * |(h / M - a / q) - round (h / M - a / q)|) + 2 / M := by
  set θ : ℝ := h / M - a / q with hθ
  set d : ℝ := |θ - round θ| with hd
  have hMp : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set z : ℂ := eC θ with hz
  have hzn : ‖z‖ = 1 := gt42d_norm_eC θ
  have hzd : 4 * d ≤ ‖z - 1‖ := by
    have h1 := gt42d_four_le_norm_eC_sub_one (abs_sub_round θ)
    have h2 : eC θ = eC (θ - round θ) := by
      conv_lhs => rw [show θ = (θ - round θ) + ((round θ : ℤ) : ℝ) by ring]
      rw [lss_eC_add, lss_eC_int, mul_one]
    rw [hz, h2]; exact h1
  have hterm : ∀ n ∈ range M, n ≠ 0 →
      eC (-((a : ℝ) * (if n = 0 then M else n) / q)) * eC (h * n / M) = z ^ n := by
    intro n _ hn
    simp only [hn, ↓reduceIte]
    rw [hz, ← lss_eC_nat_mul, ← lss_eC_add]
    congr 1; rw [hθ]; ring
  have hsplit : ∑ n ∈ range M,
      eC (-((a : ℝ) * (if n = 0 then M else n) / q)) * eC (h * n / M) =
      ∑ n ∈ range M, z ^ n +
        (eC (-((a : ℝ) * (if (0:ℕ) = 0 then M else (0:ℕ)) / q)) * eC (h * (0:ℕ) / M) - 1) := by
    rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
    rw [sum_eq_single 0]
    · simp
    · intro n hn hn0; rw [hterm n hn hn0, sub_self]
    · intro h0; exact absurd (mem_range.mpr (by omega)) h0
  rw [hsplit, mul_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  have hg := gt42d_geom_norm_le M hM z hzn d (abs_nonneg _) hzd
  have h0 : ‖eC (-((a : ℝ) * (if (0:ℕ) = 0 then M else (0:ℕ)) / q)) * eC (h * (0:ℕ) / M) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, gt42d_norm_eC, gt42d_norm_eC]; norm_num
  have hmax : 0 < max 1 (2 * M * d) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have e1 : (M : ℝ)⁻¹ * (M / max 1 (2 * M * d)) = 1 / max 1 (2 * M * d) := by
    field_simp
  calc (M : ℝ)⁻¹ * ‖∑ n ∈ range M, z ^ n‖ + (M : ℝ)⁻¹ * ‖eC (-((a : ℝ) * (if (0:ℕ) = 0 then M else (0:ℕ)) / q)) * eC (h * (0:ℕ) / M) - 1‖
      ≤ (M : ℝ)⁻¹ * (M / max 1 (2 * M * d)) + (M : ℝ)⁻¹ * 2 := by
        gcongr
    _ = 1 / max 1 (2 * M * d) + 2 / M := by rw [e1]; ring

private theorem pair_error (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (M : ℕ) (hM : 1 ≤ M) (B : Finset ℕ)
    (hcard : (B.card : ℝ) < (M : ℝ) ^ ((1 : ℝ) / 10)) :
    ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        (q : ℝ) ^ (ε / 2 - 1) * (2 / M) ≤ 2 * (B.card : ℝ) ^ (1 + ε) := by
  set Q := ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊ with hQ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMp : (0 : ℝ) < M := by linarith
  set t : ℝ := (M : ℝ) ^ ((1 : ℝ) / 10) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hM1 (by norm_num)
  have hpow : ∀ k : ℕ, t ^ k = (M : ℝ) ^ ((k : ℝ) / 10) := by
    intro k
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hMp.le]
    congr 1; ring
  have hMt : (M : ℝ) = t ^ 10 := by
    rw [hpow]; norm_num
  have hQt : (Q : ℝ) ≤ t ^ 2 := by
    rw [hpow]
    have := Nat.floor_le (Real.rpow_nonneg hMp.le ((1 : ℝ) / 5))
    rw [← hQ] at this
    convert this using 2; norm_num
  have hinner : ∀ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      (q : ℝ) ^ (ε / 2 - 1) * (2 / M) ≤ (Q : ℝ) * (2 / M) := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := mem_Icc.mp hq
    have hw : (q : ℝ) ^ (ε / 2 - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq1) (by linarith)
    calc _ ≤ ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), (2 / M : ℝ) := by
          apply sum_le_sum; intro a _
          have : (0 : ℝ) ≤ 2 / M := by positivity
          nlinarith
      _ = (((range q).filter (fun a => Nat.Coprime a q)).card : ℝ) * (2 / M) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) * (2 / M) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 := card_filter_le (range q) (fun a => Nat.Coprime a q)
          rw [card_range] at h1
          exact_mod_cast h1.trans hqQ
  have hq : ∑ q ∈ Icc 1 Q, ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      (q : ℝ) ^ (ε / 2 - 1) * (2 / M) ≤ (Q : ℝ) * ((Q : ℝ) * (2 / M)) := by
    refine (sum_le_sum hinner).trans ?_
    rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    simp
  have hxy : ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 Q,
      ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q), (q : ℝ) ^ (ε / 2 - 1) * (2 / M) ≤
      (B.card : ℝ) * ((B.card : ℝ) * ((Q : ℝ) * ((Q : ℝ) * (2 / M)))) := by
    calc _ ≤ ∑ x ∈ B, ∑ y ∈ B, (Q : ℝ) * ((Q : ℝ) * (2 / M)) := by
          apply sum_le_sum; intro x _; apply sum_le_sum; intro y _; exact hq
      _ = _ := by simp [sum_const, nsmul_eq_mul]
  refine hxy.trans ?_
  rcases Nat.eq_zero_or_pos B.card with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, zero_mul]
    exact mul_nonneg (by norm_num) (Real.rpow_nonneg le_rfl _)
  have hc1 : (1 : ℝ) ≤ B.card := by exact_mod_cast h0
  have hcp : (1 : ℝ) ≤ (B.card : ℝ) ^ (1 + ε) := Real.one_le_rpow hc1 (by linarith)
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have hprod : (B.card : ℝ) * ((B.card : ℝ) * ((Q : ℝ) * (Q : ℝ))) ≤ t ^ 10 := by
    have h1 : (B.card : ℝ) * (B.card : ℝ) ≤ t * t := mul_le_mul hcard.le hcard.le hc0 (by linarith)
    have h2 : (Q : ℝ) * Q ≤ t ^ 2 * t ^ 2 := mul_le_mul hQt hQt hQ0 (by positivity)
    have h3 : t * t * (t ^ 2 * t ^ 2) ≤ t ^ 10 := by
      have : t ^ 6 ≤ t ^ 10 := pow_le_pow_right₀ ht1 (by norm_num)
      nlinarith
    calc (B.card : ℝ) * ((B.card : ℝ) * ((Q : ℝ) * (Q : ℝ)))
        = ((B.card : ℝ) * B.card) * ((Q : ℝ) * Q) := by ring
      _ ≤ t * t * (t ^ 2 * t ^ 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ t ^ 10 := h3
  calc (B.card : ℝ) * ((B.card : ℝ) * ((Q : ℝ) * ((Q : ℝ) * (2 / M))))
      = (B.card : ℝ) * ((B.card : ℝ) * ((Q : ℝ) * (Q : ℝ))) * (2 / M) := by ring
    _ ≤ (M : ℝ) * (2 / M) := by
        rw [hMt]; exact mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = 2 := by field_simp
    _ ≤ 2 * (B.card : ℝ) ^ (1 + ε) := by linarith

private theorem pair_count :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
      ∀ M : ℕ, 1 ≤ M → ∀ B : Finset ℕ, B ⊆ range M → (B.card : ℝ) < (M : ℝ) ^ c →
        ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            (q : ℝ) ^ (ε / 2 - 1) *
              (1 / max 1 (2 * M * |((((y : ℝ) - x)) / M - a / q) -
                round ((((y : ℝ) - x)) / M - a / q)|) + 2 / M)
          ≤ K * (B.card : ℝ) ^ (1 + ε) := by
  intro ε hε hε1
  obtain ⟨c, hc, K, hK, H⟩ := small_set_rational_kernel ε hε hε1
  refine ⟨min c (1 / 10), lt_min hc (by norm_num), K + 2, by linarith, ?_⟩
  intro M hM B hB hcard
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hc1 : (B.card : ℝ) < (M : ℝ) ^ c :=
    lt_of_lt_of_le hcard (Real.rpow_le_rpow_of_exponent_le hM1 (min_le_left _ _))
  have hc2 : (B.card : ℝ) < (M : ℝ) ^ ((1 : ℝ) / 10) :=
    lt_of_lt_of_le hcard (Real.rpow_le_rpow_of_exponent_le hM1 (min_le_right _ _))
  have h1 := H M hM B hB hc1
  have h2 := pair_error ε hε hε1 M hM B hc2
  simp only [mul_add, sum_add_distrib]
  linarith

private theorem kernel_pair_sum :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
      ∀ M : ℕ, 1 ≤ M → ∀ B : Finset ℕ, B ⊆ range M → (B.card : ℝ) < (M : ℝ) ^ c →
        ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            (q : ℝ) ^ (ε / 2 - 1) *
              ‖(M : ℂ)⁻¹ * ∑ n ∈ range M,
                eC (-((a : ℝ) * (if n = 0 then M else n) / q)) * eC (((y : ℝ) - x) * n / M)‖
          ≤ K * (B.card : ℝ) ^ (1 + ε) := by
  intro ε hε hε1
  obtain ⟨c, hc, K, hK, H⟩ := pair_count ε hε hε1
  refine ⟨c, hc, K, hK, ?_⟩
  intro M hM B hB hcard
  refine le_trans ?_ (H M hM B hB hcard)
  apply sum_le_sum; intro x _
  apply sum_le_sum; intro y _
  apply sum_le_sum; intro q hq
  apply sum_le_sum; intro a _
  apply mul_le_mul_of_nonneg_left
    (kernel_pointwise M q a hM (mem_Icc.mp hq).1 _)
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem expand_square (β : ℕ → ℝ) (M : ℕ) (B : Finset ℕ) (f : ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (M : ℝ)⁻¹ * ∑ n ∈ range M, β n * ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 ≤
      ∑ x ∈ B, ∑ y ∈ B,
        ‖(M : ℂ)⁻¹ * ∑ n ∈ range M, (β n : ℂ) * eC (((y : ℝ) - x) * n / M)‖ := by
  set T : ℕ → ℕ → ℂ := fun x y =>
    (M : ℂ)⁻¹ * ∑ n ∈ range M, (β n : ℂ) * eC (((y : ℝ) - x) * n / M) with hT
  have hsq : ∀ z : ℂ, (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod : ∀ x y n : ℕ, eC (-((x : ℝ) * n / M)) * eC ((y : ℝ) * n / M) =
      eC (((y : ℝ) - x) * n / M) := by
    intro x y n
    rw [← lss_eC_add]
    congr 1
    ring
  have key : (((M : ℝ)⁻¹ * ∑ n ∈ range M,
      β n * ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ B, ∑ y ∈ B, f x * (starRingEnd ℂ) (f y) * T x y := by
    push_cast [Complex.ofReal_sum, Complex.ofReal_mul]
    simp only [← Complex.ofReal_pow, hsq]
    have hn : ∀ n : ℕ, (β n : ℂ) * ((∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))) *
        (starRingEnd ℂ) (∑ x ∈ B, f x * eC (-((x : ℝ) * n / M)))) =
        ∑ x ∈ B, ∑ y ∈ B, f x * (starRingEnd ℂ) (f y) *
          ((β n : ℂ) * eC (((y : ℝ) - x) * n / M)) := by
      intro n
      rw [map_sum, sum_mul_sum, mul_sum]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      apply sum_congr rfl
      intro y _
      rw [map_mul, lss_eC_conj, neg_neg, ← hprod x y n]
      ring
    rw [sum_congr rfl (fun n _ => hn n), mul_sum]
    simp only [mul_sum]
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro x _
    conv_lhs => rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp only [hT, mul_sum]
    apply sum_congr rfl
    intro n _
    ring
  have hre : (M : ℝ)⁻¹ * ∑ n ∈ range M,
      β n * ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 =
      (∑ x ∈ B, ∑ y ∈ B, f x * (starRingEnd ℂ) (f y) * T x y).re := by
    rw [← key, Complex.ofReal_re]
  rw [hre]
  refine (Complex.re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro x _
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro y _
  rw [norm_mul, norm_mul, Complex.norm_conj]
  have h1 := hf x
  have h2 := hf y
  have h3 := norm_nonneg (T x y)
  have h4 := norm_nonneg (f x)
  have h5 := norm_nonneg (f y)
  calc ‖f x‖ * ‖f y‖ * ‖T x y‖ ≤ 1 * 1 * ‖T x y‖ := by gcongr
    _ = ‖T x y‖ := by ring

private theorem insert_expansion (w : ℕ) (W b : ℤ) (M : ℕ) (D : ℝ → ℝ) (v : ℕ → ℕ → ℂ)
    (ε : ℝ) (hε : 0 < ε)
    (hvb : ∀ ε : ℝ, 0 < ε → ∀ q : ℕ, 1 ≤ q → ∀ a < q, Nat.Coprime a q →
      ‖v q a‖ ≤ D ε * (q : ℝ) ^ (ε - 1))
    (hexp : ∀ n < M, (envelopingBeta w W b M n : ℂ) =
      ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          v q a * eC (-((a : ℝ) * (if n = 0 then M else n) / q))) (h : ℝ) :
    ‖(M : ℂ)⁻¹ * ∑ n ∈ range M, (envelopingBeta w W b M n : ℂ) * eC (h * n / M)‖ ≤
      ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          D ε * ((q : ℝ) ^ (ε - 1) *
            ‖(M : ℂ)⁻¹ * ∑ n ∈ range M,
              eC (-((a : ℝ) * (if n = 0 then M else n) / q)) * eC (h * n / M)‖) := by
  have hid : (M : ℂ)⁻¹ * ∑ n ∈ range M, (envelopingBeta w W b M n : ℂ) * eC (h * n / M) =
      ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
        ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
          v q a * ((M : ℂ)⁻¹ * ∑ n ∈ range M,
            eC (-((a : ℝ) * (if n = 0 then M else n) / q)) * eC (h * n / M)) := by
    rw [sum_congr rfl (fun n hn => by rw [hexp n (mem_range.mp hn)])]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro n _
    ring
  rw [hid]
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro q hq
  refine (norm_sum_le _ _).trans ?_
  apply sum_le_sum
  intro a ha
  have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
  obtain ⟨har, hcop⟩ := mem_filter.mp ha
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hvb ε hε q hq1 a (mem_range.mp har) hcop) (norm_nonneg _)

theorem gt42_small_set (A D : ℝ → ℝ)
    (hAD : ∀ ε : ℝ, 0 < ε → 0 < A ε ∧ 0 < D ε) :
    ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, 0 < K ∧
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ,
        0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ M : ℕ, 1 ≤ M →
          EnvelopingFourierBounds w (WW J w) b M A D →
          ∀ B : Finset ℕ, B ⊆ range M → (B.card : ℝ) < (M : ℝ) ^ c →
          ∀ f : ℕ → ℂ, (∀ x, ‖f x‖ ≤ 1) →
            (M : ℝ)⁻¹ * ∑ n ∈ range M, restrictionBeta w (WW J w) b M n *
              ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 ≤ K * (B.card : ℝ) ^ (1 + ε) := by
  intro ε hε
  have he : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨c, hc, K, hK, HL⟩ := kernel_pair_sum (min ε 1) he (min_le_right _ _)
  have hε2 : 0 < min ε 1 / 2 := by positivity
  have hpow : ∀ B : Finset ℕ, (B.card : ℝ) ^ (1 + min ε 1) ≤ (B.card : ℝ) ^ (1 + ε) := by
    intro B
    rcases Nat.eq_zero_or_pos B.card with h0 | h0
    · rw [h0, Nat.cast_zero, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity)]
    · exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h0) (by linarith [min_le_left ε 1])
  have hD := (hAD (min ε 1 / 2) hε2).2
  refine ⟨c, hc, D (min ε 1 / 2) * K, mul_pos hD hK, ?_⟩
  intro J w hJ hw b hb hbW ham M hM hEB B hB hcard f hf
  obtain ⟨v, -, -, hvb, hexp⟩ := hEB.2
  have hstep1 : (M : ℝ)⁻¹ * ∑ n ∈ range M, restrictionBeta w (WW J w) b M n *
      ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 ≤
      (M : ℝ)⁻¹ * ∑ n ∈ range M, envelopingBeta w (WW J w) b M n *
      ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro n _
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  refine hstep1.trans ((expand_square _ M B f hf).trans ?_)
  calc ∑ x ∈ B, ∑ y ∈ B, ‖(M : ℂ)⁻¹ * ∑ n ∈ range M,
        (envelopingBeta w (WW J w) b M n : ℂ) * eC (((y : ℝ) - x) * n / M)‖
      ≤ ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            D (min ε 1 / 2) * ((q : ℝ) ^ (min ε 1 / 2 - 1) *
              ‖(M : ℂ)⁻¹ * ∑ n ∈ range M,
                eC (-((a : ℝ) * (if n = 0 then M else n) / q)) *
                  eC (((y : ℝ) - x) * n / M)‖) := by
        apply sum_le_sum
        intro x _
        apply sum_le_sum
        intro y _
        exact insert_expansion w (WW J w) b M D v (min ε 1 / 2) hε2 hvb hexp _
    _ = D (min ε 1 / 2) * ∑ x ∈ B, ∑ y ∈ B, ∑ q ∈ Icc 1 ⌊(M : ℝ) ^ ((1 : ℝ) / 5)⌋₊,
          ∑ a ∈ (range q).filter (fun a => Nat.Coprime a q),
            (q : ℝ) ^ (min ε 1 / 2 - 1) *
              ‖(M : ℂ)⁻¹ * ∑ n ∈ range M,
                eC (-((a : ℝ) * (if n = 0 then M else n) / q)) *
                  eC (((y : ℝ) - x) * n / M)‖ := by
        simp only [mul_sum]
    _ ≤ D (min ε 1 / 2) * (K * (B.card : ℝ) ^ (1 + min ε 1)) :=
        mul_le_mul_of_nonneg_left (HL M hM B hB hcard) hD.le
    _ ≤ D (min ε 1 / 2) * (K * (B.card : ℝ) ^ (1 + ε)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hpow B) hK.le) hD.le
    _ = D (min ε 1 / 2) * K * (B.card : ℝ) ^ (1 + ε) := by ring

private theorem dual_parseval (M : ℕ) (hM : 1 ≤ M) (B : Finset ℕ) (hB : B ⊆ range M) (f : ℕ → ℂ) :
    ∑ n ∈ range M, ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 =
      (M : ℝ) * ∑ x ∈ B, ‖f x‖ ^ 2 := by
  have hM0 : M ≠ 0 := by omega
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set g : ℕ → ℂ := fun x => if x ∈ B then f x else 0 with hg
  have hP := parseval_complexFhat M hM0 g
  have hInter : range M ∩ B = B := inter_eq_right.mpr hB
  have hF : ∀ n, complexFhat M g n =
      (M : ℂ)⁻¹ * ∑ x ∈ B, f x * eC (-((x : ℝ) * n / M)) := by
    intro n
    unfold complexFhat
    congr 1
    have : ∀ x ∈ range M, g x * eC (-((n : ℝ) * x / M)) =
        if x ∈ B then f x * eC (-((x : ℝ) * n / M)) else 0 := by
      intro x _
      simp only [hg]
      split_ifs
      · congr 3; ring
      · simp
    rw [sum_congr rfl this, sum_ite_mem, hInter]
  have hG : ∑ x ∈ range M, ‖g x‖ ^ 2 = ∑ x ∈ B, ‖f x‖ ^ 2 := by
    have : ∀ x ∈ range M, ‖g x‖ ^ 2 = if x ∈ B then ‖f x‖ ^ 2 else 0 := by
      intro x _
      simp only [hg]
      split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_mem, hInter]
  simp only [hF, norm_mul, norm_inv, Complex.norm_natCast, mul_pow] at hP
  rw [← mul_sum, hG] at hP
  have hMinv : ((M : ℝ)⁻¹) ^ 2 ≠ 0 := by positivity
  field_simp at hP
  linarith

private theorem gt42_large_set (A D : ℝ → ℝ)
    (hAD : ∀ ε : ℝ, 0 < ε → 0 < A ε ∧ 0 < D ε) :
    ∀ ε : ℝ, 0 < ε → ∀ c : ℝ, 0 < c →
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ,
        0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ M : ℕ, 1 ≤ M →
          EnvelopingFourierBounds w (WW J w) b M A D →
          ∀ B : Finset ℕ, B ⊆ range M → (M : ℝ) ^ c ≤ (B.card : ℝ) →
          ∀ f : ℕ → ℂ, (∀ x, ‖f x‖ ≤ 1) →
            (M : ℝ)⁻¹ * ∑ n ∈ range M, restrictionBeta w (WW J w) b M n *
              ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 ≤
                A (ε * c) * (B.card : ℝ) ^ (1 + ε) := by
  intro ε hε c hc J w _ _ b _ _ _ M hM hEB B hB hcard f hf
  have hεc : 0 < ε * c := mul_pos hε hc
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hA := (hAD (ε * c) hεc).1
  set G : ℕ → ℝ := fun n => ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 with hGdef
  have hN1 : (1 : ℝ) ≤ B.card := (Real.one_le_rpow (by exact_mod_cast hM) hc.le).trans hcard
  have hNpos : (0 : ℝ) < B.card := by linarith
  have hpow : (M : ℝ) ^ (ε * c) ≤ (B.card : ℝ) ^ ε := by
    rw [mul_comm, Real.rpow_mul hMr.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hMr.le _) hcard hε.le
  have hsum : ∑ n ∈ range M, restrictionBeta w (WW J w) b M n * G n ≤
      A (ε * c) * (M : ℝ) ^ (ε * c) * ∑ n ∈ range M, G n := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    apply mul_le_mul_of_nonneg_right (hEB.1 (ε * c) hεc n (mem_range.mp hn)) (by positivity)
  have hpars : ∑ n ∈ range M, G n = (M : ℝ) * ∑ x ∈ B, ‖f x‖ ^ 2 :=
    dual_parseval M hM B hB f
  have hfB : ∑ x ∈ B, ‖f x‖ ^ 2 ≤ (B.card : ℝ) := by
    calc ∑ x ∈ B, ‖f x‖ ^ 2 ≤ ∑ x ∈ B, (1 : ℝ) := by
          apply sum_le_sum
          intro x _
          have h0 := norm_nonneg (f x)
          have h1 := hf x
          nlinarith
      _ = B.card := by simp
  have hsplit : (B.card : ℝ) ^ (1 + ε) = (B.card : ℝ) * (B.card : ℝ) ^ ε := by
    rw [Real.rpow_add hNpos, Real.rpow_one]
  rw [hsplit]
  calc (M : ℝ)⁻¹ * ∑ n ∈ range M, restrictionBeta w (WW J w) b M n * G n
      ≤ (M : ℝ)⁻¹ * (A (ε * c) * (M : ℝ) ^ (ε * c) * ((M : ℝ) * ∑ x ∈ B, ‖f x‖ ^ 2)) := by
        rw [← hpars]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = A (ε * c) * (M : ℝ) ^ (ε * c) * ∑ x ∈ B, ‖f x‖ ^ 2 := by
        field_simp
    _ ≤ A (ε * c) * (B.card : ℝ) ^ ε * (B.card : ℝ) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hA.le) hfB
          (sum_nonneg (fun _ _ => by positivity))
        exact mul_nonneg hA.le (Real.rpow_nonneg hNpos.le _)
    _ = A (ε * c) * ((B.card : ℝ) * (B.card : ℝ) ^ ε) := by ring

private theorem gt42_all (A D : ℝ → ℝ)
    (hAD : ∀ ε : ℝ, 0 < ε → 0 < A ε ∧ 0 < D ε) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ,
        0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ M : ℕ, 1 ≤ M →
          EnvelopingFourierBounds w (WW J w) b M A D →
          ∀ B : Finset ℕ, B ⊆ range M →
          ∀ f : ℕ → ℂ, (∀ x, ‖f x‖ ≤ 1) →
            (M : ℝ)⁻¹ * ∑ n ∈ range M, restrictionBeta w (WW J w) b M n *
              ‖∑ x ∈ B, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 ≤ K * (B.card : ℝ) ^ (1 + ε) := by
  intro ε hε
  obtain ⟨c, hc, K1, hK1, H⟩ := gt42_small_set A D hAD ε hε
  have hA := (hAD (ε * c) (mul_pos hε hc)).1
  refine ⟨K1 + A (ε * c), by linarith, ?_⟩
  intro J w hJ hw b hb hbW ham M hM hEB B hB f hf
  have hp : 0 ≤ (B.card : ℝ) ^ (1 + ε) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  rcases lt_or_ge (B.card : ℝ) ((M : ℝ) ^ c) with hs | hl
  · refine (H J w hJ hw b hb hbW ham M hM hEB B hB hs f hf).trans ?_
    nlinarith
  · refine (gt42_large_set A D hAD ε hε c hc J w hJ hw b hb hbW ham M hM hEB B hB hl f hf).trans ?_
    nlinarith

private theorem level_set_duality (M : ℕ) (hM : 1 ≤ M) (β : ℕ → ℝ) (hβ0 : ∀ n, 0 ≤ β n)
    (a : ℕ → ℂ) (δ : ℝ) (hδ : 0 < δ) (Ξ : Finset ℕ)
    (hΞ : ∀ ξ ∈ Ξ, δ * ((M : ℝ)⁻¹ * ∑ n ∈ range M, ‖a n‖ ^ 2 * β n) ^ ((1 : ℝ) / 2) <
      ‖complexFhat M (fun n => a n * (β n : ℂ)) ξ‖) :
    ∃ f : ℕ → ℂ, (∀ x, ‖f x‖ ≤ 1) ∧
      ((Ξ.card : ℝ) * δ) ^ 2 ≤ (M : ℝ)⁻¹ * ∑ n ∈ range M, β n *
        ‖∑ x ∈ Ξ, f x * eC (-((x : ℝ) * n / M))‖ ^ 2 := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  set F : ℕ → ℂ := fun ξ => complexFhat M (fun n => a n * (β n : ℂ)) ξ with hFdef
  set f : ℕ → ℂ := fun ξ => (starRingEnd ℂ) (F ξ) / (‖F ξ‖ : ℂ) with hfdef
  refine ⟨f, ?_, ?_⟩
  · intro x
    simp only [hfdef]
    by_cases h : F x = 0
    · simp [h]
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  set S : ℝ := (M : ℝ)⁻¹ * ∑ n ∈ range M, ‖a n‖ ^ 2 * β n with hSdef
  set G : ℕ → ℂ := fun n => ∑ x ∈ Ξ, f x * eC (-((x : ℝ) * n / M)) with hGdef
  set T : ℝ := (M : ℝ)⁻¹ * ∑ n ∈ range M, β n * ‖G n‖ ^ 2 with hTdef
  show ((Ξ.card : ℝ) * δ) ^ 2 ≤ T
  have hS : 0 ≤ S := mul_nonneg (by positivity)
    (sum_nonneg (fun n _ => mul_nonneg (by positivity) (hβ0 n)))
  have hT : 0 ≤ T := mul_nonneg (by positivity)
    (sum_nonneg (fun n _ => mul_nonneg (hβ0 n) (by positivity)))
  have hfF : ∀ ξ, f ξ * F ξ = ((‖F ξ‖ : ℝ) : ℂ) := by
    intro ξ
    simp only [hfdef]
    by_cases h : F ξ = 0
    · simp [h]
    · have hn : ((‖F ξ‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) (F ξ)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      field_simp
      push_cast
      ring
  -- the sum of the transforms with phases is the pairing of a beta with the dual sum G
  have hpair : ∑ ξ ∈ Ξ, f ξ * F ξ =
      (M : ℂ)⁻¹ * ∑ n ∈ range M, a n * (β n : ℂ) * G n := by
    simp only [hFdef, complexFhat, hGdef, mul_sum, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl; intro n _; apply sum_congr rfl; intro ξ _
    ring
  have hsumF : ∑ ξ ∈ Ξ, ‖F ξ‖ = ‖∑ ξ ∈ Ξ, f ξ * F ξ‖ := by
    simp only [hfF]
    rw [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
  -- Cauchy Schwarz in L2 of beta
  have hCS : (∑ n ∈ range M, ‖a n‖ * β n * ‖G n‖) ^ 2 ≤
      (∑ n ∈ range M, ‖a n‖ ^ 2 * β n) * ∑ n ∈ range M, β n * ‖G n‖ ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq (range M) (fun n => ‖a n‖ * Real.sqrt (β n))
      (fun n => Real.sqrt (β n) * ‖G n‖)
    have e1 : ∀ n, ‖a n‖ * Real.sqrt (β n) * (Real.sqrt (β n) * ‖G n‖) = ‖a n‖ * β n * ‖G n‖ := by
      intro n
      have := Real.mul_self_sqrt (hβ0 n)
      calc _ = ‖a n‖ * (Real.sqrt (β n) * Real.sqrt (β n)) * ‖G n‖ := by ring
        _ = _ := by rw [this]
    have e2 : ∀ n, (‖a n‖ * Real.sqrt (β n)) ^ 2 = ‖a n‖ ^ 2 * β n := by
      intro n; rw [mul_pow, Real.sq_sqrt (hβ0 n)]
    have e3 : ∀ n, (Real.sqrt (β n) * ‖G n‖) ^ 2 = β n * ‖G n‖ ^ 2 := by
      intro n; rw [mul_pow, Real.sq_sqrt (hβ0 n)]
    simp only [e1, e2, e3] at h
    exact h
  have hnorm : ‖(M : ℂ)⁻¹ * ∑ n ∈ range M, a n * (β n : ℂ) * G n‖ ≤
      (M : ℝ)⁻¹ * ∑ n ∈ range M, ‖a n‖ * β n * ‖G n‖ := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply sum_congr rfl; intro n _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ0 n)]
  have hP0 : 0 ≤ ∑ n ∈ range M, ‖a n‖ * β n * ‖G n‖ :=
    sum_nonneg (fun n _ => mul_nonneg (mul_nonneg (norm_nonneg _) (hβ0 n)) (norm_nonneg _))
  -- (sum of |F|)^2 at most S T
  have hmain : (∑ ξ ∈ Ξ, ‖F ξ‖) ^ 2 ≤ S * T := by
    rw [hsumF, hpair]
    have h1 := hnorm
    have h0 : 0 ≤ ‖(M : ℂ)⁻¹ * ∑ n ∈ range M, a n * (β n : ℂ) * G n‖ := norm_nonneg _
    calc ‖(M : ℂ)⁻¹ * ∑ n ∈ range M, a n * (β n : ℂ) * G n‖ ^ 2
        ≤ ((M : ℝ)⁻¹ * ∑ n ∈ range M, ‖a n‖ * β n * ‖G n‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = (M : ℝ)⁻¹ ^ 2 * (∑ n ∈ range M, ‖a n‖ * β n * ‖G n‖) ^ 2 := by ring
      _ ≤ (M : ℝ)⁻¹ ^ 2 * ((∑ n ∈ range M, ‖a n‖ ^ 2 * β n) *
            ∑ n ∈ range M, β n * ‖G n‖ ^ 2) := mul_le_mul_of_nonneg_left hCS (by positivity)
      _ = S * T := by rw [hSdef, hTdef]; ring
  have hE2 : (S ^ ((1 : ℝ) / 2)) ^ 2 = S := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS]; norm_num
  have hlow : (Ξ.card : ℝ) * (δ * S ^ ((1 : ℝ) / 2)) ≤ ∑ ξ ∈ Ξ, ‖F ξ‖ := by
    calc (Ξ.card : ℝ) * (δ * S ^ ((1 : ℝ) / 2)) = ∑ ξ ∈ Ξ, δ * S ^ ((1 : ℝ) / 2) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ξ ∈ Ξ, ‖F ξ‖ := sum_le_sum (fun ξ hξ => (hΞ ξ hξ).le)
  have hl0 : 0 ≤ (Ξ.card : ℝ) * (δ * S ^ ((1 : ℝ) / 2)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hδ.le (Real.rpow_nonneg hS _))
  have hsq : ((Ξ.card : ℝ) * δ) ^ 2 * S ≤ S * T := by
    have := (pow_le_pow_left₀ hl0 hlow 2).trans hmain
    calc ((Ξ.card : ℝ) * δ) ^ 2 * S = ((Ξ.card : ℝ) * (δ * S ^ ((1 : ℝ) / 2))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, hE2]; ring
      _ ≤ S * T := this
  rcases hS.eq_or_lt with h0 | hSpos
  · -- S = 0 forces Xi empty
    have hempty : Ξ = ∅ := by
      by_contra hne
      obtain ⟨ξ, hξ⟩ := nonempty_iff_ne_empty.mpr hne
      have hz : (∑ ξ ∈ Ξ, ‖F ξ‖) ^ 2 ≤ 0 := by rw [← h0, zero_mul] at hmain; exact hmain
      have hpos : 0 < ‖F ξ‖ := by
        have := hΞ ξ hξ
        rw [← h0, Real.zero_rpow (by norm_num), mul_zero] at this
        exact this
      have hle : ‖F ξ‖ ≤ ∑ ξ ∈ Ξ, ‖F ξ‖ :=
        single_le_sum (f := fun ξ => ‖F ξ‖) (fun _ _ => norm_nonneg _) hξ
      nlinarith
    rw [hempty, card_empty, Nat.cast_zero, zero_mul]
    norm_num
    exact hT
  · rw [mul_comm S T] at hsq
    exact le_of_mul_le_mul_right hsq hSpos

private theorem level_set_arith {N δ K ε : ℝ} (hN : 0 ≤ N) (hδ : 0 < δ) (hK : 0 < K) (hε : 0 < ε)
    (h : (N * δ) ^ 2 ≤ K * N ^ (1 + ε / (2 + ε))) :
    N ≤ K ^ ((2 + ε) / 2) * δ ^ (-(2 + ε)) := by
  have hR : 0 ≤ K ^ ((2 + ε) / 2) * δ ^ (-(2 + ε)) :=
    mul_nonneg (Real.rpow_nonneg hK.le _) (Real.rpow_nonneg hδ.le _)
  rcases hN.eq_or_lt with h0 | hNpos
  · rw [← h0]; exact hR
  set e := ε / (2 + ε) with he
  have h2e : 0 < 2 + ε := by linarith
  have hsplit : N ^ (2 : ℝ) = N ^ (1 + e) * N ^ (1 - e) := by
    rw [← Real.rpow_add hNpos]; congr 1; ring
  have hNe : 0 < N ^ (1 + e) := Real.rpow_pos_of_pos hNpos _
  have h1 : N ^ (1 - e) * δ ^ 2 ≤ K := by
    have : N ^ (1 + e) * (N ^ (1 - e) * δ ^ 2) ≤ N ^ (1 + e) * K := by
      have hh : (N * δ) ^ 2 = N ^ (2 : ℝ) * δ ^ 2 := by
        rw [mul_pow, Real.rpow_two]
      rw [hh, hsplit] at h
      linarith
    exact le_of_mul_le_mul_left this hNe
  have hδ2 : 0 < δ ^ 2 := by positivity
  have h2 : N ^ (1 - e) ≤ K * δ ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hδ.le, Real.rpow_two, ← div_eq_mul_inv, le_div_iff₀ hδ2]
    exact h1
  have hp : 0 < (2 + ε) / 2 := by positivity
  have h1e : (1 - e) * ((2 + ε) / 2) = 1 := by
    rw [he]; field_simp; ring
  have h3 := Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) h2 hp.le
  rw [← Real.rpow_mul hNpos.le, h1e, Real.rpow_one,
    Real.mul_rpow hK.le (Real.rpow_nonneg hδ.le _), ← Real.rpow_mul hδ.le] at h3
  have : -(2 : ℝ) * ((2 + ε) / 2) = -(2 + ε) := by ring
  rw [this] at h3
  exact h3

theorem level_set_bound (A D : ℝ → ℝ)
    (hAD : ∀ ε : ℝ, 0 < ε → 0 < A ε ∧ 0 < D ε) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ,
        0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ M : ℕ, 1 ≤ M →
          EnvelopingFourierBounds w (WW J w) b M A D →
          ∀ a : ℕ → ℂ, ∀ δ : ℝ, 0 < δ →
            (((range M).filter (fun ξ =>
              δ * ((M : ℝ)⁻¹ * ∑ n ∈ range M,
                ‖a n‖ ^ 2 * restrictionBeta w (WW J w) b M n) ^ ((1 : ℝ) / 2) <
              ‖complexFhat M (fun n => a n * (restrictionBeta w (WW J w) b M n : ℂ)) ξ‖)).card
                : ℝ) ≤ K * δ ^ (-(2 + ε)) := by
  intro ε hε
  have he : 0 < ε / (2 + ε) := by positivity
  obtain ⟨K, hK, H⟩ := gt42_all A D hAD (ε / (2 + ε)) he
  refine ⟨K ^ ((2 + ε) / 2), Real.rpow_pos_of_pos hK _, ?_⟩
  intro J w hJ hw b hb hbW ham M hM hEB a δ hδ
  set Ξ := (range M).filter (fun ξ =>
              δ * ((M : ℝ)⁻¹ * ∑ n ∈ range M,
                ‖a n‖ ^ 2 * restrictionBeta w (WW J w) b M n) ^ ((1 : ℝ) / 2) <
              ‖complexFhat M (fun n => a n * (restrictionBeta w (WW J w) b M n : ℂ)) ξ‖) with hΞ
  obtain ⟨f, hf, hdual⟩ := level_set_duality M hM (restrictionBeta w (WW J w) b M)
    (restrictionBeta_nonneg w (WW J w) b M) a δ hδ Ξ (fun ξ hξ => (mem_filter.mp hξ).2)
  have hg := H J w hJ hw b hb hbW ham M hM hEB Ξ (filter_subset _ _) f hf
  exact level_set_arith (Nat.cast_nonneg _) hδ hK hε (hdual.trans hg)

private theorem exists_uniform_pow_lt {ι : Type*} (s : Finset ι) (g : ι → ℝ) {T ρ : ℝ}
    (hT : 0 < T) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ J : ℕ, ∀ i ∈ s, 0 < g i → T * ρ ^ J < g i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨J1, hJ1⟩ := ih
    have h2 : ∃ J2 : ℕ, 0 < g a → T * ρ ^ J2 < g a := by
      by_cases hga : 0 < g a
      · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hga hT) hρ1
        exact ⟨n, fun _ => (lt_div_iff₀' hT).mp hn⟩
      · exact ⟨0, fun h => absurd h hga⟩
    obtain ⟨J2, hJ2⟩ := h2
    refine ⟨max J1 J2, ?_⟩
    intro i hi hgi
    rcases mem_insert.mp hi with rfl | hi
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ0 hρ1.le (le_max_right _ _)) hT.le) (hJ2 hgi)
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hρ0 hρ1.le (le_max_left _ _)) hT.le) (hJ1 i hi hgi)

private theorem rpow_le_dyadic_sum {gi T ρ r : ℝ} {J : ℕ} (hr : 0 ≤ r) (hT : 0 ≤ T) (hρ : 0 ≤ ρ)
    (hg0 : 0 < gi) (hgT : gi ≤ T) (hJ : T * ρ ^ J < gi) :
    gi ^ r ≤ ∑ j ∈ range J, if T * ρ ^ (j + 1) < gi then (T * ρ ^ j) ^ r else 0 := by
  have hJ1 : J ≠ 0 := by
    rintro rfl
    simp only [pow_zero, mul_one] at hJ
    linarith
  have hJs : J - 1 + 1 = J := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hJ1)
  have hex : ∃ j, T * ρ ^ (j + 1) < gi := ⟨J - 1, by rwa [hJs]⟩
  have hj0spec : T * ρ ^ (Nat.find hex + 1) < gi := Nat.find_spec hex
  have hj0le : Nat.find hex ≤ J - 1 := Nat.find_min' hex (by rwa [hJs])
  have hupper : gi ≤ T * ρ ^ (Nat.find hex) := by
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact hgT
    · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      push_neg at hmin
      rwa [Nat.sub_add_cancel hpos] at hmin
  have hmem : Nat.find hex ∈ range J := mem_range.mpr (by omega)
  have hterm : gi ^ r ≤ if T * ρ ^ (Nat.find hex + 1) < gi then (T * ρ ^ (Nat.find hex)) ^ r
      else 0 := by
    rw [if_pos hj0spec]
    exact Real.rpow_le_rpow hg0.le hupper hr
  refine hterm.trans (single_le_sum
    (f := fun j => if T * ρ ^ (j + 1) < gi then (T * ρ ^ j) ^ r else 0) ?_ hmem)
  intro j _
  split_ifs
  · exact Real.rpow_nonneg (mul_nonneg hT (pow_nonneg hρ j)) r
  · exact le_rfl

private theorem dyadic_unit_moment {ι : Type*} (s : Finset ι) (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    {K q r : ℝ} (hK : 0 < K) (hq : 0 < q) (hqr : q < r)
    (h : ∀ δ : ℝ, 0 < δ → ((s.filter (fun i => δ < g i)).card : ℝ) ≤ K * δ ^ (-q)) :
    ∑ i ∈ s, g i ^ r ≤ K * ((2 * K) ^ (1 / q)) ^ r * ((2 * K) ^ (1 / q)) ^ (-q) *
      (1 / 2 : ℝ) ^ (-q) * (1 - (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (-q))⁻¹ := by
  set T : ℝ := (2 * K) ^ (1 / q) with hTdef
  set ρ : ℝ := 1 / 2 with hρ
  set x : ℝ := ρ ^ r * ρ ^ (-q) with hx
  have hρ0 : 0 < ρ := by norm_num [hρ]
  have hρ1 : ρ < 1 := by norm_num [hρ]
  have hT : 0 < T := Real.rpow_pos_of_pos (by positivity) _
  have hTq : T ^ (-q) = (2 * K)⁻¹ := by
    rw [hTdef, ← Real.rpow_mul (by positivity)]
    rw [show 1 / q * -q = -1 by field_simp]
    exact Real.rpow_neg_one _
  have hr : 0 < r := hq.trans hqr
  have hbound : ∀ i ∈ s, g i ≤ T := by
    intro i hi
    by_contra hlt
    push_neg at hlt
    have hcard := h T hT
    have hmem : i ∈ s.filter (fun j => T < g j) := mem_filter.mpr ⟨hi, hlt⟩
    have h1 : (1 : ℝ) ≤ (s.filter (fun j => T < g j)).card := by
      exact_mod_cast card_pos.mpr ⟨i, hmem⟩
    rw [hTq] at hcard
    have : K * (2 * K)⁻¹ = 1 / 2 := by field_simp
    linarith
  obtain ⟨J, hJ⟩ := exists_uniform_pow_lt s g hT hρ0.le hρ1
  have hstep : ∑ i ∈ s, g i ^ r ≤ ∑ i ∈ s, ∑ j ∈ range J,
      (if T * ρ ^ (j + 1) < g i then (T * ρ ^ j) ^ r else 0) := by
    apply sum_le_sum
    intro i hi
    rcases (hg i).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow hr.ne']
      apply sum_nonneg
      intro j _
      split_ifs
      · exact Real.rpow_nonneg (mul_nonneg hT.le (pow_nonneg hρ0.le j)) r
      · exact le_rfl
    · exact rpow_le_dyadic_sum hr.le hT.le hρ0.le hpos (hbound i hi) (hJ i hi hpos)
  rw [sum_comm] at hstep
  have hswap : ∀ j ∈ range J, ∑ i ∈ s,
      (if T * ρ ^ (j + 1) < g i then (T * ρ ^ j) ^ r else 0) =
      ((s.filter (fun i => T * ρ ^ (j + 1) < g i)).card : ℝ) * (T * ρ ^ j) ^ r := by
    intro j _
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl hswap] at hstep
  have hterm : ∀ j ∈ range J,
      ((s.filter (fun i => T * ρ ^ (j + 1) < g i)).card : ℝ) * (T * ρ ^ j) ^ r ≤
        (K * T ^ r * T ^ (-q) * ρ ^ (-q)) * x ^ j := by
    intro j _
    have hδ : 0 < T * ρ ^ (j + 1) := by positivity
    have e1 : (ρ ^ (j + 1)) ^ (-q) = ρ ^ (((j : ℝ) + 1) * -q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
      push_cast
      ring_nf
    have e2 : (ρ ^ j) ^ r = ρ ^ ((j : ℝ) * r) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    have e3 : x ^ j = ρ ^ ((r + -q) * (j : ℝ)) := by
      rw [hx, ← Real.rpow_add hρ0, ← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    have key : ρ ^ (((j : ℝ) + 1) * -q) * ρ ^ ((j : ℝ) * r) =
        ρ ^ (-q) * ρ ^ ((r + -q) * (j : ℝ)) := by
      rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]
      congr 1
      ring
    calc _ ≤ K * (T * ρ ^ (j + 1)) ^ (-q) * (T * ρ ^ j) ^ r :=
          mul_le_mul_of_nonneg_right (h _ hδ)
            (Real.rpow_nonneg (mul_nonneg hT.le (pow_nonneg hρ0.le j)) r)
      _ = (K * T ^ r * T ^ (-q) * ρ ^ (-q)) * x ^ j := by
          rw [Real.mul_rpow hT.le (pow_nonneg hρ0.le _),
            Real.mul_rpow hT.le (pow_nonneg hρ0.le _), e1, e2, e3]
          linear_combination (K * T ^ r * T ^ (-q)) * key
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by
    rw [hx, ← Real.rpow_add hρ0]
    exact Real.rpow_lt_one hρ0.le hρ1 (by linarith)
  have hC0 : 0 ≤ K * T ^ r * T ^ (-q) * ρ ^ (-q) := by positivity
  calc ∑ i ∈ s, g i ^ r ≤ ∑ j ∈ range J, (K * T ^ r * T ^ (-q) * ρ ^ (-q)) * x ^ j :=
        hstep.trans (sum_le_sum hterm)
    _ = (K * T ^ r * T ^ (-q) * ρ ^ (-q)) * ∑ j ∈ range J, x ^ j := (mul_sum _ _ _).symm
    _ ≤ (K * T ^ r * T ^ (-q) * ρ ^ (-q)) * (1 - x)⁻¹ :=
        mul_le_mul_of_nonneg_left (by
          have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := J) hx0.le hx1
          rwa [← range_eq_Ico, pow_zero, one_div] at hg) hC0

private theorem dyadic_level_moment {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    {E K q r : ℝ} (hE : 0 ≤ E) (hK : 0 < K) (hq : 0 < q) (hqr : q < r)
    (h : ∀ δ : ℝ, 0 < δ → ((s.filter (fun i => δ * E < f i)).card : ℝ) ≤ K * δ ^ (-q)) :
    ∑ i ∈ s, f i ^ r ≤ (K * ((2 * K) ^ (1 / q)) ^ r * ((2 * K) ^ (1 / q)) ^ (-q) *
      (1 / 2 : ℝ) ^ (-q) * (1 - (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (-q))⁻¹) * E ^ r := by
  have hr : 0 < r := hq.trans hqr
  rcases hE.eq_or_lt with h0 | hEpos
  · subst h0
    set T : ℝ := (2 * K) ^ (1 / q) with hTdef
    have hT : 0 < T := Real.rpow_pos_of_pos (by positivity) _
    have hTq : T ^ (-q) = (2 * K)⁻¹ := by
      rw [hTdef, ← Real.rpow_mul (by positivity)]
      rw [show 1 / q * -q = -1 by field_simp]
      exact Real.rpow_neg_one _
    have hzero : ∀ i ∈ s, f i = 0 := by
      intro i hi
      by_contra hne
      have hpos : 0 < f i := lt_of_le_of_ne (hf i) (Ne.symm hne)
      have hcard := h T hT
      have hmem : i ∈ s.filter (fun j => T * 0 < f j) :=
        mem_filter.mpr ⟨hi, by rw [mul_zero]; exact hpos⟩
      have h1 : (1 : ℝ) ≤ (s.filter (fun j => T * 0 < f j)).card := by
        exact_mod_cast card_pos.mpr ⟨i, hmem⟩
      rw [hTq] at hcard
      have : K * (2 * K)⁻¹ = 1 / 2 := by field_simp
      linarith
    rw [sum_eq_zero (fun i hi => by rw [hzero i hi, Real.zero_rpow hr.ne']),
      Real.zero_rpow hr.ne', mul_zero]
  · have hunit := dyadic_unit_moment s (fun i => f i / E) (fun i => div_nonneg (hf i) hE)
      hK hq hqr (by
        intro δ hδ
        have hset : s.filter (fun i => δ < f i / E) = s.filter (fun i => δ * E < f i) := by
          apply filter_congr
          intro i _
          exact lt_div_iff₀ hEpos
        rw [hset]
        exact h δ hδ)
    have hsplit : ∑ i ∈ s, f i ^ r = (∑ i ∈ s, (f i / E) ^ r) * E ^ r := by
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [← Real.mul_rpow (div_nonneg (hf i) hE) hE, div_mul_cancel₀ _ hEpos.ne']
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hunit (Real.rpow_nonneg hE r)

private theorem level_set_card_le_M (M : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((range M).filter p).card ≤ M := by
  calc
    ((range M).filter p).card ≤ (range M).card := card_filter_le _ _
    _ = M := card_range M

theorem restriction_bound (A D : ℝ → ℝ)
    (hAD : ∀ ε : ℝ, 0 < ε → 0 < A ε ∧ 0 < D ε) :
    ∀ r : ℝ, 2 < r → ∃ C : ℝ, 0 < C ∧
      ∀ J w : ℕ, 5 ≤ J → wBig ≤ w → ∀ b : ℤ,
        0 ≤ b → b < WW J w → Amenable (WW J w) b → ∀ M : ℕ, 1 ≤ M →
          EnvelopingFourierBounds w (WW J w) b M A D →
          Restriction42 M (restrictionBeta w (WW J w) b M) r C := by
  intro r hr
  have hε : 0 < (r - 2) / 2 := by linarith
  obtain ⟨K, hK, H⟩ := level_set_bound A D hAD ((r - 2) / 2) hε
  have hq : 0 < 2 + (r - 2) / 2 := by linarith
  have hqr : 2 + (r - 2) / 2 < r := by linarith
  have hr0 : 0 < r := by linarith
  set q : ℝ := 2 + (r - 2) / 2 with hqdef
  set Cst : ℝ := K * ((2 * K) ^ (1 / q)) ^ r * ((2 * K) ^ (1 / q)) ^ (-q) *
      (1 / 2 : ℝ) ^ (-q) * (1 - (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (-q))⁻¹ with hCst
  have hx1 : (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (-q) < 1 := by
    rw [← Real.rpow_add (by norm_num)]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have hCpos : 0 < Cst := by
    have : 0 < (1 - (1 / 2 : ℝ) ^ r * (1 / 2 : ℝ) ^ (-q))⁻¹ := inv_pos.mpr (by linarith)
    positivity
  refine ⟨Cst ^ (1 / r), Real.rpow_pos_of_pos hCpos _, ?_⟩
  intro J w hJ hw b hb hbW hamen M hM hB a
  set E : ℝ := ((M : ℝ)⁻¹ * ∑ n ∈ range M,
      ‖a n‖ ^ 2 * restrictionBeta w (WW J w) b M n) ^ ((1 : ℝ) / 2) with hEdef
  have hE : 0 ≤ E := by
    apply Real.rpow_nonneg
    apply mul_nonneg (by positivity)
    exact sum_nonneg (fun n _ => mul_nonneg (by positivity)
      (restrictionBeta_nonneg w (WW J w) b M n))
  have hmom := dyadic_level_moment (range M)
    (fun ξ => ‖complexFhat M (fun n => a n * (restrictionBeta w (WW J w) b M n : ℂ)) ξ‖)
    (fun _ => norm_nonneg _) hE hK hq hqr (H J w hJ hw b hb hbW hamen M hM hB a)
  have hsum : 0 ≤ ∑ ξ ∈ range M,
      ‖complexFhat M (fun n => a n * (restrictionBeta w (WW J w) b M n : ℂ)) ξ‖ ^ r :=
    sum_nonneg (fun ξ _ => Real.rpow_nonneg (norm_nonneg _) r)
  have hroot := Real.rpow_le_rpow hsum hmom (by positivity : (0 : ℝ) ≤ 1 / r)
  rw [Real.mul_rpow hCpos.le (Real.rpow_nonneg hE r), ← Real.rpow_mul hE,
    mul_one_div_cancel hr0.ne', Real.rpow_one] at hroot
  exact hroot

#print axioms level_set_bound
#print axioms restriction_bound
end LeanLab.Teravainen2016.EnvelopingRestriction
