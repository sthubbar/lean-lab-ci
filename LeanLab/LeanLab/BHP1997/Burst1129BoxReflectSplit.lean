/-
P0069 Baker Harman Pintz 1997, pages 11, 50 and 53, read from papers/P0069-original.pdf.
Burst burst-20261129, unit S2-04 part 2, on the LEAF kept52_box_decomp of
Burst1129BoxReduceSplit.lean.

The paper treats t and -t together: the coefficients of the kept part of k_m are real and the
principal character is real, so the polynomial at 1/2 - it is the complex conjugate of the
polynomial at 1/2 + it. This file uses that to remove the blocks of negative height from the
LEAF. It is split into
1. kept52_box_decomp_pos, LEAF, HARD: the cutting into boxes for blocks with T0 <= a and b <= Y
   only.
2. the reflection, PROVED here: dirPoly_conj_one and kept_conj, the conjugation of a Dirichlet
   polynomial at the principal character, and the transport of the decomposition from the
   reflected set to S with conjugated coefficients.
kept52_box_decomp_of_pos has the exact statement of kept52_box_decomp.

New file, no new definition, no existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.Burst1129BoxReduceSplit

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- The principal character has real values. PROVED. -/
theorem conj_one_char {q : ℕ} (z : ZMod q) :
    (starRingEnd ℂ) ((1 : DirichletCharacter ℂ q) z) = (1 : DirichletCharacter ℂ q) z := by
  by_cases hu : IsUnit z
  · rw [MulChar.one_apply hu, map_one]
  · rw [MulChar.map_nonunit _ hu, map_zero]

/-- For a natural number n the power n^(conj s) is the conjugate of n^s. PROVED. -/
theorem natCast_cpow_conj (n : ℕ) (s : ℂ) :
    (n : ℂ) ^ ((starRingEnd ℂ) s) = (starRingEnd ℂ) ((n : ℂ) ^ s) := by
  have h := Complex.cpow_conj (n : ℂ) s (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [Complex.conj_natCast] at h
  exact h

/-- The conjugate of the point 1/2 + it is the point 1/2 - it. PROVED. -/
theorem conj_half (t : ℝ) : (starRingEnd ℂ) (Thm4.half t) = Thm4.half (-t) := by
  unfold Thm4.half
  apply Complex.ext <;> simp

/-- P0069 page 11: at the principal character the Dirichlet polynomial with conjugated
coefficients at 1/2 + it is the conjugate of the polynomial at 1/2 - it. PROVED. -/
theorem dirPoly_conj_one {q : ℕ} (e : ℕ → ℂ) (c₁ c₂ F : ℝ) (t : ℝ) :
    Thm4.dirPoly (fun n => (starRingEnd ℂ) (e n)) c₁ c₂ F (1 : DirichletCharacter ℂ q)
        (Thm4.half t) =
      (starRingEnd ℂ) (Thm4.dirPoly e c₁ c₂ F (1 : DirichletCharacter ℂ q) (Thm4.half (-t))) := by
  unfold Thm4.dirPoly
  rw [map_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [map_div₀, map_mul, conj_one_char, ← natCast_cpow_conj, conj_half, neg_neg]

/-- Display 3.1 is kept by conjugation of the coefficients. PROVED. -/
theorem coeffBound_conj {e : ℕ → ℂ} {B : ℝ} (h : Thm4.CoeffBound e B) :
    Thm4.CoeffBound (fun n => (starRingEnd ℂ) (e n)) B := by
  intro n
  have h1 : ‖(starRingEnd ℂ) (e n)‖ = ‖e n‖ := Complex.norm_conj (e n)
  show ‖(starRingEnd ℂ) (e n)‖ ≤ _
  rw [h1]
  exact h n

/-- P0069 page 53: the polynomial of the kept part of k_m at the principal character has real
coefficients, so its value at 1/2 + it is the conjugate of its value at 1/2 - it. PROVED. -/
theorem kept_conj {q : ℕ} (ε x : ℝ) (t : ℝ) :
    (∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      (starRingEnd ℂ) (∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_div₀, map_mul, conj_one_char, Complex.conj_ofReal, ← natCast_cpow_conj]
  congr 2
  apply Complex.ext <;> simp

/-! ### Helper lemmas for `kept52_box_decomp_pos` (AGY task303) -/

private theorem log_one_add_ge_half_t303 {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    δ / 2 ≤ Real.log (1 + δ) := by
  have hpos : (0 : ℝ) < 1 + δ := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have h2 : (1 + δ)⁻¹ - 1 = -δ / (1 + δ) := by field_simp; ring
  rw [h2] at h
  have h3 : δ / 2 ≤ δ / (1 + δ) := by
    rw [div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  linarith

private theorem pow_one_add_le_t303 {δ : ℝ} (h0 : 0 ≤ δ) (k : ℕ) (hk : (k : ℝ) * δ ≤ 1 / 2) :
    (1 + δ) ^ k ≤ 1 + 2 * (k : ℝ) * δ := by
  have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
  have h2 : (1 + δ) ^ k ≤ Real.exp ((k : ℝ) * δ) := by
    calc (1 + δ) ^ k ≤ (Real.exp δ) ^ k := pow_le_pow_left₀ (by linarith) h1 k
      _ = Real.exp ((k : ℝ) * δ) := by rw [← Real.exp_nat_mul]
  have hu : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) h0
  have h3 : 1 - (k : ℝ) * δ ≤ Real.exp (-((k : ℝ) * δ)) := by
    linarith [Real.add_one_le_exp (-((k : ℝ) * δ))]
  have hpos : 0 < 1 - (k : ℝ) * δ := by linarith
  have h4 : Real.exp ((k : ℝ) * δ) ≤ (1 - (k : ℝ) * δ)⁻¹ := by
    rw [Real.exp_neg] at h3
    have hmul : (1 - (k : ℝ) * δ) * Real.exp ((k : ℝ) * δ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h3 (Real.exp_pos ((k : ℝ) * δ)).le
      rwa [inv_mul_cancel₀ (Real.exp_pos _).ne'] at this
    exact (le_inv_iff₀' hpos).mpr hmul
  have h5 : (1 - (k : ℝ) * δ)⁻¹ ≤ 1 + 2 * (k : ℝ) * δ := by
    rw [inv_le_comm₀ hpos (by linarith)]
    rw [inv_le_iff_one_le_mul₀' (by linarith)]
    nlinarith
  exact h2.trans (h4.trans h5)

private theorem harmonic_short_interval_t303 {W η : ℝ} (hW : 1 ≤ W) (hη : 0 ≤ η) :
    ∑ n ∈ (Finset.range (⌊(1 + η) * W⌋₊ + 1)).filter
        (fun n : ℕ => W ≤ (n : ℝ) ∧ (n : ℝ) ≤ (1 + η) * W), (1 : ℝ) / (n : ℝ) ≤
      η + 2 / W := by
  set S := (Finset.range (⌊(1 + η) * W⌋₊ + 1)).filter
      (fun n : ℕ => W ≤ (n : ℝ) ∧ (n : ℝ) ≤ (1 + η) * W)
  have hWpos : 0 < W := by linarith
  have hsub : S ⊆ Finset.Icc ⌊W⌋₊ ⌊(1 + η) * W⌋₊ := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    refine Finset.mem_Icc.mpr ⟨Nat.floor_le_of_le hmem.2.1, ?_⟩
    exact Nat.le_floor hmem.2.2
  have hcard : (S.card : ℝ) ≤ η * W + 2 := by
    have h1 : S.card ≤ ⌊(1 + η) * W⌋₊ + 1 - ⌊W⌋₊ := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Icc] at this
      exact this
    have hle : ⌊W⌋₊ ≤ ⌊(1 + η) * W⌋₊ + 1 := by
      have : ⌊W⌋₊ ≤ ⌊(1 + η) * W⌋₊ := Nat.floor_le_floor (by nlinarith)
      omega
    have h2 : (S.card : ℝ) ≤ (⌊(1 + η) * W⌋₊ : ℝ) + 1 - (⌊W⌋₊ : ℝ) := by
      have h1' : (S.card : ℝ) ≤ ((⌊(1 + η) * W⌋₊ + 1 - ⌊W⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_sub hle, Nat.cast_add, Nat.cast_one] at h1'
      exact h1'
    have hfl1 : (⌊(1 + η) * W⌋₊ : ℝ) ≤ (1 + η) * W := Nat.floor_le (by positivity)
    have hfl2 : W < (⌊W⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one W
    linarith
  calc ∑ n ∈ S, (1 : ℝ) / (n : ℝ)
      ≤ ∑ _n ∈ S, (1 : ℝ) / W := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnW : W ≤ (n : ℝ) := (Finset.mem_filter.mp hn).2.1
        exact one_div_le_one_div_of_le hWpos hnW
    _ = (S.card : ℝ) * (1 / W) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (η * W + 2) * (1 / W) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = η + 2 / W := by field_simp

private theorem harmonic_sum_le_t303 (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      have hstep : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hstep, Finset.sum_insert (by simp)]
      have ih' := ih hk1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
      rw [Real.log_div hkpos.ne' hk1pos.ne'] at hlog
      have hdiff : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      rw [hdiff] at hlog
      linarith

private theorem rpow_log_le_rpow_t303 {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∃ C : ℝ, 2 ≤ C ∧ ∀ x : ℝ, C ≤ x → Real.log x ^ B ≤ x ^ c := by
  set α := c / (2 * B)
  have hα : 0 < α := by positivity
  set K := (1 / α) ^ B
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) B
  refine ⟨max 2 (K ^ (2 / c)), le_max_left _ _, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
  have hxK : K ^ (2 / c) ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : 0 < x := by linarith
  have hlog_le : Real.log x ≤ (1 / α) * x ^ α := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos α)
    rw [Real.log_rpow hxpos] at h1
    have h2 : α * Real.log x ≤ x ^ α := by linarith
    calc Real.log x = (1 / α) * (α * Real.log x) := by field_simp
      _ ≤ (1 / α) * x ^ α := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hpow : Real.log x ^ B ≤ K * x ^ (c / 2) := by
    have hlognn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    calc Real.log x ^ B ≤ ((1 / α) * x ^ α) ^ B :=
          Real.rpow_le_rpow hlognn hlog_le hB.le
      _ = (1 / α) ^ B * (x ^ α) ^ B :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hxpos.le _)
      _ = K * x ^ (c / 2) := by
          rw [← Real.rpow_mul hxpos.le]
          congr 2
          dsimp [α]; field_simp
  have hKx : K ≤ x ^ (c / 2) := by
    have := Real.rpow_le_rpow (Real.rpow_nonneg hK.le _) hxK (by positivity : 0 ≤ c / 2)
    rw [← Real.rpow_mul hK.le] at this
    have heq : 2 / c * (c / 2) = 1 := by field_simp
    rw [heq, Real.rpow_one] at this
    exact this
  calc Real.log x ^ B ≤ K * x ^ (c / 2) := hpow
    _ ≤ x ^ (c / 2) * x ^ (c / 2) :=
        mul_le_mul_of_nonneg_right hKx (Real.rpow_nonneg hxpos.le _)
    _ = x ^ c := by rw [← Real.rpow_add hxpos]; congr 1; ring

private theorem dirPoly_shift_t303 {q : ℕ} (a : ℕ → ℂ) (c₁ c₂ F : ℝ)
    (χ : DirichletCharacter ℂ q) (t T : ℝ) :
    Thm4.dirPoly a c₁ c₂ F χ (Thm4.half (t + T)) =
      Thm4.dirPoly (fun n => a n * (n : ℂ) ^ (-((T : ℂ) * I))) c₁ c₂ F χ (Thm4.half t) := by
  unfold Thm4.dirPoly Thm4.half
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have h1 : (1 / 2 + ((t + T : ℝ) : ℂ) * I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    have h2 : (1 / 2 + (t : ℂ) * I) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    simp only [Nat.cast_zero]
    rw [Complex.zero_cpow h1, Complex.zero_cpow h2, div_zero, div_zero]
  · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hsplit : (n : ℂ) ^ (1 / 2 + ((t + T : ℝ) : ℂ) * I) =
        (n : ℂ) ^ (1 / 2 + (t : ℂ) * I) * (n : ℂ) ^ ((T : ℂ) * I) := by
      rw [← Complex.cpow_add _ _ hn']; congr 1; push_cast; ring
    have hne1 : (n : ℂ) ^ (1 / 2 + (t : ℂ) * I) ≠ 0 :=
      fun h => hn' ((Complex.cpow_eq_zero_iff _ _).mp h).1
    have hne2 : (n : ℂ) ^ ((T : ℂ) * I) ≠ 0 :=
      fun h => hn' ((Complex.cpow_eq_zero_iff _ _).mp h).1
    simp only []
    rw [hsplit, Complex.cpow_neg]
    field_simp

private theorem norm_one_char_le_t303 {q : ℕ} (z : ZMod q) :
    ‖(1 : DirichletCharacter ℂ q) z‖ ≤ 1 := by
  by_cases hu : IsUnit z
  · rw [MulChar.one_apply hu, norm_one]
  · rw [MulChar.map_nonunit _ hu, norm_zero]; norm_num

private theorem prime_sum_trivial_bound_t303 {q : ℕ} {P u v : ℝ} (hP : 1 ≤ P)
    (hPu : P ≤ u) (huv : u ≤ v) (hv : v ≤ 2 * P) (t : ℝ) :
    ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
          (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
        (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
      2 * P ^ (1 / 2 : ℝ) := by
  set S := (Finset.range (⌊v⌋₊ + 1)).filter
      (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v)
  have hPpos : 0 < P := by linarith
  have hsub : S ⊆ Finset.Ioc ⌊P⌋₊ ⌊2 * P⌋₊ := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor (hm.2.2.2.trans hv)⟩
    exact Nat.floor_lt' (by intro h0; subst h0; simp at hm; linarith) |>.mpr (hPu.trans_lt hm.2.2.1)
  have hcard : (S.card : ℝ) ≤ 2 * P := by
    have hc : S.card ≤ ⌊2 * P⌋₊ - ⌊P⌋₊ := by
      have := Finset.card_le_card hsub
      rwa [Nat.card_Ioc] at this
    have hle : ⌊P⌋₊ ≤ ⌊2 * P⌋₊ := Nat.floor_le_floor (by linarith)
    have h1 : (S.card : ℝ) ≤ (⌊2 * P⌋₊ : ℝ) - (⌊P⌋₊ : ℝ) := by
      have : (S.card : ℝ) ≤ ((⌊2 * P⌋₊ - ⌊P⌋₊ : ℕ) : ℝ) := by exact_mod_cast hc
      rwa [Nat.cast_sub hle] at this
    have hfl1 : (⌊2 * P⌋₊ : ℝ) ≤ 2 * P := Nat.floor_le (by linarith)
    have hfl2 : P < (⌊P⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one P
    linarith
  have hterm : ∀ p ∈ S, ‖(1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
      P ^ (-(1 / 2 : ℝ)) := by
    intro p hp
    have hm := Finset.mem_filter.mp hp
    have hppos : 0 < p := hm.2.1.pos
    have hpP : P ≤ (p : ℝ) := (hPu.trans_lt hm.2.2.1).le
    rw [norm_div, Complex.norm_natCast_cpow_of_pos hppos]
    have hre : (Thm4.half t).re = 1 / 2 := by unfold Thm4.half; simp
    rw [hre]
    have h1 : ‖(1 : DirichletCharacter ℂ q) (p : ZMod q)‖ ≤ 1 := norm_one_char_le_t303 _
    have h2 : P ^ (1 / 2 : ℝ) ≤ (p : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hPpos.le hpP (by norm_num)
    calc ‖(1 : DirichletCharacter ℂ q) (p : ZMod q)‖ / (p : ℝ) ^ (1 / 2 : ℝ)
        ≤ 1 / (p : ℝ) ^ (1 / 2 : ℝ) := div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ 1 / P ^ (1 / 2 : ℝ) := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hPpos _) h2
      _ = P ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_neg hPpos.le, one_div]
  calc ‖∑ p ∈ S, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖
      ≤ ∑ p ∈ S, ‖(1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ := norm_sum_le _ _
    _ ≤ ∑ _p ∈ S, P ^ (-(1 / 2 : ℝ)) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * P ^ (-(1 / 2 : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * P) * P ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hPpos.le _)
    _ = 2 * P ^ (1 / 2 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_one P, ← Real.rpow_add hPpos]
        norm_num

private theorem h5_uniform_t303 {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))
    (C₀ : ℝ) (hC₀ : 2 ≤ C₀) :
    ∃ K : ℝ → ℝ, (∀ A' : ℝ, 0 < A' → 0 ≤ K A') ∧
      ∀ A' : ℝ, 0 < A' → ∀ x : ℝ, C₀ ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K A' * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  let K : ℝ → ℝ := fun A' =>
    if h : 0 < A' then
      let K₅ := Classical.choose (H5 A' h)
      let C₅ := Classical.choose (Classical.choose_spec (H5 A' h))
      max 0 (max K₅ (2 * Real.log (max C₀ C₅) ^ A'))
    else 0
  refine ⟨K, ?_, ?_⟩
  · intro A' hA'
    dsimp only [K]
    rw [dif_pos hA']
    exact le_max_left _ _
  · intro A' hA' x hx q hq hqQ P u v hP1 hP2 hPu huv hv t ht1 ht2
    dsimp only [K]
    rw [dif_pos hA']
    set K₅ := Classical.choose (H5 A' hA')
    set C₅ := Classical.choose (Classical.choose_spec (H5 A' hA'))
    have hspec := Classical.choose_spec (Classical.choose_spec (H5 A' hA'))
    have hx2 : 2 ≤ x := hC₀.trans hx
    have hxpos : 0 < x := by linarith
    have hY1 : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow (by linarith) (by linarith)
    have hPge1 : 1 ≤ P := (Real.one_le_rpow hY1 (by linarith [upperC1_ge hε8])).trans hP1
    have hPpos : 0 < P := by linarith
    have hlg : 0 < Real.log x := Real.log_pos (by linarith)
    by_cases hC : C₅ ≤ x
    · have h5 := hspec x hC q hq hqQ P u v hP1 hP2 hPu huv hv t ht1 ht2
      have hKle : K₅ ≤ max 0 (max K₅ (2 * Real.log (max C₀ C₅) ^ A')) :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      exact h5.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKle (Real.rpow_nonneg hPpos.le _))
        (Real.rpow_nonneg hlg.le _))
    · push_neg at hC
      have htriv := prime_sum_trivial_bound_t303 (q := q) hPge1 hPu huv hv t
      have hxmax : x ≤ max C₀ C₅ := le_trans hC.le (le_max_right _ _)
      have hlog_le : Real.log x ≤ Real.log (max C₀ C₅) := Real.log_le_log hxpos hxmax
      have h1 : 1 ≤ Real.log (max C₀ C₅) ^ A' * Real.log x ^ (-A') := by
        rw [Real.rpow_neg hlg.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hlg _)]
        exact Real.rpow_le_rpow hlg.le hlog_le hA'.le
      have hKle : 2 * Real.log (max C₀ C₅) ^ A' ≤
          max 0 (max K₅ (2 * Real.log (max C₀ C₅) ^ A')) :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      calc ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖
          ≤ 2 * P ^ (1 / 2 : ℝ) := htriv
        _ = 2 * P ^ (1 / 2 : ℝ) * 1 := by ring
        _ ≤ 2 * P ^ (1 / 2 : ℝ) * (Real.log (max C₀ C₅) ^ A' * Real.log x ^ (-A')) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * Real.log (max C₀ C₅) ^ A') * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by ring
        _ ≤ max 0 (max K₅ (2 * Real.log (max C₀ C₅) ^ A')) * P ^ (1 / 2 : ℝ) *
              Real.log x ^ (-A') :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hKle (Real.rpow_nonneg hPpos.le _))
              (Real.rpow_nonneg hlg.le _)

private theorem coeffBound_indicator_t303 {S : Finset ℕ} (hS : ∀ n ∈ S, 0 < n) :
    Thm4.CoeffBound (fun n => if n ∈ S then (1 : ℂ) else 0) 2 := by
  intro n
  by_cases hn : n ∈ S
  · rw [if_pos hn, norm_one]
    have hnpos : 0 < n := hS n hn
    have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      have : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hnpos.ne'⟩
      exact_mod_cast this
    exact Real.one_le_rpow h1 (by norm_num)
  · rw [if_neg hn, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

private theorem dirPoly_indicator_eq_t303 {q : ℕ} {S : Finset ℕ} {F : ℝ} (hF : 0 < F)
    (hS : ∀ n ∈ S, (1 / 4 : ℝ) * F < (n : ℝ) ∧ (n : ℝ) < 4 * F) (t : ℝ) :
    Thm4.dirPoly (fun n => if n ∈ S then (1 : ℂ) else 0) (1 / 4) 4 F
        (1 : DirichletCharacter ℂ q) (Thm4.half t) =
      ∑ n ∈ S, (1 : DirichletCharacter ℂ q) (n : ZMod q) / (n : ℂ) ^ Thm4.half t := by
  unfold Thm4.dirPoly
  set W := (Finset.range (⌊4 * F⌋₊ + 1)).filter
      (fun n : ℕ => (1 / 4 : ℝ) * F < (n : ℝ) ∧ (n : ℝ) < 4 * F)
  have hsub : S ⊆ W := by
    intro n hn
    obtain ⟨h1, h2⟩ := hS n hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h1, h2⟩
    exact Nat.lt_succ_of_le (Nat.le_floor h2.le)
  have hterm : ∀ n : ℕ,
      (if n ∈ S then (1 : ℂ) else 0) * (1 : DirichletCharacter ℂ q) (n : ZMod q) /
          (n : ℂ) ^ Thm4.half t =
        if n ∈ S then (1 : DirichletCharacter ℂ q) (n : ZMod q) / (n : ℂ) ^ Thm4.half t else 0 := by
    intro n; by_cases h : n ∈ S <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub]

private theorem coeffBound_conv_t303 {A B : Finset ℕ}
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b) :
    Thm4.CoeffBound (fun n => (((A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)).card : ℂ)) 2 := by
  intro n
  rw [Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hemp : (A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hm := Finset.mem_filter.mp hp
      have hp1 := hA p.1 (Finset.mem_product.mp hm.1).1
      have hp2 := hB p.2 (Finset.mem_product.mp hm.1).2
      have : 0 < p.1 * p.2 := Nat.mul_pos hp1 hp2
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · set F := (A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) (F : Set (ℕ × ℕ)) := by
      intro p hp q hq heq
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hp1 : 0 < p.1 := hA p.1 (Finset.mem_product.mp hp'.1).1
      have hmul : p.1 * p.2 = p.1 * q.2 := by rw [hp'.2, heq, hq'.2]
      exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1 hmul)
    have hsub : F.image (fun p : ℕ × ℕ => p.1) ⊆ n.divisors := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      have hp' := (Finset.mem_filter.mp hp).2
      exact Nat.mem_divisors.mpr ⟨⟨p.2, hp'.symm⟩, hn.ne'⟩
    have hcard : F.card ≤ n.divisors.card := by
      calc F.card = (F.image (fun p : ℕ × ℕ => p.1)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ n.divisors.card := Finset.card_le_card hsub
    have hd1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by
      have : 1 ≤ n.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn.ne'⟩
      exact_mod_cast this
    have hle : (F.card : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast hcard
    have hsq : (n.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) ^ (2 : ℝ) := by
      calc (n.divisors.card : ℝ) = (n.divisors.card : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n.divisors.card : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
    exact hle.trans hsq

private theorem dirPoly_conv_eq_mul_t303 {q : ℕ} {A B : Finset ℕ} {F : ℝ} (hF : 0 < F)
    (hA : ∀ a ∈ A, 0 < a) (hB : ∀ b ∈ B, 0 < b)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, (1 / 4 : ℝ) * F < ((a * b : ℕ) : ℝ) ∧ ((a * b : ℕ) : ℝ) < 4 * F)
    (t : ℝ) :
    Thm4.dirPoly (fun n => (((A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)).card : ℂ))
        (1 / 4) 4 F (1 : DirichletCharacter ℂ q) (Thm4.half t) =
      (∑ a ∈ A, (1 : DirichletCharacter ℂ q) (a : ZMod q) / (a : ℂ) ^ Thm4.half t) *
        (∑ b ∈ B, (1 : DirichletCharacter ℂ q) (b : ZMod q) / (b : ℂ) ^ Thm4.half t) := by
  unfold Thm4.dirPoly
  set W := (Finset.range (⌊4 * F⌋₊ + 1)).filter
      (fun n : ℕ => (1 / 4 : ℝ) * F < (n : ℝ) ∧ (n : ℝ) < 4 * F)
  have hmaps : ∀ p ∈ A ×ˢ B, p.1 * p.2 ∈ W := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨h1, h2⟩ := hAB p.1 hp1 p.2 hp2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, h1, h2⟩
    exact Nat.lt_succ_of_le (Nat.le_floor h2.le)
  have hmul : (∑ a ∈ A, (1 : DirichletCharacter ℂ q) (a : ZMod q) / (a : ℂ) ^ Thm4.half t) *
      (∑ b ∈ B, (1 : DirichletCharacter ℂ q) (b : ZMod q) / (b : ℂ) ^ Thm4.half t) =
      ∑ p ∈ A ×ˢ B, (1 : DirichletCharacter ℂ q) ((p.1 * p.2 : ℕ) : ZMod q) /
        ((p.1 * p.2 : ℕ) : ℂ) ^ Thm4.half t := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.cast_mul, Nat.cast_mul, map_mul, Complex.natCast_mul_natCast_cpow]
    ring
  rw [hmul, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hcongr : ∑ p ∈ (A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n),
      (1 : DirichletCharacter ℂ q) ((p.1 * p.2 : ℕ) : ZMod q) /
        ((p.1 * p.2 : ℕ) : ℂ) ^ Thm4.half t =
      ∑ _p ∈ (A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n),
        (1 : DirichletCharacter ℂ q) (n : ZMod q) / (n : ℂ) ^ Thm4.half t := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]

private noncomputable def validTuples_t303 (ε x : ℝ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  let Y := x ^ (11 / 20 + ε)
  let M := ⌊2 * Y⌋₊
  (Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun t =>
    let p1 := t.1; let p2 := t.2.1; let p3 := t.2.2.1; let n4 := t.2.2.2
    p1.Prime ∧ p2.Prime ∧ p3.Prime ∧
    Y ^ upperC1 ε ≤ (p3 : ℝ) ∧ p3 < p2 ∧ p2 < p1 ∧ (p1 : ℝ) < Y ^ upperC4 ε ∧
    p1 * p2 * p3 * n4 ∈ rightInterval ε x ∧
    upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y)
      (Real.log p3 / Real.log Y) ∧
    (∀ q ∈ n4.primeFactors, (p3 : ℝ) ≤ (q : ℝ))

private theorem upperKept_eq_card_validTuples_t303 {ε x : ℝ} (hY : 2 ≤ x ^ (11 / 20 + ε))
    {m : ℕ} (hm : m ∈ rightInterval ε x) :
    upperKept ε (x ^ (11 / 20 + ε)) m =
      (((validTuples_t303 ε x).filter
        (fun t => t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = m)).card : ℝ) := by
  set Y := x ^ (11 / 20 + ε)
  set M := ⌊2 * Y⌋₊
  have hm_ioc := Finset.mem_Ioc.mp hm
  have hm_pos : 0 < m := by
    have : 2 ≤ ⌊Y⌋₊ := Nat.le_floor hY
    omega
  have hm_le : m ≤ M := hm_ioc.2
  set F1 := m.primeFactors.filter (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ upperC4 ε)
  set F2 := fun p1 : ℕ => (m / p1 : ℕ).primeFactors.filter
      (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p1 : ℝ))
  set F3 := fun p1 p2 : ℕ => (m / p1 / p2 : ℕ).primeFactors.filter
      (fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ (p : ℝ) < (p2 : ℝ))
  set G := (F1.sigma fun p1 => (F2 p1).sigma fun p2 => F3 p1 p2).filter fun s =>
      upperPrimeCovered ε (Real.log s.1 / Real.log Y) (Real.log s.2.1 / Real.log Y)
        (Real.log s.2.2 / Real.log Y) ∧
      (∀ q ∈ (m / s.1 / s.2.1 / s.2.2 : ℕ).primeFactors, (s.2.2 : ℝ) ≤ (q : ℝ))
  have hLHS : upperKept ε Y m = (G.card : ℝ) := by
    unfold upperKept
    change (∑ p1 ∈ F1, ∑ p2 ∈ F2 p1, ∑ p3 ∈ F3 p1 p2,
        if upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y)
            (Real.log p3 / Real.log Y) then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) =
      (G.card : ℝ)
    have hite : ∀ p1 p2 p3 : ℕ,
        (if upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y)
            (Real.log p3 / Real.log Y) then upperRough (m / p1 / p2 / p3 : ℕ) (p3 : ℝ) else 0) =
        if upperPrimeCovered ε (Real.log p1 / Real.log Y) (Real.log p2 / Real.log Y)
            (Real.log p3 / Real.log Y) ∧
            (∀ q ∈ (m / p1 / p2 / p3 : ℕ).primeFactors, (p3 : ℝ) ≤ (q : ℝ)) then (1 : ℝ) else 0 := by
      intro p1 p2 p3
      unfold upperRough
      split_ifs <;> tauto
    simp_rw [hite]
    rw [← Finset.sum_sigma', ← Finset.sum_sigma']
    have hfilt : (∑ s ∈ F1.sigma (fun p1 => (F2 p1).sigma (fun p2 => F3 p1 p2)),
        if upperPrimeCovered ε (Real.log s.1 / Real.log Y) (Real.log s.2.1 / Real.log Y)
            (Real.log s.2.2 / Real.log Y) ∧
            (∀ q ∈ (m / s.1 / s.2.1 / s.2.2 : ℕ).primeFactors, (s.2.2 : ℝ) ≤ (q : ℝ))
        then (1 : ℝ) else 0) = (G.card : ℝ) := by
      rw [Finset.sum_boole]
      rfl
    convert hfilt using 1
    refine Finset.sum_nbij (fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma] at hx ⊢
      exact ⟨hx.1.1, hx.1.2, hx.2⟩
    · intro x _ y _ h
      cases x with | mk x1 x2 =>
      cases x1 with | mk a b =>
      cases y with | mk y1 y2 =>
      cases y1 with | mk c d =>
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    · intro s hs
      simp only [Finset.mem_sigma] at hs
      exact ⟨⟨⟨s.1, s.2.1⟩, s.2.2⟩, by simp [hs], rfl⟩
    · intro x _; rfl
  rw [hLHS]
  congr 1
  refine Finset.card_bij (fun s _ => (s.1, s.2.1, s.2.2, m / s.1 / s.2.1 / s.2.2)) ?_ ?_ ?_
  · intro s hs
    have hmem := Finset.mem_filter.mp hs
    have hs1 := Finset.mem_filter.mp (Finset.mem_sigma.mp hmem.1).1
    have hs2 := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hmem.1).2).1
    have hs3 := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hmem.1).2).2
    have hp1 := Nat.mem_primeFactors.mp hs1.1
    have hp2 := Nat.mem_primeFactors.mp hs2.1
    have hp3 := Nat.mem_primeFactors.mp hs3.1
    have hprod : s.1 * s.2.1 * s.2.2 * (m / s.1 / s.2.1 / s.2.2) = m := by
      have h1 : s.1 * (m / s.1) = m := Nat.mul_div_cancel' hp1.2.1
      have h2 : s.2.1 * (m / s.1 / s.2.1) = m / s.1 := Nat.mul_div_cancel' hp2.2.1
      have h3 : s.2.2 * (m / s.1 / s.2.1 / s.2.2) = m / s.1 / s.2.1 := Nat.mul_div_cancel' hp3.2.1
      calc s.1 * s.2.1 * s.2.2 * (m / s.1 / s.2.1 / s.2.2)
          = s.1 * (s.2.1 * (s.2.2 * (m / s.1 / s.2.1 / s.2.2))) := by ring
        _ = m := by rw [h3, h2, h1]
    have hn4pos : 0 < m / s.1 / s.2.1 / s.2.2 := by
      by_contra h0; push_neg at h0
      have : m / s.1 / s.2.1 / s.2.2 = 0 := by omega
      rw [this, mul_zero] at hprod; omega
    have hle1 : s.1 ≤ M := (Nat.le_of_dvd hm_pos hp1.2.1).trans hm_le
    have hle2 : s.2.1 ≤ M := by
      have : s.2.1 ≤ m := by
        rw [← hprod]
        calc s.2.1 ≤ s.1 * s.2.1 := Nat.le_mul_of_pos_left _ hp1.1.pos
          _ ≤ s.1 * s.2.1 * s.2.2 := Nat.le_mul_of_pos_right _ hp3.1.pos
          _ ≤ s.1 * s.2.1 * s.2.2 * (m / s.1 / s.2.1 / s.2.2) := Nat.le_mul_of_pos_right _ hn4pos
      exact this.trans hm_le
    have hle3 : s.2.2 ≤ M := by
      have : s.2.2 ≤ m := by
        rw [← hprod]
        calc s.2.2 ≤ s.1 * s.2.1 * s.2.2 := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1.1.pos hp2.1.pos)
          _ ≤ s.1 * s.2.1 * s.2.2 * (m / s.1 / s.2.1 / s.2.2) := Nat.le_mul_of_pos_right _ hn4pos
      exact this.trans hm_le
    have hle4 : m / s.1 / s.2.1 / s.2.2 ≤ M := by
      have : m / s.1 / s.2.1 / s.2.2 ≤ m := by
        rw [← hprod]
        exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos hp1.1.pos hp2.1.pos) hp3.1.pos)
      exact this.trans hm_le
    refine Finset.mem_filter.mpr ⟨?_, hprod⟩
    refine Finset.mem_filter.mpr ⟨?_, hp1.1, hp2.1, hp3.1, hs3.2.1, by exact_mod_cast hs3.2.2,
      by exact_mod_cast hs2.2.2, hs1.2.2, hprod ▸ hm, hmem.2.1, hmem.2.2⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1.1.pos, hle1⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp2.1.pos, hle2⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp3.1.pos, hle3⟩,
          Finset.mem_Icc.mpr ⟨hn4pos, hle4⟩⟩⟩⟩
  · intro s1 _ s2 _ h
    simp only [Prod.mk.injEq] at h
    cases s1 with | mk a1 b1 =>
    cases b1 with | mk a2 a3 =>
    cases s2 with | mk c1 d1 =>
    cases d1 with | mk c2 c3 =>
    obtain ⟨rfl, rfl, rfl, _⟩ := h
    rfl
  · intro t ht
    have htf := Finset.mem_filter.mp ht
    have htv := Finset.mem_filter.mp htf.1
    obtain ⟨hp1, hp2, hp3, hc1, h32, h21, hc4, _, hcov, hrough⟩ := htv.2
    have hprod : t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = m := htf.2
    have hd1 : m / t.1 = t.2.1 * t.2.2.1 * t.2.2.2 := by
      rw [← hprod, show t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = t.1 * (t.2.1 * t.2.2.1 * t.2.2.2) by ring]
      exact Nat.mul_div_right _ hp1.pos
    have hd2 : m / t.1 / t.2.1 = t.2.2.1 * t.2.2.2 := by
      rw [hd1, show t.2.1 * t.2.2.1 * t.2.2.2 = t.2.1 * (t.2.2.1 * t.2.2.2) by ring]
      exact Nat.mul_div_right _ hp2.pos
    have hd3 : m / t.1 / t.2.1 / t.2.2.1 = t.2.2.2 := by
      rw [hd2]
      exact Nat.mul_div_right _ hp3.pos
    have hne1 : m / t.1 ≠ 0 := by
      intro h0; rw [h0] at hd1; rw [← hprod, show t.1 * t.2.1 * t.2.2.1 * t.2.2.2 = t.1 * (t.2.1 * t.2.2.1 * t.2.2.2) by ring, ← hd1, mul_zero] at hm_pos; omega
    have hne2 : m / t.1 / t.2.1 ≠ 0 := by
      intro h0; rw [h0] at hd2; rw [hd2, mul_zero] at hd1; exact hne1 hd1
    have ht1_mem : t.1 ∈ F1 := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp1, ⟨t.2.1 * t.2.2.1 * t.2.2.2, by linarith⟩, hm_pos.ne'⟩,
        hc1.trans (by exact_mod_cast (h32.trans h21).le), hc4⟩
    have ht2_mem : t.2.1 ∈ F2 t.1 := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp2, ⟨t.2.2.1 * t.2.2.2, by rw [hd1]; ring⟩, hne1⟩,
        hc1.trans (by exact_mod_cast h32.le), by exact_mod_cast h21⟩
    have ht3_mem : t.2.2.1 ∈ F3 t.1 t.2.1 := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp3, ⟨t.2.2.2, by rw [hd2]⟩, hne2⟩,
        hc1, by exact_mod_cast h32⟩
    refine ⟨⟨t.1, ⟨t.2.1, t.2.2.1⟩⟩, Finset.mem_filter.mpr ⟨?_, hcov, hd3.symm ▸ hrough⟩, ?_⟩
    · simp only [Finset.mem_sigma]
      exact ⟨ht1_mem, ht2_mem, ht3_mem⟩
    · simp only [hd3]

private theorem kept_sum_eq_validTuples_t303 {q : ℕ} {ε x : ℝ} (hY : 2 ≤ x ^ (11 / 20 + ε))
    (t : ℝ) :
    (∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) *
        (1 : DirichletCharacter ℂ q) (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
      ∑ u ∈ validTuples_t303 ε x,
        (1 : DirichletCharacter ℂ q) ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ZMod q) /
          ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℂ) ^ Thm4.half t := by
  have hmaps : ∀ u ∈ validTuples_t303 ε x, u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∈ rightInterval ε x :=
    fun u hu => (Finset.mem_filter.mp hu).2.2.2.2.2.2.2.2.1
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [upperKept_eq_card_validTuples_t303 hY hm]
  have hcongr : ∑ u ∈ (validTuples_t303 ε x).filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = m),
      (1 : DirichletCharacter ℂ q) ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ZMod q) /
        ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℂ) ^ Thm4.half t =
      ∑ _u ∈ (validTuples_t303 ε x).filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = m),
        (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ Thm4.half t := by
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [(Finset.mem_filter.mp hu).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  rfl

private def arrPair_t303 (k : Fin 12) (a b c : ℝ) : ℝ × ℝ :=
  match k with
  | ⟨0, _⟩ => (a, b)
  | ⟨1, _⟩ => (b, a)
  | ⟨2, _⟩ => (a, c)
  | ⟨3, _⟩ => (c, a)
  | ⟨4, _⟩ => (b, c)
  | ⟨5, _⟩ => (c, b)
  | ⟨6, _⟩ => (a + b, c)
  | ⟨7, _⟩ => (c, a + b)
  | ⟨8, _⟩ => (a + c, b)
  | ⟨9, _⟩ => (b, a + c)
  | ⟨10, _⟩ => (b + c, a)
  | ⟨11, _⟩ => (a, b + c)

private theorem upperPrimeCovered_iff_arrPair_t303 (ε a b c : ℝ) :
    upperPrimeCovered ε a b c ↔
      ∃ k : Fin 12, upperPairRegion ε (arrPair_t303 k a b c).1 (arrPair_t303 k a b c).2 := by
  unfold upperPrimeCovered
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
    · exact ⟨5, h⟩
    · exact ⟨6, h⟩
    · exact ⟨7, h⟩
    · exact ⟨8, h⟩
    · exact ⟨9, h⟩
    · exact ⟨10, h⟩
    · exact ⟨11, h⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · exact Or.inl hk
    · exact Or.inr (Or.inl hk)
    · exact Or.inr (Or.inr (Or.inl hk))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hk)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hk))))))))))

private noncomputable def safePairRegion_t303 (ε η m₀ n₀ : ℝ) : Bool :=
  let t2 : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)
  let c1 : ℝ := (1 + 7 * t2) / 15 - ε
  let c2 : ℝ := (36 * t2 - 2) / 11 - ε
  decide (n₀ + 2 * η ≤ m₀ ∧ m₀ + 2 * η ≤ 1 / 2 ∧ c1 ≤ n₀ ∧ n₀ + 2 * η ≤ c2 ∧
    ((2 * n₀ + 4 * η - t2 + ε ≤ m₀ ∧ m₀ + 2 * η ≤ c2) ∨
      |4 * m₀ + 3 * n₀ - 2| + 14 * η ≤ t2 - ε ∨
      |4 * m₀ + n₀ - 2| + 10 * η ≤ t2 - ε))

private theorem safePairRegion_sound_t303 {ε η m₀ n₀ m n : ℝ} (hη : 0 ≤ η)
    (hs : safePairRegion_t303 ε η m₀ n₀ = true)
    (hm1 : m₀ ≤ m) (hm2 : m ≤ m₀ + 2 * η) (hn1 : n₀ ≤ n) (hn2 : n ≤ n₀ + 2 * η) :
    upperPairRegion ε m n := by
  unfold safePairRegion_t303 at hs
  rw [decide_eq_true_eq] at hs
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  unfold upperPairRegion
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_⟩
  rcases h5 with ⟨ha, hb⟩ | hP1 | hP2
  · exact Or.inl ⟨by linarith, by linarith⟩
  · right; left
    rw [abs_le] at hP1 ⊢
    constructor <;> linarith
  · right; right
    rw [abs_le] at hP2 ⊢
    constructor <;> linarith

private theorem safePairRegion_fail_slab_t303 {ε η m₀ n₀ m n : ℝ} (hη : 0 ≤ η)
    (hu : upperPairRegion ε m n)
    (hm1 : m₀ ≤ m) (hm2 : m ≤ m₀ + 2 * η) (hn1 : n₀ ≤ n) (hn2 : n ≤ n₀ + 2 * η)
    (hf : safePairRegion_t303 ε η m₀ n₀ = false) :
    let t2 : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)
    let c1 : ℝ := (1 + 7 * t2) / 15 - ε
    let c2 : ℝ := (36 * t2 - 2) / 11 - ε
    |m - n| ≤ 4 * η ∨
    |m - 1 / 2| ≤ 4 * η ∨
    |n - c1| ≤ 4 * η ∨
    |n - c2| ≤ 4 * η ∨
    |m - 2 * n - (-t2 + ε)| ≤ 8 * η ∨
    |m - c2| ≤ 4 * η ∨
    |4 * m + 3 * n - (2 + (t2 - ε))| ≤ 28 * η ∨
    |4 * m + 3 * n - (2 - (t2 - ε))| ≤ 28 * η ∨
    |4 * m + n - (2 + (t2 - ε))| ≤ 20 * η ∨
    |4 * m + n - (2 - (t2 - ε))| ≤ 20 * η := by
  unfold safePairRegion_t303 at hf
  rw [decide_eq_false_iff_not] at hf
  unfold upperPairRegion at hu
  obtain ⟨u1, u2, u3, u4, u5⟩ := hu
  set t2 : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)
  set c1 : ℝ := (1 + 7 * t2) / 15 - ε
  set c2 : ℝ := (36 * t2 - 2) / 11 - ε
  by_cases h1 : n₀ + 2 * η ≤ m₀
  · by_cases h2 : m₀ + 2 * η ≤ 1 / 2
    · by_cases h3 : c1 ≤ n₀
      · by_cases h4 : n₀ + 2 * η ≤ c2
        · rcases u5 with ⟨ua, ub⟩ | uP1 | uP2
          · by_cases ha : 2 * n₀ + 4 * η - t2 + ε ≤ m₀
            · by_cases hb : m₀ + 2 * η ≤ c2
              · exact absurd ⟨h1, h2, h3, h4, Or.inl ⟨ha, hb⟩⟩ hf
              · push_neg at hb
                exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))))))
            · push_neg at ha
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)))))
          · have hfail : ¬ (|4 * m₀ + 3 * n₀ - 2| + 14 * η ≤ t2 - ε) :=
              fun h => hf ⟨h1, h2, h3, h4, Or.inr (Or.inl h)⟩
            push_neg at hfail
            rw [abs_le] at uP1
            by_cases hsign : 0 ≤ 4 * m₀ + 3 * n₀ - 2
            · rw [abs_of_nonneg hsign] at hfail
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)))))))
            · push_neg at hsign
              rw [abs_of_neg hsign] at hfail
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))))))))
          · have hfail : ¬ (|4 * m₀ + n₀ - 2| + 10 * η ≤ t2 - ε) :=
              fun h => hf ⟨h1, h2, h3, h4, Or.inr (Or.inr h)⟩
            push_neg at hfail
            rw [abs_le] at uP2
            by_cases hsign : 0 ≤ 4 * m₀ + n₀ - 2
            · rw [abs_of_nonneg hsign] at hfail
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)))))))))
            · push_neg at hsign
              rw [abs_of_neg hsign] at hfail
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (abs_le.mpr ⟨by linarith, by linarith⟩)))))))))
        · push_neg at h4
          exact Or.inr (Or.inr (Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))))
      · push_neg at h3
        exact Or.inr (Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)))
    · push_neg at h2
      exact Or.inr (Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩))
  · push_neg at h1
    exact Or.inl (abs_le.mpr ⟨by linarith, by linarith⟩)

private theorem pinned_harmonic_bound_t303 (M : ℕ) {W_min η : ℝ} (hWmin : 2 ≤ W_min)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (W : ℕ × ℕ × ℕ → ℝ) :
    ∑ t ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
        (fun t => W_min ≤ (t.1 : ℝ) ∧ W (t.2.1, t.2.2.1, t.2.2.2) ≤ (t.1 : ℝ) ∧
          (t.1 : ℝ) ≤ (1 + η) * W (t.2.1, t.2.2.1, t.2.2.2)),
        (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) ≤
      (η + 4 / W_min) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 := by
  set I := Finset.Icc 1 M
  set H := ∑ k ∈ I, (1 : ℝ) / (k : ℝ)
  set P : ℕ × ℕ × ℕ × ℕ → Prop := fun t =>
    W_min ≤ (t.1 : ℝ) ∧ W (t.2.1, t.2.2.1, t.2.2.2) ≤ (t.1 : ℝ) ∧
      (t.1 : ℝ) ≤ (1 + η) * W (t.2.1, t.2.2.1, t.2.2.2)
  have hsum_eq :
      ∑ t ∈ (I ×ˢ I ×ˢ I ×ˢ I).filter P,
          (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) =
      ∑ u ∈ I ×ˢ I ×ˢ I,
        (∑ a ∈ I.filter (fun a => W_min ≤ (a : ℝ) ∧ W u ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 + η) * W u),
          (1 : ℝ) / (a : ℝ)) * (1 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) := by
    rw [Finset.sum_filter]
    rw [Finset.sum_product, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  rw [hsum_eq]
  have hinner : ∀ u ∈ I ×ˢ I ×ˢ I,
      ∑ a ∈ I.filter (fun a => W_min ≤ (a : ℝ) ∧ W u ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 + η) * W u),
        (1 : ℝ) / (a : ℝ) ≤ η + 4 / W_min := by
    intro u _
    set S := I.filter (fun a => W_min ≤ (a : ℝ) ∧ W u ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 + η) * W u)
    by_cases hne : S.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      have ha₀' := (Finset.mem_filter.mp ha₀).2
      have hWu_ge : W_min / 2 ≤ W u := by nlinarith
      have hWu1 : 1 ≤ W u := by linarith
      have hsub : S ⊆ (Finset.range (⌊(1 + η) * W u⌋₊ + 1)).filter
          (fun n : ℕ => W u ≤ (n : ℝ) ∧ (n : ℝ) ≤ (1 + η) * W u) := by
        intro a ha
        have ha' := (Finset.mem_filter.mp ha).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ha'.2.1, ha'.2.2⟩
        exact Nat.lt_succ_of_le (Nat.le_floor ha'.2.2)
      calc ∑ a ∈ S, (1 : ℝ) / (a : ℝ)
          ≤ ∑ a ∈ (Finset.range (⌊(1 + η) * W u⌋₊ + 1)).filter
              (fun n : ℕ => W u ≤ (n : ℝ) ∧ (n : ℝ) ≤ (1 + η) * W u), (1 : ℝ) / (a : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ η + 2 / W u := harmonic_short_interval_t303 hWu1 hη0
        _ ≤ η + 4 / W_min := by
            have : 2 / W u ≤ 4 / W_min := by
              rw [div_le_div_iff₀ (by linarith) (by linarith)]
              linarith
            linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  calc ∑ u ∈ I ×ˢ I ×ˢ I,
        (∑ a ∈ I.filter (fun a => W_min ≤ (a : ℝ) ∧ W u ≤ (a : ℝ) ∧ (a : ℝ) ≤ (1 + η) * W u),
          (1 : ℝ) / (a : ℝ)) * (1 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)))
      ≤ ∑ u ∈ I ×ˢ I ×ˢ I, (η + 4 / W_min) * (1 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ))) := by
        refine Finset.sum_le_sum fun u hu => ?_
        exact mul_le_mul_of_nonneg_right (hinner u hu) (by positivity)
    _ = (η + 4 / W_min) * ∑ u ∈ I ×ˢ I ×ˢ I, (1 : ℝ) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)) := by
        rw [← Finset.mul_sum]
    _ = (η + 4 / W_min) * H ^ 3 := by
        congr 1
        rw [Finset.sum_product, Finset.sum_product]
        have h3 : H ^ 3 = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (1 : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ)) := by
          rw [pow_three]
          dsimp [H]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => ?_
          ring
        exact h3.symm

private theorem pinned_harmonic_bound2_t303 (M : ℕ) {W_min η : ℝ} (hWmin : 2 ≤ W_min)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (W : ℕ × ℕ × ℕ → ℝ) :
    ∑ t ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
        (fun t => W_min ≤ (t.2.1 : ℝ) ∧ W (t.1, t.2.2.1, t.2.2.2) ≤ (t.2.1 : ℝ) ∧
          (t.2.1 : ℝ) ≤ (1 + η) * W (t.1, t.2.2.1, t.2.2.2)),
        (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) ≤
      (η + 4 / W_min) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 := by
  have h := pinned_harmonic_bound_t303 M hWmin hη0 hη1 W
  refine le_trans ?_ h
  apply le_of_eq
  refine Finset.sum_nbij (fun t => (t.2.1, t.1, t.2.2.1, t.2.2.2)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
    exact ⟨⟨ht.1.2.1, ht.1.1, ht.1.2.2.1, ht.1.2.2.2⟩, ht.2⟩
  · intro t1 _ t2 _ heq
    simp only [Prod.mk.injEq] at heq
    rcases t1 with ⟨a1, b1, c1, d1⟩
    rcases t2 with ⟨a2, b2, c2, d2⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    rfl
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_product] at hs
    refine ⟨(s.2.1, s.1, s.2.2.1, s.2.2.2), ?_, by rcases s with ⟨a, b, c, d⟩; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hs.1.2.1, hs.1.1, hs.1.2.2.1, hs.1.2.2.2⟩, hs.2⟩
  · intro t _; ring

private theorem pinned_harmonic_bound3_t303 (M : ℕ) {W_min η : ℝ} (hWmin : 2 ≤ W_min)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (W : ℕ × ℕ × ℕ → ℝ) :
    ∑ t ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
        (fun t => W_min ≤ (t.2.2.1 : ℝ) ∧ W (t.1, t.2.1, t.2.2.2) ≤ (t.2.2.1 : ℝ) ∧
          (t.2.2.1 : ℝ) ≤ (1 + η) * W (t.1, t.2.1, t.2.2.2)),
        (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) ≤
      (η + 4 / W_min) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 := by
  have h := pinned_harmonic_bound_t303 M hWmin hη0 hη1 W
  refine le_trans ?_ h
  apply le_of_eq
  refine Finset.sum_nbij (fun t => (t.2.2.1, t.1, t.2.1, t.2.2.2)) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_product] at ht ⊢
    exact ⟨⟨ht.1.2.2.1, ht.1.1, ht.1.2.1, ht.1.2.2.2⟩, ht.2⟩
  · intro t1 _ t2 _ heq
    simp only [Prod.mk.injEq] at heq
    rcases t1 with ⟨a1, b1, c1, d1⟩
    rcases t2 with ⟨a2, b2, c2, d2⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
    rfl
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_product] at hs
    refine ⟨(s.2.1, s.2.2.1, s.1, s.2.2.2), ?_, by rcases s with ⟨a, b, c, d⟩; rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hs.1.2.1, hs.1.2.2.1, hs.1.1, hs.1.2.2.2⟩, hs.2⟩
  · intro t _; ring

private theorem linear_slab_harmonic_bound_t303 (M : ℕ) {Y δ W_min C : ℝ}
    (hY : 2 ≤ Y) (hδ0 : 0 < δ) (hWmin : 2 ≤ W_min)
    (c₁ c₂ c₃ : ℤ) (hcnz : c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0) (w : ℕ) (hw : 2 * (w : ℝ) * δ ≤ 1 / 2) :
    ∑ t ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
        (fun t => W_min ≤ (t.1 : ℝ) ∧ W_min ≤ (t.2.1 : ℝ) ∧ W_min ≤ (t.2.2.1 : ℝ) ∧
          |(c₁ : ℝ) * (Real.log t.1 / Real.log Y) + (c₂ : ℝ) * (Real.log t.2.1 / Real.log Y) +
            (c₃ : ℝ) * (Real.log t.2.2.1 / Real.log Y) - C| ≤
            (w : ℝ) * (Real.log (1 + δ) / Real.log Y)),
        (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) ≤
      (4 * (w : ℝ) * δ + 4 / W_min) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 := by
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlog1d : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  have hpow : (1 + δ) ^ (2 * w) ≤ 1 + 4 * (w : ℝ) * δ := by
    have h := pow_one_add_le_t303 hδ0.le (2 * w) (by push_cast; linarith)
    push_cast at h; linarith
  have hη0 : 0 ≤ 4 * (w : ℝ) * δ := by positivity
  have hη1 : 4 * (w : ℝ) * δ ≤ 1 := by linarith
  have hexp_step : ∀ {p : ℕ} {L₀ : ℝ}, (0 : ℝ) < (p : ℝ) →
      |Real.log (p : ℝ) - L₀| ≤ (w : ℝ) * Real.log (1 + δ) →
      Real.exp (L₀ - (w : ℝ) * Real.log (1 + δ)) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (1 + 4 * (w : ℝ) * δ) * Real.exp (L₀ - (w : ℝ) * Real.log (1 + δ)) := by
    intro p L₀ hp hlog
    rw [abs_le] at hlog
    constructor
    · calc Real.exp (L₀ - (w : ℝ) * Real.log (1 + δ)) ≤ Real.exp (Real.log (p : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (p : ℝ) := Real.exp_log hp
    · calc (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp).symm
        _ ≤ Real.exp (L₀ + (w : ℝ) * Real.log (1 + δ)) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (2 * (w : ℝ) * Real.log (1 + δ)) * Real.exp (L₀ - (w : ℝ) * Real.log (1 + δ)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ = (1 + δ) ^ (2 * w) * Real.exp (L₀ - (w : ℝ) * Real.log (1 + δ)) := by
            congr 1
            rw [show 2 * (w : ℝ) * Real.log (1 + δ) = ((2 * w : ℕ) : ℝ) * Real.log (1 + δ) by push_cast; ring,
              Real.exp_nat_mul, Real.exp_log (by linarith)]
        _ ≤ (1 + 4 * (w : ℝ) * δ) * Real.exp (L₀ - (w : ℝ) * Real.log (1 + δ)) :=
            mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
  have hdiv_abs : ∀ {c : ℤ} {a b : ℝ}, c ≠ 0 → |(c : ℝ) * a - b| ≤ (w : ℝ) * Real.log (1 + δ) →
      |a - b / (c : ℝ)| ≤ (w : ℝ) * Real.log (1 + δ) := by
    intro c a b hc hab
    have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have hge1 : (1 : ℝ) ≤ |(c : ℝ)| := by
      have : (1 : ℤ) ≤ |c| := Int.one_le_abs hc
      exact_mod_cast this
    have hmul : |(c : ℝ)| * |a - b / (c : ℝ)| = |(c : ℝ) * a - b| := by
      rw [← abs_mul]; congr 1; field_simp
    calc |a - b / (c : ℝ)| = 1 * |a - b / (c : ℝ)| := by ring
      _ ≤ |(c : ℝ)| * |a - b / (c : ℝ)| := mul_le_mul_of_nonneg_right hge1 (abs_nonneg _)
      _ = |(c : ℝ) * a - b| := hmul
      _ ≤ (w : ℝ) * Real.log (1 + δ) := hab
  rcases hcnz with hc1 | hc2 | hc3
  · let W : ℕ × ℕ × ℕ → ℝ := fun u =>
      Real.exp ((C * Real.log Y - (c₂ : ℝ) * Real.log u.1 - (c₃ : ℝ) * Real.log u.2.1) / (c₁ : ℝ) -
        (w : ℝ) * Real.log (1 + δ))
    refine le_trans ?_ (pinned_harmonic_bound_t303 M hWmin hη0 hη1 W)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro t ht
    obtain ⟨hmem, h1, h2, h3, hslab⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨hmem, h1, ?_⟩
    have hslab' : |(c₁ : ℝ) * Real.log t.1 - (C * Real.log Y - (c₂ : ℝ) * Real.log t.2.1 -
        (c₃ : ℝ) * Real.log t.2.2.1)| ≤ (w : ℝ) * Real.log (1 + δ) := by
      have hmul := mul_le_mul_of_nonneg_right hslab hlogY.le
      rw [← abs_of_pos hlogY, ← abs_mul] at hmul
      have h1' : ((c₁ : ℝ) * (Real.log t.1 / Real.log Y) + (c₂ : ℝ) * (Real.log t.2.1 / Real.log Y) +
          (c₃ : ℝ) * (Real.log t.2.2.1 / Real.log Y) - C) * Real.log Y =
          (c₁ : ℝ) * Real.log t.1 - (C * Real.log Y - (c₂ : ℝ) * Real.log t.2.1 -
            (c₃ : ℝ) * Real.log t.2.2.1) := by field_simp; ring
      have h2' : (w : ℝ) * (Real.log (1 + δ) / Real.log Y) * Real.log Y =
          (w : ℝ) * Real.log (1 + δ) := by field_simp
      rw [h1', h2'] at hmul
      exact hmul
    exact hexp_step (by linarith) (hdiv_abs hc1 hslab')
  · let W : ℕ × ℕ × ℕ → ℝ := fun u =>
      Real.exp ((C * Real.log Y - (c₁ : ℝ) * Real.log u.1 - (c₃ : ℝ) * Real.log u.2.1) / (c₂ : ℝ) -
        (w : ℝ) * Real.log (1 + δ))
    refine le_trans ?_ (pinned_harmonic_bound2_t303 M hWmin hη0 hη1 W)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro t ht
    obtain ⟨hmem, h1, h2, h3, hslab⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨hmem, h2, ?_⟩
    have hslab' : |(c₂ : ℝ) * Real.log t.2.1 - (C * Real.log Y - (c₁ : ℝ) * Real.log t.1 -
        (c₃ : ℝ) * Real.log t.2.2.1)| ≤ (w : ℝ) * Real.log (1 + δ) := by
      have hmul := mul_le_mul_of_nonneg_right hslab hlogY.le
      rw [← abs_of_pos hlogY, ← abs_mul] at hmul
      have h1' : ((c₁ : ℝ) * (Real.log t.1 / Real.log Y) + (c₂ : ℝ) * (Real.log t.2.1 / Real.log Y) +
          (c₃ : ℝ) * (Real.log t.2.2.1 / Real.log Y) - C) * Real.log Y =
          (c₂ : ℝ) * Real.log t.2.1 - (C * Real.log Y - (c₁ : ℝ) * Real.log t.1 -
            (c₃ : ℝ) * Real.log t.2.2.1) := by field_simp; ring
      have h2' : (w : ℝ) * (Real.log (1 + δ) / Real.log Y) * Real.log Y =
          (w : ℝ) * Real.log (1 + δ) := by field_simp
      rw [h1', h2'] at hmul
      exact hmul
    exact hexp_step (by linarith) (hdiv_abs hc2 hslab')
  · let W : ℕ × ℕ × ℕ → ℝ := fun u =>
      Real.exp ((C * Real.log Y - (c₁ : ℝ) * Real.log u.1 - (c₂ : ℝ) * Real.log u.2.1) / (c₃ : ℝ) -
        (w : ℝ) * Real.log (1 + δ))
    refine le_trans ?_ (pinned_harmonic_bound3_t303 M hWmin hη0 hη1 W)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro t ht
    obtain ⟨hmem, h1, h2, h3, hslab⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨hmem, h3, ?_⟩
    have hslab' : |(c₃ : ℝ) * Real.log t.2.2.1 - (C * Real.log Y - (c₁ : ℝ) * Real.log t.1 -
        (c₂ : ℝ) * Real.log t.2.1)| ≤ (w : ℝ) * Real.log (1 + δ) := by
      have hmul := mul_le_mul_of_nonneg_right hslab hlogY.le
      rw [← abs_of_pos hlogY, ← abs_mul] at hmul
      have h1' : ((c₁ : ℝ) * (Real.log t.1 / Real.log Y) + (c₂ : ℝ) * (Real.log t.2.1 / Real.log Y) +
          (c₃ : ℝ) * (Real.log t.2.2.1 / Real.log Y) - C) * Real.log Y =
          (c₃ : ℝ) * Real.log t.2.2.1 - (C * Real.log Y - (c₁ : ℝ) * Real.log t.1 -
            (c₂ : ℝ) * Real.log t.2.1) := by field_simp; ring
      have h2' : (w : ℝ) * (Real.log (1 + δ) / Real.log Y) * Real.log Y =
          (w : ℝ) * Real.log (1 + δ) := by field_simp
      rw [h1', h2'] at hmul
      exact hmul
    exact hexp_step (by linarith) (hdiv_abs hc3 hslab')

private theorem arrPair_linear_slab_bound_t303 (M : ℕ) {Y δ W_min C : ℝ}
    (hY : 2 ≤ Y) (hδ0 : 0 < δ) (hWmin : 2 ≤ W_min)
    (k : Fin 12) (α β : ℤ) (hαβ : α ≠ 0 ∨ β ≠ 0) (w : ℕ) (hw : 2 * (w : ℝ) * δ ≤ 1 / 2) :
    ∑ t ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
        (fun t => W_min ≤ (t.1 : ℝ) ∧ W_min ≤ (t.2.1 : ℝ) ∧ W_min ≤ (t.2.2.1 : ℝ) ∧
          |(α : ℝ) * (arrPair_t303 k (Real.log t.1 / Real.log Y) (Real.log t.2.1 / Real.log Y)
              (Real.log t.2.2.1 / Real.log Y)).1 +
            (β : ℝ) * (arrPair_t303 k (Real.log t.1 / Real.log Y) (Real.log t.2.1 / Real.log Y)
              (Real.log t.2.2.1 / Real.log Y)).2 - C| ≤
            (w : ℝ) * (Real.log (1 + δ) / Real.log Y)),
        (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) ≤
      (4 * (w : ℝ) * δ + 4 / W_min) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 := by
  have hsimp : ∀ (c₁ c₂ c₃ : ℤ), c₁ ≠ 0 ∨ c₂ ≠ 0 ∨ c₃ ≠ 0 →
      (∀ a b c : ℝ, (α : ℝ) * (arrPair_t303 k a b c).1 + (β : ℝ) * (arrPair_t303 k a b c).2 - C =
        (c₁ : ℝ) * a + (c₂ : ℝ) * b + (c₃ : ℝ) * c - C) →
      ∑ t ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
          (fun t => W_min ≤ (t.1 : ℝ) ∧ W_min ≤ (t.2.1 : ℝ) ∧ W_min ≤ (t.2.2.1 : ℝ) ∧
            |(α : ℝ) * (arrPair_t303 k (Real.log t.1 / Real.log Y) (Real.log t.2.1 / Real.log Y)
                (Real.log t.2.2.1 / Real.log Y)).1 +
              (β : ℝ) * (arrPair_t303 k (Real.log t.1 / Real.log Y) (Real.log t.2.1 / Real.log Y)
                (Real.log t.2.2.1 / Real.log Y)).2 - C| ≤
              (w : ℝ) * (Real.log (1 + δ) / Real.log Y)),
          (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) ≤
        (4 * (w : ℝ) * δ + 4 / W_min) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 3 := by
    intro c₁ c₂ c₃ hnz heq
    simp_rw [heq]
    exact linear_slab_harmonic_bound_t303 M hY hδ0 hWmin c₁ c₂ c₃ hnz w hw (C := C)
  fin_cases k
  · exact hsimp α β 0 (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)
  · exact hsimp β α 0 (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)
  · exact hsimp α 0 β (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)
  · exact hsimp β 0 α (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)
  · exact hsimp 0 α β (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)
  · exact hsimp 0 β α (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)
  · exact hsimp α α β (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)
  · exact hsimp β β α (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)
  · exact hsimp α β α (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)
  · exact hsimp β α β (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)
  · exact hsimp β α α (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)
  · exact hsimp α β β (by tauto) (fun a b c => by dsimp [arrPair_t303]; push_cast; ring)

private theorem buchstab_boundary_harmonic_bound_t303 (M : ℕ) {δ W_min : ℝ}
    (hδ0 : 0 ≤ δ) (hWmin : 1 ≤ W_min) :
    ∑ t ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter
        (fun t => W_min ≤ (t.2.2.1 : ℝ) ∧
          ∃ q' ∈ t.2.2.2.primeFactors, (t.2.2.1 : ℝ) ≤ (q' : ℝ) ∧
            (q' : ℝ) ≤ (1 + δ) * (t.2.2.1 : ℝ)),
        (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) ≤
      (δ + 2 / W_min) * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 4 := by
  set I := Finset.Icc 1 M
  set H := ∑ k ∈ I, (1 : ℝ) / (k : ℝ)
  set B := (I ×ˢ I ×ˢ I ×ˢ I).filter
      (fun t => W_min ≤ (t.2.2.1 : ℝ) ∧
        ∃ q' ∈ t.2.2.2.primeFactors, (t.2.2.1 : ℝ) ≤ (q' : ℝ) ∧
          (q' : ℝ) ≤ (1 + δ) * (t.2.2.1 : ℝ))
  let S5 := ((I ×ˢ I ×ˢ I ×ˢ I).filter fun u => W_min ≤ (u.2.2.1 : ℝ)).sigma fun u =>
      (Finset.range (⌊(1 + δ) * (u.2.2.1 : ℝ)⌋₊ + 1)).filter
        (fun q' : ℕ => (u.2.2.1 : ℝ) ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ (1 + δ) * (u.2.2.1 : ℝ))
  have hinj : ∀ t ∈ B, ∃ x ∈ S5,
      (x.1.1, x.1.2.1, x.1.2.2.1, x.2 * x.1.2.2.2) = t := by
    intro t ht
    obtain ⟨hmem, hW, q', hq', hq1, hq2⟩ := Finset.mem_filter.mp ht
    have hqp := Nat.mem_primeFactors.mp hq'
    set k := t.2.2.2 / q'
    have hmul : q' * k = t.2.2.2 := Nat.mul_div_cancel' hqp.2.1
    have ht4 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hmem).2).2).2
    have hk_pos : 1 ≤ k := by
      by_contra hk0; push_neg at hk0
      have : k = 0 := by omega
      rw [this, mul_zero] at hmul; omega
    have hk_le : k ≤ M := (Nat.div_le_self _ _).trans ht4.2
    refine ⟨⟨(t.1, t.2.1, t.2.2.1, k), q'⟩, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨?_, hW⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hq1, hq2⟩⟩
      · simp only [Finset.mem_product] at hmem ⊢
        exact ⟨hmem.1, hmem.2.1, hmem.2.2.1, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩⟩
      · exact Nat.lt_succ_of_le (Nat.le_floor hq2)
    · simp only [hmul]
  have hle : ∑ t ∈ B, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) ≤
      ∑ x ∈ S5, (1 : ℝ) / ((x.1.1 : ℝ) * (x.1.2.1 : ℝ) * (x.1.2.2.1 : ℝ) *
        (x.1.2.2.2 : ℝ) * (x.2 : ℝ)) := by
    let f : (Σ _ : ℕ × ℕ × ℕ × ℕ, ℕ) → ℕ × ℕ × ℕ × ℕ :=
      fun x => (x.1.1, x.1.2.1, x.1.2.2.1, x.2 * x.1.2.2.2)
    have hsub : B ⊆ S5.image f := by
      intro t ht
      obtain ⟨x, hx, hfx⟩ := hinj t ht
      exact Finset.mem_image.mpr ⟨x, hx, hfx⟩
    calc ∑ t ∈ B, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ))
        ≤ ∑ t ∈ S5.image f, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ x ∈ S5, (1 : ℝ) / ((f x).1 * (f x).2.1 * (f x).2.2.1 * (f x).2.2.2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∑ x ∈ S5, (1 : ℝ) / ((x.1.1 : ℝ) * (x.1.2.1 : ℝ) * (x.1.2.2.1 : ℝ) *
            (x.1.2.2.2 : ℝ) * (x.2 : ℝ)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          dsimp [f]; push_cast; ring
  have hS5_le : ∑ x ∈ S5, (1 : ℝ) / ((x.1.1 : ℝ) * (x.1.2.1 : ℝ) * (x.1.2.2.1 : ℝ) *
      (x.1.2.2.2 : ℝ) * (x.2 : ℝ)) ≤ (δ + 2 / W_min) * H ^ 4 := by
    rw [Finset.sum_sigma]
    have hinner : ∀ u ∈ (I ×ˢ I ×ˢ I ×ˢ I).filter (fun u => W_min ≤ (u.2.2.1 : ℝ)),
        ∑ q' ∈ (Finset.range (⌊(1 + δ) * (u.2.2.1 : ℝ)⌋₊ + 1)).filter
            (fun q' : ℕ => (u.2.2.1 : ℝ) ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ (1 + δ) * (u.2.2.1 : ℝ)),
          (1 : ℝ) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) * (q' : ℝ)) ≤
        (δ + 2 / W_min) * (1 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) := by
      intro u hu
      have hW : W_min ≤ (u.2.2.1 : ℝ) := (Finset.mem_filter.mp hu).2
      have hfactor : ∀ q' : ℕ, (1 : ℝ) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) * (q' : ℝ)) =
          ((1 : ℝ) / (q' : ℝ)) * (1 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) := fun _ => by ring
      simp_rw [hfactor]
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc _ ≤ δ + 2 / (u.2.2.1 : ℝ) := harmonic_short_interval_t303 (hWmin.trans hW) hδ0
        _ ≤ δ + 2 / W_min := by
            have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (by linarith) hW
            linarith
    calc _ ≤ ∑ u ∈ (I ×ˢ I ×ˢ I ×ˢ I).filter (fun u => W_min ≤ (u.2.2.1 : ℝ)),
            (δ + 2 / W_min) * (1 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) :=
          Finset.sum_le_sum hinner
      _ ≤ ∑ u ∈ I ×ˢ I ×ˢ I ×ˢ I,
            (δ + 2 / W_min) * (1 / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (δ + 2 / W_min) * ∑ u ∈ I ×ˢ I ×ˢ I ×ˢ I,
            (1 : ℝ) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (δ + 2 / W_min) * H ^ 4 := by
          congr 1
          rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
          have h4 : H ^ 4 = ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, ∑ d ∈ I,
              (1 : ℝ) / ((a : ℝ) * (b : ℝ) * (c : ℝ) * (d : ℝ)) := by
            rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ, pow_three]
            dsimp [H]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
            ring
          exact h4.symm
  exact hle.trans hS5_le

private theorem exists_unique_box_idx_t303 {Y δ : ℝ} (hY : 2 ≤ Y) (hδ : 0 < δ)
    {p : ℕ} (hp1 : 1 < (p : ℝ)) (hp2 : (p : ℝ) ≤ 2 * Y) :
    ∃ r ∈ Finset.range (⌈Real.log (2 * Y) / Real.log (1 + δ)⌉₊ + 1),
      (1 + δ) ^ r < (p : ℝ) ∧ (p : ℝ) ≤ (1 + δ) ^ (r + 1) := by
  have hlogd : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
  have hpos : 0 < Real.log (p : ℝ) / Real.log (1 + δ) := div_pos hlogp hlogd
  set c := ⌈Real.log (p : ℝ) / Real.log (1 + δ)⌉₊
  have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : Real.log (p : ℝ) / Real.log (1 + δ) ≤ 0 := by
      have := Nat.le_ceil (Real.log (p : ℝ) / Real.log (1 + δ))
      rw [h0, Nat.cast_zero] at this
      exact this
    linarith)
  set r := c - 1
  have hr1 : r + 1 = c := Nat.sub_add_cancel hc1
  have hle_R : c ≤ ⌈Real.log (2 * Y) / Real.log (1 + δ)⌉₊ := by
    apply Nat.ceil_mono
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hp2) hlogd.le
  refine ⟨r, Finset.mem_range.mpr (by omega), ?_, ?_⟩
  · have hlt : (r : ℝ) < Real.log (p : ℝ) / Real.log (1 + δ) := by
      by_contra hge; push_neg at hge
      have : c ≤ r := Nat.ceil_le.mpr hge
      omega
    have hmul : (r : ℝ) * Real.log (1 + δ) < Real.log (p : ℝ) := (lt_div_iff₀ hlogd).mp hlt
    calc (1 + δ) ^ r = Real.exp ((r : ℝ) * Real.log (1 + δ)) := by
          rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
      _ < Real.exp (Real.log (p : ℝ)) := Real.exp_lt_exp.mpr hmul
      _ = (p : ℝ) := Real.exp_log (by linarith)
  · have hle : Real.log (p : ℝ) / Real.log (1 + δ) ≤ (r + 1 : ℕ) := by
      rw [hr1]; exact Nat.le_ceil _
    have hmul : Real.log (p : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * Real.log (1 + δ) :=
      (div_le_iff₀ hlogd).mp hle
    calc (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (((r + 1 : ℕ) : ℝ) * Real.log (1 + δ)) := Real.exp_le_exp.mpr hmul
      _ = (1 + δ) ^ (r + 1) := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]

private theorem box_idx_unique_t303 {δ : ℝ} (hδ : 0 < δ) {r r' : ℕ} {p : ℝ}
    (h1 : (1 + δ) ^ r < p) (h2 : p ≤ (1 + δ) ^ (r + 1))
    (h1' : (1 + δ) ^ r' < p) (h2' : p ≤ (1 + δ) ^ (r' + 1)) : r = r' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (1 + δ) ^ (r + 1) ≤ (1 + δ) ^ r' :=
      pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt hlt)
    linarith
  · have : (1 + δ) ^ (r' + 1) ≤ (1 + δ) ^ r :=
      pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt hgt)
    linarith

private noncomputable def primeBox_t303 (δ : ℝ) (r : ℕ) : Finset ℕ :=
  (Finset.range (⌊(1 + δ) ^ (r + 1)⌋₊ + 1)).filter
    (fun p : ℕ => p.Prime ∧ (1 + δ) ^ r < (p : ℝ) ∧ (p : ℝ) ≤ (1 + δ) ^ (r + 1))

private noncomputable def n4Box_t303 (Y δ : ℝ) (r₁ r₂ r₃ : ℕ) : Finset ℕ :=
  let U := (1 + δ) ^ r₁ * (1 + δ) ^ r₂ * (1 + δ) ^ r₃
  (Finset.range (⌊2 * Y / ((1 + δ) ^ 3 * U)⌋₊ + 1)).filter
    (fun n : ℕ => Y / U < (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y / ((1 + δ) ^ 3 * U) ∧
      ∀ q ∈ n.primeFactors, (1 + δ) ^ (r₃ + 1) ≤ (q : ℝ))

private noncomputable def isInnerTriple_t303 (ε Y δ : ℝ) (r₁ r₂ r₃ : ℕ) : Bool :=
  let η := Real.log (1 + δ) / Real.log Y
  let α := fun r : ℕ => Real.log ((1 + δ) ^ r) / Real.log Y
  decide (Y ^ upperC1 ε ≤ (1 + δ) ^ r₃ ∧ r₃ < r₂ ∧ r₂ < r₁ ∧
    (1 + δ) ^ (r₁ + 1) < Y ^ upperC4 ε ∧
    ∃ k : Fin 12, safePairRegion_t303 ε η
      (arrPair_t303 k (α r₁) (α r₂) (α r₃)).1
      (arrPair_t303 k (α r₁) (α r₂) (α r₃)).2 = true)

private noncomputable def boxArr_t303 (ε Y δ : ℝ) (r₁ r₂ r₃ : ℕ) : Fin 12 :=
  let η := Real.log (1 + δ) / Real.log Y
  let α := fun r : ℕ => Real.log ((1 + δ) ^ r) / Real.log Y
  if h : ∃ k : Fin 12, safePairRegion_t303 ε η
      (arrPair_t303 k (α r₁) (α r₂) (α r₃)).1
      (arrPair_t303 k (α r₁) (α r₂) (α r₃)).2 = true
  then Classical.choose h else 0

private noncomputable def boxCoeffs_t303 (Y δ : ℝ) (r₁ r₂ r₃ : ℕ) (k : Fin 12) :
    (ℕ → ℂ) × (ℕ → ℂ) × (ℕ → ℂ) :=
  let P1 := primeBox_t303 δ r₁
  let P2 := primeBox_t303 δ r₂
  let P3 := primeBox_t303 δ r₃
  let N4 := n4Box_t303 Y δ r₁ r₂ r₃
  let ind : Finset ℕ → ℕ → ℂ := fun S n => if n ∈ S then 1 else 0
  let conv : Finset ℕ → Finset ℕ → ℕ → ℂ := fun A B n =>
    (((A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)).card : ℂ)
  match k with
  | ⟨0, _⟩ => (conv P3 N4, ind P1, ind P2)
  | ⟨1, _⟩ => (conv P3 N4, ind P2, ind P1)
  | ⟨2, _⟩ => (conv P2 N4, ind P1, ind P3)
  | ⟨3, _⟩ => (conv P2 N4, ind P3, ind P1)
  | ⟨4, _⟩ => (conv P1 N4, ind P2, ind P3)
  | ⟨5, _⟩ => (conv P1 N4, ind P3, ind P2)
  | ⟨6, _⟩ => (ind N4, conv P1 P2, ind P3)
  | ⟨7, _⟩ => (ind N4, ind P3, conv P1 P2)
  | ⟨8, _⟩ => (ind N4, conv P1 P3, ind P2)
  | ⟨9, _⟩ => (ind N4, ind P2, conv P1 P3)
  | ⟨10, _⟩ => (ind N4, conv P2 P3, ind P1)
  | ⟨11, _⟩ => (ind N4, ind P1, conv P2 P3)

private theorem rpow_alpha_t303 {Y δ : ℝ} (hY : 2 ≤ Y) (hδ : 0 < δ) (r : ℕ) :
    Y ^ (Real.log ((1 + δ) ^ r) / Real.log Y) = (1 + δ) ^ r := by
  have hYpos : 0 < Y := by linarith
  have hlogY : Real.log Y ≠ 0 := (Real.log_pos (by linarith)).ne'
  rw [Real.rpow_def_of_pos hYpos, mul_div_cancel₀ _ hlogY, Real.exp_log (by positivity)]

private theorem box_product_eq_t303 {q : ℕ} {Y δ : ℝ} (hY : 2 ≤ Y) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 120) (r₁ r₂ r₃ : ℕ) (k : Fin 12) (t : ℝ) :
    let α := fun r : ℕ => Real.log ((1 + δ) ^ r) / Real.log Y
    let β₁ := (arrPair_t303 k (α r₁) (α r₂) (α r₃)).1
    let β₂ := (arrPair_t303 k (α r₁) (α r₂) (α r₃)).2
    let e := boxCoeffs_t303 Y δ r₁ r₂ r₃ k
    Thm4.dirPoly e.1 (1 / 4) 4 (Y ^ (1 - β₁ - β₂)) (1 : DirichletCharacter ℂ q) (Thm4.half t) *
      Thm4.dirPoly e.2.1 (1 / 4) 4 (Y ^ β₁) (1 : DirichletCharacter ℂ q) (Thm4.half t) *
      Thm4.dirPoly e.2.2 (1 / 4) 4 (Y ^ β₂) (1 : DirichletCharacter ℂ q) (Thm4.half t) =
    ∑ u ∈ primeBox_t303 δ r₁ ×ˢ primeBox_t303 δ r₂ ×ˢ primeBox_t303 δ r₃ ×ˢ n4Box_t303 Y δ r₁ r₂ r₃,
      (1 : DirichletCharacter ℂ q) ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ZMod q) /
        ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℂ) ^ Thm4.half t := by
  intro α β₁ β₂ e
  have hYpos : 0 < Y := by linarith
  have h1d : 1 < 1 + δ := by linarith
  have h1d2 : (1 + δ) ^ 2 < 4 := by nlinarith
  have h1d3 : 1 < (1 + δ) ^ 3 := one_lt_pow₀ h1d (by norm_num)
  have hU : ∀ r : ℕ, 0 < (1 + δ) ^ r := fun r => by positivity
  have hPpos : ∀ r : ℕ, ∀ p ∈ primeBox_t303 δ r, 0 < p :=
    fun r p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hPwin : ∀ r : ℕ, ∀ p ∈ primeBox_t303 δ r,
      (1 / 4 : ℝ) * (1 + δ) ^ r < (p : ℝ) ∧ (p : ℝ) < 4 * (1 + δ) ^ r := by
    intro r p hp
    obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hp
    rw [pow_succ'] at h2
    exact ⟨by nlinarith [hU r], by nlinarith [hU r]⟩
  have hNpos : ∀ n ∈ n4Box_t303 Y δ r₁ r₂ r₃, 0 < n := by
    intro n hn
    have h1 := (Finset.mem_filter.mp hn).2.1
    have hpos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) h1
    exact_mod_cast hpos
  have hNwin : ∀ n ∈ n4Box_t303 Y δ r₁ r₂ r₃,
      (1 / 4 : ℝ) * (Y / ((1 + δ) ^ r₁ * (1 + δ) ^ r₂ * (1 + δ) ^ r₃)) < (n : ℝ) ∧
      (n : ℝ) < 4 * (Y / ((1 + δ) ^ r₁ * (1 + δ) ^ r₂ * (1 + δ) ^ r₃)) := by
    intro n hn
    obtain ⟨_, h1, h2, _⟩ := Finset.mem_filter.mp hn
    set U := (1 + δ) ^ r₁ * (1 + δ) ^ r₂ * (1 + δ) ^ r₃
    have hUpos : 0 < U := by positivity
    have hYU : 0 < Y / U := div_pos hYpos hUpos
    have hle2 : 2 * Y / ((1 + δ) ^ 3 * U) ≤ 2 * (Y / U) := by
      rw [show 2 * Y / ((1 + δ) ^ 3 * U) = (2 * (Y / U)) / (1 + δ) ^ 3 by ring]
      exact div_le_self (by positivity) h1d3.le
    exact ⟨by linarith, by linarith⟩
  have hPPwin : ∀ a b : ℕ, ∀ p ∈ primeBox_t303 δ a, ∀ q' ∈ primeBox_t303 δ b,
      (1 / 4 : ℝ) * ((1 + δ) ^ a * (1 + δ) ^ b) < ((p * q' : ℕ) : ℝ) ∧
      ((p * q' : ℕ) : ℝ) < 4 * ((1 + δ) ^ a * (1 + δ) ^ b) := by
    intro a b p hp q' hq'
    obtain ⟨_, _, hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, hq1, hq2⟩ := Finset.mem_filter.mp hq'
    rw [pow_succ'] at hp2 hq2
    push_cast
    have hpa : 0 < (1 + δ) ^ a := hU a
    have hpb : 0 < (1 + δ) ^ b := hU b
    constructor
    · have := mul_lt_mul'' hp1 hq1 hpa.le hpb.le; nlinarith [mul_pos hpa hpb]
    · have := mul_le_mul hp2 hq2 (by positivity) (by positivity)
      have hmul : ((1 + δ) * (1 + δ) ^ a) * ((1 + δ) * (1 + δ) ^ b) =
          (1 + δ) ^ 2 * ((1 + δ) ^ a * (1 + δ) ^ b) := by ring
      rw [hmul] at this
      nlinarith [mul_pos hpa hpb]
  have hPNwin : ∀ a b c : ℕ, (1 + δ) ^ r₁ * (1 + δ) ^ r₂ * (1 + δ) ^ r₃ =
      (1 + δ) ^ a * (1 + δ) ^ b * (1 + δ) ^ c →
      ∀ p ∈ primeBox_t303 δ a, ∀ n ∈ n4Box_t303 Y δ r₁ r₂ r₃,
      (1 / 4 : ℝ) * (Y / ((1 + δ) ^ b * (1 + δ) ^ c)) < ((p * n : ℕ) : ℝ) ∧
      ((p * n : ℕ) : ℝ) < 4 * (Y / ((1 + δ) ^ b * (1 + δ) ^ c)) := by
    intro a b c heq p hp n hn
    obtain ⟨_, _, hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hn1, hn2, _⟩ := Finset.mem_filter.mp hn
    rw [pow_succ'] at hp2
    push_cast
    set U := (1 + δ) ^ r₁ * (1 + δ) ^ r₂ * (1 + δ) ^ r₃
    have hUpos : 0 < U := by positivity
    have hbc : 0 < (1 + δ) ^ b * (1 + δ) ^ c := by positivity
    have hrel1 : (1 + δ) ^ a * (Y / U) = Y / ((1 + δ) ^ b * (1 + δ) ^ c) := by
      rw [heq]; field_simp
    have hrel2 : ((1 + δ) * (1 + δ) ^ a) * (2 * Y / ((1 + δ) ^ 3 * U)) =
        (2 / (1 + δ) ^ 2) * (Y / ((1 + δ) ^ b * (1 + δ) ^ c)) := by
      rw [heq]; field_simp; ring
    have h1 : (1 + δ) ^ a * (Y / U) < (p : ℝ) * (n : ℝ) :=
      mul_lt_mul'' hp1 hn1 (hU a).le (div_pos hYpos hUpos).le
    have h2 : (p : ℝ) * (n : ℝ) ≤ ((1 + δ) * (1 + δ) ^ a) * (2 * Y / ((1 + δ) ^ 3 * U)) :=
      mul_le_mul hp2 hn2 (by positivity) (by positivity)
    rw [hrel1] at h1
    rw [hrel2] at h2
    have h2div : 2 / (1 + δ) ^ 2 < 4 := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [sq_nonneg δ]
    have hYbc : 0 < Y / ((1 + δ) ^ b * (1 + δ) ^ c) := div_pos hYpos hbc
    exact ⟨by linarith, by nlinarith⟩
  set S1 := ∑ p ∈ primeBox_t303 δ r₁, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t
  set S2 := ∑ p ∈ primeBox_t303 δ r₂, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t
  set S3 := ∑ p ∈ primeBox_t303 δ r₃, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t
  set S4 := ∑ n ∈ n4Box_t303 Y δ r₁ r₂ r₃, (1 : DirichletCharacter ℂ q) (n : ZMod q) / (n : ℂ) ^ Thm4.half t
  have hRHS : S1 * S2 * S3 * S4 =
      ∑ u ∈ primeBox_t303 δ r₁ ×ˢ primeBox_t303 δ r₂ ×ˢ primeBox_t303 δ r₃ ×ˢ n4Box_t303 Y δ r₁ r₂ r₃,
        (1 : DirichletCharacter ℂ q) ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ZMod q) /
          ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℂ) ^ Thm4.half t := by
    dsimp only [S1, S2, S3, S4]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_product, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun p1 _ => Finset.sum_congr rfl fun p2 _ =>
      Finset.sum_congr rfl fun p3 _ => Finset.sum_congr rfl fun n4 _ => ?_
    simp only [Nat.cast_mul, map_mul, Complex.natCast_mul_natCast_cpow]
    ring
  rw [← hRHS]
  have hY1 : ∀ a b : ℕ, Y ^ (1 - α a - α b) = Y / ((1 + δ) ^ a * (1 + δ) ^ b) := by
    intro a b
    rw [show 1 - α a - α b = 1 - (α a + α b) by ring, Real.rpow_sub hYpos, Real.rpow_one,
      Real.rpow_add hYpos, rpow_alpha_t303 hY hδ0 a, rpow_alpha_t303 hY hδ0 b]
  have hY2 : ∀ a b : ℕ, Y ^ (α a + α b) = (1 + δ) ^ a * (1 + δ) ^ b := by
    intro a b
    rw [Real.rpow_add hYpos, rpow_alpha_t303 hY hδ0 a, rpow_alpha_t303 hY hδ0 b]
  have hY3 : Y ^ (1 - (α r₁ + α r₂) - α r₃) = Y / ((1 + δ) ^ r₁ * (1 + δ) ^ r₂ * (1 + δ) ^ r₃) := by
    rw [show 1 - (α r₁ + α r₂) - α r₃ = 1 - (α r₁ + α r₂ + α r₃) by ring, Real.rpow_sub hYpos,
      Real.rpow_one, Real.rpow_add hYpos, Real.rpow_add hYpos,
      rpow_alpha_t303 hY hδ0 r₁, rpow_alpha_t303 hY hδ0 r₂, rpow_alpha_t303 hY hδ0 r₃]
  fin_cases k <;> dsimp only [e, β₁, β₂, boxCoeffs_t303, arrPair_t303]
  · rw [hY1 r₁ r₂, rpow_alpha_t303 hY hδ0 r₁, rpow_alpha_t303 hY hδ0 r₂,
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₃) hNpos (hPNwin r₃ r₁ r₂ (by ring)),
      dirPoly_indicator_eq_t303 (hU r₁) (hPwin r₁), dirPoly_indicator_eq_t303 (hU r₂) (hPwin r₂)]
    ring
  · rw [hY1 r₂ r₁, rpow_alpha_t303 hY hδ0 r₂, rpow_alpha_t303 hY hδ0 r₁,
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₃) hNpos (hPNwin r₃ r₂ r₁ (by ring)),
      dirPoly_indicator_eq_t303 (hU r₂) (hPwin r₂), dirPoly_indicator_eq_t303 (hU r₁) (hPwin r₁)]
    ring
  · rw [hY1 r₁ r₃, rpow_alpha_t303 hY hδ0 r₁, rpow_alpha_t303 hY hδ0 r₃,
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₂) hNpos (hPNwin r₂ r₁ r₃ (by ring)),
      dirPoly_indicator_eq_t303 (hU r₁) (hPwin r₁), dirPoly_indicator_eq_t303 (hU r₃) (hPwin r₃)]
    ring
  · rw [hY1 r₃ r₁, rpow_alpha_t303 hY hδ0 r₃, rpow_alpha_t303 hY hδ0 r₁,
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₂) hNpos (hPNwin r₂ r₃ r₁ (by ring)),
      dirPoly_indicator_eq_t303 (hU r₃) (hPwin r₃), dirPoly_indicator_eq_t303 (hU r₁) (hPwin r₁)]
    ring
  · rw [hY1 r₂ r₃, rpow_alpha_t303 hY hδ0 r₂, rpow_alpha_t303 hY hδ0 r₃,
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₁) hNpos (hPNwin r₁ r₂ r₃ (by ring)),
      dirPoly_indicator_eq_t303 (hU r₂) (hPwin r₂), dirPoly_indicator_eq_t303 (hU r₃) (hPwin r₃)]
    ring
  · rw [hY1 r₃ r₂, rpow_alpha_t303 hY hδ0 r₃, rpow_alpha_t303 hY hδ0 r₂,
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₁) hNpos (hPNwin r₁ r₃ r₂ (by ring)),
      dirPoly_indicator_eq_t303 (hU r₃) (hPwin r₃), dirPoly_indicator_eq_t303 (hU r₂) (hPwin r₂)]
    ring
  · rw [hY3, hY2 r₁ r₂, rpow_alpha_t303 hY hδ0 r₃,
      dirPoly_indicator_eq_t303 (by positivity) hNwin,
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₁) (hPpos r₂) (hPPwin r₁ r₂),
      dirPoly_indicator_eq_t303 (hU r₃) (hPwin r₃)]
    ring
  · rw [show 1 - α r₃ - (α r₁ + α r₂) = 1 - (α r₁ + α r₂) - α r₃ by ring, hY3,
      rpow_alpha_t303 hY hδ0 r₃, hY2 r₁ r₂,
      dirPoly_indicator_eq_t303 (by positivity) hNwin,
      dirPoly_indicator_eq_t303 (hU r₃) (hPwin r₃),
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₁) (hPpos r₂) (hPPwin r₁ r₂)]
    ring
  · rw [show 1 - (α r₁ + α r₃) - α r₂ = 1 - (α r₁ + α r₂) - α r₃ by ring, hY3,
      hY2 r₁ r₃, rpow_alpha_t303 hY hδ0 r₂,
      dirPoly_indicator_eq_t303 (by positivity) hNwin,
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₁) (hPpos r₃) (hPPwin r₁ r₃),
      dirPoly_indicator_eq_t303 (hU r₂) (hPwin r₂)]
    ring
  · rw [show 1 - α r₂ - (α r₁ + α r₃) = 1 - (α r₁ + α r₂) - α r₃ by ring, hY3,
      rpow_alpha_t303 hY hδ0 r₂, hY2 r₁ r₃,
      dirPoly_indicator_eq_t303 (by positivity) hNwin,
      dirPoly_indicator_eq_t303 (hU r₂) (hPwin r₂),
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₁) (hPpos r₃) (hPPwin r₁ r₃)]
    ring
  · rw [show 1 - (α r₂ + α r₃) - α r₁ = 1 - (α r₁ + α r₂) - α r₃ by ring, hY3,
      hY2 r₂ r₃, rpow_alpha_t303 hY hδ0 r₁,
      dirPoly_indicator_eq_t303 (by positivity) hNwin,
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₂) (hPpos r₃) (hPPwin r₂ r₃),
      dirPoly_indicator_eq_t303 (hU r₁) (hPwin r₁)]
    ring
  · rw [show 1 - α r₁ - (α r₂ + α r₃) = 1 - (α r₁ + α r₂) - α r₃ by ring, hY3,
      rpow_alpha_t303 hY hδ0 r₁, hY2 r₂ r₃,
      dirPoly_indicator_eq_t303 (by positivity) hNwin,
      dirPoly_indicator_eq_t303 (hU r₁) (hPwin r₁),
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos r₂) (hPpos r₃) (hPPwin r₂ r₃)]
    ring

private theorem box_coeffBound_t303 {Y δ : ℝ} (hY : 2 ≤ Y) (hδ0 : 0 < δ)
    (r₁ r₂ r₃ : ℕ) (k : Fin 12) :
    let e := boxCoeffs_t303 Y δ r₁ r₂ r₃ k
    Thm4.CoeffBound e.1 2 ∧ Thm4.CoeffBound e.2.1 2 ∧ Thm4.CoeffBound e.2.2 2 := by
  have hYpos : 0 < Y := by linarith
  have hPpos : ∀ r : ℕ, ∀ p ∈ primeBox_t303 δ r, 0 < p :=
    fun r p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hNpos : ∀ n ∈ n4Box_t303 Y δ r₁ r₂ r₃, 0 < n := by
    intro n hn
    have h1 := (Finset.mem_filter.mp hn).2.1
    have hpos : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) h1
    exact_mod_cast hpos
  fin_cases k <;> dsimp only [boxCoeffs_t303] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    first
    | exact coeffBound_indicator_t303 (hPpos _)
    | exact coeffBound_indicator_t303 hNpos
    | exact coeffBound_conv_t303 (hPpos _) hNpos
    | exact coeffBound_conv_t303 (hPpos _) (hPpos _)

private theorem box_h5_bound_t303 {ε x δ : ℝ} {q : ℕ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hx2 : 2 ≤ x) (hY : 2 ≤ x ^ (11 / 20 + ε))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 120)
    {r₁ r₂ r₃ : ℕ}
    (hr3 : (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ (1 + δ) ^ r₃)
    (hr32 : r₃ < r₂) (hr21 : r₂ < r₁)
    (hr1 : (1 + δ) ^ (r₁ + 1) < (x ^ (11 / 20 + ε)) ^ upperC4 ε)
    {K_s : ℝ} (hKs : 0 ≤ K_s) {A' t : ℝ}
    (hH5 : ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K_s * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))
    (k : Fin 12) :
    let Y := x ^ (11 / 20 + ε)
    let α := fun r : ℕ => Real.log ((1 + δ) ^ r) / Real.log Y
    let β₁ := (arrPair_t303 k (α r₁) (α r₂) (α r₃)).1
    let β₂ := (arrPair_t303 k (α r₁) (α r₂) (α r₃)).2
    let e := boxCoeffs_t303 Y δ r₁ r₂ r₃ k
    ‖Thm4.dirPoly e.2.1 (1 / 4) 4 (Y ^ β₁) (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
        (2 * K_s) * (Y ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') ∧
      ‖Thm4.dirPoly e.2.2 (1 / 4) 4 (Y ^ β₂) (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
        (2 * K_s) * (Y ^ β₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
  set Y := x ^ (11 / 20 + ε)
  have hYpos : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hc4le1 : upperC4 ε ≤ 1 := by unfold upperC4; linarith
  have hYc4 : Y ^ upperC4 ε ≤ Y := by
    calc Y ^ upperC4 ε ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 hc4le1
      _ = Y := Real.rpow_one Y
  have hU_lo : ∀ r ∈ ({r₁, r₂, r₃} : Finset ℕ), Y ^ upperC1 ε ≤ (1 + δ) ^ r := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl
    · exact hr3.trans (pow_le_pow_right₀ (by linarith) (by omega))
    · exact hr3.trans (pow_le_pow_right₀ (by linarith) (by omega))
    · exact hr3
  have hU_hi : ∀ r ∈ ({r₁, r₂, r₃} : Finset ℕ), (1 + δ) ^ r ≤ Y := by
    intro r hr
    have hle1 : (1 + δ) ^ r ≤ (1 + δ) ^ (r₁ + 1) := by
      apply pow_le_pow_right₀ (by linarith)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> omega
    exact (hle1.trans hr1.le).trans hYc4
  have hU_ge1 : ∀ r : ℕ, 1 ≤ (1 + δ) ^ r := fun r => one_le_pow₀ (by linarith)
  have hPpos : ∀ r : ℕ, ∀ p ∈ primeBox_t303 δ r, 0 < p :=
    fun r p hp => (Finset.mem_filter.mp hp).2.1.pos
  have hPwin : ∀ r : ℕ, ∀ p ∈ primeBox_t303 δ r,
      (1 / 4 : ℝ) * (1 + δ) ^ r < (p : ℝ) ∧ (p : ℝ) < 4 * (1 + δ) ^ r := by
    intro r p hp
    obtain ⟨_, _, h1, h2⟩ := Finset.mem_filter.mp hp
    rw [pow_succ'] at h2
    exact ⟨by nlinarith [hU_ge1 r], by nlinarith [hU_ge1 r]⟩
  have hPPwin : ∀ a b : ℕ, ∀ p ∈ primeBox_t303 δ a, ∀ q' ∈ primeBox_t303 δ b,
      (1 / 4 : ℝ) * ((1 + δ) ^ a * (1 + δ) ^ b) < ((p * q' : ℕ) : ℝ) ∧
      ((p * q' : ℕ) : ℝ) < 4 * ((1 + δ) ^ a * (1 + δ) ^ b) := by
    intro a b p hp q' hq'
    obtain ⟨_, _, hp1, hp2⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, _, hq1, hq2⟩ := Finset.mem_filter.mp hq'
    rw [pow_succ'] at hp2 hq2
    push_cast
    have hpa : 0 < (1 + δ) ^ a := by positivity
    have hpb : 0 < (1 + δ) ^ b := by positivity
    constructor
    · have := mul_lt_mul'' hp1 hq1 hpa.le hpb.le; nlinarith [mul_pos hpa hpb]
    · have := mul_le_mul hp2 hq2 (by positivity) (by positivity)
      have hmul : ((1 + δ) * (1 + δ) ^ a) * ((1 + δ) * (1 + δ) ^ b) =
          (1 + δ) ^ 2 * ((1 + δ) ^ a * (1 + δ) ^ b) := by ring
      rw [hmul] at this
      have h1d2 : (1 + δ) ^ 2 < 4 := by nlinarith
      nlinarith [mul_pos hpa hpb]
  have hsingle_raw : ∀ r ∈ ({r₁, r₂, r₃} : Finset ℕ),
      ‖∑ p ∈ primeBox_t303 δ r, (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
        K_s * ((1 + δ) ^ r) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    intro r hr
    have h1 := hH5 ((1 + δ) ^ r) ((1 + δ) ^ r) ((1 + δ) ^ (r + 1)) (hU_lo r hr) (hU_hi r hr)
      le_rfl (pow_le_pow_right₀ (by linarith) (Nat.le_succ r))
      (by rw [pow_succ']; nlinarith [hU_ge1 r])
    exact h1
  have hsingle : ∀ r ∈ ({r₁, r₂, r₃} : Finset ℕ),
      ‖Thm4.dirPoly (fun n => if n ∈ primeBox_t303 δ r then (1 : ℂ) else 0) (1 / 4) 4
          (Y ^ (Real.log ((1 + δ) ^ r) / Real.log Y)) (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
        (2 * K_s) * (Y ^ (Real.log ((1 + δ) ^ r) / Real.log Y)) ^ (1 / 2 : ℝ) *
          Real.log x ^ (-A') := by
    intro r hr
    rw [rpow_alpha_t303 hY hδ0 r, dirPoly_indicator_eq_t303 (by positivity) (hPwin r)]
    have h1 := hsingle_raw r hr
    have hnn : 0 ≤ ((1 + δ) ^ r) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    calc _ ≤ K_s * ((1 + δ) ^ r) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := h1
      _ = K_s * (((1 + δ) ^ r) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) := by ring
      _ ≤ (2 * K_s) * (((1 + δ) ^ r) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = (2 * K_s) * ((1 + δ) ^ r) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by ring
  have hpair : ∀ a ∈ ({r₁, r₂, r₃} : Finset ℕ), ∀ b ∈ ({r₁, r₂, r₃} : Finset ℕ),
      ‖Thm4.dirPoly (fun n => (((primeBox_t303 δ a ×ˢ primeBox_t303 δ b).filter
            (fun p : ℕ × ℕ => p.1 * p.2 = n)).card : ℂ)) (1 / 4) 4
          (Y ^ (Real.log ((1 + δ) ^ a) / Real.log Y + Real.log ((1 + δ) ^ b) / Real.log Y))
          (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
        (2 * K_s) *
          (Y ^ (Real.log ((1 + δ) ^ a) / Real.log Y + Real.log ((1 + δ) ^ b) / Real.log Y)) ^
            (1 / 2 : ℝ) * Real.log x ^ (-A') := by
    intro a ha b hb
    rw [Real.rpow_add hYpos, rpow_alpha_t303 hY hδ0 a, rpow_alpha_t303 hY hδ0 b,
      dirPoly_conv_eq_mul_t303 (by positivity) (hPpos a) (hPpos b) (hPPwin a b), norm_mul]
    have h1 := hsingle_raw a ha
    have h2 := prime_sum_trivial_bound_t303 (q := q) (hU_ge1 b) le_rfl
      (pow_le_pow_right₀ (by linarith) (Nat.le_succ b))
      (by rw [pow_succ']; nlinarith [hU_ge1 b]) t
    calc _ ≤ (K_s * ((1 + δ) ^ a) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) *
            (2 * ((1 + δ) ^ b) ^ (1 / 2 : ℝ)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = (2 * K_s) * (((1 + δ) ^ a) ^ (1 / 2 : ℝ) * ((1 + δ) ^ b) ^ (1 / 2 : ℝ)) *
            Real.log x ^ (-A') := by ring
      _ = (2 * K_s) * ((1 + δ) ^ a * (1 + δ) ^ b) ^ (1 / 2 : ℝ) * Real.log x ^ (-A') := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]
  have hm1 : r₁ ∈ ({r₁, r₂, r₃} : Finset ℕ) := by simp
  have hm2 : r₂ ∈ ({r₁, r₂, r₃} : Finset ℕ) := by simp
  have hm3 : r₃ ∈ ({r₁, r₂, r₃} : Finset ℕ) := by simp
  fin_cases k <;> dsimp only [boxCoeffs_t303, arrPair_t303]
  · exact ⟨hsingle r₁ hm1, hsingle r₂ hm2⟩
  · exact ⟨hsingle r₂ hm2, hsingle r₁ hm1⟩
  · exact ⟨hsingle r₁ hm1, hsingle r₃ hm3⟩
  · exact ⟨hsingle r₃ hm3, hsingle r₁ hm1⟩
  · exact ⟨hsingle r₂ hm2, hsingle r₃ hm3⟩
  · exact ⟨hsingle r₃ hm3, hsingle r₂ hm2⟩
  · exact ⟨hpair r₁ hm1 r₂ hm2, hsingle r₃ hm3⟩
  · exact ⟨hsingle r₃ hm3, hpair r₁ hm1 r₂ hm2⟩
  · exact ⟨hpair r₁ hm1 r₃ hm3, hsingle r₂ hm2⟩
  · exact ⟨hsingle r₂ hm2, hpair r₁ hm1 r₃ hm3⟩
  · exact ⟨hpair r₂ hm2 r₃ hm3, hsingle r₁ hm1⟩
  · exact ⟨hsingle r₁ hm1, hpair r₂ hm2 r₃ hm3⟩

private theorem box_subset_validTuples_t303 {ε x δ : ℝ}
    (hY : 2 ≤ x ^ (11 / 20 + ε)) (hδ0 : 0 < δ) {r₁ r₂ r₃ : ℕ}
    (hinner : isInnerTriple_t303 ε (x ^ (11 / 20 + ε)) δ r₁ r₂ r₃ = true) :
    primeBox_t303 δ r₁ ×ˢ primeBox_t303 δ r₂ ×ˢ primeBox_t303 δ r₃ ×ˢ
        n4Box_t303 (x ^ (11 / 20 + ε)) δ r₁ r₂ r₃ ⊆
      validTuples_t303 ε x := by
  set Y := x ^ (11 / 20 + ε)
  set M := ⌊2 * Y⌋₊
  have hYpos : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogd : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  unfold isInnerTriple_t303 at hinner
  rw [decide_eq_true_eq] at hinner
  obtain ⟨hr3, hr32, hr21, hr1, k, hk⟩ := hinner
  intro u hu
  obtain ⟨hp1, hp2, hp3, hn4⟩ :=
    ⟨(Finset.mem_product.mp hu).1,
     (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1,
     (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1,
     (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2⟩
  obtain ⟨_, hp1_pr, hp1_lo, hp1_hi⟩ := Finset.mem_filter.mp hp1
  obtain ⟨_, hp2_pr, hp2_lo, hp2_hi⟩ := Finset.mem_filter.mp hp2
  obtain ⟨_, hp3_pr, hp3_lo, hp3_hi⟩ := Finset.mem_filter.mp hp3
  obtain ⟨_, hn4_lo, hn4_hi, hn4_rough⟩ := Finset.mem_filter.mp hn4
  have h32 : u.2.2.1 < u.2.1 := by
    have hpow : (1 + δ) ^ (r₃ + 1) ≤ (1 + δ) ^ r₂ :=
      pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt hr32)
    have : (u.2.2.1 : ℝ) < (u.2.1 : ℝ) := lt_of_le_of_lt (hp3_hi.trans hpow) hp2_lo
    exact_mod_cast this
  have h21 : u.2.1 < u.1 := by
    have hpow : (1 + δ) ^ (r₂ + 1) ≤ (1 + δ) ^ r₁ :=
      pow_le_pow_right₀ (by linarith) (Nat.succ_le_of_lt hr21)
    have : (u.2.1 : ℝ) < (u.1 : ℝ) := lt_of_le_of_lt (hp2_hi.trans hpow) hp1_lo
    exact_mod_cast this
  have hprod_gt : Y < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) := by
    push_cast
    set U := (1 + δ) ^ r₁ * (1 + δ) ^ r₂ * (1 + δ) ^ r₃
    have hUpos : 0 < U := by positivity
    have h12 : (1 + δ) ^ r₁ * (1 + δ) ^ r₂ < (u.1 : ℝ) * (u.2.1 : ℝ) :=
      mul_lt_mul'' hp1_lo hp2_lo (by positivity) (by positivity)
    have h123 : U < (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) :=
      mul_lt_mul'' h12 hp3_lo (by positivity) (by positivity)
    have h1234 : U * (Y / U) < (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) :=
      mul_lt_mul'' h123 hn4_lo hUpos.le (div_pos hYpos hUpos).le
    rwa [mul_div_cancel₀ _ hUpos.ne'] at h1234
  have hprod_le : ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) ≤ 2 * Y := by
    push_cast
    set U := (1 + δ) ^ r₁ * (1 + δ) ^ r₂ * (1 + δ) ^ r₃
    have hUpos : 0 < U := by positivity
    have h12 : (u.1 : ℝ) * (u.2.1 : ℝ) ≤ (1 + δ) ^ (r₁ + 1) * (1 + δ) ^ (r₂ + 1) :=
      mul_le_mul hp1_hi hp2_hi (by positivity) (by positivity)
    have h123 : (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) ≤ (1 + δ) ^ 3 * U := by
      have h := mul_le_mul h12 hp3_hi (by positivity) (by positivity)
      have heq : (1 + δ) ^ (r₁ + 1) * (1 + δ) ^ (r₂ + 1) * (1 + δ) ^ (r₃ + 1) =
          (1 + δ) ^ 3 * U := by dsimp [U]; ring
      rwa [heq] at h
    have h1234 : (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) ≤
        ((1 + δ) ^ 3 * U) * (2 * Y / ((1 + δ) ^ 3 * U)) :=
      mul_le_mul h123 hn4_hi (by positivity) (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at h1234
  have hprod_mem : u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∈ rightInterval ε x := by
    refine Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hprod_le⟩
    exact (Nat.floor_lt' (by
      intro h0
      have : ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) = 0 := by exact_mod_cast h0
      linarith)).mpr hprod_gt
  have hn4_pos : 0 < u.2.2.2 := by
    have : (0 : ℝ) < (u.2.2.2 : ℝ) := lt_trans (by positivity) hn4_lo
    exact_mod_cast this
  have hprod_leM : u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ≤ M := (Finset.mem_Ioc.mp hprod_mem).2
  have hlog_bnd : ∀ {p : ℕ} {r : ℕ}, (1 + δ) ^ r < (p : ℝ) → (p : ℝ) ≤ (1 + δ) ^ (r + 1) →
      Real.log ((1 + δ) ^ r) / Real.log Y ≤ Real.log (p : ℝ) / Real.log Y ∧
      Real.log (p : ℝ) / Real.log Y ≤
        Real.log ((1 + δ) ^ r) / Real.log Y + Real.log (1 + δ) / Real.log Y := by
    intro p r hlo hhi
    have hlo' : Real.log ((1 + δ) ^ r) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) hlo.le
    have hhi' : Real.log (p : ℝ) ≤ Real.log ((1 + δ) ^ (r + 1)) :=
      Real.log_le_log (lt_trans (by positivity) hlo) hhi
    rw [Real.log_pow, Real.log_pow] at hhi' ⊢
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hhi'
    rw [Real.log_pow] at hlo'
    constructor
    · exact div_le_div_of_nonneg_right hlo' hlogY.le
    · rw [← add_div]
      exact div_le_div_of_nonneg_right hhi' hlogY.le
  obtain ⟨ha1, ha2⟩ := hlog_bnd hp1_lo hp1_hi
  obtain ⟨hb1, hb2⟩ := hlog_bnd hp2_lo hp2_hi
  obtain ⟨hc1, hc2⟩ := hlog_bnd hp3_lo hp3_hi
  have hcov : upperPrimeCovered ε (Real.log u.1 / Real.log Y) (Real.log u.2.1 / Real.log Y)
      (Real.log u.2.2.1 / Real.log Y) := by
    rw [upperPrimeCovered_iff_arrPair_t303]
    refine ⟨k, safePairRegion_sound_t303 (div_nonneg hlogd hlogY.le) hk ?_ ?_ ?_ ?_⟩ <;>
      (fin_cases k <;> dsimp only [arrPair_t303] <;> linarith)
  refine Finset.mem_filter.mpr ⟨?_, hp1_pr, hp2_pr, hp3_pr, hr3.trans hp3_lo.le, h32, h21,
    hp1_hi.trans_lt hr1, hprod_mem, hcov, fun q' hq' => hp3_hi.trans (hn4_rough q' hq')⟩
  refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1_pr.pos, ?_⟩,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp2_pr.pos, ?_⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp3_pr.pos, ?_⟩,
        Finset.mem_Icc.mpr ⟨hn4_pos, ?_⟩⟩⟩⟩
  · exact (Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos hp2_pr.pos hp3_pr.pos) hn4_pos) |>
      fun h => by calc u.1 ≤ u.1 * (u.2.1 * u.2.2.1 * u.2.2.2) := h
        _ = u.1 * u.2.1 * u.2.2.1 * u.2.2.2 := by ring).trans hprod_leM
  · exact (by calc u.2.1 ≤ u.1 * u.2.1 := Nat.le_mul_of_pos_left _ hp1_pr.pos
      _ ≤ u.1 * u.2.1 * u.2.2.1 := Nat.le_mul_of_pos_right _ hp3_pr.pos
      _ ≤ u.1 * u.2.1 * u.2.2.1 * u.2.2.2 := Nat.le_mul_of_pos_right _ hn4_pos).trans hprod_leM
  · exact (by calc u.2.2.1 ≤ u.1 * u.2.1 * u.2.2.1 :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1_pr.pos hp2_pr.pos)
      _ ≤ u.1 * u.2.1 * u.2.2.1 * u.2.2.2 := Nat.le_mul_of_pos_right _ hn4_pos).trans hprod_leM
  · exact (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (Nat.mul_pos hp1_pr.pos hp2_pr.pos) hp3_pr.pos)).trans hprod_leM

private theorem sum_union_le_t303 {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ ∑ x ∈ s₁, f x + ∑ x ∈ s₂, f x := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private theorem sum_biUnion_le_t303 {ι α : Type*} [DecidableEq α] {s : Finset ι}
    {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_t303 hf).trans (add_le_add_left ih _)

private theorem edge_harmonic_bound_t303 {ε x δ : ℝ}
    (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (hY : 2 ≤ x ^ (11 / 20 + ε))
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 120)
    (hWmin : 2 ≤ (x ^ (11 / 20 + ε)) ^ upperC1 ε)
    (hWδ : ((x ^ (11 / 20 + ε)) ^ upperC1 ε)⁻¹ ≤ δ) :
    let Y := x ^ (11 / 20 + ε)
    let M := ⌊2 * Y⌋₊
    let R := ⌈Real.log (2 * Y) / Real.log (1 + δ)⌉₊
    let innerBoxes := (Finset.range (R + 1) ×ˢ Finset.range (R + 1) ×ˢ Finset.range (R + 1)).filter
      (fun r => isInnerTriple_t303 ε Y δ r.1 r.2.1 r.2.2 = true)
    let innerTuples := innerBoxes.biUnion (fun r =>
      primeBox_t303 δ r.1 ×ˢ primeBox_t303 δ r.2.1 ×ˢ primeBox_t303 δ r.2.2 ×ˢ
        n4Box_t303 Y δ r.1 r.2.1 r.2.2)
    ∑ u ∈ (validTuples_t303 ε x) \ innerTuples,
        (1 : ℝ) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) ≤
      14000 * δ * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 4 := by
  intro Y M R innerBoxes innerTuples
  set I := Finset.Icc 1 M
  set U4 := I ×ˢ I ×ˢ I ×ˢ I
  set H := ∑ k ∈ I, (1 : ℝ) / (k : ℝ)
  set W_min := Y ^ upperC1 ε
  have hYpos : 0 < Y := by linarith
  have hM1 : 1 ≤ M := by
    have : 4 ≤ ⌊2 * Y⌋₊ := Nat.le_floor (by linarith)
    omega
  have hH1 : 1 ≤ H := by
    have h1mem : (1 : ℕ) ∈ I := Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩
    calc (1 : ℝ) = (1 : ℝ) / ((1 : ℕ) : ℝ) := by simp
      _ ≤ H := Finset.single_le_sum (fun _ _ => by positivity) h1mem
  have hH3le4 : H ^ 3 ≤ H ^ 4 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, pow_succ]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ H) 3]
  have hWdiv : 4 / W_min ≤ 4 * δ := by
    rw [div_eq_mul_inv]
    linarith
  have hWdiv2 : 2 / W_min ≤ 2 * δ := by
    rw [div_eq_mul_inv]
    linarith
  have hlogY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlogd : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
  set η₀ := Real.log (1 + δ) / Real.log Y
  set f : ℕ × ℕ × ℕ × ℕ → ℝ :=
    fun u => (1 : ℝ) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))
  have hfnn : ∀ u, 0 ≤ f u := fun _ => by dsimp [f]; positivity
  have hpow3 : (1 + δ) ^ 3 ≤ 1 + 6 * δ := by
    have h := pow_one_add_le_t303 hδ0.le 3 (by push_cast; linarith)
    push_cast at h; linarith
  -- Define the 8 boundary finsets
  set B1 := U4.filter fun t => W_min ≤ (t.2.2.1 : ℝ) ∧ W_min ≤ (t.2.2.1 : ℝ) ∧
    (t.2.2.1 : ℝ) ≤ (1 + δ) * W_min
  set B2 := U4.filter fun t => W_min ≤ (t.1 : ℝ) ∧
    Y ^ upperC4 ε / (1 + δ) ≤ (t.1 : ℝ) ∧ (t.1 : ℝ) ≤ (1 + δ) * (Y ^ upperC4 ε / (1 + δ))
  set B3 := U4.filter fun t => W_min ≤ (t.2.1 : ℝ) ∧ (t.2.2.1 : ℝ) ≤ (t.2.1 : ℝ) ∧
    (t.2.1 : ℝ) ≤ (1 + δ) * (t.2.2.1 : ℝ)
  set B4 := U4.filter fun t => W_min ≤ (t.1 : ℝ) ∧ (t.2.1 : ℝ) ≤ (t.1 : ℝ) ∧
    (t.1 : ℝ) ≤ (1 + δ) * (t.2.1 : ℝ)
  set t2 : ℝ := 2 * (1 / 16 - 1 / 10 ^ 5)
  set c1 : ℝ := (1 + 7 * t2) / 15 - ε
  set c2 : ℝ := (36 * t2 - 2) / 11 - ε
  let slabSet : Fin 12 → ℤ → ℤ → ℝ → ℕ → Finset (ℕ × ℕ × ℕ × ℕ) := fun k α β C w =>
    U4.filter fun t => W_min ≤ (t.1 : ℝ) ∧ W_min ≤ (t.2.1 : ℝ) ∧ W_min ≤ (t.2.2.1 : ℝ) ∧
      |(α : ℝ) * (arrPair_t303 k (Real.log t.1 / Real.log Y) (Real.log t.2.1 / Real.log Y)
          (Real.log t.2.2.1 / Real.log Y)).1 +
        (β : ℝ) * (arrPair_t303 k (Real.log t.1 / Real.log Y) (Real.log t.2.1 / Real.log Y)
          (Real.log t.2.2.1 / Real.log Y)).2 - C| ≤ (w : ℝ) * η₀
  let B5k : Fin 12 → Finset (ℕ × ℕ × ℕ × ℕ) := fun k =>
    slabSet k 1 (-1) 0 4 ∪ slabSet k 1 0 (1 / 2) 4 ∪ slabSet k 0 1 c1 4 ∪
    slabSet k 0 1 c2 4 ∪ slabSet k 1 (-2) (-t2 + ε) 8 ∪ slabSet k 1 0 c2 4 ∪
    slabSet k 4 3 (2 + (t2 - ε)) 28 ∪ slabSet k 4 3 (2 - (t2 - ε)) 28 ∪
    slabSet k 4 1 (2 + (t2 - ε)) 20 ∪ slabSet k 4 1 (2 - (t2 - ε)) 20
  set B5 := (Finset.univ : Finset (Fin 12)).biUnion B5k
  set B6 := U4.filter fun t => W_min ≤ (t.1 : ℝ) ∧
    Y / ((t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) ≤ (t.1 : ℝ) ∧
    (t.1 : ℝ) ≤ (1 + 6 * δ) * (Y / ((t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)))
  set B7 := U4.filter fun t => W_min ≤ (t.1 : ℝ) ∧
    2 * Y / ((1 + δ) ^ 3 * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)) ≤ (t.1 : ℝ) ∧
    (t.1 : ℝ) ≤ (1 + 6 * δ) * (2 * Y / ((1 + δ) ^ 3 * (t.2.1 : ℝ) * (t.2.2.1 : ℝ) * (t.2.2.2 : ℝ)))
  set B8 := U4.filter fun t => W_min ≤ (t.2.2.1 : ℝ) ∧
    ∃ q' ∈ t.2.2.2.primeFactors, (t.2.2.1 : ℝ) ≤ (q' : ℝ) ∧ (q' : ℝ) ≤ (1 + δ) * (t.2.2.1 : ℝ)
  -- Show (validTuples_t303 ε x) \ innerTuples ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 ∪ B8
  have hcover : (validTuples_t303 ε x) \ innerTuples ⊆
      B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7 ∪ B8 := by
    intro u hu
    rw [Finset.mem_sdiff] at hu
    obtain ⟨hval, hnot⟩ := hu
    obtain ⟨huU4, hp1, hp2, hp3, hc1, h32, h21, hc4, hprod_mem, hcov, hrough⟩ :=
      Finset.mem_filter.mp hval
    have hp3_ge : W_min ≤ (u.2.2.1 : ℝ) := hc1
    have hp2_ge : W_min ≤ (u.2.1 : ℝ) := hc1.trans (by exact_mod_cast h32.le)
    have hp1_ge : W_min ≤ (u.1 : ℝ) := hp2_ge.trans (by exact_mod_cast h21.le)
    have hu_le2Y : ∀ n ∈ ({u.1, u.2.1, u.2.2.1} : Finset ℕ), (n : ℝ) ≤ 2 * Y := by
      intro n hn
      have hleM : n ≤ M := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl
        · exact (Finset.mem_Icc.mp (Finset.mem_product.mp huU4).1).2
        · exact (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp huU4).2).1).2
        · exact (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp huU4).2).2).1).2
      exact (Nat.cast_le.mpr hleM).trans (Nat.floor_le (by positivity))
    obtain ⟨r₁, hr₁R, hr₁_lo, hr₁_hi⟩ :=
      exists_unique_box_idx_t303 hY hδ0 (by linarith) (hu_le2Y u.1 (by simp))
    obtain ⟨r₂, hr₂R, hr₂_lo, hr₂_hi⟩ :=
      exists_unique_box_idx_t303 hY hδ0 (by linarith) (hu_le2Y u.2.1 (by simp))
    obtain ⟨r₃, hr₃R, hr₃_lo, hr₃_hi⟩ :=
      exists_unique_box_idx_t303 hY hδ0 (by linarith) (hu_le2Y u.2.2.1 (by simp))
    have hP1 : u.1 ∈ primeBox_t303 δ r₁ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hr₁_hi)), hp1, hr₁_lo, hr₁_hi⟩
    have hP2 : u.2.1 ∈ primeBox_t303 δ r₂ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hr₂_hi)), hp2, hr₂_lo, hr₂_hi⟩
    have hP3 : u.2.2.1 ∈ primeBox_t303 δ r₃ := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hr₃_hi)), hp3, hr₃_lo, hr₃_hi⟩
    by_cases hA : W_min ≤ (1 + δ) ^ r₃
    · by_cases hB : (1 + δ) ^ (r₁ + 1) < Y ^ upperC4 ε
      · by_cases hC : r₃ < r₂
        · by_cases hD : r₂ < r₁
          · by_cases hE : ∃ k : Fin 12, safePairRegion_t303 ε η₀
                (arrPair_t303 k (Real.log ((1 + δ) ^ r₁) / Real.log Y)
                  (Real.log ((1 + δ) ^ r₂) / Real.log Y)
                  (Real.log ((1 + δ) ^ r₃) / Real.log Y)).1
                (arrPair_t303 k (Real.log ((1 + δ) ^ r₁) / Real.log Y)
                  (Real.log ((1 + δ) ^ r₂) / Real.log Y)
                  (Real.log ((1 + δ) ^ r₃) / Real.log Y)).2 = true
            · -- (r₁, r₂, r₃) is an inner box! So u.2.2.2 must fail n4Box_t303
              have hbox_mem : (r₁, r₂, r₃) ∈ innerBoxes := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hr₁R, Finset.mem_product.mpr ⟨hr₂R, hr₃R⟩⟩, ?_⟩
                unfold isInnerTriple_t303
                rw [decide_eq_true_eq]
                exact ⟨hA, hC, hD, hB, hE⟩
              have hn4_not : u.2.2.2 ∉ n4Box_t303 Y δ r₁ r₂ r₃ := by
                intro hn4
                apply hnot
                exact Finset.mem_biUnion.mpr ⟨(r₁, r₂, r₃), hbox_mem,
                  Finset.mem_product.mpr ⟨hP1, Finset.mem_product.mpr ⟨hP2, Finset.mem_product.mpr ⟨hP3, hn4⟩⟩⟩⟩
              set U := (1 + δ) ^ r₁ * (1 + δ) ^ r₂ * (1 + δ) ^ r₃
              have hUpos : 0 < U := by positivity
              have hprod_gt : Y < (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) := by
                have h1 := (Finset.mem_Ioc.mp hprod_mem).1
                have h2 : (⌊Y⌋₊ : ℝ) < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) := by exact_mod_cast h1
                have h3 : Y < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) := by
                  exact (Nat.lt_floor_add_one Y).trans_le (by
                    have : (⌊Y⌋₊ : ℕ) + 1 ≤ u.1 * u.2.1 * u.2.2.1 * u.2.2.2 := h1
                    exact_mod_cast this)
                push_cast at h3; exact h3
              have hprod_le : (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) ≤ 2 * Y := by
                have h1 := (Finset.mem_Ioc.mp hprod_mem).2
                have h2 : ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) ≤ (⌊2 * Y⌋₊ : ℝ) := by exact_mod_cast h1
                have h3 := h2.trans (Nat.floor_le (by positivity))
                push_cast at h3; exact h3
              have hdenpos : 0 < (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) := by
                have h4 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp huU4).2).2).2).1
                have : (0 : ℝ) < (u.2.2.2 : ℝ) := by exact_mod_cast h4
                have : (0 : ℝ) < (u.2.1 : ℝ) := by exact_mod_cast hp2.pos
                have : (0 : ℝ) < (u.2.2.1 : ℝ) := by exact_mod_cast hp3.pos
                positivity
              by_cases hF : Y / U < (u.2.2.2 : ℝ)
              · by_cases hG : (u.2.2.2 : ℝ) ≤ 2 * Y / ((1 + δ) ^ 3 * U)
                · -- Case H: rough fails
                  have hH : ¬ (∀ q' ∈ u.2.2.2.primeFactors, (1 + δ) ^ (r₃ + 1) ≤ (q' : ℝ)) := by
                    intro hok
                    apply hn4_not
                    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hG)),
                      hF, hG, hok⟩
                  push_neg at hH
                  obtain ⟨q', hq', hqlt⟩ := hH
                  have hqle : (q' : ℝ) ≤ (1 + δ) * (u.2.2.1 : ℝ) := by
                    rw [pow_succ'] at hqlt
                    nlinarith
                  refine Finset.mem_union_right _ ?_
                  exact Finset.mem_filter.mpr ⟨huU4, hp3_ge, q', hq', hrough q' hq', hqle⟩
                · -- Case G: u.2.2.2 > 2 * Y / ((1 + δ)^3 * U)
                  push_neg at hG
                  have h12 : (1 + δ) ^ r₁ * (1 + δ) ^ r₂ < (u.1 : ℝ) * (u.2.1 : ℝ) :=
                    mul_lt_mul'' hr₁_lo hr₂_lo (by positivity) (by positivity)
                  have h123 : U < (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) :=
                    mul_lt_mul'' h12 hr₃_lo (by positivity) (by positivity)
                  have hprod_gt2 : 2 * Y / (1 + δ) ^ 3 <
                      (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) := by
                    have h := mul_lt_mul'' h123 hG hUpos.le (by positivity)
                    have heq : U * (2 * Y / ((1 + δ) ^ 3 * U)) = 2 * Y / (1 + δ) ^ 3 := by
                      field_simp
                    rwa [heq] at h
                  have hlo : 2 * Y / ((1 + δ) ^ 3 * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) ≤ (u.1 : ℝ) := by
                    rw [show 2 * Y / ((1 + δ) ^ 3 * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) =
                      (2 * Y / (1 + δ) ^ 3) / ((u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) by ring]
                    rw [div_le_iff₀ hdenpos]
                    linarith
                  have hhi : (u.1 : ℝ) ≤ (1 + 6 * δ) *
                      (2 * Y / ((1 + δ) ^ 3 * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) := by
                    calc (u.1 : ℝ) ≤ 2 * Y / ((u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) := by
                          rw [le_div_iff₀ hdenpos]; linarith
                      _ = (1 + δ) ^ 3 * (2 * Y / ((1 + δ) ^ 3 * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) := by
                          field_simp
                      _ ≤ (1 + 6 * δ) * (2 * Y / ((1 + δ) ^ 3 * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) :=
                          mul_le_mul_of_nonneg_right hpow3 (by positivity)
                  refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
                  exact Finset.mem_filter.mpr ⟨huU4, hp1_ge, hlo, hhi⟩
              · -- Case F: u.2.2.2 ≤ Y / U
                push_neg at hF
                have h12 : (u.1 : ℝ) * (u.2.1 : ℝ) ≤ (1 + δ) ^ (r₁ + 1) * (1 + δ) ^ (r₂ + 1) :=
                  mul_le_mul hr₁_hi hr₂_hi (by positivity) (by positivity)
                have h123 : (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) ≤ (1 + δ) ^ 3 * U := by
                  have h := mul_le_mul h12 hr₃_hi (by positivity) (by positivity)
                  have heq : (1 + δ) ^ (r₁ + 1) * (1 + δ) ^ (r₂ + 1) * (1 + δ) ^ (r₃ + 1) =
                      (1 + δ) ^ 3 * U := by dsimp [U]; ring
                  rwa [heq] at h
                have hprod_le2 : (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ) ≤ (1 + δ) ^ 3 * Y := by
                  have h := mul_le_mul h123 hF (by positivity) (by positivity)
                  have heq : (1 + δ) ^ 3 * U * (Y / U) = (1 + δ) ^ 3 * Y := by field_simp
                  rwa [heq] at h
                have hlo : Y / ((u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) ≤ (u.1 : ℝ) := by
                  rw [div_le_iff₀ hdenpos]; linarith
                have hhi : (u.1 : ℝ) ≤ (1 + 6 * δ) * (Y / ((u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) := by
                  calc (u.1 : ℝ) ≤ (1 + δ) ^ 3 * Y / ((u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) := by
                        rw [le_div_iff₀ hdenpos]; linarith
                    _ = (1 + δ) ^ 3 * (Y / ((u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) := by ring
                    _ ≤ (1 + 6 * δ) * (Y / ((u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ))) :=
                        mul_le_mul_of_nonneg_right hpow3 (by positivity)
                refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
                exact Finset.mem_filter.mpr ⟨huU4, hp1_ge, hlo, hhi⟩
            · -- Case E: safePairRegion fails for every k : Fin 12
              push_neg at hE
              rw [upperPrimeCovered_iff_arrPair_t303] at hcov
              obtain ⟨k, hk⟩ := hcov
              have hkf : safePairRegion_t303 ε η₀
                  (arrPair_t303 k (Real.log ((1 + δ) ^ r₁) / Real.log Y)
                    (Real.log ((1 + δ) ^ r₂) / Real.log Y)
                    (Real.log ((1 + δ) ^ r₃) / Real.log Y)).1
                  (arrPair_t303 k (Real.log ((1 + δ) ^ r₁) / Real.log Y)
                    (Real.log ((1 + δ) ^ r₂) / Real.log Y)
                    (Real.log ((1 + δ) ^ r₃) / Real.log Y)).2 = false :=
                Bool.eq_false_iff.mpr (hE k)
              have hlog_bnd : ∀ {p : ℕ} {r : ℕ}, (1 + δ) ^ r < (p : ℝ) → (p : ℝ) ≤ (1 + δ) ^ (r + 1) →
                  Real.log ((1 + δ) ^ r) / Real.log Y ≤ Real.log (p : ℝ) / Real.log Y ∧
                  Real.log (p : ℝ) / Real.log Y ≤ Real.log ((1 + δ) ^ r) / Real.log Y + η₀ := by
                intro p r hlo hhi
                have hlo' := Real.log_le_log (by positivity) hlo.le
                have hhi' := Real.log_le_log (lt_trans (by positivity) hlo) hhi
                rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hhi'
                rw [Real.log_pow] at hlo' ⊢
                exact ⟨div_le_div_of_nonneg_right hlo' hlogY.le, by
                  rw [show (r : ℝ) * Real.log (1 + δ) / Real.log Y + η₀ =
                    ((r : ℝ) * Real.log (1 + δ) + Real.log (1 + δ)) / Real.log Y by dsimp [η₀]; ring]
                  exact div_le_div_of_nonneg_right hhi' hlogY.le⟩
              obtain ⟨ha1, ha2⟩ := hlog_bnd hr₁_lo hr₁_hi
              obtain ⟨hb1, hb2⟩ := hlog_bnd hr₂_lo hr₂_hi
              obtain ⟨hc1', hc2'⟩ := hlog_bnd hr₃_lo hr₃_hi
              have hslab := safePairRegion_fail_slab_t303 (div_nonneg hlogd hlogY.le) hk
                (by fin_cases k <;> dsimp only [arrPair_t303] <;> linarith)
                (by fin_cases k <;> dsimp only [arrPair_t303] <;> linarith)
                (by fin_cases k <;> dsimp only [arrPair_t303] <;> linarith)
                (by fin_cases k <;> dsimp only [arrPair_t303] <;> linarith) hkf
              have huB5k : u ∈ B5k k := by
                dsimp only [B5k, slabSet]
                rcases hslab with h | h | h | h | h | h | h | h | h | h
                · simp only [Finset.mem_union, Finset.mem_filter]
                  left; left; left; left; left; left; left; left; left
                  exact ⟨huU4, hp1_ge, hp2_ge, hp3_ge, by
                    convert h using 2 <;> (push_cast; ring)⟩
                · simp only [Finset.mem_union, Finset.mem_filter]
                  left; left; left; left; left; left; left; left; right
                  exact ⟨huU4, hp1_ge, hp2_ge, hp3_ge, by
                    convert h using 2 <;> (push_cast; ring)⟩
                · simp only [Finset.mem_union, Finset.mem_filter]
                  left; left; left; left; left; left; left; right
                  exact ⟨huU4, hp1_ge, hp2_ge, hp3_ge, by
                    convert h using 2 <;> (push_cast; ring)⟩
                · simp only [Finset.mem_union, Finset.mem_filter]
                  left; left; left; left; left; left; right
                  exact ⟨huU4, hp1_ge, hp2_ge, hp3_ge, by
                    convert h using 2 <;> (push_cast; ring)⟩
                · simp only [Finset.mem_union, Finset.mem_filter]
                  left; left; left; left; left; right
                  exact ⟨huU4, hp1_ge, hp2_ge, hp3_ge, by
                    convert h using 2 <;> (push_cast; ring)⟩
                · simp only [Finset.mem_union, Finset.mem_filter]
                  left; left; left; left; right
                  exact ⟨huU4, hp1_ge, hp2_ge, hp3_ge, by
                    convert h using 2 <;> (push_cast; ring)⟩
                · simp only [Finset.mem_union, Finset.mem_filter]
                  left; left; left; right
                  exact ⟨huU4, hp1_ge, hp2_ge, hp3_ge, by
                    convert h using 2 <;> (push_cast; ring)⟩
                · simp only [Finset.mem_union, Finset.mem_filter]
                  left; left; right
                  exact ⟨huU4, hp1_ge, hp2_ge, hp3_ge, by
                    convert h using 2 <;> (push_cast; ring)⟩
                · simp only [Finset.mem_union, Finset.mem_filter]
                  left; right
                  exact ⟨huU4, hp1_ge, hp2_ge, hp3_ge, by
                    convert h using 2 <;> (push_cast; ring)⟩
                · simp only [Finset.mem_union, Finset.mem_filter]
                  right
                  exact ⟨huU4, hp1_ge, hp2_ge, hp3_ge, by
                    convert h using 2 <;> (push_cast; ring)⟩
              refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ ?_)))
              exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, huB5k⟩
          · -- Case D: r₁ ≤ r₂, since p₂ < p₁ we have r₁ = r₂
            push_neg at hD
            have hle : (1 + δ) ^ (r₁ + 1) ≤ (1 + δ) ^ (r₂ + 1) :=
              pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ hD)
            have hhi : (u.1 : ℝ) ≤ (1 + δ) * (u.2.1 : ℝ) := by
              have h1 := hr₁_hi.trans hle
              rw [pow_succ'] at h1
              nlinarith
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
            exact Finset.mem_filter.mpr ⟨huU4, hp1_ge, by exact_mod_cast h21.le, hhi⟩
        · -- Case C: r₂ ≤ r₃
          push_neg at hC
          have hle : (1 + δ) ^ (r₂ + 1) ≤ (1 + δ) ^ (r₃ + 1) :=
            pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ hC)
          have hhi : (u.2.1 : ℝ) ≤ (1 + δ) * (u.2.2.1 : ℝ) := by
            have h1 := hr₂_hi.trans hle
            rw [pow_succ'] at h1
            nlinarith
          refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)))))
          exact Finset.mem_filter.mpr ⟨huU4, hp2_ge, by exact_mod_cast h32.le, hhi⟩
      · -- Case B: Y^(upperC4 ε) ≤ (1+δ)^(r₁+1)
        push_neg at hB
        rw [pow_succ'] at hB
        have hlo : Y ^ upperC4 ε / (1 + δ) ≤ (u.1 : ℝ) := by
          have : Y ^ upperC4 ε / (1 + δ) ≤ (1 + δ) ^ r₁ := (div_le_iff₀ (by linarith)).mpr (by linarith)
          linarith
        have hhi : (u.1 : ℝ) ≤ (1 + δ) * (Y ^ upperC4 ε / (1 + δ)) := by
          rw [mul_div_cancel₀ _ (by linarith)]; exact hc4.le
        refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ ?_))))))
        exact Finset.mem_filter.mpr ⟨huU4, hp1_ge, hlo, hhi⟩
    · -- Case A: (1+δ)^r₃ < W_min
      push_neg at hA
      have hhi : (u.2.2.1 : ℝ) ≤ (1 + δ) * W_min := by
        rw [pow_succ'] at hr₃_hi; nlinarith
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ ?_))))))
      exact Finset.mem_filter.mpr ⟨huU4, hp3_ge, hp3_ge, hhi⟩
  -- Now bound each of B1 .. B8!
  have hB1 : ∑ u ∈ B1, f u ≤ 5 * δ * H ^ 4 := by
    have h := pinned_harmonic_bound3_t303 M hWmin hδ0.le (by linarith) (fun _ => W_min)
    calc ∑ u ∈ B1, f u ≤ (δ + 4 / W_min) * H ^ 3 := h
      _ ≤ (5 * δ) * H ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 5 * δ * H ^ 4 := mul_le_mul_of_nonneg_left hH3le4 (by positivity)
  have hB2 : ∑ u ∈ B2, f u ≤ 5 * δ * H ^ 4 := by
    have h := pinned_harmonic_bound_t303 M hWmin hδ0.le (by linarith)
      (fun _ => Y ^ upperC4 ε / (1 + δ))
    calc ∑ u ∈ B2, f u ≤ (δ + 4 / W_min) * H ^ 3 := h
      _ ≤ (5 * δ) * H ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 5 * δ * H ^ 4 := mul_le_mul_of_nonneg_left hH3le4 (by positivity)
  have hB3 : ∑ u ∈ B3, f u ≤ 5 * δ * H ^ 4 := by
    have h := pinned_harmonic_bound2_t303 M hWmin hδ0.le (by linarith) (fun u => (u.2.1 : ℝ))
    calc ∑ u ∈ B3, f u ≤ (δ + 4 / W_min) * H ^ 3 := h
      _ ≤ (5 * δ) * H ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 5 * δ * H ^ 4 := mul_le_mul_of_nonneg_left hH3le4 (by positivity)
  have hB4 : ∑ u ∈ B4, f u ≤ 5 * δ * H ^ 4 := by
    have h := pinned_harmonic_bound_t303 M hWmin hδ0.le (by linarith) (fun u => (u.1 : ℝ))
    calc ∑ u ∈ B4, f u ≤ (δ + 4 / W_min) * H ^ 3 := h
      _ ≤ (5 * δ) * H ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 5 * δ * H ^ 4 := mul_le_mul_of_nonneg_left hH3le4 (by positivity)
  have hB5 : ∑ u ∈ B5, f u ≤ 13920 * δ * H ^ 4 := by
    have hslab_le : ∀ (k : Fin 12) (α β : ℤ) (_ : α ≠ 0 ∨ β ≠ 0) (C : ℝ) (w : ℕ) (_ : w ≤ 28),
        ∑ u ∈ slabSet k α β C w, f u ≤ 116 * δ * H ^ 3 := by
      intro k α β hnz C w hw
      have hw' : 2 * (w : ℝ) * δ ≤ 1 / 2 := by
        have : (w : ℝ) ≤ 28 := by exact_mod_cast hw
        nlinarith
      have h := arrPair_linear_slab_bound_t303 M hY hδ0 hWmin k α β hnz w hw' (C := C)
      have hw4 : 4 * (w : ℝ) * δ + 4 / W_min ≤ 116 * δ := by
        have : (w : ℝ) ≤ 28 := by exact_mod_cast hw
        nlinarith
      exact h.trans (mul_le_mul_of_nonneg_right hw4 (by positivity))
    have hBk : ∀ k : Fin 12, ∑ u ∈ B5k k, f u ≤ 1160 * δ * H ^ 3 := by
      intro k
      dsimp only [B5k]
      have hu := fun {s t : Finset (ℕ × ℕ × ℕ × ℕ)} =>
        sum_union_le_t303 (s₁ := s) (s₂ := t) (f := f) hfnn
      have h1 := hslab_le k 1 (-1) (by omega) 0 4 (by omega)
      have h2 := hslab_le k 1 0 (by omega) (1 / 2) 4 (by omega)
      have h3 := hslab_le k 0 1 (by omega) c1 4 (by omega)
      have h4 := hslab_le k 0 1 (by omega) c2 4 (by omega)
      have h5 := hslab_le k 1 (-2) (by omega) (-t2 + ε) 8 (by omega)
      have h6 := hslab_le k 1 0 (by omega) c2 4 (by omega)
      have h7 := hslab_le k 4 3 (by omega) (2 + (t2 - ε)) 28 (by omega)
      have h8 := hslab_le k 4 3 (by omega) (2 - (t2 - ε)) 28 (by omega)
      have h9 := hslab_le k 4 1 (by omega) (2 + (t2 - ε)) 20 (by omega)
      have h10 := hslab_le k 4 1 (by omega) (2 - (t2 - ε)) 20 (by omega)
      have u1 := hu (s := slabSet k 1 (-1) 0 4 ∪ slabSet k 1 0 (1 / 2) 4 ∪ slabSet k 0 1 c1 4 ∪
        slabSet k 0 1 c2 4 ∪ slabSet k 1 (-2) (-t2 + ε) 8 ∪ slabSet k 1 0 c2 4 ∪
        slabSet k 4 3 (2 + (t2 - ε)) 28 ∪ slabSet k 4 3 (2 - (t2 - ε)) 28 ∪
        slabSet k 4 1 (2 + (t2 - ε)) 20) (t := slabSet k 4 1 (2 - (t2 - ε)) 20)
      have u2 := hu (s := slabSet k 1 (-1) 0 4 ∪ slabSet k 1 0 (1 / 2) 4 ∪ slabSet k 0 1 c1 4 ∪
        slabSet k 0 1 c2 4 ∪ slabSet k 1 (-2) (-t2 + ε) 8 ∪ slabSet k 1 0 c2 4 ∪
        slabSet k 4 3 (2 + (t2 - ε)) 28 ∪ slabSet k 4 3 (2 - (t2 - ε)) 28)
        (t := slabSet k 4 1 (2 + (t2 - ε)) 20)
      have u3 := hu (s := slabSet k 1 (-1) 0 4 ∪ slabSet k 1 0 (1 / 2) 4 ∪ slabSet k 0 1 c1 4 ∪
        slabSet k 0 1 c2 4 ∪ slabSet k 1 (-2) (-t2 + ε) 8 ∪ slabSet k 1 0 c2 4 ∪
        slabSet k 4 3 (2 + (t2 - ε)) 28) (t := slabSet k 4 3 (2 - (t2 - ε)) 28)
      have u4 := hu (s := slabSet k 1 (-1) 0 4 ∪ slabSet k 1 0 (1 / 2) 4 ∪ slabSet k 0 1 c1 4 ∪
        slabSet k 0 1 c2 4 ∪ slabSet k 1 (-2) (-t2 + ε) 8 ∪ slabSet k 1 0 c2 4)
        (t := slabSet k 4 3 (2 + (t2 - ε)) 28)
      have u5 := hu (s := slabSet k 1 (-1) 0 4 ∪ slabSet k 1 0 (1 / 2) 4 ∪ slabSet k 0 1 c1 4 ∪
        slabSet k 0 1 c2 4 ∪ slabSet k 1 (-2) (-t2 + ε) 8) (t := slabSet k 1 0 c2 4)
      have u6 := hu (s := slabSet k 1 (-1) 0 4 ∪ slabSet k 1 0 (1 / 2) 4 ∪ slabSet k 0 1 c1 4 ∪
        slabSet k 0 1 c2 4) (t := slabSet k 1 (-2) (-t2 + ε) 8)
      have u7 := hu (s := slabSet k 1 (-1) 0 4 ∪ slabSet k 1 0 (1 / 2) 4 ∪ slabSet k 0 1 c1 4)
        (t := slabSet k 0 1 c2 4)
      have u8 := hu (s := slabSet k 1 (-1) 0 4 ∪ slabSet k 1 0 (1 / 2) 4) (t := slabSet k 0 1 c1 4)
      have u9 := hu (s := slabSet k 1 (-1) 0 4) (t := slabSet k 1 0 (1 / 2) 4)
      linarith
    calc ∑ u ∈ B5, f u ≤ ∑ k : Fin 12, ∑ u ∈ B5k k, f u :=
          sum_biUnion_le_t303 hfnn
      _ ≤ ∑ _k : Fin 12, (1160 * δ * H ^ 3) := Finset.sum_le_sum (fun k _ => hBk k)
      _ = 13920 * δ * H ^ 3 := by simp [Finset.sum_const]; ring
      _ ≤ 13920 * δ * H ^ 4 := mul_le_mul_of_nonneg_left hH3le4 (by positivity)
  have hB6 : ∑ u ∈ B6, f u ≤ 10 * δ * H ^ 4 := by
    have h := pinned_harmonic_bound_t303 M hWmin (by positivity) (by linarith)
      (fun u => Y / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)))
    calc ∑ u ∈ B6, f u ≤ (6 * δ + 4 / W_min) * H ^ 3 := h
      _ ≤ (10 * δ) * H ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 10 * δ * H ^ 4 := mul_le_mul_of_nonneg_left hH3le4 (by positivity)
  have hB7 : ∑ u ∈ B7, f u ≤ 10 * δ * H ^ 4 := by
    have h := pinned_harmonic_bound_t303 M hWmin (by positivity) (by linarith)
      (fun u => 2 * Y / ((1 + δ) ^ 3 * (u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2 : ℝ)))
    calc ∑ u ∈ B7, f u ≤ (6 * δ + 4 / W_min) * H ^ 3 := h
      _ ≤ (10 * δ) * H ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 10 * δ * H ^ 4 := mul_le_mul_of_nonneg_left hH3le4 (by positivity)
  have hB8 : ∑ u ∈ B8, f u ≤ 3 * δ * H ^ 4 := by
    have h := buchstab_boundary_harmonic_bound_t303 M hδ0.le (by linarith)
    calc ∑ u ∈ B8, f u ≤ (δ + 2 / W_min) * H ^ 4 := h
      _ ≤ 3 * δ * H ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have htot := Finset.sum_le_sum_of_subset_of_nonneg hcover (fun x _ _ => hfnn x)
  have hu := fun {s t : Finset (ℕ × ℕ × ℕ × ℕ)} =>
    sum_union_le_t303 (s₁ := s) (s₂ := t) (f := f) hfnn
  have v1 := hu (s := B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 ∪ B7) (t := B8)
  have v2 := hu (s := B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6) (t := B7)
  have v3 := hu (s := B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5) (t := B6)
  have v4 := hu (s := B1 ∪ B2 ∪ B3 ∪ B4) (t := B5)
  have v5 := hu (s := B1 ∪ B2 ∪ B3) (t := B4)
  have v6 := hu (s := B1 ∪ B2) (t := B3)
  have v7 := hu (s := B1) (t := B2)
  linarith [hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, htot, v1, v2, v3, v4, v5, v6, v7,
    mul_nonneg hδ0.le (pow_nonneg (by linarith : (0 : ℝ) ≤ H) 4)]

/-- LEAF: P0069 page 53, "the terms of k_m for which Lemma 33 applies to some arrangement of the
variables", with the proof of Lemma 34 on page 50, for blocks of positive height only,
T0 <= a and b <= Y. The kept part of k_m is cut into boxes for p1, p2, p3 and n4 of ratio
1 + L^(-A''). An inner box is a product LMN with (beta1, beta2) in R, P1 or P2, coefficients
with (3.1), and M and N with (3.2) by Lemma 5. The boxes at the edges form the remainder E,
with small mean square over S by Lemma 1, display 3.3. There are at most L^D inner boxes.
Lemma 5 and Lemma 1 enter as H5 and H1. HARD. -/
theorem kept52_box_decomp_pos {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))
    (H1 : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∃ C : ℝ, ∀ x T F : ℝ, ∀ q : ℕ,
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ x → 2 ≤ T → T ≤ x → 1 ≤ F → F ≤ x →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ T) → (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ a : ℕ → ℂ,
        ∑ t ∈ S, ‖Thm4.dirPoly a c₁ c₂ F (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 ≤
          C * Real.log x * ((q : ℝ) * T + F) *
            ∑ n ∈ (Finset.range (⌊c₂ * F⌋₊ + 1)).filter
                (fun n : ℕ => c₁ * F < n ∧ (n : ℝ) < c₂ * F), ‖a n‖ ^ 2 / n) :
    ∀ A : ℝ, 0 < A → ∃ D B c₁ c₂ : ℝ, ∃ K : ℝ → ℝ, ∃ C₀ : ℝ, 0 ≤ D ∧ 0 < c₁ ∧ c₁ < c₂ ∧
      ∀ x : ℝ, C₀ ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ a → b ≤ x ^ (11 / 20 + ε) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∃ (J : Finset ℕ) (β₁ β₂ : ℕ → ℝ) (eL eM eN : ℕ → ℕ → ℂ) (E : ℝ → ℂ),
        (J.card : ℝ) ≤ Real.log x ^ D ∧
        (∀ j ∈ J, upperPairRegion ε (β₁ j) (β₂ j) ∧
          Thm4.CoeffBound (eL j) B ∧ Thm4.CoeffBound (eM j) B ∧ Thm4.CoeffBound (eN j) B ∧
          (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
            ‖Thm4.dirPoly (eM j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
              K A' * ((x ^ (11 / 20 + ε)) ^ β₁ j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
          (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
            ‖Thm4.dirPoly (eN j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
              K A' * ((x ^ (11 / 20 + ε)) ^ β₂ j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))) ∧
        (∀ t ∈ S,
          (∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
          ∑ j ∈ J, Thm4.dirPoly (eL j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ j - β₂ j))
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eM j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eN j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) + E t) ∧
        ∑ t ∈ S, ‖E t‖ ^ 2 ≤ C₀ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  set A'' : ℝ := A + 6
  have hA'' : 0 < A'' := by linarith
  set D : ℝ := 3 * A'' + 4
  have hD : 0 ≤ D := by dsimp [D, A'']; linarith
  obtain ⟨C₁, hH1⟩ := H1 (1 / 4) 4 (by norm_num) (by norm_num)
  have hc_pos : 0 < (11 / 20 + ε) * upperC1 ε := by
    have := upperC1_ge hε8
    positivity
  obtain ⟨C_W, hCW2, hCW⟩ := rpow_log_le_rpow_t303 hc_pos hA''
  set C₀ : ℝ := max (max C_W (Real.exp 100)) (max 2 (2 * |C₁| * 5832 * 224000))
  have hC₀2 : 2 ≤ C₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  obtain ⟨K_s, hKs_nn, hH5u⟩ := h5_uniform_t303 hε hε8 H5 C₀ hC₀2
  refine ⟨D, 2, 1 / 4, 4, fun A' => 2 * K_s A', C₀, hD, by norm_num, by norm_num, ?_⟩
  intro x hx q hq hqQ a b hab hlen ha_lo hb_hi S hS hsp
  have hxCW : C_W ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxExp : Real.exp 100 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hC₀_bd : 2 * |C₁| * 5832 * 224000 ≤ C₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hx2 : 2 ≤ x := hC₀2.trans hx
  have hxpos : 0 < x := by linarith
  have hL100 : 100 ≤ Real.log x := by
    calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp 100).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 100) hxExp
  have hLpos : 0 < Real.log x := by linarith
  set Y := x ^ (11 / 20 + ε)
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hxpos _
  have hx4 : 4 ≤ x := by
    have h1 : (4 : ℝ) ≤ Real.exp 100 := by
      have : (101 : ℝ) ≤ Real.exp 100 := by linarith [Real.add_one_le_exp (100 : ℝ)]
      linarith
    linarith
  have hY2 : 2 ≤ Y := upper_Y_ge_two hε hx4
  have hYle_x : Y ≤ x := by
    calc Y = x ^ (11 / 20 + ε) := rfl
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x := Real.rpow_one x
  set δ := Real.log x ^ (-A'')
  have hδ0 : 0 < δ := Real.rpow_pos_of_pos hLpos _
  have hδ120 : δ ≤ 1 / 120 := by
    have h1 : (100 : ℝ) ^ (6 : ℝ) ≤ Real.log x ^ A'' := by
      calc (100 : ℝ) ^ (6 : ℝ) ≤ (100 : ℝ) ^ A'' :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [A'']; linarith)
        _ ≤ Real.log x ^ A'' := Real.rpow_le_rpow (by norm_num) hL100 hA''.le
    have h100_6 : (120 : ℝ) ≤ (100 : ℝ) ^ (6 : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    rw [show δ = (Real.log x ^ A'')⁻¹ by exact Real.rpow_neg hLpos.le A'', one_div]
    exact inv_anti₀ (by norm_num) (h100_6.trans h1)
  have hW_ge_log : Real.log x ^ A'' ≤ Y ^ upperC1 ε := by
    have h := hCW x hxCW
    rwa [← Real.rpow_mul hxpos.le] at h
  have hWmin : 2 ≤ Y ^ upperC1 ε := by
    have h1 : (2 : ℝ) ≤ Real.log x ^ A'' := by
      calc (2 : ℝ) ≤ Real.log x := by linarith
        _ = Real.log x ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ Real.log x ^ A'' := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [A'']; linarith)
    exact h1.trans hW_ge_log
  have hWδ : (Y ^ upperC1 ε)⁻¹ ≤ δ := by
    rw [show δ = (Real.log x ^ A'')⁻¹ by exact Real.rpow_neg hLpos.le A'']
    exact inv_anti₀ (Real.rpow_pos_of_pos hLpos _) hW_ge_log
  -- Box grid parameters
  set R := ⌈Real.log (2 * Y) / Real.log (1 + δ)⌉₊
  set B_grid := Finset.range (R + 1) ×ˢ Finset.range (R + 1) ×ˢ Finset.range (R + 1)
  set innerBoxes := B_grid.filter fun r => isInnerTriple_t303 ε Y δ r.1 r.2.1 r.2.2 = true
  let enc : ℕ × ℕ × ℕ → ℕ := fun r => r.1 + (R + 1) * (r.2.1 + (R + 1) * r.2.2)
  let dec : ℕ → ℕ × ℕ × ℕ := fun j => (j % (R + 1), (j / (R + 1)) % (R + 1), j / (R + 1) / (R + 1))
  have hdec_enc : ∀ r ∈ B_grid, dec (enc r) = r := by
    intro r hr
    have h1 : r.1 < R + 1 := Finset.mem_range.mp (Finset.mem_product.mp hr).1
    have h2 : r.2.1 < R + 1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hr).2).1
    have h3 : r.2.2 < R + 1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hr).2).2
    have hRpos : 0 < R + 1 := Nat.succ_pos R
    dsimp only [dec, enc]
    have e1 : (r.1 + (R + 1) * (r.2.1 + (R + 1) * r.2.2)) % (R + 1) = r.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
    have e2 : (r.1 + (R + 1) * (r.2.1 + (R + 1) * r.2.2)) / (R + 1) = r.2.1 + (R + 1) * r.2.2 := by
      rw [Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt h1, zero_add]
    have e3 : (r.2.1 + (R + 1) * r.2.2) % (R + 1) = r.2.1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h2]
    have e4 : (r.2.1 + (R + 1) * r.2.2) / (R + 1) = r.2.2 := by
      rw [Nat.add_mul_div_left _ _ hRpos, Nat.div_eq_of_lt h2, zero_add]
    rw [e1, e2, e3, e4]
  set J := innerBoxes.image enc
  let α : ℕ → ℝ := fun r => Real.log ((1 + δ) ^ r) / Real.log Y
  let β₁ : ℕ → ℝ := fun j =>
    let r := dec j
    (arrPair_t303 (boxArr_t303 ε Y δ r.1 r.2.1 r.2.2) (α r.1) (α r.2.1) (α r.2.2)).1
  let β₂ : ℕ → ℝ := fun j =>
    let r := dec j
    (arrPair_t303 (boxArr_t303 ε Y δ r.1 r.2.1 r.2.2) (α r.1) (α r.2.1) (α r.2.2)).2
  let eL : ℕ → ℕ → ℂ := fun j =>
    let r := dec j
    (boxCoeffs_t303 Y δ r.1 r.2.1 r.2.2 (boxArr_t303 ε Y δ r.1 r.2.1 r.2.2)).1
  let eM : ℕ → ℕ → ℂ := fun j =>
    let r := dec j
    (boxCoeffs_t303 Y δ r.1 r.2.1 r.2.2 (boxArr_t303 ε Y δ r.1 r.2.1 r.2.2)).2.1
  let eN : ℕ → ℕ → ℂ := fun j =>
    let r := dec j
    (boxCoeffs_t303 Y δ r.1 r.2.1 r.2.2 (boxArr_t303 ε Y δ r.1 r.2.1 r.2.2)).2.2
  set innerTuples := innerBoxes.biUnion (fun r =>
    primeBox_t303 δ r.1 ×ˢ primeBox_t303 δ r.2.1 ×ˢ primeBox_t303 δ r.2.2 ×ˢ
      n4Box_t303 Y δ r.1 r.2.1 r.2.2)
  set edgeTuples := (validTuples_t303 ε x) \ innerTuples
  let e_edge : ℕ → ℂ := fun m =>
    ((edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = m)).card : ℂ)
  let E : ℝ → ℂ := fun t =>
    Thm4.dirPoly e_edge (1 / 4) 4 Y (1 : DirichletCharacter ℂ q) (Thm4.half t)
  refine ⟨J, β₁, β₂, eL, eM, eN, E, ?_, ?_, ?_, ?_⟩
  · -- Cardinality bound: (J.card : ℝ) ≤ Real.log x ^ D
    have hcard_le : J.card ≤ (R + 1) ^ 3 := by
      calc J.card ≤ innerBoxes.card := Finset.card_image_le
        _ ≤ B_grid.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = (R + 1) ^ 3 := by
            simp only [B_grid, Finset.card_product, Finset.card_range]; ring
    have hlog2Y : Real.log (2 * Y) ≤ Real.log x := by
      rw [Real.log_mul (by norm_num) hYpos.ne', Real.log_rpow hxpos]
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      nlinarith
    have hlog1d : δ / 2 ≤ Real.log (1 + δ) := log_one_add_ge_half_t303 hδ0.le (by linarith)
    have hRle : (R : ℝ) ≤ 2 * Real.log x ^ (A'' + 1) + 1 := by
      have hdiv : Real.log (2 * Y) / Real.log (1 + δ) ≤ 2 * Real.log x ^ (A'' + 1) := by
        calc Real.log (2 * Y) / Real.log (1 + δ) ≤ Real.log x / (δ / 2) :=
              div_le_div₀ hLpos.le hlog2Y (by positivity) hlog1d
          _ = 2 * Real.log x * (Real.log x ^ (-A''))⁻¹ := by ring
          _ = 2 * Real.log x * Real.log x ^ A'' := by
              rw [Real.rpow_neg hLpos.le, inv_inv]
          _ = 2 * Real.log x ^ (A'' + 1) := by
              rw [Real.rpow_add hLpos, Real.rpow_one]; ring
      have hceil : (R : ℝ) < Real.log (2 * Y) / Real.log (1 + δ) + 1 :=
        Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by linarith)) (by positivity))
      linarith
    have hR1 : (R + 1 : ℝ) ≤ 4 * Real.log x ^ (A'' + 1) := by
      have h1 : (1 : ℝ) ≤ Real.log x ^ (A'' + 1) :=
        Real.one_le_rpow (by linarith) (by linarith)
      linarith
    have hpow3 : ((R + 1 : ℝ)) ^ 3 ≤ Real.log x ^ D := by
      calc ((R + 1 : ℝ)) ^ 3 ≤ (4 * Real.log x ^ (A'' + 1)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hR1 3
        _ = 64 * (Real.log x ^ (A'' + 1)) ^ 3 := by ring
        _ = 64 * Real.log x ^ (3 * A'' + 3) := by
            rw [← Real.rpow_natCast (Real.log x ^ (A'' + 1)) 3, ← Real.rpow_mul hLpos.le]
            congr 2; push_cast; ring
        _ ≤ Real.log x * Real.log x ^ (3 * A'' + 3) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hLpos.le _)
        _ = Real.log x ^ D := by
            rw [mul_comm, ← Real.rpow_one (Real.log x), ← Real.rpow_add hLpos]
            congr 1; dsimp [D]; ring
    calc (J.card : ℝ) ≤ ((R + 1) ^ 3 : ℕ) := by exact_mod_cast hcard_le
      _ = ((R + 1 : ℝ)) ^ 3 := by push_cast; ring
      _ ≤ Real.log x ^ D := hpow3
  · -- Inner box properties: upperPairRegion, CoeffBound, H5 bounds for eM and eN
    intro j hj
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hj
    have hrB : r ∈ B_grid := (Finset.mem_filter.mp hr).1
    have hrIn : isInnerTriple_t303 ε Y δ r.1 r.2.1 r.2.2 = true := (Finset.mem_filter.mp hr).2
    have hdec : dec (enc r) = r := hdec_enc r hrB
    unfold isInnerTriple_t303 at hrIn
    rw [decide_eq_true_eq] at hrIn
    obtain ⟨hr3, hr32, hr21, hr1, hex⟩ := hrIn
    have hsafe : safePairRegion_t303 ε (Real.log (1 + δ) / Real.log Y)
        (arrPair_t303 (boxArr_t303 ε Y δ r.1 r.2.1 r.2.2) (α r.1) (α r.2.1) (α r.2.2)).1
        (arrPair_t303 (boxArr_t303 ε Y δ r.1 r.2.1 r.2.2) (α r.1) (α r.2.1) (α r.2.2)).2 = true := by
      unfold boxArr_t303
      rw [dif_pos hex]
      exact Classical.choose_spec hex
    have hreg : upperPairRegion ε (β₁ (enc r)) (β₂ (enc r)) := by
      dsimp only [β₁, β₂]; rw [hdec]
      exact safePairRegion_sound_t303 (div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by linarith)).le)
        hsafe le_rfl (by linarith [div_nonneg (Real.log_nonneg (by linarith : 1 ≤ 1 + δ)) (Real.log_pos (by linarith : 1 < Y)).le])
        le_rfl (by linarith [div_nonneg (Real.log_nonneg (by linarith : 1 ≤ 1 + δ)) (Real.log_pos (by linarith : 1 < Y)).le])
    have hcb := box_coeffBound_t303 hY2 hδ0 r.1 r.2.1 r.2.2 (boxArr_t303 ε Y δ r.1 r.2.1 r.2.2)
    refine ⟨hreg, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [eL]; rw [hdec]; exact hcb.1
    · dsimp only [eM]; rw [hdec]; exact hcb.2.1
    · dsimp only [eN]; rw [hdec]; exact hcb.2.2
    · intro A' hA' t ht
      have ht_range := hS t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) (ha_lo.trans ht_range.1)
      have habs : |t| = t := abs_of_pos ht_pos
      have hh5 := box_h5_bound_t303 hε hε8 hx2 hY2 hδ0 hδ120 hr3 hr32 hr21 hr1
        (hKs_nn A' hA')
        (fun P u v h1 h2 h3 h4 h5 => hH5u A' hA' x hx q hq hqQ P u v h1 h2 h3 h4 h5 t
          (by rw [habs]; linarith) (by rw [habs]; linarith))
        (boxArr_t303 ε Y δ r.1 r.2.1 r.2.2)
      dsimp only [eM, β₁]; rw [hdec]
      exact hh5.1
    · intro A' hA' t ht
      have ht_range := hS t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (Real.exp_pos _) (ha_lo.trans ht_range.1)
      have habs : |t| = t := abs_of_pos ht_pos
      have hh5 := box_h5_bound_t303 hε hε8 hx2 hY2 hδ0 hδ120 hr3 hr32 hr21 hr1
        (hKs_nn A' hA')
        (fun P u v h1 h2 h3 h4 h5 => hH5u A' hA' x hx q hq hqQ P u v h1 h2 h3 h4 h5 t
          (by rw [habs]; linarith) (by rw [habs]; linarith))
        (boxArr_t303 ε Y δ r.1 r.2.1 r.2.2)
      dsimp only [eN, β₂]; rw [hdec]
      exact hh5.2
  · -- Decomposition identity for every t ∈ S
    intro t _
    rw [kept_sum_eq_validTuples_t303 hY2 t]
    have hsub_in : innerTuples ⊆ validTuples_t303 ε x := by
      intro u hu
      obtain ⟨r, hr, hur⟩ := Finset.mem_biUnion.mp hu
      exact box_subset_validTuples_t303 hY2 hδ0 (Finset.mem_filter.mp hr).2 hur
    have hsplit : ∑ u ∈ validTuples_t303 ε x,
          (1 : DirichletCharacter ℂ q) ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ZMod q) /
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℂ) ^ Thm4.half t =
        (∑ u ∈ innerTuples,
          (1 : DirichletCharacter ℂ q) ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ZMod q) /
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℂ) ^ Thm4.half t) +
        (∑ u ∈ edgeTuples,
          (1 : DirichletCharacter ℂ q) ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ZMod q) /
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℂ) ^ Thm4.half t) := by
      rw [← Finset.sum_sdiff hsub_in, add_comm]
    rw [hsplit]
    congr 1
    · -- Inner tuples sum equals sum over j ∈ J of L_j * M_j * N_j
      have hdisj : Set.PairwiseDisjoint (innerBoxes : Set (ℕ × ℕ × ℕ))
          (fun r => primeBox_t303 δ r.1 ×ˢ primeBox_t303 δ r.2.1 ×ˢ primeBox_t303 δ r.2.2 ×ˢ
            n4Box_t303 Y δ r.1 r.2.1 r.2.2) := by
        intro r₁ _ r₂ _ hne
        rw [Finset.disjoint_left]
        intro u hu1 hu2
        have h11 := (Finset.mem_filter.mp (Finset.mem_product.mp hu1).1).2.2
        have h21 := (Finset.mem_filter.mp (Finset.mem_product.mp hu2).1).2.2
        have e1 := box_idx_unique_t303 hδ0 h11.1 h11.2 h21.1 h21.2
        have h12 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hu1).2).1).2.2
        have h22 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp hu2).2).1).2.2
        have e2 := box_idx_unique_t303 hδ0 h12.1 h12.2 h22.1 h22.2
        have h13 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu1).2).2).1).2.2
        have h23 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu2).2).2).1).2.2
        have e3 := box_idx_unique_t303 hδ0 h13.1 h13.2 h23.1 h23.2
        exact hne (Prod.ext e1 (Prod.ext e2 e3))
      rw [Finset.sum_biUnion hdisj]
      have hinj : Set.InjOn enc (innerBoxes : Set (ℕ × ℕ × ℕ)) := by
        intro r₁ hr₁ r₂ hr₂ heq
        have h1 := hdec_enc r₁ (Finset.mem_filter.mp hr₁).1
        have h2 := hdec_enc r₂ (Finset.mem_filter.mp hr₂).1
        rw [← h1, ← h2, heq]
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hdec := hdec_enc r (Finset.mem_filter.mp hr).1
      dsimp only [eL, eM, eN, β₁, β₂]
      rw [hdec]
      exact (box_product_eq_t303 hY2 hδ0 hδ120 r.1 r.2.1 r.2.2
        (boxArr_t303 ε Y δ r.1 r.2.1 r.2.2) t).symm
    · -- Edge tuples sum equals E t
      dsimp only [E, Thm4.dirPoly]
      set W := (Finset.range (⌊4 * Y⌋₊ + 1)).filter
          (fun n : ℕ => (1 / 4 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 4 * Y)
      have hmaps : ∀ u ∈ edgeTuples, u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∈ W := by
        intro u hu
        have hval := (Finset.mem_sdiff.mp hu).1
        have hprod_mem := (Finset.mem_filter.mp hval).2.2.2.2.2.2.2.2.1
        have h1 := (Finset.mem_Ioc.mp hprod_mem).1
        have h2 := (Finset.mem_Ioc.mp hprod_mem).2
        have hgt : Y < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) :=
          (Nat.lt_floor_add_one Y).trans_le (by
            have h1' : ⌊Y⌋₊ + 1 ≤ u.1 * u.2.1 * u.2.2.1 * u.2.2.2 := h1
            exact_mod_cast h1')
        have hle : ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) ≤ 2 * Y :=
          (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by linarith, by linarith⟩
        exact Nat.lt_succ_of_le (Nat.le_floor (by linarith))
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hcongr : ∑ u ∈ edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = m),
          (1 : DirichletCharacter ℂ q) ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ZMod q) /
            ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℂ) ^ Thm4.half t =
          ∑ _u ∈ edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = m),
            (1 : DirichletCharacter ℂ q) (m : ZMod q) / (m : ℂ) ^ Thm4.half t := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [(Finset.mem_filter.mp hu).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  · -- Mean square bound for E via H1
    set S' := S.image (fun t => t - a)
    set T := max 2 (b - a)
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hQ_ge1 : (1 : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast (hq.trans hqQ)
    have hQ_le : (sieveQ ε x : ℝ) ≤ Y / 2 := by
      unfold sieveQ
      refine (Nat.floor_le (by positivity)).trans ?_
      have hpow : (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) ≤ Y := by
        rw [← Real.rpow_mul hYpos.le]
        calc Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5) * (1 / 2 : ℝ))
            ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = Y := Real.rpow_one Y
      linarith
    have hqx : (q : ℝ) ≤ x := by
      have : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
      linarith
    have hba_le : b - a ≤ Y := by
      have h1 : (1 : ℝ) ≤ (q : ℝ) * (sieveQ ε x : ℝ) := by nlinarith
      calc b - a ≤ Y / ((q : ℝ) * (sieveQ ε x : ℝ)) := hlen
        _ ≤ Y / 1 := div_le_div_of_nonneg_left hYpos.le zero_lt_one h1
        _ = Y := div_one Y
    have hT2 : 2 ≤ T := le_max_left _ _
    have hTx : T ≤ x := max_le hx2 (hba_le.trans hYle_x)
    have hS'bd : ∀ u ∈ S', |u| ≤ T := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      have htr := hS t ht
      rw [abs_of_nonneg (by linarith)]
      exact (by linarith : t - a ≤ b - a).trans (le_max_right _ _)
    have hS'sp : ∀ u ∈ S', ∀ u' ∈ S', u ≠ u' → 1 ≤ |u - u'| := by
      intro u hu u' hu' hne
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hu'
      have htne : t ≠ t' := fun h => hne (by rw [h])
      have heq : (t - a) - (t' - a) = t - t' := by ring
      rw [heq]
      exact hsp t ht t' ht' htne
    let e_shift : ℕ → ℂ := fun n => e_edge n * (n : ℂ) ^ (-((a : ℂ) * I))
    have hsum_eq : ∑ t ∈ S, ‖E t‖ ^ 2 =
        ∑ u ∈ S', ‖Thm4.dirPoly e_shift (1 / 4) 4 Y (1 : DirichletCharacter ℂ q) (Thm4.half u)‖ ^ 2 := by
      rw [Finset.sum_image (fun x _ y _ h => by linarith)]
      refine Finset.sum_congr rfl fun t _ => ?_
      dsimp only [E, e_shift]
      have hta : t = (t - a) + a := by ring
      conv_lhs => rw [hta]
      rw [dirPoly_shift_t303]
    rw [hsum_eq]
    have h1 := hH1 x T Y q hx2 hq hqx hT2 hTx (by linarith) hYle_x S' hS'bd hS'sp e_shift
    -- Bound (q : ℝ) * T + Y ≤ 2 * Y
    have hqT : (q : ℝ) * T ≤ Y := by
      dsimp only [T]
      rcases le_total 2 (b - a) with hle | hle
      · rw [max_eq_right hle]
        calc (q : ℝ) * (b - a) ≤ (q : ℝ) * (Y / ((q : ℝ) * (sieveQ ε x : ℝ))) :=
              mul_le_mul_of_nonneg_left hlen (by positivity)
          _ = Y / (sieveQ ε x : ℝ) := by field_simp
          _ ≤ Y / 1 := div_le_div_of_nonneg_left hYpos.le zero_lt_one hQ_ge1
          _ = Y := div_one Y
      · rw [max_eq_left hle]
        have : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
        linarith
    -- Bound ∑ n in window, ‖e_shift n‖^2 / n ≤ 5832 * ∑ u ∈ edgeTuples, 1 / (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)
    set M := ⌊2 * Y⌋₊
    have hH_le : ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.log x := by
      have hM1 : 1 ≤ M := by
        have : 4 ≤ ⌊2 * Y⌋₊ := Nat.le_floor (by linarith)
        omega
      have h1' := harmonic_sum_le_t303 M hM1
      have hlogM : Real.log (M : ℝ) ≤ Real.log (2 * Y) :=
        Real.log_le_log (by exact_mod_cast hM1) (Nat.floor_le (by positivity))
      have hlog2Y : Real.log (2 * Y) ≤ Real.log x := by
        rw [Real.log_mul (by norm_num) hYpos.ne', Real.log_rpow hxpos]
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      linarith
    have henergy_le : ∑ n ∈ (Finset.range (⌊4 * Y⌋₊ + 1)).filter
          (fun n : ℕ => (1 / 4 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 4 * Y),
          ‖e_shift n‖ ^ 2 / (n : ℝ) ≤
        5832 * (224000 * δ * Real.log x ^ 4) := by
      have hterm_le : ∀ n ∈ (Finset.range (⌊4 * Y⌋₊ + 1)).filter
            (fun n : ℕ => (1 / 4 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 4 * Y),
            ‖e_shift n‖ ^ 2 / (n : ℝ) ≤
              5832 * ((edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = n)).card : ℝ) / (n : ℝ) := by
        intro n hn
        have hn_pos : 0 < n := by
          have : (0 : ℝ) < (n : ℝ) := lt_trans (by positivity) (Finset.mem_filter.mp hn).2.1
          exact_mod_cast this
        have hnorm : ‖e_shift n‖ =
            ((edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = n)).card : ℝ) := by
          dsimp only [e_shift, e_edge]
          rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos hn_pos]
          simp
        rw [hnorm]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
        set c := (edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = n)).card
        by_cases hc0 : c = 0
        · simp [hc0]
        · have hne : (edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = n)).Nonempty :=
            Finset.card_pos.mp (Nat.pos_of_ne_zero hc0)
          obtain ⟨u₀, hu₀⟩ := hne
          have hm_mem : n ∈ rightInterval ε x := by
            have h1' := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu₀).1).1
            have h2' := (Finset.mem_filter.mp h1').2.2.2.2.2.2.2.2.1
            rwa [(Finset.mem_filter.mp hu₀).2] at h2'
          have hcle : (c : ℝ) ≤ 5832 := by
            have hsub : edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = n) ⊆
                (validTuples_t303 ε x).filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = n) :=
              Finset.filter_subset_filter _ Finset.sdiff_subset
            have hc1 : (c : ℝ) ≤ upperKept ε Y n := by
              rw [upperKept_eq_card_validTuples_t303 hY2 hm_mem]
              exact_mod_cast Finset.card_le_card hsub
            have hn2Y : (n : ℝ) ≤ 2 * Y :=
              (Nat.cast_le.mpr (Finset.mem_Ioc.mp hm_mem).2).trans (Nat.floor_le (by positivity))
            have hcard18 : ∀ k : ℕ, k ∣ n → ∀ P : ℕ → Prop,
                (k.primeFactors.filter fun p : ℕ => Y ^ upperC1 ε ≤ (p : ℝ) ∧ P p).card ≤ 18 := by
              intro k hk P
              exact upper_large_prime_card_le hε8 hY2 hn_pos.ne' hn2Y _
                (fun p hp => Nat.primeFactors_mono hk hn_pos.ne' (Finset.mem_filter.mp hp).1)
                (fun p hp => (Finset.mem_filter.mp hp).2.1)
            have hdivp : ∀ {k p : ℕ}, p ∈ k.primeFactors → k / p ∣ k := fun hp =>
              Nat.div_dvd_of_dvd (Nat.mem_primeFactors.mp hp).2.1
            have hK5832 : upperKept ε Y n ≤ 5832 := by
              have h := (upper_sum_bound (by positivity) (hcard18 n dvd_rfl _) fun p1 hp1 => by
                have h1' := hdivp (Finset.mem_filter.mp hp1).1
                exact upper_sum_bound (by positivity) (hcard18 (n / p1) h1' _) fun p2 hp2 =>
                  upper_sum_bound (by positivity)
                    (hcard18 (n / p1 / p2) ((hdivp (Finset.mem_filter.mp hp2).1).trans h1') _)
                    fun p3 _ => by
                      split_ifs
                      · exact ⟨upperRough_nonneg _ _, upperRough_le_one _ _⟩
                      · exact ⟨le_rfl, zero_le_one⟩).2
              unfold upperKept
              have : ((18 : ℕ) : ℝ) * (((18 : ℕ) : ℝ) * (((18 : ℕ) : ℝ) * 1)) = 5832 := by norm_num
              linarith
            exact hc1.trans hK5832
          nlinarith [Nat.cast_nonneg (α := ℝ) c]
      have hmaps : ∀ u ∈ edgeTuples, u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∈
          (Finset.range (⌊4 * Y⌋₊ + 1)).filter
            (fun n : ℕ => (1 / 4 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 4 * Y) := by
        intro u hu
        have hval := (Finset.mem_sdiff.mp hu).1
        have hprod_mem := (Finset.mem_filter.mp hval).2.2.2.2.2.2.2.2.1
        have hgt : Y < ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) :=
          (Nat.lt_floor_add_one Y).trans_le (by
            have h1' : ⌊Y⌋₊ + 1 ≤ u.1 * u.2.1 * u.2.2.1 * u.2.2.2 := (Finset.mem_Ioc.mp hprod_mem).1
            exact_mod_cast h1')
        have hle : ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) ≤ 2 * Y :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hprod_mem).2).trans (Nat.floor_le (by positivity))
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by linarith, by linarith⟩
        exact Nat.lt_succ_of_le (Nat.le_floor (by linarith))
      have hfib : ∑ n ∈ (Finset.range (⌊4 * Y⌋₊ + 1)).filter
            (fun n : ℕ => (1 / 4 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 4 * Y),
            ((edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = n)).card : ℝ) / (n : ℝ) =
          ∑ u ∈ edgeTuples, (1 : ℝ) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) := by
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hcongr : ∑ u ∈ edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = n),
            (1 : ℝ) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) =
            ∑ _u ∈ edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = n), (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have heq : ((u.1 * u.2.1 * u.2.2.1 * u.2.2.2 : ℕ) : ℝ) = (n : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hu).2
          push_cast at heq
          rw [heq]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have hedge := edge_harmonic_bound_t303 hε hε8 hY2 hδ0 hδ120 hWmin hWδ
      have hH4 : (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 4 ≤ 16 * Real.log x ^ 4 := by
        calc (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 4 ≤ (2 * Real.log x) ^ 4 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hH_le 4
          _ = 16 * Real.log x ^ 4 := by ring
      calc ∑ n ∈ (Finset.range (⌊4 * Y⌋₊ + 1)).filter
            (fun n : ℕ => (1 / 4 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 4 * Y),
            ‖e_shift n‖ ^ 2 / (n : ℝ)
          ≤ ∑ n ∈ (Finset.range (⌊4 * Y⌋₊ + 1)).filter
              (fun n : ℕ => (1 / 4 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 4 * Y),
              5832 * (((edgeTuples.filter (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = n)).card : ℝ) / (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            rw [← mul_div_assoc]; exact hterm_le n hn
        _ = 5832 * ∑ u ∈ edgeTuples, (1 : ℝ) / ((u.1 : ℝ) * (u.2.1 : ℝ) * (u.2.2.1 : ℝ) * (u.2.2.2 : ℝ)) := by
            rw [← Finset.mul_sum, hfib]
        _ ≤ 5832 * (14000 * δ * (∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_left hedge (by norm_num)
        _ ≤ 5832 * (14000 * δ * (16 * Real.log x ^ 4)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH4 (by positivity)) (by norm_num)
        _ = 5832 * (224000 * δ * Real.log x ^ 4) := by ring
    have hδL5 : δ * Real.log x ^ 5 ≤ Real.log x ^ (-A) := by
      have heq : δ * Real.log x ^ 5 = Real.log x ^ (-A - 1) := by
        dsimp only [δ, A'']
        rw [← Real.rpow_natCast (Real.log x) 5, ← Real.rpow_add hLpos]
        congr 1; push_cast; ring
      rw [heq]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc ∑ u ∈ S', ‖Thm4.dirPoly e_shift (1 / 4) 4 Y (1 : DirichletCharacter ℂ q) (Thm4.half u)‖ ^ 2
        ≤ C₁ * Real.log x * ((q : ℝ) * T + Y) *
            ∑ n ∈ (Finset.range (⌊4 * Y⌋₊ + 1)).filter
              (fun n : ℕ => (1 / 4 : ℝ) * Y < (n : ℝ) ∧ (n : ℝ) < 4 * Y),
              ‖e_shift n‖ ^ 2 / (n : ℝ) := h1
      _ ≤ |C₁| * Real.log x * (2 * Y) * (5832 * (224000 * δ * Real.log x ^ 4)) := by
          have hC1le : C₁ * Real.log x * ((q : ℝ) * T + Y) ≤ |C₁| * Real.log x * (2 * Y) := by
            calc C₁ * Real.log x * ((q : ℝ) * T + Y)
                ≤ |C₁| * Real.log x * ((q : ℝ) * T + Y) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (le_abs_self C₁) hLpos.le) (by positivity)
              _ ≤ |C₁| * Real.log x * (2 * Y) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          exact mul_le_mul hC1le henergy_le
            (Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
            (by positivity)
      _ = (2 * |C₁| * 5832 * 224000) * Y * (δ * Real.log x ^ 5) := by ring
      _ ≤ C₀ * Y * Real.log x ^ (-A) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_right hC₀_bd hYpos.le) hδL5
            (by positivity) (by positivity)

/-- P0069 page 53: the exact statement of the LEAF kept52_box_decomp of Burst1129BoxReduceSplit,
from its form for blocks of positive height, kept52_box_decomp_pos. A block of negative height is
reflected to -S; the decomposition there is carried back by complex conjugation, with conjugated
coefficients and the remainder conj (E (-t)). PROVED from that LEAF, so CONDITIONAL on it. -/
theorem kept52_box_decomp_of_pos {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (H5 : ∀ A' : ℝ, 0 < A' → ∃ K C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ P u v : ℝ, (x ^ (11 / 20 + ε)) ^ upperC1 ε ≤ P → P ≤ x ^ (11 / 20 + ε) →
        P ≤ u → u ≤ v → v ≤ 2 * P →
      ∀ t : ℝ, Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ |t| → |t| ≤ x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.range (⌊v⌋₊ + 1)).filter
              (fun n : ℕ => n.Prime ∧ u < (n : ℝ) ∧ (n : ℝ) ≤ v),
            (1 : DirichletCharacter ℂ q) (p : ZMod q) / (p : ℂ) ^ Thm4.half t‖ ≤
          K * P ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))
    (H1 : ∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∃ C : ℝ, ∀ x T F : ℝ, ∀ q : ℕ,
      2 ≤ x → 1 ≤ q → (q : ℝ) ≤ x → 2 ≤ T → T ≤ x → 1 ≤ F → F ≤ x →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ T) → (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ a : ℕ → ℂ,
        ∑ t ∈ S, ‖Thm4.dirPoly a c₁ c₂ F (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ^ 2 ≤
          C * Real.log x * ((q : ℝ) * T + F) *
            ∑ n ∈ (Finset.range (⌊c₂ * F⌋₊ + 1)).filter
                (fun n : ℕ => c₁ * F < n ∧ (n : ℝ) < c₂ * F), ‖a n‖ ^ 2 / n) :
    ∀ A : ℝ, 0 < A → ∃ D B c₁ c₂ : ℝ, ∃ K : ℝ → ℝ, ∃ C₀ : ℝ, 0 ≤ D ∧ 0 < c₁ ∧ c₁ < c₂ ∧
      ∀ x : ℝ, C₀ ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ((Real.exp (Real.log x ^ (1 / 3 : ℝ)) ≤ a ∧ b ≤ x ^ (11 / 20 + ε)) ∨
        (-x ^ (11 / 20 + ε) ≤ a ∧ b ≤ -Real.exp (Real.log x ^ (1 / 3 : ℝ)))) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∃ (J : Finset ℕ) (β₁ β₂ : ℕ → ℝ) (eL eM eN : ℕ → ℕ → ℂ) (E : ℝ → ℂ),
        (J.card : ℝ) ≤ Real.log x ^ D ∧
        (∀ j ∈ J, upperPairRegion ε (β₁ j) (β₂ j) ∧
          Thm4.CoeffBound (eL j) B ∧ Thm4.CoeffBound (eM j) B ∧ Thm4.CoeffBound (eN j) B ∧
          (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
            ‖Thm4.dirPoly (eM j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
              K A' * ((x ^ (11 / 20 + ε)) ^ β₁ j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) ∧
          (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
            ‖Thm4.dirPoly (eN j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
              K A' * ((x ^ (11 / 20 + ε)) ^ β₂ j) ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))) ∧
        (∀ t ∈ S,
          (∑ m ∈ rightInterval ε x, (upperKept ε (x ^ (11 / 20 + ε)) m : ℂ) *
            (1 : DirichletCharacter ℂ q) (m : ZMod q) /
              (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)) =
          ∑ j ∈ J, Thm4.dirPoly (eL j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ j - β₂ j))
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eM j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) *
              Thm4.dirPoly (eN j) c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂ j)
                (1 : DirichletCharacter ℂ q) (Thm4.half t) + E t) ∧
        ∑ t ∈ S, ‖E t‖ ^ 2 ≤ C₀ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨D, B, c₁, c₂, K, C₀, hD, hc₁, hc₂, hpos⟩ := kept52_box_decomp_pos hε hε8 H5 H1 A hA
  refine ⟨D, B, c₁, c₂, K, C₀, hD, hc₁, hc₂, ?_⟩
  intro x hx q hq hqQ a b hab hlen hrange S hS hsp
  rcases hrange with hr | hr
  · exact hpos x hx q hq hqQ a b hab hlen hr.1 hr.2 S hS hsp
  · have himg : ∀ s ∈ S.image (fun t => -t), -b ≤ s ∧ s ≤ -a := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      exact ⟨by linarith [(hS t ht).2], by linarith [(hS t ht).1]⟩
    have hsp' : ∀ s ∈ S.image (fun t => -t), ∀ s' ∈ S.image (fun t => -t), s ≠ s' →
        1 ≤ |s - s'| := by
      intro s hs s' hs' hne
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hs'
      have h := hsp t ht t' ht' (fun h => hne (by rw [h]))
      have e : -t - -t' = -(t - t') := by ring
      rw [e, abs_neg]
      exact h
    obtain ⟨J, β₁, β₂, eL, eM, eN, E, hcard, hbox, hid, hE⟩ :=
      hpos x hx q hq hqQ (-b) (-a) (by linarith) (by linarith) (by linarith [hr.2])
        (by linarith [hr.1]) (S.image (fun t => -t)) himg hsp'
    refine ⟨J, β₁, β₂, fun j n => (starRingEnd ℂ) (eL j n), fun j n => (starRingEnd ℂ) (eM j n),
      fun j n => (starRingEnd ℂ) (eN j n), fun t => (starRingEnd ℂ) (E (-t)), hcard, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨hreg, hL, hM, hN, h32M, h32N⟩ := hbox j hj
      refine ⟨hreg, coeffBound_conj hL, coeffBound_conj hM, coeffBound_conj hN, ?_, ?_⟩
      · intro A' hA' t ht
        rw [dirPoly_conj_one, Complex.norm_conj]
        exact h32M A' hA' (-t) (Finset.mem_image_of_mem _ ht)
      · intro A' hA' t ht
        rw [dirPoly_conj_one, Complex.norm_conj]
        exact h32N A' hA' (-t) (Finset.mem_image_of_mem _ ht)
    · intro t ht
      have h := hid (-t) (Finset.mem_image_of_mem _ ht)
      rw [kept_conj, h, map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_mul, map_mul, dirPoly_conj_one, dirPoly_conj_one, dirPoly_conj_one]
    · have e : ∑ t ∈ S, ‖(starRingEnd ℂ) (E (-t))‖ ^ 2 =
          ∑ s ∈ S.image (fun t => -t), ‖E s‖ ^ 2 := by
        rw [Finset.sum_image (fun x _ y _ h => neg_injective h)]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Complex.norm_conj]
      rw [e]
      exact hE

end LeanLab.BHP1997.DecompC165d
