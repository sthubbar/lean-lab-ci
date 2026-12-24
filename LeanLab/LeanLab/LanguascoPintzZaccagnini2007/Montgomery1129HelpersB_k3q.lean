import LeanLab.LanguascoPintzZaccagnini2007.Montgomery1129HelpersA_k3q

namespace LeanLab.LPZ2007

open Finset Real
open Complex MeasureTheory Topology Filter Set
open scoped Interval

noncomputable section

theorem clog_add_one_le_k3q (X : ℕ) (hX : 1 ≤ X) (B L : ℝ) (hB : 1 ≤ B)
    (hL : 1 ≤ L) (hXexp : (X : ℝ) ≤ Real.exp (B * L)) :
    ((Nat.clog 2 X + 1 : ℕ) : ℝ) ≤ (1 / Real.log 2 + 2) * B * L := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBL : (1 : ℝ) ≤ B * L := by nlinarith
  have hcoef : (1 : ℝ) ≤ 1 / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    have := Real.log_two_lt_d9
    nlinarith
  have hR : (1 : ℝ) ≤ (1 / Real.log 2 + 2) * B * L := by nlinarith
  by_cases hX1 : X = 1
  · subst X
    rw [Nat.clog_one_right]
    norm_num
    simpa [one_div] using hR
  · have hXgt : 1 < X := by omega
    have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) hXgt
    have hpred : (Nat.clog 2 X).pred + 1 = Nat.clog 2 X :=
      Nat.succ_pred_eq_of_pos (Nat.clog_pos (by norm_num) hXgt)
    have hcast : ((2 : ℕ) ^ (Nat.clog 2 X).pred : ℝ) < (X : ℝ) := by
      exact_mod_cast hlt
    push_cast at hcast
    have hpos2 : (0 : ℝ) < 2 ^ (Nat.clog 2 X).pred := by positivity
    have hloglt := Real.log_lt_log hpos2 hcast
    rw [Real.log_pow] at hloglt
    have hXpos : (0 : ℝ) < X := by exact_mod_cast (Nat.pos_of_ne_zero (by omega : X ≠ 0))
    have hlogX : Real.log X ≤ B * L := by
      have := Real.log_le_log hXpos hXexp
      rwa [Real.log_exp] at this
    have hpredle : ((Nat.clog 2 X).pred : ℝ) = (Nat.clog 2 X : ℝ) - 1 := by
      have hpos : 0 < Nat.clog 2 X := Nat.clog_pos (by norm_num) hXgt
      have := hpred
      have hcast2 : (((Nat.clog 2 X).pred + 1 : ℕ) : ℝ) = ((Nat.clog 2 X : ℕ) : ℝ) := by
        norm_cast
      push_cast at hcast2
      linarith
    rw [hpredle] at hloglt
    have hdiv : ((Nat.clog 2 X : ℕ) : ℝ) - 1 < Real.log X / Real.log 2 := by
      rw [lt_div_iff₀ hl2]
      nlinarith
    have hlogdiv : Real.log X / Real.log 2 ≤ (B * L) / Real.log 2 :=
      div_le_div_of_nonneg_right hlogX hl2.le
    have hbound : ((Nat.clog 2 X : ℕ) : ℝ) + 1 ≤ (B * L) / Real.log 2 + 2 := by linarith
    have hfac : (B * L) / Real.log 2 + 2 ≤ (1 / Real.log 2 + 2) * B * L := by
      have heq : (1 / Real.log 2 + 2) * B * L = (B * L) / Real.log 2 + 2 * (B * L) := by
        field_simp [hl2.ne']
      rw [heq]
      have : 2 * (B * L) ≥ 2 := by nlinarith
      linarith
    calc ((Nat.clog 2 X + 1 : ℕ) : ℝ)
        = ((Nat.clog 2 X : ℕ) : ℝ) + 1 := by push_cast; ring
      _ ≤ (B * L) / Real.log 2 + 2 := hbound
      _ ≤ _ := hfac

theorem classI_block_exists_k3q (X0 Y2 : ℕ) (hX0 : 1 ≤ X0) (hY2 : X0 < Y2)
    (f : ℕ → ℂ) (hf0 : ∀ n, (n ≤ X0 ∨ Y2 < n) → f n = 0)
    (z : ℂ) (η : ℝ) (hη : 0 < η)
    (h : η ≤ ‖∑ n ∈ Finset.Ioc X0 Y2, f n * (n : ℂ) ^ (-z)‖) :
    let J := Nat.clog 2 (Y2 + 1) + 1
    0 < J ∧ ∃ V : ℕ, X0 ≤ V ∧ V < Y2 ∧ (∃ j < J, V = X0 * 2 ^ j) ∧
      ∃ a : ℕ → ℂ, (∀ n, a n = if V < n ∧ n ≤ Y2 ∧ n ≤ 2 * V then f n else 0) ∧
        (∀ n, ‖a n‖ ≤ ‖f n‖) ∧
        (∀ n, a n ≠ 0 → n ∈ Finset.Icc V (2 * V)) ∧
        η / (J : ℝ) ≤ ‖∑ n ∈ Finset.Icc V (2 * V), a n * (n : ℂ) ^ (-z)‖ := by
  classical
  intro J
  have hJpos : 0 < J := by dsimp [J]; omega
  have hYle : Y2 + 1 ≤ 2 ^ Nat.clog 2 (Y2 + 1) := Nat.le_pow_clog (by norm_num) (Y2 + 1)
  have hJpow : 2 ^ J = 2 * 2 ^ Nat.clog 2 (Y2 + 1) := by
    dsimp [J]
    rw [pow_succ]
    ring
  have hY2pow : Y2 ≤ X0 * 2 ^ J := by
    have h1 : Y2 + 1 ≤ 2 ^ J := by rw [hJpow]; nlinarith
    have h2 : 2 ^ J ≤ X0 * 2 ^ J := by
      have := Nat.mul_le_mul_right (2 ^ J) hX0
      simpa using this
    omega
  let g (n : ℕ) : ℂ := if n ≤ Y2 then f n else 0
  have hsum_big : ∑ n ∈ Finset.Ioc X0 Y2, f n * (n : ℂ) ^ (-z) =
      ∑ n ∈ Finset.Ioc X0 (X0 * 2 ^ J), g n * (n : ℂ) ^ (-z) := by
    have hsub : Finset.Ioc X0 Y2 ⊆ Finset.Ioc X0 (X0 * 2 ^ J) :=
      Finset.Ioc_subset_Ioc_right hY2pow
    have hzero : ∀ n ∈ Finset.Ioc X0 (X0 * 2 ^ J), n ∉ Finset.Ioc X0 Y2 →
        g n * (n : ℂ) ^ (-z) = 0 := by
      intro n hn hnn
      simp only [Finset.mem_Ioc] at hn hnn
      have hgt : Y2 < n := by
        by_contra hle2
        push Not at hle2
        exact hnn ⟨hn.1, hle2⟩
      simp [g, not_le.mpr hgt]
    rw [← Finset.sum_subset hsub hzero]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    simp [g, hn.2]
  have hdyad := LeanLab.PNTPort.BV.sum_Ioc_dyadic (fun n => g n * (n : ℂ) ^ (-z)) X0 J
  have hdecomp : ∑ n ∈ Finset.Ioc X0 (X0 * 2 ^ J), g n * (n : ℂ) ^ (-z) =
      ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc (X0 * 2 ^ j) (X0 * 2 ^ j + X0 * 2 ^ j),
        g n * (n : ℂ) ^ (-z) := by
    simpa using hdyad
  have hnorm : η ≤ ∑ j ∈ Finset.range J,
      ‖∑ n ∈ Finset.Ioc (X0 * 2 ^ j) (X0 * 2 ^ j + X0 * 2 ^ j),
        g n * (n : ℂ) ^ (-z)‖ := by
    have h1 := h
    rw [hsum_big, hdecomp] at h1
    exact h1.trans (norm_sum_le _ _)
  have hexists : ∃ j ∈ Finset.range J,
      η / (J : ℝ) ≤ ‖∑ n ∈ Finset.Ioc (X0 * 2 ^ j) (X0 * 2 ^ j + X0 * 2 ^ j),
        g n * (n : ℂ) ^ (-z)‖ := by
    by_contra hcon
    push Not at hcon
    have hlt : ∑ j ∈ Finset.range J,
        ‖∑ n ∈ Finset.Ioc (X0 * 2 ^ j) (X0 * 2 ^ j + X0 * 2 ^ j),
          g n * (n : ℂ) ^ (-z)‖ <
        ∑ j ∈ Finset.range J, η / (J : ℝ) := by
      apply Finset.sum_lt_sum
      · intro j hj; exact (hcon j hj).le
      · exact ⟨0, Finset.mem_range.mpr hJpos, hcon 0 (Finset.mem_range.mpr hJpos)⟩
    have heval : ∑ j ∈ Finset.range J, η / (J : ℝ) = η := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [Nat.cast_ne_zero.mpr hJpos.ne']
    rw [heval] at hlt
    linarith
  obtain ⟨j0, hj0range, hj0⟩ := hexists
  let V : ℕ := X0 * 2 ^ j0
  have hj0lt : j0 < J := Finset.mem_range.mp hj0range
  have hVge : X0 ≤ V := by
    dsimp [V]
    exact Nat.le_mul_of_pos_right X0 (by positivity)
  refine ⟨hJpos, V, hVge, ?_, ⟨j0, hj0lt, rfl⟩, ?_⟩
  · by_contra hle
    push Not at hle
    have hblk0 : ∑ n ∈ Finset.Ioc V (V + V), g n * (n : ℂ) ^ (-z) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      simp only [Finset.mem_Ioc] at hn
      have hgt : Y2 < n := by omega
      simp [g, not_le.mpr hgt]
    have hvV : Finset.Ioc (X0 * 2 ^ j0) (X0 * 2 ^ j0 + X0 * 2 ^ j0) = Finset.Ioc V (V + V) := by
      dsimp [V]
    rw [hvV, hblk0, norm_zero] at hj0
    have hposη : 0 < η / (J : ℝ) := div_pos hη (Nat.cast_pos.mpr hJpos)
    linarith
  · let a (n : ℕ) : ℂ := if V < n ∧ n ≤ Y2 ∧ n ≤ 2 * V then f n else 0
    refine ⟨a, ?_, ?_, ?_, ?_⟩
    · intro n; rfl
    · intro n
      dsimp [a]
      split_ifs
      · exact le_rfl
      · simp [norm_nonneg]
    · intro n hn
      dsimp [a] at hn
      split_ifs at hn with h
      · obtain ⟨h1, h2, h3⟩ := h
        exact Finset.mem_Icc.mpr ⟨le_of_lt h1, h3⟩
      · simp at hn
    · have hcongr : ∑ n ∈ Finset.Icc V (2 * V), a n * (n : ℂ) ^ (-z) =
          ∑ n ∈ Finset.Ioc V (V + V), g n * (n : ℂ) ^ (-z) := by
        have hset : Finset.Icc V (2 * V) = insert V (Finset.Ioc V (2 * V)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hset, Finset.sum_insert (by simp)]
        have haV : a V * (V : ℂ) ^ (-z) = 0 := by simp [a]
        rw [haV, zero_add, show V + V = 2 * V by ring]
        apply Finset.sum_congr rfl
        intro n hn
        simp only [Finset.mem_Ioc] at hn
        have h1 : V < n := hn.1
        have h2V : n ≤ 2 * V := by
          have := hn.2
          omega
        by_cases hny : n ≤ Y2
        · simp [a, g, h1, hny, h2V]
        · have hgt : Y2 < n := lt_of_not_ge hny
          simp [a, g, h1, hgt, hny]
      rw [hcongr]
      have hvV' : Finset.Ioc (X0 * 2 ^ j0) (X0 * 2 ^ j0 + X0 * 2 ^ j0) =
          Finset.Ioc V (V + V) := by dsimp [V]
      rw [← hvV']
      exact hj0

theorem mobius_poly_dyadic_block_k3q (X0 : ℕ) (hX0 : 1 ≤ X0) (z : ℂ) (η : ℝ)
    (hη : 0 < η)
    (h : η ≤ ‖∑ n ∈ Finset.Icc 1 X0,
      (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-z)‖) :
    let J := Nat.clog 2 X0 + 1
    ∃ j : ℕ, j < J + 1 ∧ ∃ V : ℕ, ∃ a : ℕ → ℂ,
      1 ≤ V ∧ V ≤ X0 ∧ V = 2 ^ (j - 1) ∧
      (∀ n, a n = if j = 0 then (if n = 1 then (1 : ℂ) else 0)
        else if V < n ∧ n ≤ X0 ∧ n ≤ 2 * V then
          (ArithmeticFunction.moebius n : ℂ) else 0) ∧
      (∀ n, ‖a n‖ ≤ 1) ∧
      (∀ n, a n ≠ 0 → n ∈ Finset.Icc V (2 * V)) ∧
      η / ((J + 1 : ℕ) : ℝ) ≤ ‖∑ n ∈ Finset.Icc V (2 * V), a n * (n : ℂ) ^ (-z)‖ := by
  classical
  intro J
  have hJpos : 0 < J := by dsimp [J]; omega
  let f (n : ℕ) : ℂ := if n ≤ X0 then (ArithmeticFunction.moebius n : ℂ) else 0
  have hJpow : 2 ^ (J - 1) = 2 ^ Nat.clog 2 X0 := by
    dsimp [J]
  have hXpow : X0 ≤ 2 ^ (J - 1) := by
    rw [hJpow]
    exact Nat.le_pow_clog (by norm_num : 1 < 2) X0
  have hsum1 : ∑ n ∈ Finset.Icc 1 X0,
      (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-z) =
      1 + ∑ n ∈ Finset.Ioc 1 X0, f n * (n : ℂ) ^ (-z) := by
    have hset : Finset.Icc 1 X0 = insert 1 (Finset.Ioc 1 X0) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hset, Finset.sum_insert (by simp)]
    have hterm1 : (ArithmeticFunction.moebius 1 : ℂ) * ((1 : ℕ) : ℂ) ^ (-z) = 1 := by
      rw [ArithmeticFunction.moebius_apply_one]
      simp
    have hsumIoc : ∑ n ∈ Finset.Ioc 1 X0,
        (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-z) =
        ∑ n ∈ Finset.Ioc 1 X0, f n * (n : ℂ) ^ (-z) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Finset.mem_Ioc] at hn
      simp [f, hn.2]
    rw [hterm1, hsumIoc]
  have hpowJ : 1 * 2 ^ J = 2 ^ J := by ring
  have hsum_extend : ∑ n ∈ Finset.Ioc 1 X0, f n * (n : ℂ) ^ (-z) =
      ∑ n ∈ Finset.Ioc 1 (1 * 2 ^ J), f n * (n : ℂ) ^ (-z) := by
    have hsub : Finset.Ioc 1 X0 ⊆ Finset.Ioc 1 (1 * 2 ^ J) := by
      apply Finset.Ioc_subset_Ioc_right
      rw [hpowJ]
      have : X0 ≤ 2 ^ (J - 1) := hXpow
      have hle : 2 ^ (J - 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hzero : ∀ n ∈ Finset.Ioc 1 (1 * 2 ^ J), n ∉ Finset.Ioc 1 X0 →
        f n * (n : ℂ) ^ (-z) = 0 := by
      intro n hn hnn
      simp only [Finset.mem_Ioc] at hn hnn
      have hgt : X0 < n := by omega
      simp [f, not_le.mpr hgt]
    exact Finset.sum_subset hsub hzero
  have hdyad := LeanLab.PNTPort.BV.sum_Ioc_dyadic (fun n => f n * (n : ℂ) ^ (-z)) 1 J
  have hdecomp : ∑ n ∈ Finset.Ioc 1 (1 * 2 ^ J), f n * (n : ℂ) ^ (-z) =
      ∑ j ∈ Finset.range J,
        ∑ n ∈ Finset.Ioc (1 * 2 ^ j) (1 * 2 ^ j + 1 * 2 ^ j),
          f n * (n : ℂ) ^ (-z) := by
    simpa using hdyad
  let block (j : ℕ) : ℂ := ∑ n ∈ Finset.Ioc (2 ^ j) (2 ^ j + 2 ^ j),
    f n * (n : ℂ) ^ (-z)
  have hdecomp' : ∑ n ∈ Finset.Ioc 1 X0, f n * (n : ℂ) ^ (-z) =
      ∑ j ∈ Finset.range J, block j := by
    simpa [block] using (hsum_extend.trans hdecomp)
  let c (j : ℕ) : ℂ := if j = 0 then 1 else block (j - 1)
  have hMdecomp : ∑ n ∈ Finset.Icc 1 X0,
      (ArithmeticFunction.moebius n : ℂ) * (n : ℂ) ^ (-z) =
      ∑ j ∈ Finset.range (J + 1), c j := by
    rw [hsum1, hdecomp']
    have hsplit : ∑ j ∈ Finset.range (J + 1), c j =
        c 0 + ∑ j ∈ Finset.range J, c (j + 1) := by
      rw [Finset.sum_range_succ', add_comm]
    rw [hsplit]
    simp [c, block]
  have hnorm : η ≤ ∑ j ∈ Finset.range (J + 1), ‖c j‖ := by
    have h1 := h
    rw [hMdecomp] at h1
    exact h1.trans (norm_sum_le _ _)
  have hexists : ∃ j ∈ Finset.range (J + 1),
      η / ((J + 1 : ℕ) : ℝ) ≤ ‖c j‖ := by
    by_contra hcon
    push Not at hcon
    have hposK : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := by positivity
    have hlt : ∑ j ∈ Finset.range (J + 1), ‖c j‖ <
        ∑ j ∈ Finset.range (J + 1), η / ((J + 1 : ℕ) : ℝ) := by
      apply Finset.sum_lt_sum
      · intro j hj; exact (hcon j hj).le
      · exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos J), hcon 0 (Finset.mem_range.mpr (Nat.succ_pos J))⟩
    have heval : ∑ j ∈ Finset.range (J + 1), η / ((J + 1 : ℕ) : ℝ) = η := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hposK.ne']
    rw [heval] at hlt
    linarith
  obtain ⟨j0, hj0range, hj0⟩ := hexists
  have hj0lt : j0 < J + 1 := Finset.mem_range.mp hj0range
  by_cases hj0zero : j0 = 0
  · subst j0
    let a : ℕ → ℂ := fun n => if n = 1 then 1 else 0
    refine ⟨0, Nat.succ_pos J, 1, a, le_rfl, hX0, by norm_num, ?_, ?_, ?_, ?_⟩
    · intro n; simp [a]
    · intro n
      dsimp [a]; split_ifs <;> norm_num
    · intro n hn
      dsimp [a] at hn
      split_ifs at hn with h1
      · subst n; norm_num
      · simp at hn
    · have hsum_a : ∑ n ∈ Finset.Icc 1 (2 * 1), a n * (n : ℂ) ^ (-z) = 1 := by
        have hset : Finset.Icc 1 (2 * 1) = insert 1 {2} := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
        rw [hset, Finset.sum_insert (by simp), Finset.sum_singleton]
        have h2 : a 2 * ((2 : ℕ) : ℂ) ^ (-z) = 0 := by simp [a]
        rw [h2, add_zero]
        simp [a]
      rw [hsum_a]
      simpa [c] using hj0
  · have hjpos : 0 < j0 := Nat.pos_of_ne_zero hj0zero
    let k : ℕ := j0 - 1
    have hklt : k < J := by omega
    have hj0eq : j0 = k + 1 := by dsimp [k]; omega
    let V : ℕ := 2 ^ k
    have hV1 : 1 ≤ V := by dsimp [V]; exact Nat.one_le_pow k 2 (by norm_num)
    have hVX : V ≤ X0 := by
      by_contra hle
      push Not at hle
      have hblock0 : block k = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        simp only [Finset.mem_Ioc] at hn
        have hgt : X0 < n := lt_trans hle hn.1
        simp [f, not_le.mpr hgt]
      have hc' : c j0 = block k := by
        rw [hj0eq]
        dsimp [c]
      rw [hc', hblock0, norm_zero] at hj0
      have hposη : 0 < η / ((J + 1 : ℕ) : ℝ) := div_pos hη (by positivity)
      linarith
    let a : ℕ → ℂ := fun n =>
      if V < n ∧ n ≤ X0 ∧ n ≤ 2 * V then (ArithmeticFunction.moebius n : ℂ) else 0
    refine ⟨j0, hj0lt, V, a, hV1, hVX, rfl, ?_, ?_, ?_, ?_⟩
    · intro n; dsimp [a]; simp [hj0zero]
    · intro n
      dsimp [a]
      split_ifs
      · rw [Complex.norm_intCast, ← Int.cast_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      · simp
    · intro n hn
      dsimp [a] at hn
      split_ifs at hn with h
      · obtain ⟨h1, h2, h3⟩ := h
        exact Finset.mem_Icc.mpr ⟨le_of_lt h1, h3⟩
      · simp at hn
    · have hcongr : ∑ n ∈ Finset.Icc V (2 * V), a n * (n : ℂ) ^ (-z) =
          ∑ n ∈ Finset.Ioc V (V + V), f n * (n : ℂ) ^ (-z) := by
        have hset : Finset.Icc V (2 * V) = insert V (Finset.Ioc V (2 * V)) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
        rw [hset, Finset.sum_insert (by simp)]
        have haV : a V * (V : ℂ) ^ (-z) = 0 := by simp [a]
        rw [haV, zero_add, show V + V = 2 * V by ring]
        apply Finset.sum_congr rfl
        intro n hn
        simp only [Finset.mem_Ioc] at hn
        have h1 : V < n := hn.1
        have h2V : n ≤ 2 * V := by omega
        by_cases hnx : n ≤ X0
        · simp [a, f, h1, hnx, h2V]
        · have hgt : X0 < n := lt_of_not_ge hnx
          simp [a, f, h1, hgt, hnx]
      rw [hcongr]
      have hc : c j0 = block k := by
        rw [hj0eq]
        dsimp [c]
      rw [hc] at hj0
      dsimp [block] at hj0
      have hblk : Finset.Ioc (2 ^ k) (2 ^ k + 2 ^ k) = Finset.Ioc V (V + V) := rfl
      rw [hblk] at hj0
      exact hj0

theorem detector_series_summable_k3q (X0 : ℕ) (Y : ℝ) (hY : 0 < Y) (ρ : ℂ)
    (hρ : 0 ≤ ρ.re) :
    Summable (fun n : ℕ => if X0 < n then
      (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
        (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
          (Real.exp (-(n : ℝ) / Y) : ℂ) else 0) := by
  classical
  let q : ℝ := Real.exp (-(3 / (4 * Y)))
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by
    have hpos : (0 : ℝ) < 3 / (4 * Y) := by positivity
    linarith)
  have hgeom : Summable (fun n : ℕ => (4 * Y) * q ^ n) :=
    (summable_geometric_of_lt_one hq0.le hq1).mul_left (4 * Y)
  let b (n : ℕ) : ℂ := ∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
    (ArithmeticFunction.moebius d : ℂ)
  let term (n : ℕ) : ℂ := if X0 < n then b n * (n : ℂ) ^ (-ρ) *
    (Real.exp (-(n : ℝ) / Y) : ℂ) else 0
  have hbound (n : ℕ) : ‖term n‖ ≤ (4 * Y) * q ^ n := by
    dsimp [term]
    split_ifs with hn
    · have hn1 : (1 : ℝ) ≤ n := by
        have : (1 : ℕ) ≤ n := by omega
        exact_mod_cast this
      have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
      have hb : ‖b n‖ ≤ n := mobius_coefficient_bound_real_k3q X0 n
      have hpow : ‖(n : ℂ) ^ (-ρ)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
      have hexp_le : ‖(Real.exp (-(n : ℝ) / Y) : ℂ)‖ = Real.exp (-(n : ℝ) / Y) := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hn_le : n ≤ 4 * Y * Real.exp ((n : ℝ) / (4 * Y)) := by
        have h := Real.add_one_le_exp ((n : ℝ) / (4 * Y))
        have hpos : (0 : ℝ) < 4 * Y := by positivity
        have h2 : (n : ℝ) / (4 * Y) ≤ Real.exp ((n : ℝ) / (4 * Y)) := by linarith
        have := mul_le_mul_of_nonneg_left h2 hpos.le
        have e : 4 * Y * ((n : ℝ) / (4 * Y)) = n := by field_simp
        linarith
      have hn_exp : (n : ℝ) * Real.exp (-(n : ℝ) / Y) ≤ 4 * Y * q ^ n := by
        have h1 := mul_le_mul_of_nonneg_right hn_le (Real.exp_pos (-(n : ℝ) / Y)).le
        have hcomb : Real.exp ((n : ℝ) / (4 * Y)) * Real.exp (-(n : ℝ) / Y) = q ^ n := by
          rw [← Real.exp_add]
          dsimp [q]
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
          ring
        calc (n : ℝ) * Real.exp (-(n : ℝ) / Y)
            ≤ (4 * Y * Real.exp ((n : ℝ) / (4 * Y))) * Real.exp (-(n : ℝ) / Y) := h1
          _ = 4 * Y * (Real.exp ((n : ℝ) / (4 * Y)) * Real.exp (-(n : ℝ) / Y)) := by ring
          _ = 4 * Y * q ^ n := by rw [hcomb]
      calc ‖b n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖
          = ‖b n‖ * ‖(n : ℂ) ^ (-ρ)‖ * ‖(Real.exp (-(n : ℝ) / Y) : ℂ)‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ (n : ℝ) * 1 * Real.exp (-(n : ℝ) / Y) := by
              rw [hexp_le]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hb hpow (norm_nonneg _) (by linarith [hn1]))
                (Real.exp_pos _).le
        _ = (n : ℝ) * Real.exp (-(n : ℝ) / Y) := by ring
        _ ≤ 4 * Y * q ^ n := hn_exp
    · simp [hq0.le]
      positivity
  exact Summable.of_norm_bounded hgeom hbound


set_option maxHeartbeats 16000000 in
theorem classI_sep_bound_k3q
    (B C_LV A₁ X Y M α σ T L : ℝ) (X0 Y2 : ℕ)
    (hB : 1 ≤ B) (hC_LV : 0 ≤ C_LV) (hA1pos : 0 < A₁)
    (hA1large : 256 * C_LV * (2 / Real.log 2 + 3) ^ 3 * (3 + Real.log 2) ^ 3 * B ^ 6 ≤ A₁)
    (hX1 : 1 ≤ X) (hXY : X ≤ Y) (hY1 : 1 ≤ Y)
    (hL1 : 1 ≤ L) (hlogY : Real.log Y ≤ B * L)
    (hT2 : 2 ≤ T) (hLdef : L = Real.log T)
    (hX0 : 1 ≤ X0) (hX0le : (X0 : ℝ) ≤ X) (hXle2 : X ≤ 2 * (X0 : ℝ))
    (hX0Y2 : X0 < Y2) (hY2le : (Y2 : ℝ) ≤ Y ^ 2)
    (hα0 : 1 / 2 ≤ α) (hαle : α ≤ 1) (hσlo : (1 + α) / 2 < σ)
    (hσ1 : σ < 1) (hσ0 : 0 < σ)
    (hM8 : ∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M)
    (hM1 : 1 ≤ M)
    (hcond1 : A₁ * M * L ^ 5 ≤ X ^ (2 * σ - 1 - α))
    (hLV : ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T θ M : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T → 1 / 2 ≤ θ → θ ≤ 1 →
      (∀ s : ℂ, θ ≤ s.re → |s.im| ≤ 4 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
      (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
        C_LV * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * M * (N : ℝ) ^ θ) *
          ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀))
    (δ : ℝ) (hδ1 : 1 ≤ δ)
    (P : Finset ℂ)
    (hPzeros : ∀ ρ ∈ P, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → δ ≤ |x.im - y.im|)
    (hPclass : ∀ ρ ∈ P, (1 / 4 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc X0 Y2,
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
          (Real.exp (-(n : ℝ) / Y) : ℂ)‖) :
    (P.card : ℝ) ≤
      (128 * C_LV * (2 / Real.log 2 + 3) ^ 3 * (3 + Real.log 2) ^ 3 * B ^ 6) *
        Y ^ (2 - 2 * σ) * L ^ 6 := by
  classical
  have hYpos : 0 < Y := by linarith only [hY1]
  let J : ℕ := Nat.clog 2 (Y2 + 1) + 1
  have hJpos : 0 < J := by dsimp [J]; omega
  let f (n : ℕ) : ℂ := if n ≤ X0 ∨ Y2 < n then 0 else
    (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
      (ArithmeticFunction.moebius d : ℂ)) * (Real.exp (-(n : ℝ) / Y) : ℂ)
  have hf0 : ∀ n, (n ≤ X0 ∨ Y2 < n) → f n = 0 := by
    intro n hn; dsimp [f]; rw [if_pos hn]
  have hPclass' : ∀ ρ ∈ P, (1 / 4 : ℝ) ≤ ‖∑ n ∈ Finset.Ioc X0 Y2, f n * (n : ℂ) ^ (-ρ)‖ := by
    intro ρ hρ
    have h1 := hPclass ρ hρ
    have hcongr : ∑ n ∈ Finset.Ioc X0 Y2, f n * (n : ℂ) ^ (-ρ) =
        ∑ n ∈ Finset.Ioc X0 Y2,
          (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
            (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ) := by
      apply Finset.sum_congr rfl
      intro n hn
      simp only [Finset.mem_Ioc] at hn
      dsimp [f]
      rw [if_neg (by omega)]
      ring
    rwa [hcongr]
  have hwit : ∀ ρ ∈ P, ∃ j : ℕ, j < J ∧
      (1 / 4 : ℝ) / (J : ℝ) ≤ ‖∑ n ∈ Finset.Icc (X0 * 2 ^ j) (2 * (X0 * 2 ^ j)),
        (if X0 * 2 ^ j < n ∧ n ≤ Y2 ∧ n ≤ 2 * (X0 * 2 ^ j) then f n else 0) *
          (n : ℂ) ^ (-ρ)‖ := by
    intro ρ hρ
    obtain ⟨-, V, hVge, hVlt, ⟨j, hjlt, hVeq⟩, a, haeq, -, -, halow⟩ :=
      classI_block_exists_k3q X0 Y2 hX0 hX0Y2 f hf0 ρ (1 / 4) (by norm_num) (hPclass' ρ hρ)
    refine ⟨j, hjlt, ?_⟩
    rw [hVeq] at haeq halow
    have hcongr : ∑ n ∈ Finset.Icc (X0 * 2 ^ j) (2 * (X0 * 2 ^ j)),
        (if X0 * 2 ^ j < n ∧ n ≤ Y2 ∧ n ≤ 2 * (X0 * 2 ^ j) then f n else 0) *
          (n : ℂ) ^ (-ρ) =
        ∑ n ∈ Finset.Icc (X0 * 2 ^ j) (2 * (X0 * 2 ^ j)), a n * (n : ℂ) ^ (-ρ) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [haeq n]
    rw [hcongr]
    exact halow
  let j1 : ℂ → ℕ := fun ρ => if hρ : ρ ∈ P then (hwit ρ hρ).choose else 0
  have hj1lt : ∀ (ρ : ℂ) (hρ : ρ ∈ P), j1 ρ < J := by
    intro ρ hρ
    simpa [j1, hρ] using (hwit ρ hρ).choose_spec.1
  have hj1prop : ∀ (ρ : ℂ) (hρ : ρ ∈ P), (1 / 4 : ℝ) / (J : ℝ) ≤
      ‖∑ n ∈ Finset.Icc (X0 * 2 ^ j1 ρ) (2 * (X0 * 2 ^ j1 ρ)),
        (if X0 * 2 ^ j1 ρ < n ∧ n ≤ Y2 ∧ n ≤ 2 * (X0 * 2 ^ j1 ρ) then f n else 0) *
          (n : ℂ) ^ (-ρ)‖ := by
    intro ρ hρ
    simpa [j1, hρ] using (hwit ρ hρ).choose_spec.2
  have hcover_j : ∀ ρ ∈ P, ∃ j ∈ Finset.range J, j1 ρ = j := by
    intro ρ hρ
    exact ⟨j1 ρ, Finset.mem_range.mpr (hj1lt ρ hρ), rfl⟩
  have hcard_cover := sum_le_sum_cover_k3q (Finset.range J) P (fun _ => (1 : ℝ))
    (fun _ => by norm_num) (fun j ρ => j1 ρ = j) hcover_j
  have hcard_eq : ∑ x ∈ P, (1 : ℝ) = (P.card : ℝ) := by simp
  rw [hcard_eq] at hcard_cover
  have hcard_cover' : (P.card : ℝ) ≤
      ∑ j ∈ Finset.range J, ((P.filter (fun ρ => j1 ρ = j)).card : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hcard_cover
  have hJle : (J : ℝ) ≤ (2 / Real.log 2 + 3) * B * L := by
    have hY2p_ge2 : 2 ≤ Y2 + 1 := by omega
    have hlt := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (by omega : 1 < Y2 + 1)
    have hpred : (Nat.clog 2 (Y2 + 1)).pred + 1 = Nat.clog 2 (Y2 + 1) :=
      Nat.succ_pred_eq_of_pos (Nat.clog_pos (by norm_num) (by omega))
    have hcast : ((2 : ℕ) ^ (Nat.clog 2 (Y2 + 1)).pred : ℝ) < (Y2 + 1 : ℝ) := by
      exact_mod_cast hlt
    push_cast at hcast
    have hpos2 : (0 : ℝ) < 2 ^ (Nat.clog 2 (Y2 + 1)).pred := by positivity
    have hloglt := Real.log_lt_log hpos2 hcast
    rw [Real.log_pow] at hloglt
    have hloglt' : ((Nat.clog 2 (Y2 + 1)).pred : ℝ) * Real.log 2 <
        Real.log ((Y2 + 1 : ℕ) : ℝ) := by simpa using hloglt
    have hlogY2p : Real.log ((Y2 + 1 : ℕ) : ℝ) ≤ Real.log 2 + 2 * B * L := by
      have hposY2p : (0 : ℝ) < ((Y2 + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_pos Y2
      have h1 : ((Y2 + 1 : ℕ) : ℝ) ≤ 2 * Y ^ 2 := by
        push_cast
        have hYsq1 : (1 : ℝ) ≤ Y ^ 2 := by nlinarith only [hY1]
        linarith only [hY2le, hYsq1]
      have hle := Real.log_le_log hposY2p h1
      have h2 : Real.log (2 * Y ^ 2) = Real.log 2 + 2 * Real.log Y := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
      rw [h2] at hle
      have hlogY' : 2 * Real.log Y ≤ 2 * (B * L) := by linarith only [hlogY]
      linarith only [hle, hlogY']
    have hpredle : ((Nat.clog 2 (Y2 + 1)).pred : ℝ) = (Nat.clog 2 (Y2 + 1) : ℝ) - 1 := by
      have hpos : 0 < Nat.clog 2 (Y2 + 1) := Nat.clog_pos (by norm_num) (by omega)
      have hcast2 : (((Nat.clog 2 (Y2 + 1)).pred + 1 : ℕ) : ℝ) =
          ((Nat.clog 2 (Y2 + 1) : ℕ) : ℝ) := by norm_cast
      push_cast at hcast2
      linarith only [hcast2]
    rw [hpredle] at hloglt'
    have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv : ((Nat.clog 2 (Y2 + 1) : ℕ) : ℝ) - 1 <
        (Real.log 2 + 2 * B * L) / Real.log 2 := by
      rw [lt_div_iff₀ hl2pos]
      linarith only [hlogY2p, hloglt']
    have hbound : (J : ℝ) ≤ 3 + 2 * B * L / Real.log 2 := by
      have hJcast : (J : ℝ) = (Nat.clog 2 (Y2 + 1) : ℝ) + 1 := by
        dsimp [J]; push_cast; ring
      rw [hJcast]
      have hdiv2 : (Real.log 2 + 2 * B * L) / Real.log 2 =
          1 + 2 * B * L / Real.log 2 := by
        field_simp [hl2pos.ne']
      rw [hdiv2] at hdiv
      linarith only [hdiv]
    have hBL1 : 1 ≤ B * L := by nlinarith only [hB, hL1]
    have h3BL : (3 : ℝ) ≤ 3 * (B * L) := by linarith only [hBL1]
    have heq : 3 + 2 * B * L / Real.log 2 = 3 + (2 / Real.log 2) * (B * L) := by
      field_simp [hl2pos.ne']
    have hrhs : (2 / Real.log 2 + 3) * B * L =
        (2 / Real.log 2) * (B * L) + 3 * (B * L) := by ring
    calc (J : ℝ) ≤ 3 + 2 * B * L / Real.log 2 := hbound
      _ = 3 + (2 / Real.log 2) * (B * L) := heq
      _ ≤ (2 / Real.log 2) * (B * L) + 3 * (B * L) := by linarith only [h3BL]
      _ = (2 / Real.log 2 + 3) * B * L := by ring
  let C_I : ℝ := 128 * C_LV * (2 / Real.log 2 + 3) ^ 3 *
    (3 + Real.log 2) ^ 3 * B ^ 6
  let BoundJ : ℝ := (128 * C_LV * (2 / Real.log 2 + 3) ^ 3 *
    (3 + Real.log 2) ^ 3 * B ^ 6) / (J : ℝ) ^ 2
  -- bound each fiber
  have hfiber : ∀ j ∈ Finset.range J,
      ((P.filter (fun ρ => j1 ρ = j)).card : ℝ) ≤
        (128 * C_LV * (J : ℝ) ^ 2 * ((3 + Real.log 2) * B * L) ^ 3) *
          Y ^ (2 - 2 * σ) := by
    intro j hj
    let Pj := P.filter (fun ρ => j1 ρ = j)
    have hjlt : j < J := Finset.mem_range.mp hj
    by_cases hne : Pj.Nonempty
    · obtain ⟨ρ0, hρ0⟩ := hne
      rw [Finset.mem_filter] at hρ0
      obtain ⟨hρ0P, hρ0j⟩ := hρ0
      have hprop0 := hj1prop ρ0 hρ0P
      rw [hρ0j] at hprop0
      have hblkpos : 0 < ‖∑ n ∈ Finset.Icc (X0 * 2 ^ j) (2 * (X0 * 2 ^ j)),
          (if X0 * 2 ^ j < n ∧ n ≤ Y2 ∧ n ≤ 2 * (X0 * 2 ^ j) then f n else 0) *
            (n : ℂ) ^ (-ρ0)‖ := by
        have hJn : (0 : ℝ) < (1 / 4 : ℝ) / (J : ℝ) := by positivity
        exact lt_of_lt_of_le hJn hprop0
      have hVltY2 : X0 * 2 ^ j < Y2 := by
        by_contra hle
        push Not at hle
        have hzero : ∑ n ∈ Finset.Icc (X0 * 2 ^ j) (2 * (X0 * 2 ^ j)),
            (if X0 * 2 ^ j < n ∧ n ≤ Y2 ∧ n ≤ 2 * (X0 * 2 ^ j) then f n else 0) *
              (n : ℂ) ^ (-ρ0) = 0 := by
          apply Finset.sum_eq_zero
          intro n hn
          simp only [Finset.mem_Icc] at hn
          have : ¬ (X0 * 2 ^ j < n ∧ n ≤ Y2 ∧ n ≤ 2 * (X0 * 2 ^ j)) := fun h => by
            have := h.2.1
            omega
          simp [this]
        rw [hzero, norm_zero] at hblkpos
        linarith only [hblkpos]
      let V : ℕ := X0 * 2 ^ j
      have hV1 : 1 ≤ V := by
        dsimp [V]
        have h1 : 0 < X0 := by omega
        have h2 : 0 < 2 ^ j := by positivity
        exact Nat.succ_le_of_lt (mul_pos h1 h2)
      have hX0leV : X0 ≤ V := by
        dsimp [V]
        have h2j : 0 < 2 ^ j := by positivity
        have := Nat.mul_le_mul_left X0 (Nat.one_le_iff_ne_zero.mpr h2j.ne')
        simpa using this
      let a : ℕ → ℂ := fun n => if V < n ∧ n ≤ Y2 ∧ n ≤ 2 * V then f n else 0
      have hPjsub : Pj ⊆ P := Finset.filter_subset _ _
      have hPjzeros : ∀ ρ ∈ Pj, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T := by
        intro ρ hρ; exact hPzeros ρ (hPjsub hρ)
      have hPjsep : ∀ x ∈ Pj, ∀ y ∈ Pj, x ≠ y → δ ≤ |x.im - y.im| := by
        intro x hx y hy hxy; exact hPsep x (hPjsub hx) y (hPjsub hy) hxy
      have hPjgeo : ∀ s ∈ Pj, σ ≤ s.re ∧ |s.im| ≤ 2 * T := by
        intro s hs; obtain ⟨-, h1, h2⟩ := hPzeros s (hPjsub hs); exact ⟨h1, by linarith only [h2, hT2]⟩
      have hM8' : ∀ s : ℂ, α ≤ s.re → |s.im| ≤ 4 * (2 * T) → 1 ≤ ‖s - 1‖ →
          ‖riemannZeta s‖ ≤ M := by
        intro s h1 h2 h3; exact hM8 s h1 (by linarith only [h2]) h3
      have hδpos : 0 < δ := by linarith only [hδ1]
      have hLVapp := hLV V a Pj σ δ (2 * T) α M hV1 hσ0.le hσ1.le hδpos (by linarith only [hT2])
        hα0 hαle hM8' hPjgeo hPjsep
      have hsepδ : (1 : ℝ) ≤ 1 + δ⁻¹ := by
        have := inv_pos.mpr hδpos; linarith only [this]
      -- lower bound on LHS
      have hLHS_lower : (Pj.card : ℝ) * ((1 / 4 : ℝ) / (J : ℝ)) ^ 2 ≤
          ∑ s ∈ Pj, ‖∑ n ∈ Finset.Icc V (2 * V), a n * (n : ℂ) ^ (-s)‖ ^ 2 := by
        calc (Pj.card : ℝ) * ((1 / 4 : ℝ) / (J : ℝ)) ^ 2
            = ∑ _s ∈ Pj, ((1 / 4 : ℝ) / (J : ℝ)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ s ∈ Pj, ‖∑ n ∈ Finset.Icc V (2 * V), a n * (n : ℂ) ^ (-s)‖ ^ 2 := by
              apply Finset.sum_le_sum
              intro s hs
              rw [Finset.mem_filter] at hs
              obtain ⟨hsP, hsj⟩ := hs
              have hprop := hj1prop s hsP
              rw [hsj] at hprop
              have hnorm := hprop
              -- hprop is lower bound with V=X0*2^j and f; equals a
              have hcongr : ∑ n ∈ Finset.Icc (X0 * 2 ^ j) (2 * (X0 * 2 ^ j)),
                  (if X0 * 2 ^ j < n ∧ n ≤ Y2 ∧ n ≤ 2 * (X0 * 2 ^ j) then f n else 0) *
                    (n : ℂ) ^ (-s) =
                  ∑ n ∈ Finset.Icc V (2 * V), a n * (n : ℂ) ^ (-s) := by
                rfl
              rw [hcongr] at hnorm
              have hsq := pow_le_pow_left₀ (by positivity) hnorm 2
              simpa [div_pow] using hsq
      -- bound E
      let Etot : ℝ := ∑ n ∈ Finset.Icc V (2 * V), ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ)
      have hEbound : Etot ≤ 2 * (1 + Real.log (2 * V)) ^ 3 *
          Real.exp (-2 * V / Y) * (V : ℝ) ^ (1 - 2 * σ) := by
        have hterm (n : ℕ) (hn : n ∈ Finset.Icc V (2 * V)) :
            ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) ≤
              (n.divisors.card : ℝ) ^ 2 * Real.exp (-2 * V / Y) * (V : ℝ) ^ (-2 * σ) := by
          simp only [Finset.mem_Icc] at hn
          dsimp [a]
          split_ifs with hcond
          · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans hV1 hn.1)
            have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
            dsimp [f]
            have hnX0 : ¬ n ≤ X0 := by omega
            have hcondf : ¬ (n ≤ X0 ∨ Y2 < n) := by
              rintro (h1 | h2)
              · exact hnX0 h1
              · have := hcond.2.1; omega
            rw [if_neg hcondf]
            have hcoef : ‖(∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
                (ArithmeticFunction.moebius d : ℂ)) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖ ≤
                (n.divisors.card : ℝ) * Real.exp (-(n : ℝ) / Y) := by
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
              exact mul_le_mul_of_nonneg_right (mobius_coefficient_bound_k3q X0 n)
                (Real.exp_pos _).le
            have hexp_le : Real.exp (-(n : ℝ) / Y) ≤ Real.exp (-(V : ℝ) / Y) := by
              apply Real.exp_le_exp.mpr
              have hVn : (V : ℝ) ≤ n := by exact_mod_cast hn.1
              simpa [neg_div] using neg_le_neg (div_le_div_of_nonneg_right hVn hYpos.le)
            have hpow_le : (n : ℝ) ^ (-2 * σ) ≤ (V : ℝ) ^ (-2 * σ) := by
              have hVpos : 0 < (V : ℝ) := by exact_mod_cast hV1
              have hVn : (V : ℝ) ≤ n := by exact_mod_cast hn.1
              exact Real.rpow_le_rpow_of_nonpos hVpos hVn (by linarith only [hσ0])
            calc ‖(∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
                  (ArithmeticFunction.moebius d : ℂ)) * (Real.exp (-(n : ℝ) / Y) : ℂ)‖ ^ 2 *
                  (n : ℝ) ^ (-2 * σ)
                ≤ ((n.divisors.card : ℝ) * Real.exp (-(n : ℝ) / Y)) ^ 2 *
                    (n : ℝ) ^ (-2 * σ) := by
                  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
                  exact pow_le_pow_left₀ (norm_nonneg _) hcoef 2
              _ ≤ ((n.divisors.card : ℝ) * Real.exp (-(V : ℝ) / Y)) ^ 2 *
                    (V : ℝ) ^ (-2 * σ) := by
                  have hcard0 : 0 ≤ (n.divisors.card : ℝ) := Nat.cast_nonneg _
                  have hposn : 0 ≤ Real.exp (-(n : ℝ) / Y) := (Real.exp_pos _).le
                  have hposV : 0 ≤ Real.exp (-(V : ℝ) / Y) := (Real.exp_pos _).le
                  have hE1 : ((n.divisors.card : ℝ) * Real.exp (-(n : ℝ) / Y)) ^ 2 ≤
                      ((n.divisors.card : ℝ) * Real.exp (-(V : ℝ) / Y)) ^ 2 := by
                    apply pow_le_pow_left₀ (mul_nonneg hcard0 hposn)
                    exact mul_le_mul_of_nonneg_left hexp_le hcard0
                  exact mul_le_mul hE1 hpow_le (Real.rpow_nonneg hn0.le _)
                    (pow_nonneg (mul_nonneg hcard0 hposV) 2)
              _ = (n.divisors.card : ℝ) ^ 2 * Real.exp (-2 * V / Y) * (V : ℝ) ^ (-2 * σ) := by
                  rw [mul_pow, ← Real.exp_nat_mul]
                  have harg : ((2 : ℕ) : ℝ) * (-(V : ℝ) / Y) = -2 * V / Y := by
                    push_cast; ring
                  rw [harg]
          · rw [norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_mul]
            exact mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
              (Real.rpow_nonneg (Nat.cast_nonneg V) _)
        calc Etot = ∑ n ∈ Finset.Icc V (2 * V), ‖a n‖ ^ 2 * (n : ℝ) ^ (-2 * σ) := rfl
          _ ≤ ∑ n ∈ Finset.Icc V (2 * V),
                (n.divisors.card : ℝ) ^ 2 * Real.exp (-2 * V / Y) * (V : ℝ) ^ (-2 * σ) :=
              Finset.sum_le_sum hterm
          _ = Real.exp (-2 * V / Y) * (V : ℝ) ^ (-2 * σ) *
                ∑ n ∈ Finset.Icc V (2 * V), (n.divisors.card : ℝ) ^ 2 := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro n _; ring
          _ ≤ Real.exp (-2 * V / Y) * (V : ℝ) ^ (-2 * σ) *
                ((2 * V : ℕ) * (1 + Real.log ((2 * V : ℕ) : ℝ)) ^ 3) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              have hIoc' : Finset.Ioc (V - 1) (2 * V) = Finset.Icc V (2 * V) := by
                ext n; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
              have h := LeanLab.PNTPort.BV.sum_divisors_sq_Ioc (V - 1) (V + 1)
              rw [show V - 1 + (V + 1) = 2 * V by omega] at h
              rw [hIoc'] at h
              exact h
          _ ≤ 2 * (1 + Real.log (2 * V)) ^ 3 * Real.exp (-2 * V / Y) * (V : ℝ) ^ (1 - 2 * σ) := by
              have hcast : ((2 * V : ℕ) : ℝ) = 2 * (V : ℝ) := by push_cast; ring
              rw [hcast]
              rw [show (V : ℝ) ^ (1 - 2 * σ) = (V : ℝ) ^ (-2 * σ) * (V : ℝ) by
                calc (V : ℝ) ^ (1 - 2 * σ)
                    = (V : ℝ) ^ (1 + (-2 * σ)) := by congr 1; ring
                  _ = (V : ℝ) ^ (1 : ℝ) * (V : ℝ) ^ (-2 * σ) := by
                      rw [Real.rpow_add (by positivity : (0 : ℝ) < (V : ℝ))]
                  _ = (V : ℝ) ^ (-2 * σ) * (V : ℝ) := by rw [Real.rpow_one]; ring]
              exact le_of_eq (by ring)
      -- bound Hlog
      have hHlog : 1 + Real.log (2 * V) ≤ (3 + Real.log 2) * B * L := by
        have hVpos : 0 < (V : ℝ) := by exact_mod_cast hV1
        have hVleY2 : (V : ℝ) ≤ Y ^ 2 := by
          have : V ≤ Y2 := le_of_lt hVltY2
          exact (Nat.cast_le.mpr this).trans hY2le
        have hlogV : Real.log (2 * (V : ℝ)) ≤ Real.log 2 + 2 * (B * L) := by
          have hle : 2 * (V : ℝ) ≤ 2 * Y ^ 2 :=
            mul_le_mul_of_nonneg_left hVleY2 (by norm_num)
          have h := Real.log_le_log (by positivity) hle
          have h2 : Real.log (2 * Y ^ 2) = Real.log 2 + 2 * Real.log Y := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; ring
          rw [h2] at h
          linarith only [h, hlogY]
        have hBL1 : 1 ≤ B * L := by nlinarith only [hB, hL1]
        have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        nlinarith only [hlogV, hBL1, hlog2pos]
      -- absorb second term
      have he1 : 0 < 2 * σ - 1 - α := by linarith only [hσlo, hαle]
      have he_le1 : 2 * σ - 1 - α ≤ 1 := by linarith only [hσ1, hα0]
      have hXpow : X ^ (2 * σ - 1 - α) ≤ 2 * (V : ℝ) ^ (2 * σ - 1 - α) := by
        have hXV : X ≤ 2 * (V : ℝ) := by
          dsimp [V]
          have hX0V : (X0 : ℝ) ≤ (X0 : ℝ) * 2 ^ j := by
            have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            have hx0nn : (0 : ℝ) ≤ (X0 : ℝ) := Nat.cast_nonneg X0
            calc (X0 : ℝ) = (X0 : ℝ) * 1 := by ring
              _ ≤ (X0 : ℝ) * 2 ^ j := mul_le_mul_of_nonneg_left hpow1 hx0nn
          calc X ≤ 2 * (X0 : ℝ) := hXle2
            _ ≤ 2 * ((X0 : ℝ) * 2 ^ j) := by
                exact mul_le_mul_of_nonneg_left hX0V (by norm_num)
            _ = 2 * (V : ℝ) := by dsimp [V]; push_cast; ring
        have hx0pos : (0 : ℝ) ≤ X := by linarith only [hX1]
        calc X ^ (2 * σ - 1 - α) ≤ (2 * (V : ℝ)) ^ (2 * σ - 1 - α) :=
              Real.rpow_le_rpow hx0pos hXV (by linarith only [he1])
          _ = (2 : ℝ) ^ (2 * σ - 1 - α) * (V : ℝ) ^ (2 * σ - 1 - α) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 2 * (V : ℝ) ^ (2 * σ - 1 - α) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
              have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he_le1
              rwa [Real.rpow_one] at this
      have hMbound : M ≤ 2 * (V : ℝ) ^ (2 * σ - 1 - α) / (A₁ * L ^ 5) := by
        have h2 : A₁ * M * L ^ 5 ≤ 2 * (V : ℝ) ^ (2 * σ - 1 - α) := hcond1.trans hXpow
        have hden : 0 < A₁ * L ^ 5 := by positivity
        rw [le_div_iff₀ hden]
        nlinarith only [h2]
      have hVYexp : (V : ℝ) ^ (2 - 2 * σ) * Real.exp (-2 * V / Y) ≤ Y ^ (2 - 2 * σ) := by
        have hVpos : 0 < (V : ℝ) := by exact_mod_cast hV1
        let t : ℝ := (V : ℝ) / Y
        have ht0 : 0 ≤ t := div_nonneg hVpos.le hYpos.le
        have hp0 : 0 ≤ 2 - 2 * σ := by linarith only [hσ1]
        have hp1 : 2 - 2 * σ ≤ 1 := by linarith only [hα0, hσlo]
        have hVeq : (V : ℝ) = Y * t := by dsimp [t]; field_simp [hYpos.ne']
        have hrpow : (V : ℝ) ^ (2 - 2 * σ) = Y ^ (2 - 2 * σ) * t ^ (2 - 2 * σ) := by
          rw [hVeq, Real.mul_rpow hYpos.le ht0]
        have harg : -2 * (V : ℝ) / Y = -2 * t := by dsimp [t]; ring
        have htbound : t ^ (2 - 2 * σ) * Real.exp (-2 * t) ≤ 1 := by
          by_cases ht1 : t ≤ 1
          · have h1 : t ^ (2 - 2 * σ) ≤ 1 := Real.rpow_le_one ht0 ht1 hp0
            have h2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ht0])
            calc t ^ (2 - 2 * σ) * Real.exp (-2 * t)
                ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (by norm_num)
              _ = 1 := by norm_num
          · push Not at ht1
            have h1 : t ^ (2 - 2 * σ) ≤ t := Real.rpow_le_self_of_one_le ht1.le hp1
            have h2 : t * Real.exp (-2 * t) ≤ 1 := by
              have h := Real.mul_exp_neg_le_exp_neg_one (2 * t)
              have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
              have hh : Real.exp (-(2 * t)) = Real.exp (-2 * t) := by
                congr 1; ring
              rw [hh] at h
              have h2t : (2 * t) * Real.exp (-2 * t) ≤ 1 := h.trans hexp
              have hle : t ≤ 2 * t := by linarith only [ht1]
              exact (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le).trans h2t
            have h3 : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
            calc t ^ (2 - 2 * σ) * Real.exp (-2 * t)
                ≤ t * Real.exp (-2 * t) := by gcongr
              _ ≤ 1 := h2
        calc (V : ℝ) ^ (2 - 2 * σ) * Real.exp (-2 * V / Y)
            = Y ^ (2 - 2 * σ) * (t ^ (2 - 2 * σ) * Real.exp (-2 * t)) := by
                rw [hrpow, harg]; ring
          _ ≤ Y ^ (2 - 2 * σ) * 1 :=
              mul_le_mul_of_nonneg_left htbound (Real.rpow_nonneg hYpos.le _)
          _ = Y ^ (2 - 2 * σ) := by ring
      have hEtot_nonneg : 0 ≤ Etot :=
        Finset.sum_nonneg fun n _ => mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
      have hblog_nonneg : 0 ≤ 1 + Real.log (2 * V) := by
        have hVge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1
        have h2V : (1 : ℝ) ≤ 2 * (V : ℝ) := by linarith only [hVge1]
        exact add_nonneg zero_le_one (Real.log_nonneg h2V)
      have hVE : (V : ℝ) * Etot ≤ 2 * ((3 + Real.log 2) * B * L) ^ 3 * Y ^ (2 - 2 * σ) := by
        have h1 := mul_le_mul_of_nonneg_left hEbound (show 0 ≤ (V : ℝ) by positivity)
        have hVpos : 0 < (V : ℝ) := by exact_mod_cast hV1
        have hpowcomb : (V : ℝ) * (V : ℝ) ^ (1 - 2 * σ) = (V : ℝ) ^ (2 - 2 * σ) := by
          calc (V : ℝ) * (V : ℝ) ^ (1 - 2 * σ)
              = (V : ℝ) ^ (1 : ℝ) * (V : ℝ) ^ (1 - 2 * σ) := by rw [Real.rpow_one]
            _ = (V : ℝ) ^ ((1 : ℝ) + (1 - 2 * σ)) :=
                (Real.rpow_add hVpos 1 (1 - 2 * σ)).symm
            _ = (V : ℝ) ^ (2 - 2 * σ) := by congr 1; ring
        have hinner : 1 + Real.log (2 * V) ≤ (3 + Real.log 2) * B * L := hHlog
        have hinner3 : (1 + Real.log (2 * V)) ^ 3 ≤ ((3 + Real.log 2) * B * L) ^ 3 := by
          apply pow_le_pow_left₀ hblog_nonneg hinner
        have hnon1 : 0 ≤ (1 + Real.log (2 * V)) ^ 3 := by
          exact pow_nonneg hblog_nonneg 3
        have hnon2 : 0 ≤ (V : ℝ) ^ (2 - 2 * σ) * Real.exp (-2 * V / Y) :=
          mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
        have hstep : (V : ℝ) * Etot ≤
            (V : ℝ) * (2 * (1 + Real.log (2 * V)) ^ 3 * Real.exp (-2 * V / Y) *
              (V : ℝ) ^ (1 - 2 * σ)) := h1
        calc (V : ℝ) * Etot
            ≤ 2 * (1 + Real.log (2 * V)) ^ 3 * ((V : ℝ) ^ (2 - 2 * σ) * Real.exp (-2 * V / Y)) := by
              rw [show (V : ℝ) * (2 * (1 + Real.log (2 * V)) ^ 3 * Real.exp (-2 * V / Y) *
                  (V : ℝ) ^ (1 - 2 * σ)) =
                  2 * (1 + Real.log (2 * V)) ^ 3 *
                    ((V : ℝ) * (V : ℝ) ^ (1 - 2 * σ) * Real.exp (-2 * V / Y)) by ring] at hstep
              rw [hpowcomb] at hstep
              linarith only [hstep]
          _ ≤ 2 * ((3 + Real.log 2) * B * L) ^ 3 *
                (Y ^ (2 - 2 * σ) * 1) := by
              apply mul_le_mul
              · apply mul_le_mul_of_nonneg_left hinner3 (by norm_num)
              · simpa using hVYexp
              · exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
              · positivity
          _ = 2 * ((3 + Real.log 2) * B * L) ^ 3 * Y ^ (2 - 2 * σ) := by ring
      have hsecond : 2 * C_LV * M * (V : ℝ) ^ α * Etot ≤ 1 / (32 * (J : ℝ) ^ 2) := by
        have hMVE : M * (V : ℝ) ^ α * Etot ≤
            (2 * (V : ℝ) ^ (2 * σ - 1 - α) / (A₁ * L ^ 5)) * (V : ℝ) ^ α *
              (2 * (1 + Real.log (2 * V)) ^ 3 * Real.exp (-2 * V / Y) *
                (V : ℝ) ^ (1 - 2 * σ)) := by
          apply mul_le_mul
          · exact mul_le_mul hMbound le_rfl (Real.rpow_nonneg (by positivity) _) (by positivity)
          · exact hEbound
          · exact hEtot_nonneg
          · positivity
        have hpow1 : (V : ℝ) ^ (2 * σ - 1 - α) * (V : ℝ) ^ α = (V : ℝ) ^ (2 * σ - 1) := by
          rw [← Real.rpow_add (by positivity)]
          congr 1; ring
        have hpow2 : (2 * σ - 1) + (1 - 2 * σ) = 0 := by ring
        have hpowall : (V : ℝ) ^ (2 * σ - 1 - α) * (V : ℝ) ^ α * (V : ℝ) ^ (1 - 2 * σ) = 1 := by
          rw [hpow1, ← Real.rpow_add (by positivity), hpow2, Real.rpow_zero]
        have hstep : M * (V : ℝ) ^ α * Etot ≤
            4 * (1 + Real.log (2 * V)) ^ 3 * Real.exp (-2 * V / Y) / (A₁ * L ^ 5) := by
          have hEq : (2 * (V : ℝ) ^ (2 * σ - 1 - α) / (A₁ * L ^ 5)) * (V : ℝ) ^ α *
              (2 * (1 + Real.log (2 * V)) ^ 3 * Real.exp (-2 * V / Y) *
                (V : ℝ) ^ (1 - 2 * σ)) =
              4 * (1 + Real.log (2 * V)) ^ 3 * Real.exp (-2 * V / Y) /
                (A₁ * L ^ 5) *
                ((V : ℝ) ^ (2 * σ - 1 - α) * (V : ℝ) ^ α * (V : ℝ) ^ (1 - 2 * σ)) := by
            field_simp [show (A₁ * L ^ 5) ≠ 0 by positivity]
            ring
          rw [hEq, hpowall, mul_one] at hMVE
          exact hMVE
        have hstep2 : 4 * (1 + Real.log (2 * V)) ^ 3 * Real.exp (-2 * V / Y) / (A₁ * L ^ 5) ≤
            4 * ((3 + Real.log 2) * B * L) ^ 3 / (A₁ * L ^ 5) := by
          have hinner3 : (1 + Real.log (2 * V)) ^ 3 ≤ ((3 + Real.log 2) * B * L) ^ 3 :=
            pow_le_pow_left₀ hblog_nonneg hHlog 3
          have hexp_le1 : Real.exp (-2 * V / Y) ≤ 1 := by
            apply Real.exp_le_one_iff.mpr
            have hVYpos : 0 ≤ 2 * (V : ℝ) / Y := by positivity
            have hneg : -2 * (V : ℝ) / Y = -(2 * (V : ℝ) / Y) := by ring
            rw [hneg]
            linarith only [hVYpos]
          have hposden : 0 < A₁ * L ^ 5 := by positivity
          apply div_le_div_of_nonneg_right _ hposden.le
          calc 4 * (1 + Real.log (2 * V)) ^ 3 * Real.exp (-2 * V / Y)
              ≤ (4 * ((3 + Real.log 2) * B * L) ^ 3) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hinner3 (by norm_num))
                  hexp_le1 (Real.exp_pos _).le (by positivity)
            _ = 4 * ((3 + Real.log 2) * B * L) ^ 3 := by ring
        have hstep3 : 4 * ((3 + Real.log 2) * B * L) ^ 3 / (A₁ * L ^ 5) =
            4 * (3 + Real.log 2) ^ 3 * B ^ 3 / (A₁ * L ^ 2) := by
          have hLne : L ≠ 0 := by linarith only [hL1]
          field_simp [show A₁ ≠ 0 by positivity, hLne]
        have h2CLV : 2 * C_LV * (M * (V : ℝ) ^ α * Etot) ≤
            8 * C_LV * (3 + Real.log 2) ^ 3 * B ^ 3 / (A₁ * L ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left (hstep.trans hstep2) (show 0 ≤ 2 * C_LV by positivity)
          have hEq2 : 2 * C_LV * (4 * ((3 + Real.log 2) * B * L) ^ 3 / (A₁ * L ^ 5)) =
              8 * C_LV * (3 + Real.log 2) ^ 3 * B ^ 3 / (A₁ * L ^ 2) := by
            have hLne : L ≠ 0 := by linarith only [hL1]
            field_simp [show A₁ ≠ 0 by positivity, hLne]
            ring
          calc 2 * C_LV * (M * (V : ℝ) ^ α * Etot)
              ≤ 2 * C_LV * (4 * ((3 + Real.log 2) * B * L) ^ 3 / (A₁ * L ^ 5)) := h1
            _ = _ := hEq2
        have h2CLV' : 2 * C_LV * M * (V : ℝ) ^ α * Etot ≤
            8 * C_LV * (3 + Real.log 2) ^ 3 * B ^ 3 / (A₁ * L ^ 2) := by
          simpa [mul_assoc] using h2CLV
        refine (h2CLV'.trans ?_)
        have hJsq : (J : ℝ) ^ 2 ≤ (2 / Real.log 2 + 3) ^ 2 * B ^ 2 * L ^ 2 := by
          have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
          have hB0 : 0 ≤ B := by linarith only [hB]
          have hL0' : 0 ≤ L := by linarith only [hL1]
          have := pow_le_pow_left₀ hJ0 hJle 2
          nlinarith only [this, sq_nonneg (B * L), sq_nonneg (2 / Real.log 2 + 3)]
        have hneed : 256 * C_LV * (3 + Real.log 2) ^ 3 * B ^ 3 * (J : ℝ) ^ 2 ≤ A₁ * L ^ 2 := by
          have h1 : 256 * C_LV * (3 + Real.log 2) ^ 3 * B ^ 3 * (J : ℝ) ^ 2 ≤
              256 * C_LV * (3 + Real.log 2) ^ 3 * B ^ 3 *
                ((2 / Real.log 2 + 3) ^ 2 * B ^ 2 * L ^ 2) := by
            apply mul_le_mul_of_nonneg_left hJsq
            positivity
          have h2 : 256 * C_LV * (3 + Real.log 2) ^ 3 * B ^ 3 *
                ((2 / Real.log 2 + 3) ^ 2 * B ^ 2 * L ^ 2) =
              256 * C_LV * (2 / Real.log 2 + 3) ^ 2 * (3 + Real.log 2) ^ 3 * B ^ 5 * L ^ 2 := by
            ring
          have hJ1c1 : (1 : ℝ) ≤ 2 / Real.log 2 + 3 := by
            have hl : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
            have hle : (1 : ℝ) ≤ 1 / Real.log 2 := by
              rw [le_div_iff₀ hl]
              have hlt := Real.log_two_lt_d9
              nlinarith only [hlt, hl]
            have h2le : (2 : ℝ) ≤ 2 / Real.log 2 := by
              calc (2 : ℝ) = 2 * 1 := by ring
                _ ≤ 2 * (1 / Real.log 2) :=
                    mul_le_mul_of_nonneg_left hle (by norm_num)
                _ = 2 / Real.log 2 := by ring
            linarith only [h2le]
          have hB1' : (1 : ℝ) ≤ B := hB
          have hC_LV' : 0 ≤ C_LV := hC_LV
          have h3 : 256 * C_LV * (2 / Real.log 2 + 3) ^ 2 * (3 + Real.log 2) ^ 3 *
                B ^ 5 * L ^ 2 ≤
              256 * C_LV * (2 / Real.log 2 + 3) ^ 3 * (3 + Real.log 2) ^ 3 *
                B ^ 6 * L ^ 2 := by
            have hl2nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have h3lognn : 0 ≤ 3 + Real.log 2 := by linarith only [hl2nn]
            have hbase1 : (0 : ℝ) ≤ 2 / Real.log 2 + 3 := by linarith only [hJ1c1]
            have hB0' : (0 : ℝ) ≤ B := by linarith only [hB1']
            have hcoef256 : 0 ≤ 256 * C_LV * (3 + Real.log 2) ^ 3 * L ^ 2 :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC_LV')
                (pow_nonneg h3lognn 3)) (sq_nonneg L)
            have hbase_sq_le : (2 / Real.log 2 + 3) ^ 2 ≤ (2 / Real.log 2 + 3) ^ 3 := by
              have hnn2 : 0 ≤ (2 / Real.log 2 + 3) ^ 2 := pow_nonneg hbase1 2
              calc (2 / Real.log 2 + 3) ^ 2
                  = (2 / Real.log 2 + 3) ^ 2 * 1 := by ring
                _ ≤ (2 / Real.log 2 + 3) ^ 2 * (2 / Real.log 2 + 3) :=
                    mul_le_mul_of_nonneg_left hJ1c1 hnn2
                _ = (2 / Real.log 2 + 3) ^ 3 := by ring
            have hBpow_le : B ^ 5 ≤ B ^ 6 := by
              have hnn5 : 0 ≤ B ^ 5 := pow_nonneg hB0' 5
              calc B ^ 5 = B ^ 5 * 1 := by ring
                _ ≤ B ^ 5 * B := mul_le_mul_of_nonneg_left hB1' hnn5
                _ = B ^ 6 := by ring
            have hprod_le : (2 / Real.log 2 + 3) ^ 2 * B ^ 5 ≤
                (2 / Real.log 2 + 3) ^ 3 * B ^ 6 := by
              have hnn2 : 0 ≤ (2 / Real.log 2 + 3) ^ 2 := pow_nonneg hbase1 2
              calc (2 / Real.log 2 + 3) ^ 2 * B ^ 5
                  ≤ (2 / Real.log 2 + 3) ^ 2 * B ^ 6 :=
                    mul_le_mul_of_nonneg_left hBpow_le hnn2
                _ ≤ (2 / Real.log 2 + 3) ^ 3 * B ^ 6 :=
                    mul_le_mul_of_nonneg_right hbase_sq_le (pow_nonneg hB0' 6)
            calc 256 * C_LV * (2 / Real.log 2 + 3) ^ 2 * (3 + Real.log 2) ^ 3 *
                  B ^ 5 * L ^ 2
                = (256 * C_LV * (3 + Real.log 2) ^ 3 * L ^ 2) *
                    ((2 / Real.log 2 + 3) ^ 2 * B ^ 5) := by ring
              _ ≤ (256 * C_LV * (3 + Real.log 2) ^ 3 * L ^ 2) *
                    ((2 / Real.log 2 + 3) ^ 3 * B ^ 6) :=
                  mul_le_mul_of_nonneg_left hprod_le hcoef256
              _ = 256 * C_LV * (2 / Real.log 2 + 3) ^ 3 * (3 + Real.log 2) ^ 3 *
                    B ^ 6 * L ^ 2 := by ring
          have h4 : 256 * C_LV * (2 / Real.log 2 + 3) ^ 3 * (3 + Real.log 2) ^ 3 *
                B ^ 6 * L ^ 2 ≤ A₁ * L ^ 2 := by
            exact mul_le_mul_of_nonneg_right hA1large (sq_nonneg L)
          calc 256 * C_LV * (3 + Real.log 2) ^ 3 * B ^ 3 * (J : ℝ) ^ 2
              ≤ _ := h1
            _ = _ := h2
            _ ≤ _ := h3
            _ ≤ _ := h4
        have hposden : 0 < A₁ * L ^ 2 := by positivity
        rw [div_le_iff₀ hposden]
        rw [show (1 / (32 * (J : ℝ) ^ 2)) * (A₁ * L ^ 2) =
            (A₁ * L ^ 2) / (32 * (J : ℝ) ^ 2) by ring]
        rw [le_div_iff₀ (by positivity : 0 < 32 * (J : ℝ) ^ 2)]
        nlinarith only [hneed]
      have hhalf : 2 * C_LV * (Pj.card : ℝ) * M * (V : ℝ) ^ α * Etot ≤
          (Pj.card : ℝ) * ((1 / 4 : ℝ) / (J : ℝ)) ^ 2 / 2 := by
        have hη2 : ((1 / 4 : ℝ) / (J : ℝ)) ^ 2 = 1 / (16 * (J : ℝ) ^ 2) := by
          have hJ0 : (J : ℝ) ≠ 0 := by positivity
          field_simp [hJ0]; ring
        rw [hη2]
        have hpc : (0 : ℝ) ≤ Pj.card := Nat.cast_nonneg _
        calc 2 * C_LV * (Pj.card : ℝ) * M * (V : ℝ) ^ α * Etot
            = (Pj.card : ℝ) * (2 * C_LV * M * (V : ℝ) ^ α * Etot) := by ring
          _ ≤ (Pj.card : ℝ) * (1 / (32 * (J : ℝ) ^ 2)) := by
              apply mul_le_mul_of_nonneg_left hsecond hpc
          _ = (Pj.card : ℝ) * (1 / (16 * (J : ℝ) ^ 2)) / 2 := by ring
      have hper : (Pj.card : ℝ) ≤
          128 * C_LV * (J : ℝ) ^ 2 * ((3 + Real.log 2) * B * L) ^ 3 *
            Y ^ (2 - 2 * σ) := by
        let η2 : ℝ := ((1 / 4 : ℝ) / (J : ℝ)) ^ 2
        have hη2pos : 0 < η2 := by dsimp [η2]; positivity
        have hRHS_bound : C_LV * (1 + δ⁻¹) * ((V : ℝ) + (Pj.card : ℝ) * M * (V : ℝ) ^ α) * Etot ≤
            2 * C_LV * (V : ℝ) * Etot + 2 * C_LV * (Pj.card : ℝ) * M * (V : ℝ) ^ α * Etot := by
          have hle : C_LV * (1 + δ⁻¹) ≤ 2 * C_LV := by
            have hδp : 0 < δ := by linarith only [hδ1]
            have : 1 + δ⁻¹ ≤ 2 := by
              have := inv_pos.mpr hδp
              have : δ⁻¹ ≤ 1 := by
                rw [inv_le_one₀ hδp]
                exact hδ1
              linarith only [this]
            calc C_LV * (1 + δ⁻¹) ≤ C_LV * 2 := mul_le_mul_of_nonneg_left this hC_LV
              _ = 2 * C_LV := by ring
          have hA0 : 0 ≤ (V : ℝ) + (Pj.card : ℝ) * M * (V : ℝ) ^ α := by
            have hM0 : 0 ≤ M := by linarith only [hM1]
            have hterm : 0 ≤ (Pj.card : ℝ) * M * (V : ℝ) ^ α :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM0) (Real.rpow_nonneg (by positivity) _)
            exact add_nonneg (Nat.cast_nonneg V) hterm
          calc C_LV * (1 + δ⁻¹) * ((V : ℝ) + (Pj.card : ℝ) * M * (V : ℝ) ^ α) * Etot
              ≤ (2 * C_LV) * ((V : ℝ) + (Pj.card : ℝ) * M * (V : ℝ) ^ α) * Etot := by
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hA0) hEtot_nonneg
            _ = 2 * C_LV * (V : ℝ) * Etot +
                  2 * C_LV * (Pj.card : ℝ) * M * (V : ℝ) ^ α * Etot := by ring
        have hsum_lhs : (Pj.card : ℝ) * η2 ≤
            ∑ s ∈ Pj, ‖∑ n ∈ Finset.Icc V (2 * V), a n * (n : ℂ) ^ (-s)‖ ^ 2 := by
          -- use hLHS_lower and definition eta
          have hηeq : ((1 / 4 : ℝ) / (J : ℝ)) ^ 2 = η2 := rfl
          rw [← hηeq]
          exact hLHS_lower
        have hineq1 : (Pj.card : ℝ) * η2 ≤
            2 * C_LV * (V : ℝ) * Etot + 2 * C_LV * (Pj.card : ℝ) * M * (V : ℝ) ^ α * Etot :=
          hsum_lhs.trans ((hLVapp.trans hRHS_bound))
        have hhalfη : 2 * C_LV * (Pj.card : ℝ) * M * (V : ℝ) ^ α * Etot ≤
            (Pj.card : ℝ) * η2 / 2 := by
          dsimp [η2]
          exact hhalf
        have hineq2 : (Pj.card : ℝ) * η2 / 2 ≤ 2 * C_LV * (V : ℝ) * Etot := by
          rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          nlinarith only [hineq1, hhalfη]
        have hVpos : 0 < (V : ℝ) := by exact_mod_cast hV1
        have hdiv : (Pj.card : ℝ) ≤ 4 * C_LV * (V : ℝ) * Etot / η2 := by
          rw [le_div_iff₀ hη2pos]
          nlinarith only [hineq2]
        have hηinv : 1 / η2 = 16 * (J : ℝ) ^ 2 := by
          dsimp [η2]
          have hJ0 : (J : ℝ) ≠ 0 := by positivity
          field_simp [hJ0]; ring
        have hstep : (Pj.card : ℝ) ≤ 64 * C_LV * (J : ℝ) ^ 2 * ((V : ℝ) * Etot) := by
          calc (Pj.card : ℝ) ≤ 4 * C_LV * (V : ℝ) * Etot / η2 := hdiv
            _ = (4 * C_LV * (V : ℝ) * Etot) * (16 * (J : ℝ) ^ 2) := by
                rw [div_eq_mul_inv]
                have hηinv' : η2⁻¹ = 16 * (J : ℝ) ^ 2 := by
                  simpa [one_div] using hηinv
                rw [hηinv']
            _ = 64 * C_LV * (J : ℝ) ^ 2 * ((V : ℝ) * Etot) := by ring
        refine hstep.trans ?_
        have := mul_le_mul_of_nonneg_left hVE (show 0 ≤ 64 * C_LV * (J : ℝ) ^ 2 by positivity)
        calc 64 * C_LV * (J : ℝ) ^ 2 * ((V : ℝ) * Etot)
            ≤ 64 * C_LV * (J : ℝ) ^ 2 *
                (2 * ((3 + Real.log 2) * B * L) ^ 3 * Y ^ (2 - 2 * σ)) := this
          _ = 128 * C_LV * (J : ℝ) ^ 2 * ((3 + Real.log 2) * B * L) ^ 3 *
                Y ^ (2 - 2 * σ) := by ring
      exact hper
    · have hzero : (P.filter (fun ρ => j1 ρ = j)).card = 0 := by
        have h1 : Pj = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simpa [Pj] using congrArg Finset.card h1
      rw [hzero]; simp only [Nat.cast_zero]
      positivity
  refine hcard_cover'.trans ?_
  calc ∑ j ∈ Finset.range J, ((P.filter (fun ρ => j1 ρ = j)).card : ℝ)
      ≤ ∑ j ∈ Finset.range J,
          (128 * C_LV * (J : ℝ) ^ 2 * ((3 + Real.log 2) * B * L) ^ 3 *
            Y ^ (2 - 2 * σ)) := Finset.sum_le_sum hfiber
    _ = (J : ℝ) * (128 * C_LV * (J : ℝ) ^ 2 * ((3 + Real.log 2) * B * L) ^ 3 *
          Y ^ (2 - 2 * σ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 128 * C_LV * (J : ℝ) ^ 3 * ((3 + Real.log 2) * B * L) ^ 3 *
          Y ^ (2 - 2 * σ) := by ring
    _ ≤ 128 * C_LV * ((2 / Real.log 2 + 3) * B * L) ^ 3 *
          ((3 + Real.log 2) * B * L) ^ 3 * Y ^ (2 - 2 * σ) := by
        have hJ3 : (J : ℝ) ^ 3 ≤ ((2 / Real.log 2 + 3) * B * L) ^ 3 := by
          have hJ0 : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
          have hBL : 0 ≤ (2 / Real.log 2 + 3) * B * L := by
            have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have : 0 < 2 / Real.log 2 := by positivity
            positivity
          exact pow_le_pow_left₀ hJ0 hJle 3
        have hnon : 0 ≤ 128 * C_LV := by positivity
        have hnon2 : 0 ≤ ((3 + Real.log 2) * B * L) ^ 3 := by positivity
        have hnon3 : 0 ≤ Y ^ (2 - 2 * σ) := Real.rpow_nonneg hYpos.le _
        have := mul_le_mul_of_nonneg_right hJ3
          (mul_nonneg (mul_nonneg hnon hnon2) hnon3)
        calc 128 * C_LV * (J : ℝ) ^ 3 * ((3 + Real.log 2) * B * L) ^ 3 *
              Y ^ (2 - 2 * σ)
            = (J : ℝ) ^ 3 * (128 * C_LV * ((3 + Real.log 2) * B * L) ^ 3 *
                Y ^ (2 - 2 * σ)) := by ring
          _ ≤ ((2 / Real.log 2 + 3) * B * L) ^ 3 *
                (128 * C_LV * ((3 + Real.log 2) * B * L) ^ 3 * Y ^ (2 - 2 * σ)) := this
          _ = 128 * C_LV * ((2 / Real.log 2 + 3) * B * L) ^ 3 *
                ((3 + Real.log 2) * B * L) ^ 3 * Y ^ (2 - 2 * σ) := by ring
    _ = 128 * C_LV * (2 / Real.log 2 + 3) ^ 3 * (3 + Real.log 2) ^ 3 * B ^ 6 *
          Y ^ (2 - 2 * σ) * L ^ 6 := by ring

theorem detector_tail_split_k3q (X0 Y2 : ℕ) (Y : ℝ) (hY : 0 < Y)
    (hX0Y2 : X0 < Y2) (hY2def : Y2 = ⌊Y ^ 2⌋₊) (ρ : ℂ) (hρ : 0 ≤ ρ.re) :
    (∑' n : ℕ, if X0 < n then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ) else 0) =
      (∑ n ∈ Finset.Ioc X0 Y2,
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ)) +
      (∑' n : ℕ, if Y ^ 2 < (n : ℝ) then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ) else 0) := by
  classical
  let b (n : ℕ) : ℂ := ∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
    (ArithmeticFunction.moebius d : ℂ)
  let term (n : ℕ) : ℂ := b n * (n : ℂ) ^ (-ρ) *
    (Real.exp (-(n : ℝ) / Y) : ℂ)
  let F (n : ℕ) : ℂ := if X0 < n then term n else 0
  let Mid (n : ℕ) : ℂ := if n ∈ Finset.Ioc X0 Y2 then term n else 0
  let Tail (n : ℕ) : ℂ := if Y ^ 2 < (n : ℝ) then term n else 0
  have hiff : ∀ n : ℕ, Y ^ 2 < (n : ℝ) ↔ Y2 < n := by
    intro n
    rw [hY2def]
    constructor
    · intro h
      by_contra hle
      push Not at hle
      have h2 : (n : ℝ) ≤ Y ^ 2 := (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ Y ^ 2)).mp hle
      linarith only [h, h2]
    · intro h
      by_contra hle
      push Not at hle
      have h2 : (n : ℝ) ≤ Y ^ 2 := hle
      have h3 : n ≤ ⌊Y ^ 2⌋₊ := (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ Y ^ 2)).mpr h2
      omega
  have hF_split : ∀ n : ℕ, F n = Mid n + Tail n := by
    intro n
    dsimp [F, Mid, Tail, term]
    by_cases h1 : X0 < n
    · rw [if_pos h1]
      by_cases h2 : n ≤ Y2
      · have hmem : n ∈ Finset.Ioc X0 Y2 := Finset.mem_Ioc.mpr ⟨h1, h2⟩
        have hlt : ¬ Y2 < n := not_lt.mpr h2
        have hYlt : ¬ Y ^ 2 < (n : ℝ) := by rw [hiff n]; exact hlt
        simp [hmem, hYlt]
      · have h2' : Y2 < n := lt_of_not_ge h2
        have hmem : n ∉ Finset.Ioc X0 Y2 := by
          simp only [Finset.mem_Ioc]; omega
        have hYgt : Y ^ 2 < (n : ℝ) := (hiff n).mpr h2'
        simp [hmem, hYgt]
    · have hle : n ≤ X0 := le_of_not_gt h1
      have hmem : n ∉ Finset.Ioc X0 Y2 := by
        simp only [Finset.mem_Ioc]; omega
      have hlt : ¬ Y2 < n := by omega
      have hYlt : ¬ Y ^ 2 < (n : ℝ) := by rw [hiff n]; exact hlt
      simp [h1, hmem, hYlt]
  have hFsum : Summable F := detector_series_summable_k3q X0 Y hY ρ hρ
  have hMidsumm : Summable Mid :=
    summable_of_ne_finset_zero (s := Finset.Ioc X0 Y2) (by
      intro n hn
      dsimp [Mid]
      rw [if_neg hn])
  have htailsumm : Summable Tail := by
    have hsub : Summable (fun n : ℕ => F n - Mid n) := hFsum.sub hMidsumm
    refine hsub.congr (fun n => ?_)
    rw [hF_split n, add_sub_cancel_left]
  have htsum_eq : ∑' n : ℕ, F n = ∑' n : ℕ, Mid n + ∑' n : ℕ, Tail n := by
    calc ∑' n : ℕ, F n = ∑' n : ℕ, (Mid n + Tail n) := tsum_congr hF_split
      _ = ∑' n : ℕ, Mid n + ∑' n : ℕ, Tail n := hMidsumm.tsum_add htailsumm
  have hmid_tsum : ∑' n : ℕ, Mid n = ∑ n ∈ Finset.Ioc X0 Y2, term n := by
    rw [tsum_eq_sum (f := Mid) (s := Finset.Ioc X0 Y2) (by
      intro n hn
      dsimp [Mid]
      rw [if_neg hn])]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp [Mid]
    rw [if_pos hn]
  have hgoal : ∑' n : ℕ, F n =
      (∑ n ∈ Finset.Ioc X0 Y2, term n) + ∑' n : ℕ, Tail n := by
    rw [htsum_eq, hmid_tsum]
  simpa [F, Tail, term, b] using hgoal

set_option maxHeartbeats 8000000 in
theorem classII_sep_bound_k3q
    (B C_LV Kres Kser Kzt Cγint A₂ X Y M α σ T L : ℝ) (X0 Y2 : ℕ)
    (hB : 1 ≤ B) (hC_LV : 0 ≤ C_LV) (hM1 : 1 ≤ M) (hL1 : 1 ≤ L)
    (hX1 : 1 ≤ X) (hXY : X ≤ Y) (hY1 : 1 ≤ Y) (hY1000 : 1000 ≤ Y)
    (hX0 : 1 ≤ X0) (hX0le : (X0 : ℝ) ≤ X) (hX0Y2 : X0 < Y2)
    (hY2def : Y2 = ⌊Y ^ 2⌋₊)
    (hα0 : 1 / 2 ≤ α) (hαle : α ≤ 1) (hαlt1 : α < 1)
    (hσlo : (1 + α) / 2 < σ) (hσ1 : σ < 1) (hσ0 : 0 < σ)
    (hσgap : 1 / L ≤ σ - α)
    (hT2 : 2 ≤ T) (hLdef : L = Real.log T)
    (hM8 : ∀ s : ℂ, α ≤ s.re → |s.im| ≤ 8 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M)
    (hLV : ∀ (N : ℕ) (a : ℕ → ℂ) (P : Finset ℂ) (σ₀ δ T θ M : ℝ),
      1 ≤ N → 0 ≤ σ₀ → σ₀ ≤ 1 → 0 < δ → 2 ≤ T → 1 / 2 ≤ θ → θ ≤ 1 →
      (∀ s : ℂ, θ ≤ s.re → |s.im| ≤ 4 * T → 1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M) →
      (∀ s ∈ P, σ₀ ≤ s.re ∧ |s.im| ≤ T) →
      (∀ s ∈ P, ∀ s' ∈ P, s ≠ s' → δ ≤ |s.im - s'.im|) →
      (∑ s ∈ P, ‖∑ n ∈ Finset.Icc N (2 * N), a n * (n : ℂ) ^ (-s)‖ ^ (2 : ℕ)) ≤
        C_LV * (1 + δ⁻¹) * ((N : ℝ) + (P.card : ℝ) * M * (N : ℝ) ^ θ) *
          ∑ n ∈ Finset.Icc N (2 * N), ‖a n‖ ^ (2 : ℕ) * (n : ℝ) ^ (-2 * σ₀))
    (hcond2 : A₂ * M ^ (3 : ℕ) * X ^ (1 - α) * L ^ (4 : ℕ) ≤ Y ^ (2 * σ - 2 * α))
    (hA2large : 6 * C_LV * (1 / Real.log 2 + 3) ^ 2 * B ^ 2 /
        (Real.pi / (6 * (Cγint + 1))) ^ 2 ≤ A₂)
    (hKres1 : 1 ≤ Kres) (hKreslarge : 2 * Kzt + 2 ≤ Kres)
    (hKresb : ∀ (X : ℕ) (Y : ℝ) (ρ : ℂ) (N : ℝ),
      1 ≤ Y → 1 ≤ N → (X : ℝ) ≤ Y → Y ≤ Real.exp N →
      3 / 4 ≤ ρ.re → ρ.re < 1 → Kres * N ≤ |ρ.im| →
      ‖(∑ m ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-(1 : ℂ))) *
          (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ)‖ ≤ 1 / 6)
    (hKser1 : 1 ≤ Kser) (hKserY : Kser ≤ Y)
    (hKserb : ∀ (X : ℕ) (Y : ℝ) (ρ : ℂ),
      3 / 4 ≤ ρ.re → ρ.re < 1 → Kser ≤ Y →
      ‖∑' n : ℕ, if Y ^ 2 < (n : ℝ) then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ) else 0‖ ≤ 1 / 6)
    (hKzt1 : 1 ≤ Kzt)
    (hKztb : ∀ (X : ℕ) (α a ρim Y N Z : ℝ),
      1 ≤ X → 1 / 2 ≤ α → α < 1 → -(1 / 2) < a → a < 0 → 1 ≤ Y →
      1 ≤ N → 1 / (1 - α) ≤ N → 1 + |ρim| ≤ Real.exp N →
      (X : ℝ) ≤ Real.exp N → Kzt * N ≤ Z →
      ‖(1 / (2 * Real.pi) : ℝ) • ∫ t in Set.Ioi Z,
          riemannZeta ((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I) *
            (∑ m ∈ Finset.Icc 1 X,
              (ArithmeticFunction.moebius m : ℂ) *
                (m : ℂ) ^ (-(((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I)))) *
            (Y : ℂ) ^ (a + (t : ℂ) * I) * Complex.Gamma (a + (t : ℂ) * I)‖ ≤ 1 / 12 ∧
      ‖(1 / (2 * Real.pi) : ℝ) • ∫ t in Set.Iio (-Z),
          riemannZeta ((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I) *
            (∑ m ∈ Finset.Icc 1 X,
              (ArithmeticFunction.moebius m : ℂ) *
                (m : ℂ) ^ (-(((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I)))) *
            (Y : ℂ) ^ (a + (t : ℂ) * I) * Complex.Gamma (a + (t : ℂ) * I)‖ ≤ 1 / 12 ∧
      Integrable (fun t : ℝ =>
          riemannZeta ((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I) *
            (∑ m ∈ Finset.Icc 1 X,
              (ArithmeticFunction.moebius m : ℂ) *
                (m : ℂ) ^ (-(((α : ℂ) + ((ρim + t : ℝ) : ℂ) * I)))) *
            (Y : ℂ) ^ (a + (t : ℂ) * I) * Complex.Gamma (a + (t : ℂ) * I)))
    (hCγint0 : 0 ≤ Cγint)
    (hCγintb : ∀ (a Z L : ℝ), -(1 / 2 : ℝ) ≤ a → a < 0 →
      1 ≤ L → 1 / L ≤ -a → 0 ≤ Z →
      ∫ t in Set.Icc (-Z) Z, ‖Complex.Gamma (a + (t : ℂ) * I)‖ ≤ Cγint * L)
    (N Z : ℝ)
    (hN1 : 1 ≤ N) (h1αN : 1 / (1 - α) ≤ N)
    (hYexpN : Y ≤ Real.exp N) (hX0expN : (X0 : ℝ) ≤ Real.exp N)
    (hX0expBL : (X0 : ℝ) ≤ Real.exp (B * L))
    (h2TexpN : 2 * T ≤ Real.exp N)
    (hZdef : Z = Kzt * N) (hZT : Z ≤ T)
    (P : Finset ℂ)
    (hPzeros : ∀ ρ ∈ P, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T)
    (hPsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 4 * Z ≤ |x.im - y.im|)
    (hPhigh : ∀ ρ ∈ P, Kres * N ≤ |ρ.im|)
    (hPnot : ∀ ρ ∈ P, ‖∑ n ∈ Finset.Ioc X0 Y2,
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
          (Real.exp (-(n : ℝ) / Y) : ℂ)‖ < 1 / 4) :
    (P.card : ℝ) ≤
      (8 * C_LV * (1 / Real.log 2 + 3) ^ 3 * B ^ 3 /
          (Real.pi / (6 * (Cγint + 1))) ^ 2) *
        X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ (2 : ℕ) * L ^ (5 : ℕ) := by
  classical
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let J0 : ℕ := Nat.clog 2 X0 + 1
  let J2c : ℝ := 1 / Real.log 2 + 3
  have hJ2cpos : 0 < J2c := by
    dsimp [J2c]
    exact add_pos (one_div_pos.mpr hl2) (by norm_num)
  let c1 : ℝ := Real.pi / (6 * (Cγint + 1))
  have hCγ1pos : 0 < Cγint + 1 := by linarith only [hCγint0]
  have hc1pos : 0 < c1 := by
    dsimp [c1]
    exact div_pos Real.pi_pos (by positivity)
  let η : ℝ := c1 * Y ^ (σ - α) / (M * L)
  have hηpos : 0 < η := by
    dsimp [η]
    have hYpowpos : 0 < Y ^ (σ - α) := Real.rpow_pos_of_pos hYpos _
    exact div_pos (mul_pos hc1pos hYpowpos) (mul_pos hMpos hLpos)
  have hZ1 : 1 ≤ Z := by
    rw [hZdef]
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ Kzt * N := mul_le_mul hKzt1 hN1 (by norm_num) (by linarith only [hKzt1])
  have hZpos : 0 < Z := lt_of_lt_of_le zero_lt_one hZ1
  have hBL1 : 1 ≤ B * L := by nlinarith only [hB, hL1]
  have hdenpos : 0 < J2c * B * L := by
    exact mul_pos (mul_pos hJ2cpos hBpos) hLpos
  have hJle : ((J0 + 1 : ℕ) : ℝ) ≤ J2c * B * L := by
    have hclog := clog_add_one_le_k3q X0 hX0 B L hB hL1 hX0expBL
    have hJ0eq : ((J0 + 1 : ℕ) : ℝ) = ((Nat.clog 2 X0 + 1 : ℕ) : ℝ) + 1 := by
      dsimp [J0]; push_cast; ring
    calc ((J0 + 1 : ℕ) : ℝ) = ((Nat.clog 2 X0 + 1 : ℕ) : ℝ) + 1 := hJ0eq
      _ ≤ (1 / Real.log 2 + 2) * B * L + 1 := by linarith only [hclog]
      _ ≤ (1 / Real.log 2 + 2) * B * L + B * L := by linarith only [hBL1]
      _ = J2c * B * L := by dsimp [J2c]; ring
  -- step 1: for every high zero in P, find a nearby point t with large mollified sum
  have htexists : ∀ ρ ∈ P, ∃ t : ℝ, |t| ≤ Z ∧
      η ≤ ‖∑ m ∈ Finset.Icc 1 X0,
        (ArithmeticFunction.moebius m : ℂ) *
          (m : ℂ) ^ (-(((α : ℂ) + (((ρ.im + t : ℝ) : ℂ)) * I)))‖ := by
    intro ρ hρ
    obtain ⟨hρζ, hσρ, hρT⟩ := hPzeros ρ hρ
    have hρ1 : ρ.re < 1 := by
      by_contra hcon1
      push Not at hcon1
      exact riemannZeta_ne_zero_of_one_le_re hcon1 hρζ
    have hρgtα : α < ρ.re := by linarith only [hαlt1, hσlo, hσρ]
    have hρ34 : 3 / 4 ≤ ρ.re := by linarith only [hσlo, hα0, hσρ]
    have ha : α - ρ.re < 0 := by linarith only [hρgtα]
    have ha2 : -(1 / 2 : ℝ) < α - ρ.re := by linarith only [hα0, hρ1]
    let a : ℝ := α - ρ.re
    have ha0 : a < 0 := by dsimp [a]; linarith only [ha]
    have ha1 : -(1 / 2 : ℝ) < a := by dsimp [a]; linarith only [hα0, hρ1]
    have h1L : 1 / L ≤ -a := by dsimp [a]; linarith only [hσgap, hσρ]
    have hNrho : 1 + |ρ.im| ≤ Real.exp N := by
      have h1 : |ρ.im| ≤ T := hρT
      linarith only [hT2, h2TexpN, h1]
    let Mpoly (s : ℂ) : ℂ := ∑ m ∈ Finset.Icc 1 X0,
      (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)
    let Fv (t : ℝ) : ℂ :=
      riemannZeta ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I) *
        (∑ m ∈ Finset.Icc 1 X0,
          (ArithmeticFunction.moebius m : ℂ) *
            (m : ℂ) ^ (-(((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)))) *
        (Y : ℂ) ^ (a + (t : ℂ) * I) * Complex.Gamma (a + (t : ℂ) * I)
    have hZtail := hKztb X0 α a ρ.im Y N Z hX0 hα0 hαlt1 ha1 ha0 hY1 hN1 h1αN
      hNrho hX0expN (by rw [hZdef])
    obtain ⟨hIoi_small, hIio_small, hintF⟩ := hZtail
    have hintF' : Integrable Fv := by simpa [Fv] using hintF
    have hMzone : ∀ t : ℝ, |t| ≤ Z →
        ‖riemannZeta ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)‖ ≤ M := by
      intro t ht
      have him_ub : |ρ.im + t| ≤ 8 * T := by
        have h1 : |ρ.im + t| ≤ |ρ.im| + |t| := abs_add_le _ _
        linarith only [hρT, ht, hZT, hT2, h1]
      have him_lb : 3 ≤ |ρ.im + t| := by
        have htri : |ρ.im| ≤ |ρ.im + t| + |t| := by
          have h := abs_add_le (ρ.im + t) (-t)
          simpa [abs_neg, add_assoc] using h
        have hKN : Kres * N ≤ |ρ.im| := hPhigh ρ hρ
        have h3 : 3 ≤ Kres * N - Z := by
          rw [hZdef]
          have hKr : 3 ≤ Kres - Kzt := by linarith only [hKreslarge, hKzt1]
          have hmul : 3 ≤ (Kres - Kzt) * N := by
            nlinarith only [hKr, hN1]
          have heq : Kres * N - Kzt * N = (Kres - Kzt) * N := by ring
          linarith only [hmul, heq]
        linarith only [hKN, h3, htri, ht]
      have hdist : 1 ≤ ‖((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I) - 1‖ := by
        have h := Complex.abs_im_le_norm (((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I) - 1)
        have him : (((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I) - 1).im = ρ.im + t := by simp
        rw [him] at h
        linarith only [h, him_lb]
      have him_ub' : |((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I).im| ≤ 8 * T := by
        simpa using him_ub
      exact hM8 _ (by simp) him_ub' hdist
    have hres_small : ‖(∑ m ∈ Finset.Icc 1 X0,
          (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-(1 : ℂ))) *
          (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ)‖ ≤ 1 / 6 :=
      hKresb X0 Y ρ N hY1 hN1 (hX0le.trans hXY) hYexpN hρ34 hρ1 (hPhigh ρ hρ)
    have htail_small : ‖∑' n : ℕ, if Y ^ 2 < (n : ℝ) then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ) else 0‖ ≤ 1 / 6 :=
      hKserb X0 Y ρ hρ34 hρ1 hKserY
    let mid : ℂ := ∑ n ∈ Finset.Ioc X0 Y2,
      (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
        (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
        (Real.exp (-(n : ℝ) / Y) : ℂ)
    let tail : ℂ := ∑' n : ℕ, if Y ^ 2 < (n : ℝ) then
      (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
        (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
        (Real.exp (-(n : ℝ) / Y) : ℂ) else 0
    have hmid_small : ‖mid‖ < 1 / 4 := hPnot ρ hρ
    have htail_small' : ‖tail‖ ≤ 1 / 6 := htail_small
    let residue : ℂ := (∑ m ∈ Finset.Icc 1 X0,
      (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-(1 : ℂ))) *
      (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ)
    have hres_small' : ‖residue‖ ≤ 1 / 6 := hres_small
    let Vint : ℂ := VerticalIntegral' (fun w => riemannZeta (ρ + w) *
      Mpoly (ρ + w) * (Y : ℂ) ^ w * Complex.Gamma w) a
    have hid : (Real.exp (-1 / Y) : ℂ) + (∑' n : ℕ, if X0 < n then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ) else 0) =
        Vint + residue := by
      have h0 := detector_identity_k3q X0 hX0 Y hYpos ρ hρζ α hα0 hαlt1 hρgtα hρ1
      dsimp only at h0
      simpa [Mpoly, Vint, residue, a] using h0
    have hsplit := detector_tail_split_k3q X0 Y2 Y hYpos hX0Y2 hY2def ρ (by linarith only [hρ34])
    have hfull : (∑' n : ℕ, if X0 < n then
        (∑ d ∈ n.divisors.filter (fun d => d ≤ X0),
          (ArithmeticFunction.moebius d : ℂ)) * (n : ℂ) ^ (-ρ) *
            (Real.exp (-(n : ℝ) / Y) : ℂ) else 0) = mid + tail := by
      simpa [mid, tail] using hsplit
    have hexpr : (Real.exp (-1 / Y) : ℂ) = Vint + residue - mid - tail := by
      have h1 : (Real.exp (-1 / Y) : ℂ) + (mid + tail) = Vint + residue := by
        rw [hfull] at hid
        exact hid
      linear_combination h1
    have hV_lower : (1 / 3 : ℝ) ≤ ‖Vint‖ := by
      have hexp_ge : (999 / 1000 : ℝ) ≤ Real.exp (-1 / Y) := by
        have h := Real.add_one_le_exp (-1 / Y)
        have h' : (1 : ℝ) - 1 / Y ≤ Real.exp (-1 / Y) := by
          calc (1 : ℝ) - 1 / Y = -1 / Y + 1 := by ring
            _ ≤ Real.exp (-1 / Y) := h
        have hinv : 1 / Y ≤ 1 / 1000 := by
          rw [div_le_div_iff₀ hYpos (by norm_num)]
          linarith only [hY1000]
        have h2 : (999 / 1000 : ℝ) ≤ 1 - 1 / Y := by linarith only [hinv]
        exact h2.trans h'
      have htri : Real.exp (-1 / Y) ≤ ‖Vint‖ + ‖residue‖ + ‖mid‖ + ‖tail‖ := by
        have hn : ‖(Real.exp (-1 / Y) : ℂ)‖ = Real.exp (-1 / Y) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        calc Real.exp (-1 / Y) = ‖(Real.exp (-1 / Y) : ℂ)‖ := hn.symm
          _ = ‖Vint + residue - mid - tail‖ := by rw [hexpr]
          _ ≤ ‖Vint + residue - mid‖ + ‖tail‖ := norm_sub_le _ _
          _ ≤ (‖Vint + residue‖ + ‖mid‖) + ‖tail‖ := by
              linarith only [norm_sub_le (Vint + residue) mid]
          _ ≤ ((‖Vint‖ + ‖residue‖) + ‖mid‖) + ‖tail‖ := by
              linarith only [norm_add_le Vint residue]
      linarith only [hexp_ge, htri, hres_small', hmid_small, htail_small']
    have hVeq : Vint = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, Fv t := by
      change VerticalIntegral' (fun w => riemannZeta (ρ + w) * Mpoly (ρ + w) *
        (Y : ℂ) ^ w * Complex.Gamma w) a = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, Fv t
      rw [verticalIntegral'_eq_real_smul_integral_k3q]
      congr 1
      apply MeasureTheory.integral_congr_ae
      filter_upwards with t
      have harg : ρ + ((a : ℂ) + (t : ℂ) * I) =
          (α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [a] <;> ring
      dsimp [Fv, Mpoly]
      rw [harg]
    have hIio_add := intervalIntegral.integral_Iio_add_Ici (b := -Z) (f := Fv) hintF'.integrableOn hintF'.integrableOn
    have hIci_split : ∫ t in Set.Ici (-Z), Fv t =
        (∫ t in Set.Icc (-Z) Z, Fv t) + (∫ t in Set.Ioi Z, Fv t) := by
      have hdisj : Disjoint (Set.Icc (-Z) Z) (Set.Ioi Z) := by
        rw [Set.disjoint_left]
        intro x hx hx2
        simp only [Set.mem_Icc, Set.mem_Ioi] at hx hx2
        linarith only [hx.2, hx2]
      have hunion : Set.Icc (-Z) Z ∪ Set.Ioi Z = Set.Ici (-Z) := by
        ext x
        simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ici]
        constructor
        · rintro (⟨h1, _⟩ | h2) <;> first | exact h1 | linarith only [h2, hZpos]
        · intro h
          by_cases hx : x ≤ Z
          · left; exact ⟨h, hx⟩
          · right; exact lt_of_not_ge hx
      rw [← hunion]
      exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        hintF'.integrableOn hintF'.integrableOn
    have hsplit_int : (∫ t : ℝ, Fv t) =
        (∫ t in Set.Iio (-Z), Fv t) + (∫ t in Set.Icc (-Z) Z, Fv t) +
          (∫ t in Set.Ioi Z, Fv t) := by
      rw [← hIio_add, hIci_split]
      exact (add_assoc _ _ _).symm
    let Tlo : ℂ := (1 / (2 * Real.pi) : ℝ) • ∫ t in Set.Iio (-Z), Fv t
    let Tmid : ℂ := (1 / (2 * Real.pi) : ℝ) • ∫ t in Set.Icc (-Z) Z, Fv t
    let Thi : ℂ := (1 / (2 * Real.pi) : ℝ) • ∫ t in Set.Ioi Z, Fv t
    have hVsum : Vint = Tlo + Tmid + Thi := by
      rw [hVeq, hsplit_int]
      dsimp [Tlo, Tmid, Thi]
      rw [mul_add, mul_add]
    have hTlo_norm : ‖Tlo‖ ≤ 1 / 12 := by simpa [Tlo, Fv] using hIio_small
    have hThi_norm : ‖Thi‖ ≤ 1 / 12 := by simpa [Thi, Fv] using hIoi_small
    have hTmid_lower : (1 / 6 : ℝ) ≤ ‖Tmid‖ := by
      have htri : ‖Vint‖ ≤ ‖Tmid‖ + (‖Tlo‖ + ‖Thi‖) := by
        rw [hVsum]
        calc ‖Tlo + Tmid + Thi‖ = ‖Tmid + (Tlo + Thi)‖ := by
              congr 1; abel
          _ ≤ ‖Tmid‖ + ‖Tlo + Thi‖ := norm_add_le _ _
          _ ≤ ‖Tmid‖ + (‖Tlo‖ + ‖Thi‖) := by
              linarith only [norm_add_le Tlo Thi]
      linarith only [hV_lower, htri, hTlo_norm, hThi_norm]
    have hMpoly_diff : Differentiable ℂ Mpoly := mobius_polynomial_differentiable_k3q X0
    have hpoly_cont : Continuous (fun t : ℝ => ‖Mpoly ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)‖) := by
      have harg : Continuous (fun t : ℝ => (α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I) := by fun_prop
      have hcomp : Continuous (fun t : ℝ => Mpoly ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)) :=
        hMpoly_diff.continuous.comp harg
      exact hcomp.norm
    have hneIcc : (Set.Icc (-Z) Z).Nonempty := ⟨0, by constructor <;> linarith only [hZ1]⟩
    obtain ⟨t0, ht0mem, ht0max⟩ := isCompact_Icc.exists_isMaxOn hneIcc hpoly_cont.continuousOn
    let S : ℝ := ‖Mpoly ((α : ℂ) + ((ρ.im + t0 : ℝ) : ℂ) * I)‖
    have hS0 : 0 ≤ S := norm_nonneg _
    have hSbound : ∀ t ∈ Set.Icc (-Z) Z,
        ‖Mpoly ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)‖ ≤ S := by
      intro t ht
      exact (Filter.eventually_principal.mp ht0max) t ht
    have hgamma_cont : ContinuousOn (fun t : ℝ => ‖Complex.Gamma (a + (t : ℂ) * I)‖)
        (Set.Icc (-Z) Z) := by
      apply ContinuousOn.norm
      intro t ht
      have hne : a + (t : ℂ) * I ≠ 0 := by
        intro h0
        have hre := congrArg Complex.re h0
        simp at hre
        linarith only [hre, ha0]
      have hdiff : DifferentiableAt ℂ Complex.Gamma (a + (t : ℂ) * I) := by
        apply Complex.differentiableAt_Gamma
        intro n hn
        have hre := congrArg Complex.re hn
        simp at hre
        rcases n with _ | n
        · norm_num at hre; linarith only [hre, ha0]
        · have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
          linarith only [hre, hn1, ha1]
      have harg : ContinuousAt (fun u : ℝ => a + (u : ℂ) * I) t := by fun_prop
      exact (hdiff.continuousAt.comp (f := fun u : ℝ => a + (u : ℂ) * I) (x := t) harg).continuousWithinAt
    have hFpoint : ∀ t ∈ Set.Icc (-Z) Z,
        ‖Fv t‖ ≤ M * S * Y ^ a * ‖Complex.Gamma (a + (t : ℂ) * I)‖ := by
      intro t ht
      have htabs : |t| ≤ Z := abs_le.mpr ht
      dsimp [Fv]
      simp only [norm_mul]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hYpos]
      have hre : (a + (t : ℂ) * I).re = a := by simp
      rw [hre]
      have hM' := hMzone t htabs
      have hS' := hSbound t ht
      have h1 : ‖riemannZeta ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)‖ *
            ‖Mpoly ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)‖ ≤ M * S :=
        mul_le_mul hM' hS' (norm_nonneg _) (by linarith only [hM1])
      have hYpow0 : 0 ≤ Y ^ a := Real.rpow_nonneg hYpos.le _
      calc ‖riemannZeta ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)‖ *
            ‖Mpoly ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)‖ * Y ^ a *
            ‖Complex.Gamma (a + (t : ℂ) * I)‖
          = (‖riemannZeta ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)‖ *
              ‖Mpoly ((α : ℂ) + ((ρ.im + t : ℝ) : ℂ) * I)‖) * Y ^ a *
              ‖Complex.Gamma (a + (t : ℂ) * I)‖ := by ring
        _ ≤ (M * S) * Y ^ a * ‖Complex.Gamma (a + (t : ℂ) * I)‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right h1 hYpow0
        _ = M * S * Y ^ a * ‖Complex.Gamma (a + (t : ℂ) * I)‖ := by ring
    have hInt_le : ∫ t in Set.Icc (-Z) Z, ‖Fv t‖ ≤
        ∫ t in Set.Icc (-Z) Z, (M * S * Y ^ a) * ‖Complex.Gamma (a + (t : ℂ) * I)‖ := by
      apply MeasureTheory.setIntegral_mono_on
      · exact hintF'.integrableOn.norm
      · exact (hgamma_cont.integrableOn_compact isCompact_Icc).const_mul _
      · exact measurableSet_Icc
      · exact hFpoint
    have hgamma_int_le : ∫ t in Set.Icc (-Z) Z, ‖Complex.Gamma (a + (t : ℂ) * I)‖ ≤
        Cγint * L := hCγintb a Z L (by linarith only [hα0, hρ1]) ha0 hL1 h1L hZpos.le
    have hInt_upper : ∫ t in Set.Icc (-Z) Z, ‖Fv t‖ ≤ (M * S * Y ^ a) * (Cγint * L) := by
      have h1 : ∫ t in Set.Icc (-Z) Z, (M * S * Y ^ a) * ‖Complex.Gamma (a + (t : ℂ) * I)‖ =
          (M * S * Y ^ a) * ∫ t in Set.Icc (-Z) Z, ‖Complex.Gamma (a + (t : ℂ) * I)‖ := by
        rw [MeasureTheory.integral_const_mul]
      rw [h1] at hInt_le
      have hnon : 0 ≤ M * S * Y ^ a :=
        mul_nonneg (mul_nonneg (le_of_lt hMpos) hS0) (Real.rpow_nonneg hYpos.le _)
      exact hInt_le.trans (mul_le_mul_of_nonneg_left hgamma_int_le hnon)
    have hTmid_upper : ‖Tmid‖ ≤ (1 / (2 * Real.pi)) * ((M * S * Y ^ a) * (Cγint * L)) := by
      dsimp [Tmid]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : ‖∫ t in Set.Icc (-Z) Z, Fv t‖ ≤ ∫ t in Set.Icc (-Z) Z, ‖Fv t‖ :=
        norm_integral_le_integral_norm _
      calc (1 / (2 * Real.pi)) * ‖∫ t in Set.Icc (-Z) Z, Fv t‖
          ≤ (1 / (2 * Real.pi)) * ∫ t in Set.Icc (-Z) Z, ‖Fv t‖ :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (1 / (2 * Real.pi)) * ((M * S * Y ^ a) * (Cγint * L)) :=
            mul_le_mul_of_nonneg_left hInt_upper (by positivity)
    have hS_lower_rho : c1 * Y ^ (ρ.re - α) / (M * L) ≤ S := by
      have h1 : (1 / 6 : ℝ) ≤ (1 / (2 * Real.pi)) * ((M * S * Y ^ a) * (Cγint * L)) :=
        hTmid_lower.trans hTmid_upper
      have h2 : Real.pi / 3 ≤ (M * S * Y ^ a) * (Cγint * L) := by
        have hpi2 : 0 < 2 * Real.pi := by positivity
        have := mul_le_mul_of_nonneg_left h1 hpi2.le
        have hcalc : (2 * Real.pi) * ((1 / (2 * Real.pi)) * ((M * S * Y ^ a) * (Cγint * L))) =
            (M * S * Y ^ a) * (Cγint * L) := by
          field_simp [Real.pi_ne_zero]
        rw [hcalc] at this
        have hleft : (2 * Real.pi) * (1 / 6) = Real.pi / 3 := by ring
        linarith only [this, hleft]
      have h2b : Real.pi / 3 ≤ (M * S * Y ^ a) * ((Cγint + 1) * L) := by
        have hle : (M * S * Y ^ a) * (Cγint * L) ≤ (M * S * Y ^ a) * ((Cγint + 1) * L) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg (le_of_lt hMpos) hS0) (Real.rpow_nonneg hYpos.le _))
          nlinarith only [hCγint0, hL1]
        linarith only [h2, hle]
      have hApos : 0 < M * Y ^ a * (Cγint + 1) * L := by
        have hYpowpos : 0 < Y ^ a := Real.rpow_pos_of_pos hYpos _
        positivity
      have hS1 : (Real.pi / 3) / (M * Y ^ a * (Cγint + 1) * L) ≤ S := by
        rw [div_le_iff₀ hApos]
        have heq : (M * S * Y ^ a) * ((Cγint + 1) * L) =
            S * (M * Y ^ a * (Cγint + 1) * L) := by ring
        rw [heq] at h2b
        exact h2b
      have ha_neg : ρ.re - α = -a := by dsimp [a]; ring
      have hYpow_neg : Y ^ (ρ.re - α) = (Y ^ a)⁻¹ := by
        rw [ha_neg]
        exact Real.rpow_neg hYpos.le a
      have htwo : (Real.pi / 3) / (M * Y ^ a * (Cγint + 1) * L) =
          2 * (c1 * Y ^ (ρ.re - α) / (M * L)) := by
        rw [hYpow_neg]
        dsimp [c1]
        have hYa_ne : Y ^ a ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hYpos a)
        have hC1ne : Cγint + 1 ≠ 0 := ne_of_gt hCγ1pos
        have hMne : M ≠ 0 := ne_of_gt hMpos
        have hLne : L ≠ 0 := ne_of_gt hLpos
        field_simp [hYa_ne, hC1ne, hMne, hLne, Real.pi_ne_zero]
        ring
      have hle2 : c1 * Y ^ (ρ.re - α) / (M * L) ≤
          (Real.pi / 3) / (M * Y ^ a * (Cγint + 1) * L) := by
        rw [htwo]
        have hnonneg : 0 ≤ c1 * Y ^ (ρ.re - α) / (M * L) := by positivity
        linarith only [hnonneg]
      exact hle2.trans hS1
    have hS_sigma : η ≤ S := by
      have hpow_le : Y ^ (σ - α) ≤ Y ^ (ρ.re - α) :=
        Real.rpow_le_rpow_of_exponent_le hY1 (by linarith only [hσρ])
      have hcoef_nonneg : 0 ≤ c1 / (M * L) := by positivity
      calc η = c1 * Y ^ (σ - α) / (M * L) := rfl
        _ = (c1 / (M * L)) * Y ^ (σ - α) := by ring
        _ ≤ (c1 / (M * L)) * Y ^ (ρ.re - α) :=
            mul_le_mul_of_nonneg_left hpow_le hcoef_nonneg
        _ = c1 * Y ^ (ρ.re - α) / (M * L) := by ring
        _ ≤ S := hS_lower_rho
    refine ⟨t0, abs_le.mpr ht0mem, ?_⟩
    simpa [S, Mpoly] using hS_sigma
  let tfun : ℂ → ℝ := fun ρ => if hρ : ρ ∈ P then (htexists ρ hρ).choose else 0
  have htfun : ∀ (ρ : ℂ) (hρ : ρ ∈ P), |tfun ρ| ≤ Z ∧
      η ≤ ‖∑ m ∈ Finset.Icc 1 X0,
        (ArithmeticFunction.moebius m : ℂ) *
          (m : ℂ) ^ (-(((α : ℂ) + (((ρ.im + tfun ρ : ℝ) : ℂ)) * I)))‖ := by
    intro ρ hρ
    dsimp [tfun]
    rw [dif_pos hρ]
    exact (htexists ρ hρ).choose_spec
  let zfun : ℂ → ℂ := fun ρ => (α : ℂ) + ((ρ.im + tfun ρ : ℝ) : ℂ) * I
  have hper : ∀ ρ ∈ P, ∃ j : ℕ, j < J0 + 1 ∧ 2 ^ (j - 1) ≤ X0 ∧
      η / (((J0 + 1 : ℕ) : ℝ)) ≤
        ‖∑ n ∈ Finset.Icc (2 ^ (j - 1)) (2 * 2 ^ (j - 1)),
          (if j = 0 then (if n = 1 then (1 : ℂ) else 0)
           else if 2 ^ (j - 1) < n ∧ n ≤ X0 ∧ n ≤ 2 * 2 ^ (j - 1) then
             (ArithmeticFunction.moebius n : ℂ) else 0) * (n : ℂ) ^ (-(zfun ρ))‖ := by
    intro ρ hρ
    have hlow := (htfun ρ hρ).2
    have hb := mobius_poly_dyadic_block_k3q X0 hX0 (zfun ρ) η hηpos
      (by simpa [zfun] using hlow)
    dsimp only at hb
    obtain ⟨j, hjlt, V, a, hV1, hVX, hVeq, haeq, -, -, hlow'⟩ := hb
    rw [hVeq] at haeq hlow'
    refine ⟨j, by simpa [J0] using hjlt, by simpa [hVeq] using hVX, ?_⟩
    have hcongr : ∑ n ∈ Finset.Icc (2 ^ (j - 1)) (2 * 2 ^ (j - 1)),
          a n * (n : ℂ) ^ (-(zfun ρ)) =
        ∑ n ∈ Finset.Icc (2 ^ (j - 1)) (2 * 2 ^ (j - 1)),
          (if j = 0 then (if n = 1 then (1 : ℂ) else 0)
           else if 2 ^ (j - 1) < n ∧ n ≤ X0 ∧ n ≤ 2 * 2 ^ (j - 1) then
             (ArithmeticFunction.moebius n : ℂ) else 0) * (n : ℂ) ^ (-(zfun ρ)) := by
      apply Finset.sum_congr rfl
      intro n _
      rw [haeq n]
    rw [hcongr] at hlow'
    simpa [J0] using hlow'
  let jfun : ℂ → ℕ := fun ρ => if hρ : ρ ∈ P then (hper ρ hρ).choose else 0
  have hjfun : ∀ (ρ : ℂ) (hρ : ρ ∈ P), jfun ρ < J0 + 1 ∧
      2 ^ (jfun ρ - 1) ≤ X0 ∧
      η / (((J0 + 1 : ℕ) : ℝ)) ≤
        ‖∑ n ∈ Finset.Icc (2 ^ (jfun ρ - 1)) (2 * 2 ^ (jfun ρ - 1)),
          (if jfun ρ = 0 then (if n = 1 then (1 : ℂ) else 0)
           else if 2 ^ (jfun ρ - 1) < n ∧ n ≤ X0 ∧ n ≤ 2 * 2 ^ (jfun ρ - 1) then
             (ArithmeticFunction.moebius n : ℂ) else 0) * (n : ℂ) ^ (-(zfun ρ))‖ := by
    intro ρ hρ
    have hchoose : jfun ρ = (hper ρ hρ).choose := by
      dsimp [jfun]
      exact dif_pos hρ
    rw [hchoose]
    exact (hper ρ hρ).choose_spec
  have hfiber : ∀ j ∈ Finset.range (J0 + 1),
      ((P.filter (fun ρ => jfun ρ = j)).card : ℝ) ≤
        (6 * C_LV * J2c ^ 2 * B ^ 2 / c1 ^ 2) *
          X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ (2 : ℕ) * L ^ (4 : ℕ) := by
    intro j hj
    let Pj : Finset ℂ := P.filter (fun ρ => jfun ρ = j)
    have hjlt : j < J0 + 1 := Finset.mem_range.mp hj
    by_cases hne : Pj.Nonempty
    · obtain ⟨ρ0, hρ0Pj⟩ := hne
      have hρ0P : ρ0 ∈ P := (Finset.mem_filter.mp hρ0Pj).1
      have hj0 : jfun ρ0 = j := (Finset.mem_filter.mp hρ0Pj).2
      let Vj : ℕ := 2 ^ (j - 1)
      have hVj1 : 1 ≤ Vj := by dsimp [Vj]; exact Nat.one_le_pow (j - 1) 2 (by norm_num)
      have hVjX0 : Vj ≤ X0 := by
        have h := (hjfun ρ0 hρ0P).2.1
        rw [hj0] at h
        exact h
      have hVjpos : 0 < (Vj : ℝ) := by exact_mod_cast hVj1
      let aj : ℕ → ℂ := fun n =>
        if j = 0 then (if n = 1 then (1 : ℂ) else 0)
        else if Vj < n ∧ n ≤ X0 ∧ n ≤ 2 * Vj then (ArithmeticFunction.moebius n : ℂ) else 0
      let zmap : ℂ → ℂ := fun ρ => zfun ρ
      let Pset : Finset ℂ := Pj.image zmap
      have hinj : Set.InjOn zmap (Pj : Set ℂ) := by
        intro x hx y hy hxy
        by_contra hne'
        have hxP : x ∈ P := (Finset.mem_filter.mp hx).1
        have hyP : y ∈ P := (Finset.mem_filter.mp hy).1
        have hsep := hPsep x hxP y hyP hne'
        have hxim := congrArg Complex.im hxy
        dsimp [zmap, zfun] at hxim
        simp at hxim
        have htx : |tfun x| ≤ Z := (htfun x hxP).1
        have hty : |tfun y| ≤ Z := (htfun y hyP).1
        have hdiff : x.im - y.im = tfun y - tfun x := by linarith only [hxim]
        have hbound : |x.im - y.im| ≤ 2 * Z := by
          rw [hdiff]
          calc |tfun y - tfun x| ≤ |tfun y| + |tfun x| := by
                simpa [sub_eq_add_neg, abs_neg] using abs_add_le (tfun y) (-tfun x)
            _ ≤ Z + Z := add_le_add hty htx
            _ = 2 * Z := by ring
        linarith only [hsep, hbound, hZpos]
      have hcard_img : Pset.card = Pj.card := Finset.card_image_of_injOn hinj
      have hPgeo : ∀ s ∈ Pset, α ≤ s.re ∧ |s.im| ≤ 2 * T := by
        intro s hs
        change s ∈ Pj.image zmap at hs
        rw [Finset.mem_image] at hs
        obtain ⟨ρ, hρPj, rfl⟩ := hs
        constructor
        · dsimp [zmap, zfun]; simp
        · have hρP : ρ ∈ P := (Finset.mem_filter.mp hρPj).1
          have hρT := (hPzeros ρ hρP).2.2
          have htZ := (htfun ρ hρP).1
          dsimp [zmap, zfun]; simp
          have h1 : |ρ.im + tfun ρ| ≤ |ρ.im| + |tfun ρ| := abs_add_le _ _
          linarith only [h1, hρT, htZ, hZT]
      have hPsepPts : ∀ s ∈ Pset, ∀ s' ∈ Pset, s ≠ s' → 2 * Z ≤ |s.im - s'.im| := by
        intro s hs s' hs' hss'
        change s ∈ Pj.image zmap at hs
        change s' ∈ Pj.image zmap at hs'
        rw [Finset.mem_image] at hs hs'
        obtain ⟨x, hxPj, rfl⟩ := hs
        obtain ⟨y, hyPj, rfl⟩ := hs'
        have hxy : x ≠ y := by
          intro h; apply hss'; subst h; rfl
        have hxP : x ∈ P := (Finset.mem_filter.mp hxPj).1
        have hyP : y ∈ P := (Finset.mem_filter.mp hyPj).1
        have hsep := hPsep x hxP y hyP hxy
        have htx := (htfun x hxP).1
        have hty := (htfun y hyP).1
        have htb : |tfun x - tfun y| ≤ 2 * Z := by
          calc |tfun x - tfun y| ≤ |tfun x| + |tfun y| := by
                simpa [sub_eq_add_neg, abs_neg] using abs_add_le (tfun x) (-tfun y)
            _ ≤ Z + Z := add_le_add htx hty
            _ = 2 * Z := by ring
        have htri : |x.im - y.im| ≤
            |(x.im + tfun x) - (y.im + tfun y)| + |tfun x - tfun y| := by
          have h := abs_add_le ((x.im + tfun x) - (y.im + tfun y)) (tfun y - tfun x)
          have heq : ((x.im + tfun x) - (y.im + tfun y)) + (tfun y - tfun x) =
              x.im - y.im := by ring
          rw [heq] at h
          rw [abs_sub_comm (tfun y) (tfun x)] at h
          exact h
        have htarget : 2 * Z ≤ |(x.im + tfun x) - (y.im + tfun y)| := by linarith only [hsep, htri, htb]
        simpa [zmap, zfun] using htarget
      have hM8'' : ∀ s : ℂ, α ≤ s.re → |s.im| ≤ 4 * (2 * T) →
          1 ≤ ‖s - 1‖ → ‖riemannZeta s‖ ≤ M := by
        intro s h1 h2 h3
        exact hM8 s h1 (by linarith only [h2]) h3
      have hδpos : 0 < 2 * Z := by linarith only [hZpos]
      have hT8 : 2 ≤ 2 * T := by linarith only [hT2]
      have hLVapp := hLV Vj aj Pset α (2 * Z) (2 * T) α M hVj1
        (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) hα0) hαle hδpos hT8 hα0 hαle
        hM8'' hPgeo hPsepPts
      let den : ℝ := J2c * B * L
      have hdenpos' : 0 < den := by dsimp [den]; exact hdenpos
      have hperlower : ∀ ρ ∈ Pj, η / den ≤ ‖∑ n ∈ Finset.Icc Vj (2 * Vj),
          aj n * (n : ℂ) ^ (-(zfun ρ))‖ := by
        intro ρ hρ
        have hρP : ρ ∈ P := (Finset.mem_filter.mp hρ).1
        have hρj : jfun ρ = j := (Finset.mem_filter.mp hρ).2
        have hlowj := (hjfun ρ hρP).2.2
        rw [hρj] at hlowj
        have hlowj' : η / (((J0 + 1 : ℕ) : ℝ)) ≤
            ‖∑ n ∈ Finset.Icc Vj (2 * Vj), aj n * (n : ℂ) ^ (-(zfun ρ))‖ := by
          simpa [Vj, aj] using hlowj
        have hle_denom : η / den ≤ η / (((J0 + 1 : ℕ) : ℝ)) := by
          have hpos1 : 0 < (((J0 + 1 : ℕ) : ℝ)) := by positivity
          have hdenle : (((J0 + 1 : ℕ) : ℝ)) ≤ den := by simpa [den] using hJle
          rw [div_le_div_iff₀ hdenpos' hpos1]
          nlinarith only [hηpos, hdenle]
        exact hle_denom.trans hlowj'
      have hsum_img : ∑ s ∈ Pset, ‖∑ n ∈ Finset.Icc Vj (2 * Vj), aj n * (n : ℂ) ^ (-s)‖ ^ 2 =
          ∑ ρ ∈ Pj, ‖∑ n ∈ Finset.Icc Vj (2 * Vj), aj n * (n : ℂ) ^ (-(zfun ρ))‖ ^ 2 := by
        dsimp [Pset, zmap]
        rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      have hLower : (Pj.card : ℝ) * (η / den) ^ 2 ≤
          ∑ s ∈ Pset, ‖∑ n ∈ Finset.Icc Vj (2 * Vj), aj n * (n : ℂ) ^ (-s)‖ ^ 2 := by
        rw [hsum_img]
        calc (Pj.card : ℝ) * (η / den) ^ 2
            = ∑ _ρ ∈ Pj, (η / den) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ ρ ∈ Pj, ‖∑ n ∈ Finset.Icc Vj (2 * Vj), aj n * (n : ℂ) ^ (-(zfun ρ))‖ ^ 2 := by
              apply Finset.sum_le_sum
              intro ρ hρ
              have hlow := hperlower ρ hρ
              have hsq := pow_le_pow_left₀ (by positivity) hlow 2
              simpa [div_pow] using hsq
      let E : ℝ := ∑ n ∈ Finset.Icc Vj (2 * Vj), ‖aj n‖ ^ 2 * (n : ℝ) ^ (-2 * α)
      have hEbound : E ≤ 2 * (Vj : ℝ) ^ (1 - 2 * α) := by
        have hterm : ∀ n ∈ Finset.Icc Vj (2 * Vj),
            ‖aj n‖ ^ 2 * (n : ℝ) ^ (-2 * α) ≤ (Vj : ℝ) ^ (-2 * α) := by
          intro n hn
          simp only [Finset.mem_Icc] at hn
          have hna : ‖aj n‖ ^ 2 ≤ 1 := by
            have hle1 : ‖aj n‖ ≤ 1 := by
              dsimp [aj]
              split_ifs with h1 h2
              · simp
              · simp
              · rw [Complex.norm_intCast, ← Int.cast_abs]
                exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
              · simp
            nlinarith only [hle1, norm_nonneg (aj n)]
          have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hVjle : (Vj : ℝ) ≤ n := by exact_mod_cast hn.1
          have hpow : (n : ℝ) ^ (-2 * α) ≤ (Vj : ℝ) ^ (-2 * α) :=
            Real.rpow_le_rpow_of_nonpos hVjpos hVjle (by linarith only [hα0])
          calc ‖aj n‖ ^ 2 * (n : ℝ) ^ (-2 * α) ≤ 1 * (n : ℝ) ^ (-2 * α) :=
                mul_le_mul_of_nonneg_right hna (Real.rpow_nonneg hnpos.le _)
            _ ≤ 1 * (Vj : ℝ) ^ (-2 * α) :=
                mul_le_mul_of_nonneg_left hpow zero_le_one
            _ = (Vj : ℝ) ^ (-2 * α) := one_mul _
        calc E = ∑ n ∈ Finset.Icc Vj (2 * Vj), ‖aj n‖ ^ 2 * (n : ℝ) ^ (-2 * α) := rfl
          _ ≤ ∑ _n ∈ Finset.Icc Vj (2 * Vj), (Vj : ℝ) ^ (-2 * α) :=
              Finset.sum_le_sum hterm
          _ = ((Finset.Icc Vj (2 * Vj)).card : ℝ) * (Vj : ℝ) ^ (-2 * α) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (Vj : ℝ)) * (Vj : ℝ) ^ (-2 * α) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hVjpos.le _)
              have hcard : (Finset.Icc Vj (2 * Vj)).card = Vj + 1 := by
                rw [Nat.card_Icc]
                omega
              rw [hcard]
              exact_mod_cast (show Vj + 1 ≤ 2 * Vj by omega)
          _ = 2 * (Vj : ℝ) ^ (1 - 2 * α) := by
              have hcomb : (Vj : ℝ) * (Vj : ℝ) ^ (-2 * α) = (Vj : ℝ) ^ (1 - 2 * α) := by
                calc (Vj : ℝ) * (Vj : ℝ) ^ (-2 * α)
                    = (Vj : ℝ) ^ (1 : ℝ) * (Vj : ℝ) ^ (-2 * α) := by rw [Real.rpow_one]
                  _ = (Vj : ℝ) ^ ((1 : ℝ) + (-2 * α)) :=
                      (Real.rpow_add hVjpos 1 (-2 * α)).symm
                  _ = (Vj : ℝ) ^ (1 - 2 * α) := by congr 1; ring
              rw [show (2 * (Vj : ℝ)) * (Vj : ℝ) ^ (-2 * α) =
                  2 * ((Vj : ℝ) * (Vj : ℝ) ^ (-2 * α)) by ring, hcomb]
      have hδinv : 1 + (2 * Z)⁻¹ ≤ 3 / 2 := by
        have h2Zge : (2 : ℝ) ≤ 2 * Z := by linarith only [hZ1]
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 2) h2Zge
        have hinv' : (2 * Z)⁻¹ ≤ 1 / 2 := by simpa using hinv
        linarith only [hinv']
      have hRHS_bound :
          C_LV * (1 + (2 * Z)⁻¹) * ((Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α) * E ≤
            3 * C_LV * ((Vj : ℝ) ^ (2 - 2 * α) + (Pj.card : ℝ) * M * (Vj : ℝ) ^ (1 - α)) := by
        have hA0 : 0 ≤ (Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α := by
          have h1 : 0 ≤ (Pset.card : ℝ) * M * (Vj : ℝ) ^ α :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hMpos)) (Real.rpow_nonneg hVjpos.le _)
          exact add_nonneg (Nat.cast_nonneg Vj) h1
        have h1 : C_LV * (1 + (2 * Z)⁻¹) ≤ C_LV * (3 / 2) :=
          mul_le_mul_of_nonneg_left hδinv hC_LV
        have h2 : C_LV * (1 + (2 * Z)⁻¹) * ((Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α) ≤
            (C_LV * (3 / 2)) * ((Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_right h1 hA0
        have h3 : (C_LV * (3 / 2)) * ((Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α) *
            E ≤ (C_LV * (3 / 2)) * ((Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α) *
              (2 * (Vj : ℝ) ^ (1 - 2 * α)) :=
          mul_le_mul_of_nonneg_left hEbound
            (mul_nonneg (mul_nonneg hC_LV (by norm_num)) hA0)
        have hE0 : 0 ≤ E := by
          dsimp [E]
          exact Finset.sum_nonneg fun n _ =>
            mul_nonneg (sq_nonneg ‖aj n‖) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        have h2E : C_LV * (1 + (2 * Z)⁻¹) * ((Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α) * E ≤
            (C_LV * (3 / 2)) * ((Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α) * E :=
          mul_le_mul_of_nonneg_right h2 hE0
        have hcardP : (Pset.card : ℝ) = (Pj.card : ℝ) := by rw [hcard_img]
        have hp1 : (Vj : ℝ) * (Vj : ℝ) ^ (1 - 2 * α) = (Vj : ℝ) ^ (2 - 2 * α) := by
          calc (Vj : ℝ) * (Vj : ℝ) ^ (1 - 2 * α)
              = (Vj : ℝ) ^ (1 : ℝ) * (Vj : ℝ) ^ (1 - 2 * α) := by rw [Real.rpow_one]
            _ = (Vj : ℝ) ^ ((1 : ℝ) + (1 - 2 * α)) :=
                (Real.rpow_add hVjpos 1 (1 - 2 * α)).symm
            _ = (Vj : ℝ) ^ (2 - 2 * α) := by congr 1; ring
        have hp2 : (Vj : ℝ) ^ α * (Vj : ℝ) ^ (1 - 2 * α) = (Vj : ℝ) ^ (1 - α) := by
          rw [← Real.rpow_add hVjpos]
          congr 1; ring
        calc C_LV * (1 + (2 * Z)⁻¹) * ((Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α) * E
            ≤ (C_LV * (3 / 2)) * ((Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α) *
                (2 * (Vj : ℝ) ^ (1 - 2 * α)) := h2E.trans h3
          _ = 3 * C_LV * (((Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α) *
                (Vj : ℝ) ^ (1 - 2 * α)) := by ring
          _ = 3 * C_LV * ((Vj : ℝ) ^ (2 - 2 * α) +
                (Pj.card : ℝ) * M * (Vj : ℝ) ^ (1 - α)) := by
              rw [hcardP, add_mul]
              congr 1
              rw [hp1]
              congr 1
              rw [show (Pj.card : ℝ) * M * (Vj : ℝ) ^ α * (Vj : ℝ) ^ (1 - 2 * α) =
                  (Pj.card : ℝ) * M * ((Vj : ℝ) ^ α * (Vj : ℝ) ^ (1 - 2 * α)) by ring, hp2]
      have hVj_le_X : (Vj : ℝ) ≤ X := by
        have hcast : (Vj : ℝ) ≤ (X0 : ℝ) := by exact_mod_cast hVjX0
        exact hcast.trans hX0le
      have hcoef_le : 6 * C_LV * J2c ^ 2 * B ^ 2 / c1 ^ 2 ≤ A₂ := by
        simpa [J2c, c1] using hA2large
      have hYpow_ge : 6 * C_LV * J2c ^ 2 * B ^ 2 * M ^ 3 *
          (Vj : ℝ) ^ (1 - α) * L ^ 4 / c1 ^ 2 ≤ Y ^ (2 * σ - 2 * α) := by
        have h1 : (6 * C_LV * J2c ^ 2 * B ^ 2 / c1 ^ 2) *
              (M ^ 3 * X ^ (1 - α) * L ^ 4) ≤
            A₂ * (M ^ 3 * X ^ (1 - α) * L ^ 4) := by
          apply mul_le_mul_of_nonneg_right hcoef_le
          have hM0 : 0 ≤ M := le_of_lt hMpos
          have hX0' : 0 ≤ X := le_of_lt (lt_of_lt_of_le zero_lt_one hX1)
          have hXpow : 0 ≤ X ^ (1 - α) := Real.rpow_nonneg hX0' _
          have hL4 : 0 ≤ L ^ 4 := pow_nonneg hLpos.le 4
          positivity
        have h2 : A₂ * (M ^ 3 * X ^ (1 - α) * L ^ 4) ≤ Y ^ (2 * σ - 2 * α) := by
          simpa [mul_assoc] using hcond2
        have hpowX : (Vj : ℝ) ^ (1 - α) ≤ X ^ (1 - α) :=
          Real.rpow_le_rpow hVjpos.le hVj_le_X (by linarith only [hαle])
        have h3 : M ^ 3 * (Vj : ℝ) ^ (1 - α) * L ^ 4 ≤ M ^ 3 * X ^ (1 - α) * L ^ 4 := by
          have hM3 : 0 ≤ M ^ 3 := pow_nonneg hMpos.le 3
          have hL4 : 0 ≤ L ^ 4 := pow_nonneg hLpos.le 4
          have hthis := mul_le_mul_of_nonneg_left hpowX hM3
          exact mul_le_mul_of_nonneg_right hthis hL4
        have hcoef0 : 0 ≤ 6 * C_LV * J2c ^ 2 * B ^ 2 / c1 ^ 2 := by positivity
        have h4 := mul_le_mul_of_nonneg_left h3 hcoef0
        have h0 : 6 * C_LV * J2c ^ 2 * B ^ 2 * M ^ 3 * (Vj : ℝ) ^ (1 - α) * L ^ 4 / c1 ^ 2 =
            (6 * C_LV * J2c ^ 2 * B ^ 2 / c1 ^ 2) * (M ^ 3 * (Vj : ℝ) ^ (1 - α) * L ^ 4) := by ring
        exact (le_of_eq h0).trans (h4.trans (h1.trans h2))
      have hQeq : (η / den) ^ 2 =
          (c1 ^ 2 * Y ^ (2 * σ - 2 * α)) / (J2c ^ 2 * B ^ 2 * M ^ 2 * L ^ 4) := by
        dsimp [η, den]
        have hYsq : (Y ^ (σ - α)) ^ 2 = Y ^ (2 * σ - 2 * α) := by
          rw [← Real.rpow_natCast (Y ^ (σ - α)) 2, ← Real.rpow_mul hYpos.le]
          congr 1; ring
        have hMne : M ≠ 0 := ne_of_gt hMpos
        have hLne : L ≠ 0 := ne_of_gt hLpos
        have hBne : B ≠ 0 := ne_of_gt hBpos
        have hJne : J2c ≠ 0 := ne_of_gt hJ2cpos
        field_simp [hMne, hLne, hBne, hJne]
        rw [hYsq]
        ring
      have hQpos : 0 < (η / den) ^ 2 := by
        have hquot : 0 < η / den := div_pos hηpos hdenpos'
        exact pow_pos hquot 2
      have habsorb : 3 * C_LV * M * (Vj : ℝ) ^ (1 - α) ≤ (1 / 2) * (η / den) ^ 2 := by
        rw [hQeq]
        let fcoef : ℝ := (1 / 2) * c1 ^ 2 / (J2c ^ 2 * B ^ 2 * M ^ 2 * L ^ 4)
        have hf_nonneg : 0 ≤ fcoef := by
          dsimp [fcoef]
          apply div_nonneg
          · exact mul_nonneg (by norm_num) (sq_nonneg c1)
          · have h1 : 0 ≤ J2c ^ 2 := sq_nonneg _
            have h2 : 0 ≤ B ^ 2 := sq_nonneg _
            have h3 : 0 ≤ M ^ 2 := sq_nonneg _
            have h4 : 0 ≤ L ^ 4 := pow_nonneg hLpos.le 4
            positivity
        have hmul := mul_le_mul_of_nonneg_right hYpow_ge hf_nonneg
        have hleft : (6 * C_LV * J2c ^ 2 * B ^ 2 * M ^ 3 *
              (Vj : ℝ) ^ (1 - α) * L ^ 4 / c1 ^ 2) * fcoef =
            3 * C_LV * M * (Vj : ℝ) ^ (1 - α) := by
          dsimp [fcoef]
          have hc1ne : c1 ≠ 0 := ne_of_gt hc1pos
          have hJne : J2c ≠ 0 := ne_of_gt hJ2cpos
          have hBne : B ≠ 0 := ne_of_gt hBpos
          have hMne : M ≠ 0 := ne_of_gt hMpos
          have hLne : L ≠ 0 := ne_of_gt hLpos
          field_simp [hc1ne, hJne, hBne, hMne, hLne]
          ring
        have hright : Y ^ (2 * σ - 2 * α) * fcoef =
            (1 / 2) * (c1 ^ 2 * Y ^ (2 * σ - 2 * α) /
              (J2c ^ 2 * B ^ 2 * M ^ 2 * L ^ 4)) := by
          dsimp [fcoef]
          field_simp [ne_of_gt hJ2cpos, ne_of_gt hBpos, ne_of_gt hMpos, ne_of_gt hLpos]
        rw [hleft, hright] at hmul
        exact hmul
      have hineq : (Pj.card : ℝ) * (η / den) ^ 2 ≤
          3 * C_LV * (Vj : ℝ) ^ (2 - 2 * α) +
            (1 / 2) * (Pj.card : ℝ) * (η / den) ^ 2 := by
        calc (Pj.card : ℝ) * (η / den) ^ 2
            ≤ ∑ s ∈ Pset, ‖∑ n ∈ Finset.Icc Vj (2 * Vj), aj n * (n : ℂ) ^ (-s)‖ ^ 2 := hLower
          _ ≤ C_LV * (1 + (2 * Z)⁻¹) * ((Vj : ℝ) + (Pset.card : ℝ) * M * (Vj : ℝ) ^ α) * E := hLVapp
          _ ≤ 3 * C_LV * ((Vj : ℝ) ^ (2 - 2 * α) + (Pj.card : ℝ) * M * (Vj : ℝ) ^ (1 - α)) := hRHS_bound
          _ = 3 * C_LV * (Vj : ℝ) ^ (2 - 2 * α) +
                3 * C_LV * (Pj.card : ℝ) * M * (Vj : ℝ) ^ (1 - α) := by ring
          _ ≤ 3 * C_LV * (Vj : ℝ) ^ (2 - 2 * α) +
                (1 / 2) * (Pj.card : ℝ) * (η / den) ^ 2 := by
              have hpc : 0 ≤ (Pj.card : ℝ) := Nat.cast_nonneg _
              have hm := mul_le_mul_of_nonneg_left habsorb hpc
              have hre : (Pj.card : ℝ) * (3 * C_LV * M * (Vj : ℝ) ^ (1 - α)) =
                  3 * C_LV * (Pj.card : ℝ) * M * (Vj : ℝ) ^ (1 - α) := by ring
              rw [hre] at hm
              have hm' : 3 * C_LV * (Pj.card : ℝ) * M * (Vj : ℝ) ^ (1 - α) ≤
                  (1 / 2) * (Pj.card : ℝ) * (η / den) ^ 2 := by
                calc 3 * C_LV * (Pj.card : ℝ) * M * (Vj : ℝ) ^ (1 - α)
                    ≤ (Pj.card : ℝ) * ((1 / 2) * (η / den) ^ 2) := hm
                  _ = (1 / 2) * (Pj.card : ℝ) * (η / den) ^ 2 := by ring
              linarith only [hm']
      have hPj_le : (Pj.card : ℝ) ≤ 6 * C_LV * (Vj : ℝ) ^ (2 - 2 * α) / (η / den) ^ 2 := by
        rw [le_div_iff₀ hQpos]
        nlinarith only [hineq]
      have hinvQ : 1 / (η / den) ^ 2 =
          (J2c ^ 2 * B ^ 2 * M ^ 2 * L ^ 4 / c1 ^ 2) * Y ^ (2 * α - 2 * σ) := by
        rw [hQeq]
        have hYinv : Y ^ (2 * α - 2 * σ) = (Y ^ (2 * σ - 2 * α))⁻¹ := by
          rw [show 2 * α - 2 * σ = -(2 * σ - 2 * α) by ring]
          exact Real.rpow_neg hYpos.le _
        rw [hYinv]
        have hc1ne : c1 ^ 2 ≠ 0 := (sq_pos_of_pos hc1pos).ne'
        have hJne : J2c ^ 2 ≠ 0 := (sq_pos_of_pos hJ2cpos).ne'
        have hBne : B ^ 2 ≠ 0 := (sq_pos_of_pos hBpos).ne'
        have hMne : M ^ 2 ≠ 0 := (sq_pos_of_pos hMpos).ne'
        have hLne : L ^ 4 ≠ 0 := (pow_pos hLpos 4).ne'
        have hYne : Y ^ (2 * σ - 2 * α) ≠ 0 := (Real.rpow_pos_of_pos hYpos _).ne'
        field_simp [hc1ne, hJne, hBne, hMne, hLne, hYne]
      have hpowX2 : (Vj : ℝ) ^ (2 - 2 * α) ≤ X ^ (2 - 2 * α) :=
        Real.rpow_le_rpow hVjpos.le hVj_le_X (by linarith only [hαle])
      have hinvQ_nonneg : 0 ≤ 1 / (η / den) ^ 2 := by positivity
      calc (Pj.card : ℝ) ≤ 6 * C_LV * (Vj : ℝ) ^ (2 - 2 * α) / (η / den) ^ 2 := hPj_le
        _ = 6 * C_LV * (Vj : ℝ) ^ (2 - 2 * α) * (1 / (η / den) ^ 2) := by rw [div_eq_mul_one_div]
        _ ≤ 6 * C_LV * X ^ (2 - 2 * α) * (1 / (η / den) ^ 2) := by
            have hCnon : 0 ≤ 6 * C_LV := by linarith only [hC_LV]
            apply mul_le_mul_of_nonneg_right _ hinvQ_nonneg
            exact mul_le_mul_of_nonneg_left hpowX2 hCnon
        _ = (6 * C_LV * J2c ^ 2 * B ^ 2 / c1 ^ 2) *
              X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ 2 * L ^ 4 := by
            rw [hinvQ]
            have hCne : c1 ^ 2 ≠ 0 := (sq_pos_of_pos hc1pos).ne'
            field_simp [hCne]
    · have hPjzero : (P.filter (fun ρ => jfun ρ = j)).card = 0 := by
        have h1 : Pj = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simpa [Pj] using congrArg Finset.card h1
      rw [hPjzero]
      simp only [Nat.cast_zero]
      have hC0 : 0 ≤ 6 * C_LV * J2c ^ 2 * B ^ 2 / c1 ^ 2 := by positivity
      have hX0' : 0 ≤ X := by positivity
      have hY0' : 0 ≤ Y := le_of_lt hYpos
      have hM0' : 0 ≤ M := le_of_lt hMpos
      have hL0' : 0 ≤ L := le_of_lt hLpos
      positivity
  have hcover_j : ∀ ρ ∈ P, ∃ j ∈ Finset.range (J0 + 1), jfun ρ = j := by
    intro ρ hρ
    exact ⟨jfun ρ, Finset.mem_range.mpr (hjfun ρ hρ).1, rfl⟩
  have hcard_cover := sum_le_sum_cover_k3q (Finset.range (J0 + 1)) P (fun _ => (1 : ℝ))
    (fun _ => by norm_num) (fun j ρ => jfun ρ = j) hcover_j
  have hcard_eq : ∑ ρ ∈ P, (1 : ℝ) = (P.card : ℝ) := by simp
  rw [hcard_eq] at hcard_cover
  have hsum_fiber : (P.card : ℝ) ≤
      ∑ j ∈ Finset.range (J0 + 1), ((P.filter (fun ρ => jfun ρ = j)).card : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hcard_cover
  have hsum_bound : ∑ j ∈ Finset.range (J0 + 1),
      ((P.filter (fun ρ => jfun ρ = j)).card : ℝ) ≤
      ∑ _j ∈ Finset.range (J0 + 1),
        (6 * C_LV * J2c ^ 2 * B ^ 2 / c1 ^ 2) *
          X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ 2 * L ^ 4 :=
    Finset.sum_le_sum hfiber
  let Cper : ℝ := (6 * C_LV * J2c ^ 2 * B ^ 2 / c1 ^ 2) *
      X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ 2 * L ^ 4
  have hCper_nonneg : 0 ≤ Cper := by
    dsimp [Cper]
    have h1 : 0 ≤ 6 * C_LV * J2c ^ 2 * B ^ 2 / c1 ^ 2 := by positivity
    have h2 : 0 ≤ X ^ (2 - 2 * α) := Real.rpow_nonneg (by positivity) _
    have h3 : 0 ≤ Y ^ (2 * α - 2 * σ) := Real.rpow_nonneg hYpos.le _
    have h4 : 0 ≤ M ^ 2 := sq_nonneg _
    have h5 : 0 ≤ L ^ 4 := pow_nonneg hLpos.le 4
    positivity
  have hstep1 : (P.card : ℝ) ≤ (((J0 + 1 : ℕ) : ℝ)) * Cper := by
    calc (P.card : ℝ) ≤ ∑ j ∈ Finset.range (J0 + 1),
          ((P.filter (fun ρ => jfun ρ = j)).card : ℝ) := hsum_fiber
      _ ≤ ∑ _j ∈ Finset.range (J0 + 1), Cper := by simpa [Cper] using hsum_bound
      _ = (((J0 + 1 : ℕ) : ℝ)) * Cper := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hstep2 : (((J0 + 1 : ℕ) : ℝ)) * Cper ≤ (J2c * B * L) * Cper :=
    mul_le_mul_of_nonneg_right hJle hCper_nonneg
  have hstep3 : (J2c * B * L) * Cper =
      (6 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2) *
        X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ 2 * L ^ 5 := by
    dsimp [Cper]
    have hCne : c1 ^ 2 ≠ 0 := (sq_pos_of_pos hc1pos).ne'
    field_simp [hCne]
  have hconst : 6 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2 ≤
      8 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2 := by
    have hnon : 0 ≤ C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2 := by positivity
    calc 6 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2
        = 6 * (C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2) := by ring
      _ ≤ 8 * (C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num : (6 : ℝ) ≤ 8) hnon
      _ = 8 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2 := by ring
  have hstep4 : (6 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2) *
        X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ 2 * L ^ 5 ≤
      (8 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2) *
        X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ 2 * L ^ 5 := by
    have hnon : 0 ≤ X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ 2 * L ^ 5 := by
      have h1 : 0 ≤ X ^ (2 - 2 * α) := Real.rpow_nonneg (by positivity) _
      have h2 : 0 ≤ Y ^ (2 * α - 2 * σ) := Real.rpow_nonneg hYpos.le _
      have h3 : 0 ≤ M ^ 2 := sq_nonneg _
      have h4 : 0 ≤ L ^ 5 := pow_nonneg hLpos.le 5
      positivity
    calc (6 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2) *
          X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ 2 * L ^ 5
        = (6 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2) *
            (X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ 2 * L ^ 5) := by ring
      _ ≤ (8 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2) *
            (X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ 2 * L ^ 5) :=
          mul_le_mul_of_nonneg_right hconst hnon
      _ = _ := by ring
  have hfinal : (P.card : ℝ) ≤
      (8 * C_LV * J2c ^ 3 * B ^ 3 / c1 ^ 2) *
        X ^ (2 - 2 * α) * Y ^ (2 * α - 2 * σ) * M ^ 2 * L ^ 5 :=
    hstep1.trans (hstep2.trans ((le_of_eq hstep3).trans hstep4))
  simpa [J2c, c1] using hfinal

end

end LeanLab.LPZ2007
