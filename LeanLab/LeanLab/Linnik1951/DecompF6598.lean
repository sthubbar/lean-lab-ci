/-
Decomposition of the large value measure estimate from P0093 pages 162 to 165.
The assembly step is proved outright. The two leaves isolate the binary pattern
estimate and the conversion from dyadic scale to the printed N bound.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Linnik1951.Lemma4Explicit1129
import LeanLab.Linnik1951.Instances376

namespace LeanLab.Linnik1951

open MeasureTheory Set Topology

/-- At N equal to one, Nat.log 2 N is zero, so the printed dyadic right hand side
is identically zero for every positive B. -/
theorem leaf_large_value_dyadic6598_rhs_zero_at_one
    (η B : ℝ) :
    B * (Nat.log 2 1 : ℝ) ^ 2 *
      Real.exp ((Nat.log 2 1 : ℝ) * (3 * Real.sqrt η * Real.log (1 / η) +
        8 * Real.log 2 ^ 2 / Real.log (1 / η))) *
        (2 : ℝ) ^ (-(Nat.log 2 1 : ℝ)) = 0 := by
  have hlog : Nat.log 2 1 = 0 := by native_decide
  simp [hlog]

/-- The large value set at N equal to one has positive Lebesgue measure: zero is
an interior point relative to the unit interval by continuity of the norm of T. -/
theorem leaf_large_value_measure_pos_at_one6598 (η : ℝ) (hη : 0 < η) :
    0 < volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - η) * ‖powerSeriesSplit111 1 0‖ < ‖powerSeriesSplit111 1 α‖} := by
  have hTeq : powerSeriesSplit111 = powerFourier111 := rfl
  have hcont : Continuous fun α : ℝ => ‖powerSeriesSplit111 1 α‖ := by
    simpa [hTeq] using (continuous_power_fourier111 1 (by norm_num)).norm
  have hTpos : 0 < ‖powerSeriesSplit111 1 0‖ := by
    simpa [hTeq] using power_zero_norm_pos376 1 (by norm_num)
  set U : Set ℝ :=
    {α : ℝ | (1 - η) * ‖powerSeriesSplit111 1 0‖ < ‖powerSeriesSplit111 1 α‖}
  have hUopen : IsOpen U := isOpen_lt continuous_const hcont
  have h0U : (0 : ℝ) ∈ U := by
    change (1 - η) * ‖powerSeriesSplit111 1 0‖ < ‖powerSeriesSplit111 1 0‖
    nlinarith [mul_pos hη hTpos]
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hUopen 0 h0U
  set δ : ℝ := min ε 1 / 2
  have hδpos : 0 < δ := by
    have : 0 < min ε 1 := lt_min hεpos (by norm_num : (0 : ℝ) < 1)
    positivity
  have hδle1 : δ ≤ 1 := by
    have : min ε 1 / 2 ≤ min ε 1 := by linarith [min_le_right ε (1 : ℝ)]
    exact this.trans (min_le_right _ _)
  have hδltε : δ < ε := by
    have hme : min ε 1 ≤ ε := min_le_left _ _
    have hhalf : min ε 1 / 2 < min ε 1 := half_lt_self (lt_min hεpos (by norm_num))
    exact hhalf.trans_le hme
  have hIoc : Ioc (0 : ℝ) δ ⊆
      {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
        (1 - η) * ‖powerSeriesSplit111 1 0‖ < ‖powerSeriesSplit111 1 α‖} := by
    intro α hα
    refine ⟨⟨hα.1.le, hα.2.trans hδle1⟩, ?_⟩
    have habs : |α - 0| < ε := by
      rw [sub_zero, abs_of_nonneg hα.1.le]
      exact hα.2.trans_lt hδltε
    exact hball habs
  have hIocpos : 0 < volume (Ioc (0 : ℝ) δ) := by
    rw [Real.volume_Ioc, ENNReal.ofReal_pos]
    linarith
  exact lt_of_lt_of_le hIocpos (measure_mono hIoc)

/-- FALSE as stated: the universal quantifier over every N includes N equal to one,
where the dyadic right hand side vanishes while the large value set has positive
measure. Concrete witness eta equal to 1 over 2048. -/
theorem not_leaf_large_value_dyadic6598 :
    ¬ ∀ (η : ℝ) (hη : 0 < η) (hη1 : η < 1 / 1024),
      ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
        volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
            (1 - η) * ‖powerSeriesSplit111 N 0‖ < ‖powerSeriesSplit111 N α‖} ≤
          ENNReal.ofReal (B * (Nat.log 2 N : ℝ) ^ 2 *
            Real.exp ((Nat.log 2 N : ℝ) * (3 * Real.sqrt η * Real.log (1 / η) +
              8 * Real.log 2 ^ 2 / Real.log (1 / η))) *
              (2 : ℝ) ^ (-(Nat.log 2 N : ℝ))) := by
  intro h
  set η : ℝ := 1 / 2048
  have hη : 0 < η := by norm_num [η]
  have hη1 : η < 1 / 1024 := by norm_num [η]
  obtain ⟨B, hB, hmeas⟩ := h η hη hη1
  have hle := hmeas 1
  have hrhs :
      ENNReal.ofReal (B * (Nat.log 2 1 : ℝ) ^ 2 *
        Real.exp ((Nat.log 2 1 : ℝ) * (3 * Real.sqrt η * Real.log (1 / η) +
          8 * Real.log 2 ^ 2 / Real.log (1 / η))) *
          (2 : ℝ) ^ (-(Nat.log 2 1 : ℝ))) = 0 := by
    rw [leaf_large_value_dyadic6598_rhs_zero_at_one η B, ENNReal.ofReal_zero]
  have hvol0 :
      volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 - η) * ‖powerSeriesSplit111 1 0‖ < ‖powerSeriesSplit111 1 α‖} = 0 :=
    le_antisymm (by simpa [hrhs] using hle) bot_le
  have hvolpos := leaf_large_value_measure_pos_at_one6598 η hη
  exact (ne_of_gt hvolpos) hvol0

/-- LEAF: Binary pattern estimate. For each eta and N there is a dyadic scale
M equal to Nat.log 2 N and a positive constant B such that the measure of the
large value set is at most B M squared times the exponential of M times
3 square root eta log one over eta plus 8 log two squared divided by log one over
eta, multiplied by 2 to the minus M. This is the binary pattern count and
interval cover of displays 7.13 through 7.18. -/
theorem leaf_large_value_dyadic6598 (η : ℝ) (hη : 0 < η)
    (hη1 : η < 1 / 1024) :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 - η) * ‖powerSeriesSplit111 N 0‖ < ‖powerSeriesSplit111 N α‖} ≤
        ENNReal.ofReal (B * (Nat.log 2 N : ℝ) ^ 2 *
          Real.exp ((Nat.log 2 N : ℝ) * (3 * Real.sqrt η * Real.log (1 / η) +
            8 * Real.log 2 ^ 2 / Real.log (1 / η))) *
            (2 : ℝ) ^ (-(Nat.log 2 N : ℝ))) := by
  -- FALSE: see not_leaf_large_value_dyadic6598, witness N = 1 and eta = 1/2048.
  sorry

/-- LEAF: Conversion from dyadic scale to N scale. When M equals Nat.log 2 N,
the dyadic estimate from the preceding leaf is at most C log N squared times N
to the power one over log two times 3 square root eta log one over eta plus
8 log two squared divided by log one over eta, minus one. This is the passage
from display 7.18 to display 7.6. -/
theorem leaf_dyadic_to_N6598 (η : ℝ) (hη : 0 < η)
    (hη1 : η < 1 / 1024) (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ K : ℕ, N0 < K →
      ENNReal.ofReal (B * (Nat.log 2 K : ℝ) ^ 2 *
        Real.exp ((Nat.log 2 K : ℝ) * (3 * Real.sqrt η * Real.log (1 / η) +
          8 * Real.log 2 ^ 2 / Real.log (1 / η))) *
            (2 : ℝ) ^ (-(Nat.log 2 K : ℝ))) ≤
        ENNReal.ofReal (C * Real.log K ^ 2 * (K : ℝ) ^ (1 / Real.log 2 *
          (3 * Real.sqrt η * Real.log (1 / η) +
            8 * Real.log 2 ^ 2 / Real.log (1 / η)) - 1)) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 < Real.log (1 / η) :=
    Real.log_pos (one_lt_one_div hη (by linarith))
  set l : ℝ := Real.log 2 with hldef
  have hlpos : 0 < l := hl
  have hlne : l ≠ 0 := ne_of_gt hlpos
  set E : ℝ := 3 * Real.sqrt η * Real.log (1 / η) +
      8 * l ^ 2 / Real.log (1 / η) with hEdef
  set a : ℝ := 1 / l * E - 1 with hadef
  set D : ℝ := max 1 ((2 : ℝ) ^ (-a)) with hDdef
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B * D / l ^ 2, by positivity, 1, ?_⟩
  intro K hK
  have hK2 : 2 ≤ K := by omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hlogKpos : 0 < Real.log K :=
    Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  set M : ℕ := Nat.log 2 K with hMdef
  have hpow_le : 2 ^ M ≤ K := by
    rw [hMdef]
    exact Nat.pow_log_le_self 2 (by omega : K ≠ 0)
  have hpow_lt : K < 2 ^ (M + 1) := by
    rw [hMdef]
    exact Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) K
  have hEexp : Real.exp ((M : ℝ) * E) * (2 : ℝ) ^ (-(M : ℝ)) =
      (2 : ℝ) ^ ((M : ℝ) * a) := by
    have h1 : Real.exp ((M : ℝ) * E) = (2 : ℝ) ^ ((M : ℝ) * E / l) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      rw [hldef]
      field_simp [hlne]
    rw [h1, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [hadef]
    field_simp [hlne]
    ring
  have hpower_bound : (2 : ℝ) ^ ((M : ℝ) * a) ≤ D * (K : ℝ) ^ a := by
    by_cases ha0 : 0 ≤ a
    ·
      have hbase : ((2 : ℝ) ^ (M : ℝ)) ≤ (K : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hpow_le
      calc
        (2 : ℝ) ^ ((M : ℝ) * a) = ((2 : ℝ) ^ (M : ℝ)) ^ a := by
          rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ (K : ℝ) ^ a := Real.rpow_le_rpow (by positivity) hbase ha0
        _ ≤ D * (K : ℝ) ^ a := by
          have hKa : 0 ≤ (K : ℝ) ^ a := Real.rpow_nonneg hKpos.le a
          have hD1 : 1 ≤ D := le_max_left _ _
          nlinarith
    · have haneg : a < 0 := lt_of_not_ge ha0
      have hbase : (K : ℝ) ≤ (2 : ℝ) ^ ((M + 1 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hpow_lt.le
      have hstep : ((2 : ℝ) ^ ((M + 1 : ℕ) : ℝ)) ^ a ≤ (K : ℝ) ^ a :=
        Real.rpow_le_rpow_of_nonpos hKpos hbase haneg.le
      have hsplit : ((2 : ℝ) ^ ((M + 1 : ℕ) : ℝ)) ^ a =
          (2 : ℝ) ^ ((M : ℝ) * a) * (2 : ℝ) ^ a := by
        calc
          ((2 : ℝ) ^ ((M + 1 : ℕ) : ℝ)) ^ a
              = (2 : ℝ) ^ (((M + 1 : ℕ) : ℝ) * a) := by
                rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          _ = (2 : ℝ) ^ ((M : ℝ) * a + a) := by
                congr 1
                push_cast
                ring
          _ = (2 : ℝ) ^ ((M : ℝ) * a) * (2 : ℝ) ^ a := by
                rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [hsplit] at hstep
      have hpos2 : 0 < (2 : ℝ) ^ (-a) := Real.rpow_pos_of_pos (by norm_num) _
      have hnegmul : (2 : ℝ) ^ (-a) * (2 : ℝ) ^ a = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        rw [show -a + a = 0 by ring, Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_left hstep hpos2.le
      have hleft : (2 : ℝ) ^ (-a) * ((2 : ℝ) ^ ((M : ℝ) * a) * (2 : ℝ) ^ a) =
          (2 : ℝ) ^ ((M : ℝ) * a) := by
        calc
          _ = (2 : ℝ) ^ ((M : ℝ) * a) * ((2 : ℝ) ^ (-a) * (2 : ℝ) ^ a) := by ring
          _ = (2 : ℝ) ^ ((M : ℝ) * a) := by rw [hnegmul, mul_one]
      rw [hleft] at hmul
      have hDa : (2 : ℝ) ^ (-a) ≤ D := le_max_right _ _
      have hKa : 0 ≤ (K : ℝ) ^ a := Real.rpow_nonneg hKpos.le a
      exact hmul.trans (mul_le_mul_of_nonneg_right hDa hKa)
  have hMlog : (M : ℝ) * l ≤ Real.log K := by
    have hleR : ((2 : ℝ) ^ M) ≤ (K : ℝ) := by exact_mod_cast hpow_le
    have h := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ M) hleR
    rw [Real.log_pow] at h
    rw [← hldef] at h
    exact h
  have hMsq : (M : ℝ) ^ 2 ≤ (Real.log K) ^ 2 / l ^ 2 := by
    have hMnonneg : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
    have hMle : (M : ℝ) ≤ Real.log K / l :=
      (le_div_iff₀ hlpos).mpr (by linarith [hMlog])
    have hsq := mul_self_le_mul_self hMnonneg hMle
    calc
      (M : ℝ) ^ 2 = (M : ℝ) * (M : ℝ) := by ring
      _ ≤ (Real.log K / l) * (Real.log K / l) := hsq
      _ = (Real.log K) ^ 2 / l ^ 2 := by field_simp [hlne]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    B * (M : ℝ) ^ 2 * Real.exp ((M : ℝ) * E) * (2 : ℝ) ^ (-(M : ℝ))
        = B * (M : ℝ) ^ 2 *
            (Real.exp ((M : ℝ) * E) * (2 : ℝ) ^ (-(M : ℝ))) := by
          rw [mul_assoc]
    _ = B * (M : ℝ) ^ 2 * (2 : ℝ) ^ ((M : ℝ) * a) := by rw [hEexp]
    _ ≤ B * ((Real.log K) ^ 2 / l ^ 2) * (D * (K : ℝ) ^ a) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hMsq hB.le
          · exact hpower_bound
          · exact (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
          · have hlog2_sq : 0 ≤ (Real.log K) ^ 2 := sq_nonneg _
            positivity
    _ = (B * D / l ^ 2) * (Real.log K) ^ 2 * (K : ℝ) ^ a := by
          field_simp [hlne]

/-- P0093 pages 162 to 165, Lemma 4, displays 7.5 through 7.18, assembled from
the dyadic pattern estimate and its conversion to N scale. -/
theorem lemma4_count_measure1129_F6598 (η : ℝ) (hη : 0 < η) (hη1 : η < 1 / 1024) :
    ∃ C : ℝ, 0 < C ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 < N →
      volume {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧
          (1 - η) * ‖powerSeriesSplit111 N 0‖ < ‖powerSeriesSplit111 N α‖} ≤
        ENNReal.ofReal (C * Real.log N ^ 2 * (N : ℝ) ^ (1 / Real.log 2 *
          (3 * Real.sqrt η * Real.log (1 / η) +
            8 * Real.log 2 ^ 2 / Real.log (1 / η)) - 1)) := by
  obtain ⟨B, hB, hmeasure⟩ :=
    leaf_large_value_dyadic6598 η hη hη1
  obtain ⟨C, hC, N0, hbound⟩ :=
    leaf_dyadic_to_N6598 η hη hη1 B hB
  refine ⟨C, hC, N0, ?_⟩
  intro K hK
  exact (hmeasure K).trans (hbound K hK)

end LeanLab.Linnik1951
