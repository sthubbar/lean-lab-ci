/-
Split of `lemma34` into a finite combinatorial identity, three analytic range
estimates and one mean-square recombination. The assembly does not invoke the
original theorem.
-/
import LeanLab.KumchevLiu2007.InteriorHalvesAux
import LeanLab.KumchevLiu2007.Lemma34MoebiusOpen
import LeanLab.KumchevLiu2007.TypeTwoDivisorWeights787

namespace LeanLab.KumchevLiu2007.Eq33RouteD.LeftHalf1122

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF Expand the rough weight by Möbius inversion and partition its divisors
into the small, middle and large size ranges. The positive window variable removes
the zero index, and the two strict cutoffs make the three ranges disjoint. -/
theorem lemma34_moebius_three_parts (x y z M B t α : ℝ) (am : ℕ → ℂ) (ht : 0 < t) : ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * roughWeight z k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) = (∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ (d : ℝ) ≤ Real.log x ^ B), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) + (∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ Real.log x ^ B < (d : ℝ) ∧ (d : ℝ) ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B)), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) + (∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ Real.log x ^ B < (d : ℝ) ∧ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B) < (d : ℝ)), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) := by
  classical
  let N : ℕ := ⌊Real.sqrt (3 * x)⌋₊
  let T := Finset.range (N + 1)
  let S := (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let W (m k : ℕ) := t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y
  let R (d : ℕ) := ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z
  let μ (d : ℕ) : ℂ := ((ArithmeticFunction.moebius d : ℤ) : ℂ)
  let phase (m k : ℕ) : ℂ := fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let F (d : ℕ) := μ d * ∑ m ∈ S, ∑ k ∈ T.filter (fun k => d ∣ k ∧ W m k), am m * phase m k
  let L := Real.log x ^ B
  let V := y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B)
  have hT : Finset.Icc 1 N = T.filter (· ≠ 0) := by
    ext k
    simp only [T, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
    omega
  have hW (m : ℕ) : ¬W m 0 := by simp [W, not_lt.mpr ht.le]
  have hWT (m : ℕ) : (Finset.Icc 1 N).filter (W m) = T.filter (W m) := by
    rw [hT]
    ext k
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hk, _⟩, hw⟩
      exact ⟨hk, hw⟩
    · rintro ⟨hk, hw⟩
      refine ⟨⟨hk, ?_⟩, hw⟩
      rintro rfl
      exact hW m hw
  have hWTD (m d : ℕ) : ((Finset.Icc 1 N).filter (fun k => d ∣ k)).filter (W m) = T.filter (fun k => d ∣ k ∧ W m k) := by
    rw [Finset.filter_comm, hWT, Finset.filter_filter]
    simp only [and_comm]
  have hExpand (m : ℕ) : ∑ k ∈ T.filter (W m), am m * roughWeight z k * phase m k = ∑ d ∈ T.filter R, μ d * ∑ k ∈ T.filter (fun k => d ∣ k ∧ W m k), am m * phase m k := by
    have h := Eq33RouteD.sum_roughWeight_eq_moebius_sum z N
      (fun k => if W m k then am m * phase m k else 0)
    simp only [mul_ite, mul_zero] at h
    have hR : (Finset.Icc 1 N).filter R = (T.filter R).filter (· ≠ 0) := by rw [hT, Finset.filter_comm]
    change _ = ∑ d ∈ (Finset.Icc 1 N).filter R, μ d * _ at h
    rw [hR, Finset.sum_filter] at h
    calc
      _ = ∑ k ∈ T.filter (W m), roughWeight z k * (am m * phase m k) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = ∑ k ∈ Finset.Icc 1 N, if W m k then roughWeight z k * (am m * phase m k) else 0 := by rw [← hWT m, Finset.sum_filter]
      _ = _ := h.trans (by
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : d = 0
        · subst d
          simp [μ]
        · rw [ite_eq_left hd, ← Finset.sum_filter, hWTD])
  have hpartition : (∑ d ∈ T.filter R, F d) = (∑ d ∈ T.filter (fun d => R d ∧ (d : ℝ) ≤ L), F d) + (∑ d ∈ T.filter (fun d => R d ∧ L < (d : ℝ) ∧ (d : ℝ) ≤ V), F d) + (∑ d ∈ T.filter (fun d => R d ∧ L < (d : ℝ) ∧ V < (d : ℝ)), F d) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hr : R d <;> by_cases hL : (d : ℝ) ≤ L <;> by_cases hV : (d : ℝ) ≤ V <;>
      simp [hr, hL, hV, lt_of_not_ge, not_lt.mpr]
  calc
    _ = ∑ m ∈ S, ∑ d ∈ T.filter R, μ d *
        ∑ k ∈ T.filter (fun k => d ∣ k ∧ W m k), am m * phase m k :=
      Finset.sum_congr rfl fun m _ => hExpand m
    _ = ∑ d ∈ T.filter R, F d := by
      rw [Finset.sum_comm]
      simp only [F, Finset.mul_sum]
    _ = _ := hpartition

private theorem lemma34_moebius_sq_intervalIntegrable (D S T : Finset ℕ) (am : ℕ → ℂ) (α y a b : ℝ) : IntervalIntegrable (fun t : ℝ => ‖∑ d ∈ D, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ S, ∑ k ∈ T.filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) volume a b := by
  classical
  let F (d m k : ℕ) : ℂ :=
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      (am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)))
  have hrw : ∀ t : ℝ, (∑ d ∈ D, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ S, ∑ k ∈ T.filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) = ∑ d ∈ D, ∑ m ∈ S, ∑ k ∈ T, if d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y then F d m k else 0 := by
    intro t
    simp only [Finset.sum_filter, Finset.mul_sum, F, mul_ite, mul_zero]
  have hmeas : Measurable (fun t : ℝ => ‖∑ d ∈ D, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ S, ∑ k ∈ T.filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) := by
    simp_rw [hrw]
    refine (Measurable.norm ?_).pow_const 2
    refine Finset.measurable_sum _ fun d _ => Finset.measurable_sum _ fun m _ =>
      Finset.measurable_sum _ fun k _ => ?_
    refine Measurable.ite ?_ measurable_const measurable_const
    by_cases hdk : d ∣ k
    · simp only [hdk, true_and]
      rw [Set.ofPred_and]
      exact (measurableSet_lt measurable_id measurable_const).inter
        (measurableSet_le measurable_const (measurable_id.add_const y))
    · simp [hdk]
  have hbound : ∀ t : ℝ, ‖‖∑ d ∈ D, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ S, ∑ k ∈ T.filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2‖ ≤ (∑ d ∈ D, ∑ m ∈ S, ∑ k ∈ T, ‖F d m k‖) ^ 2 := by
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), hrw]
    have h1 : ‖∑ d ∈ D, ∑ m ∈ S, ∑ k ∈ T, if d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y then F d m k else 0‖ ≤ ∑ d ∈ D, ∑ m ∈ S, ∑ k ∈ T, ‖F d m k‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      split_ifs <;> simp
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact (intervalIntegrable_const
    (c := (∑ d ∈ D, ∑ m ∈ S, ∑ k ∈ T, ‖F d m k‖) ^ 2)).mono_fun'
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

/-- Page 10 Lemma 3.1 on the corrected length range. The grouped Type I
estimate allows every fixed positive divisor power in the coefficients.
The discarded terms use the same divisor moment as in Lemma 3.2. -/
private theorem kl34_lemma31_grouped_corrected (A c : ℝ) (hA : 0 < A) (hc : 0 < c) : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∃ C x0 : ℝ, 0 < C ∧ 4 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x → Real.sqrt x * Real.log x ^ B ≤ y → y ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B → |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 → ∀ am : ℕ → ℂ, (∀ m ≠ 0, ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c) → ∀ M : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B → (∫ t in x..2 * x, ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y), (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), am m) * fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ C * y ^ 2 / Real.log x ^ A := by
  let j := ⌈c⌉₊
  let r := 4 * j + 3
  let d := 2 ^ r - 1
  let J : ℝ := A + (d : ℝ)
  let A' : ℝ := A + (J * j) * 2
  have hA' : 0 < A' := by dsimp [A', J]; positivity
  obtain ⟨B0, hB0, hTypeI⟩ := BlockSplit628.upper_half_type_one_corrected_clean A' hA'
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, _, hTypeI⟩ := hTypeI B hB
  refine ⟨2 * C + 8 * (2 : ℝ) ^ d, max x0 4, by positivity, le_max_right _ _, ?_⟩
  intro x y hx hxy hyx α q a hcop hqL hqU hα am ham M hM hMU
  let L := Real.log x
  let z := L ^ J
  let s := L ^ (J * j)
  let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
  let T (n : ℕ) := n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let cap (n : ℕ) := if n ≠ 0 ∧ (n.divisors.card : ℝ) ≤ z then am n else 0
  let tail (n : ℕ) := if (n.divisors.card : ℝ) ≤ z then 0 else am n
  let u (m : ℕ) := cap m / (s : ℂ)
  let full (n : ℕ) := ∑ m ∈ T n, am m
  let small (n : ℕ) := ∑ m ∈ T n, cap m
  let rest (n : ℕ) := ∑ m ∈ T n, tail m
  let normalized (n : ℕ) := ∑ m ∈ T n, u m
  let win (t : ℝ) := S.filter (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y)
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := by linarith
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le hxpos).2 (Real.exp_one_lt_three.le.trans (by linarith))
  have hLpos : 0 < L := by linarith
  have hz : 0 < z := Real.rpow_pos_of_pos hLpos _
  have hs : 0 < s := Real.rpow_pos_of_pos hLpos _
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hncard {n : ℕ} (hn : n ≠ 0) : (1 : ℝ) ≤ n.divisors.card := by
    have h := Finset.card_pos.mpr ⟨1, Nat.mem_divisors.2 ⟨one_dvd n, hn⟩⟩
    exact_mod_cast h
  have hnat (n : ℕ) (hn : n ≠ 0) : ‖am n‖ ≤ (n.divisors.card : ℝ) ^ j := by
    rw [← Real.rpow_natCast]
    exact (ham n hn).trans (Real.rpow_le_rpow_of_exponent_le (hncard hn) (Nat.le_ceil c))
  have hu (n : ℕ) : ‖u n‖ ≤ 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, div_le_one hs]
    by_cases hn : n ≠ 0 ∧ (n.divisors.card : ℝ) ≤ z
    · rw [show cap n = am n from ite_eq_left hn]
      refine ((hnat n hn.1).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hn.2 j)).trans_eq ?_
      dsimp only [z, s]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
    · rw [show cap n = 0 from ite_eq_right hn, norm_zero]
      exact hs.le
  have hnormal :
      (∫ t in x..2 * x, ‖∑ n ∈ win t, normalized n * phase n‖ ^ 2) ≤ C * y ^ 2 / L ^ A' :=
    hTypeI x y ((le_max_left _ _).trans hx) hxy hyx α q a hcop hqL hqU hα u hu M hM hMU
  have hsmall (n : ℕ) : small n * phase n = (s : ℂ) * (normalized n * phase n) := by
    dsimp only [small, normalized]
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [u]
    field_simp
  have hsmallEnergy : (∫ t in x..2 * x, ‖∑ n ∈ win t, small n * phase n‖ ^ 2) ≤ C * y ^ 2 / L ^ A := by
    simp_rw [hsmall, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, mul_pow]
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hnormal (sq_nonneg _)).trans_eq ?_
    have hpow : s ^ (2 : ℕ) = L ^ ((J * j) * 2) := by
      dsimp only [s]
      rw [← Real.rpow_mul_natCast hLpos.le]
      norm_num
    rw [hpow, show A' = A + (J * j) * 2 from rfl, Real.rpow_add hLpos]
    field_simp
  have htail (n : ℕ) (hn : n ≠ 0) : ‖tail n‖ ≤ (n.divisors.card : ℝ) ^ j := by
    dsimp only [tail]
    split_ifs
    · simp
    · exact hnat n hn
  have hrest (n : ℕ) : ‖rest n * phase n‖ ^ 2 ≤ (n.divisors.card : ℝ) ^ r / z := by
    have hphase : ‖phase n‖ = 1 := by dsimp only [phase]; rw [fourier_apply, Circle.norm_coe]
    rw [norm_mul, hphase, mul_one]
    have hb (k : ℕ) (hk : k ≠ 0) : ‖(1 : ℂ)‖ ≤ (k.divisors.card : ℝ) ^ j := by
      rw [norm_one]
      exact one_le_pow₀ (hncard hk)
    have hsum : rest n = ∑ m ∈ T n, if (m.divisors.card : ℝ) ≤ z ∧ ((n / m).divisors.card : ℝ) ≤ z then 0 else tail m * (1 : ℂ) := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : (m.divisors.card : ℝ) ≤ z <;> simp [tail, hm]
    rw [hsum]
    exact BlockSplit628.type_two_discarded_coeff_le n j z hz (T n) (Finset.filter_subset _ _) tail (fun _ => 1) htail hb
  have hshort : Real.sqrt x ≤ y := (le_mul_of_one_le_right (Real.sqrt_nonneg x)
    (Real.one_le_rpow hL (hB0.trans_le hB).le)).trans hxy
  have hrestEnergy := BlockSplit628.short_square_divisor_tail_le x y A r (by dsimp [r]; omega) hx4 hshort
    (fun n => rest n * phase n) hrest
  have hneg : (∫ t in x..2 * x, ‖∑ n ∈ win t, -rest n * phase n‖ ^ 2) ≤ 4 * (2 : ℝ) ^ d * y ^ 2 / L ^ A := by
    simpa only [neg_mul, Finset.sum_neg_distrib, norm_neg] using hrestEnergy
  have hadd (n : ℕ) (_hn : n ∈ S) : full n = small n - -rest n := by
    dsimp only [full, small, rest]
    rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1).ne'
    by_cases hcut : (m.divisors.card : ℝ) ≤ z <;> simp [cap, tail, hm0, hcut]
  have h := Eq33RouteD.short_sum_sub_mean_square_le S full small (fun n => -rest n) phase
    y x (2 * x) _ _ (by linarith) hadd hsmallEnergy hneg
  refine h.trans_eq ?_
  ring

/-- Page 10 Lemma 3.1 in the corrected length range. Rewrite the grouped
estimate in the original two summation variables. -/
private theorem kl34_lemma31_divisor_weighted_corrected (A c : ℝ) (hA : 0 < A) (hc : 0 < c) : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x → Real.sqrt x * Real.log x ^ B ≤ y → y ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B → |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 → ∀ am : ℕ → ℂ, (∀ m ≠ 0, ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c) → ∀ M : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ B → (∫ t in x..2 * x, ‖∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨B0, hB0, h⟩ := kl34_lemma31_grouped_corrected A c hA hc
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, by linarith, ?_⟩
  intro x y hx hxy hyx α q a hcop hqL hqU hα am ham M hM hMU
  have heq := BlockSplit628.type_two_energy_eq_grouped x y M α (by linarith) hyx (by linarith) am (fun _ => 1)
  simp only [mul_one] at heq
  exact heq.trans_le (h x y hx hxy hyx α q a hcop hqL hqU hα am ham M hM hMU)

private theorem kl34_divisor_card_le {m r : ℕ} (hm : 0 < m) (hr : 0 < r) (hdiv : m ∣ r) : m.divisors.card ≤ r.divisors.card := by
  classical
  obtain ⟨c, rfl⟩ := hdiv
  have hc : c ≠ 0 := by
    rintro rfl
    simp at hr
  refine Finset.card_le_card ?_
  intro d hd
  have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
  exact Nat.mem_divisors.mpr ⟨hdm.trans (dvd_mul_right m c), Nat.mul_ne_zero hm.ne' hc⟩

private theorem kl34_conv_bound (c : ℕ) (am : ℕ → ℂ) (ham : ∀ m : ℕ, ‖am m‖ ≤ ((Nat.divisors m).card : ℝ) ^ c) (M : ℝ) (r : ℕ) : ‖∑ m ∈ r.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), am m‖ ≤ ((Nat.divisors r).card : ℝ) ^ (c + 1) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Nat.divisors_zero]
  · let T := r.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
    have hsum : ‖∑ m ∈ T, am m‖ ≤ ∑ _m ∈ T, ((Nat.divisors r).card : ℝ) ^ c := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      have hmd : m ∈ r.divisors := (Finset.mem_filter.mp hm).1
      have hmdvd : m ∣ r := Nat.dvd_of_mem_divisors hmd
      have hmpos : 0 < m := Nat.pos_of_mem_divisors hmd
      have hcard : ((Nat.divisors m).card : ℝ) ≤ ((Nat.divisors r).card : ℝ) := by exact_mod_cast kl34_divisor_card_le hmpos hr hmdvd
      exact (ham m).trans (pow_le_pow_left₀ (by positivity) hcard c)
    calc
      ‖∑ m ∈ T, am m‖ ≤ ∑ _m ∈ T, ((Nat.divisors r).card : ℝ) ^ c := hsum
      _ = (T.card : ℝ) * ((Nat.divisors r).card : ℝ) ^ c := by simp
      _ ≤ ((Nat.divisors r).card : ℝ) * ((Nat.divisors r).card : ℝ) ^ c := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_filter_le r.divisors (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
      _ = ((Nat.divisors r).card : ℝ) ^ (c + 1) := by rw [pow_succ']
private theorem kl34_small_reindex (D S : Finset ℕ) (hD : ∀ d ∈ D, 0 < d) (hS : ∀ m ∈ S, 0 < m) (am : ℕ → ℂ) (J : Finset ℕ) (f : ℕ → ℂ) : (∑ d ∈ D, ∑ m ∈ S, ∑ j ∈ J, (((ArithmeticFunction.moebius d : ℤ) : ℂ) * am m) * f (d * m * j)) = ∑ r ∈ (D.product S).image (fun p : ℕ × ℕ => p.1 * p.2), (∑ d ∈ r.divisors.filter (fun d : ℕ => d ∈ D ∧ r / d ∈ S), (((ArithmeticFunction.moebius d : ℤ) : ℂ) * am (r / d))) * ∑ j ∈ J, f (r * j) := by
  classical
  let P : Finset (ℕ × ℕ) := D.product S
  let b (r : ℕ) : ℂ := ∑ d ∈ r.divisors.filter (fun d : ℕ => d ∈ D ∧ r / d ∈ S),
      (((ArithmeticFunction.moebius d : ℤ) : ℂ) * am (r / d))
  have hleft : (∑ d ∈ D, ∑ m ∈ S, ∑ j ∈ J, (((ArithmeticFunction.moebius d : ℤ) : ℂ) * am m) * f (d * m * j)) = ∑ p ∈ P, ∑ j ∈ J, (((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * am p.2) * f (p.1 * p.2 * j) := by
    rw [← Finset.sum_product']
    rfl
  have hfib (r : ℕ) (hr : r ∈ P.image (fun p : ℕ × ℕ => p.1 * p.2)) : ∑ p ∈ P.filter (fun p : ℕ × ℕ => p.1 * p.2 = r), (((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * am p.2) = b r := by
    have hrpos : 0 < r := by
      obtain ⟨q, hqP, hqr⟩ := Finset.mem_image.mp hr
      have h1 : 0 < q.1 := hD q.1 (Finset.mem_product.mp hqP).1
      have h2 : 0 < q.2 := hS q.2 (Finset.mem_product.mp hqP).2
      rw [← hqr]
      exact Nat.mul_pos h1 h2
    refine Finset.sum_bij (fun p hp => p.1) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpP, hprod⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpD, hpS⟩ := Finset.mem_product.mp hpP
      have hp1pos : 0 < p.1 := hD p.1 hpD
      have hquot : r / p.1 = p.2 := by rw [← hprod, Nat.mul_div_cancel_left p.2 hp1pos]
      refine Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, hrpos.ne'⟩, hpD, ?_⟩
      rw [hquot]
      exact hpS
    · intro p hp q hq hpq
      obtain ⟨hpP, hprod⟩ := Finset.mem_filter.mp hp
      obtain ⟨hqP, hqprod⟩ := Finset.mem_filter.mp hq
      have hp1pos : 0 < p.1 := hD p.1 (Finset.mem_product.mp hpP).1
      apply Prod.ext hpq
      have hmul : p.1 * p.2 = p.1 * q.2 := by
        calc
          p.1 * p.2 = r := hprod
          _ = q.1 * q.2 := hqprod.symm
          _ = p.1 * q.2 := by rw [← hpq]
      exact Nat.eq_of_mul_eq_mul_left hp1pos hmul
    · intro d hd
      obtain ⟨hddiv, hdD, hquotS⟩ := Finset.mem_filter.mp hd
      have hdr : d ∣ r := Nat.dvd_of_mem_divisors hddiv
      refine ⟨(d, r / d), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hdD, hquotS⟩, Nat.mul_div_cancel' hdr⟩
    · intro p hp
      obtain ⟨hpP, hprod⟩ := Finset.mem_filter.mp hp
      have hp1pos : 0 < p.1 := hD p.1 (Finset.mem_product.mp hpP).1
      have hquot : r / p.1 = p.2 := by rw [← hprod, Nat.mul_div_cancel_left p.2 hp1pos]
      rw [hquot]
  calc
    (∑ d ∈ D, ∑ m ∈ S,
        ∑ j ∈ J, (((ArithmeticFunction.moebius d : ℤ) : ℂ) * am m) * f (d * m * j)) =
        ∑ p ∈ P, ∑ j ∈ J,
          (((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * am p.2) * f (p.1 * p.2 * j) := hleft
    _ = ∑ p ∈ P,
          ((((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * am p.2) *
            ∑ j ∈ J, f (p.1 * p.2 * j)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ r ∈ P.image (fun p : ℕ × ℕ => p.1 * p.2),
          ∑ p ∈ P.filter (fun p : ℕ × ℕ => p.1 * p.2 = r),
            ((((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * am p.2) *
              ∑ j ∈ J, f (p.1 * p.2 * j)) := by
        exact (Finset.sum_fiberwise_of_maps_to
          (s := P) (t := P.image (fun p : ℕ × ℕ => p.1 * p.2))
          (g := fun p : ℕ × ℕ => p.1 * p.2)
          (fun p hp => Finset.mem_image.mpr ⟨p, hp, rfl⟩)
          (fun p : ℕ × ℕ => ((((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * am p.2) *
            ∑ j ∈ J, f (p.1 * p.2 * j)))).symm
    _ = ∑ r ∈ P.image (fun p : ℕ × ℕ => p.1 * p.2),
          (∑ p ∈ P.filter (fun p : ℕ × ℕ => p.1 * p.2 = r),
            (((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * am p.2)) *
          ∑ j ∈ J, f (r * j) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hstep : (∑ p ∈ P.filter (fun p : ℕ × ℕ => p.1 * p.2 = r), ((((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * am p.2) * ∑ j ∈ J, f (p.1 * p.2 * j))) = ∑ p ∈ P.filter (fun p : ℕ × ℕ => p.1 * p.2 = r), ((((ArithmeticFunction.moebius p.1 : ℤ) : ℂ) * am p.2) * ∑ j ∈ J, f (r * j)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [(Finset.mem_filter.mp hp).2]
        rw [hstep, ← Finset.sum_mul, hfib r hr]
    _ = ∑ r ∈ P.image (fun p : ℕ × ℕ => p.1 * p.2),
        (∑ d ∈ r.divisors.filter (fun d : ℕ => d ∈ D ∧ r / d ∈ S),
          (((ArithmeticFunction.moebius d : ℤ) : ℂ) * am (r / d))) *
        ∑ j ∈ J, f (r * j) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have hf := hfib r hr
        simp only [b] at hf
        rw [hf]

private theorem kl34_small_b_bound (c : ℕ) (am : ℕ → ℂ) (ham : ∀ m : ℕ, ‖am m‖ ≤ ((Nat.divisors m).card : ℝ) ^ c) (D S : Finset ℕ) (r : ℕ) : ‖∑ d ∈ r.divisors.filter (fun d : ℕ => d ∈ D ∧ r / d ∈ S), (((ArithmeticFunction.moebius d : ℤ) : ℂ) * am (r / d))‖ ≤ ((Nat.divisors r).card : ℝ) ^ (c + 1) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [Nat.divisors_zero]
  · let T := r.divisors.filter (fun d : ℕ => d ∈ D ∧ r / d ∈ S)
    have hsum : ‖∑ d ∈ T, (((ArithmeticFunction.moebius d : ℤ) : ℂ) * am (r / d))‖ ≤ ∑ _d ∈ T, ((Nat.divisors r).card : ℝ) ^ c := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      have hddiv : d ∈ r.divisors := (Finset.mem_filter.mp hd).1
      have hdvd : d ∣ r := Nat.dvd_of_mem_divisors hddiv
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hddiv
      have hqpos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hr hdvd) hdpos
      have hqdvd : r / d ∣ r := by
        refine ⟨d, ?_⟩
        rw [Nat.mul_comm]
        exact (Nat.mul_div_cancel' hdvd).symm
      have hcard : ((Nat.divisors (r / d)).card : ℝ) ≤ ((Nat.divisors r).card : ℝ) := by exact_mod_cast kl34_divisor_card_le hqpos hr hqdvd
      have hmu : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      have hterm : ‖(((ArithmeticFunction.moebius d : ℤ) : ℂ) * am (r / d))‖ ≤ ((Nat.divisors r).card : ℝ) ^ c := by
        rw [norm_mul]
        calc
          ‖((ArithmeticFunction.moebius d : ℤ) : ℂ)‖ * ‖am (r / d)‖
              ≤ 1 * ((Nat.divisors (r / d)).card : ℝ) ^ c :=
            mul_le_mul hmu (ham (r / d)) (norm_nonneg _) zero_le_one
          _ ≤ 1 * ((Nat.divisors r).card : ℝ) ^ c :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard c) zero_le_one
          _ = ((Nat.divisors r).card : ℝ) ^ c := one_mul _
      exact hterm
    calc
      ‖∑ d ∈ T, (((ArithmeticFunction.moebius d : ℤ) : ℂ) * am (r / d))‖
          ≤ ∑ _d ∈ T, ((Nat.divisors r).card : ℝ) ^ c := hsum
      _ = (T.card : ℝ) * ((Nat.divisors r).card : ℝ) ^ c := by simp
      _ ≤ ((Nat.divisors r).card : ℝ) * ((Nat.divisors r).card : ℝ) ^ c := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Finset.card_filter_le r.divisors (fun d : ℕ => d ∈ D ∧ r / d ∈ S)
      _ = ((Nat.divisors r).card : ℝ) ^ (c + 1) := by rw [pow_succ']
private theorem kl34_scaled_dyadic_partition (P V : ℝ) (hP : 0 < P) (hPV : P ≤ V) (T : Finset ℕ) (hT : ∀ p ∈ T, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ V) (g : ℕ → ℂ) : (∑ p ∈ T, g p) = ∑ i ∈ Finset.range (Nat.log 2 ⌊V / P⌋₊ + 1), ∑ p ∈ T.filter (fun p : ℕ => P * (2 : ℝ) ^ i ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (P * (2 : ℝ) ^ i)), g p := by
  classical
  let Q : ℕ → ℕ := fun p => ⌊(p : ℝ) / P⌋₊
  have hQge : ∀ p ∈ T, 1 ≤ Q p := by
    intro p hp
    refine Nat.le_floor ?_
    simpa using (one_le_div hP).mpr (hT p hp).1
  have hQle : ∀ p ∈ T, Q p ≤ ⌊V / P⌋₊ := by
    intro p hp
    exact Nat.floor_mono (div_le_div_of_nonneg_right (hT p hp).2 hP.le)
  have hmem : ∀ p ∈ T, ∀ i : ℕ, (P * (2 : ℝ) ^ i ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (P * (2 : ℝ) ^ i)) ↔ Nat.log 2 (Q p) = i := by
    intro p hp i
    have hQpos : 0 < Q p := lt_of_lt_of_le Nat.zero_lt_one (hQge p hp)
    rw [Nat.log_eq_iff (b := 2) (n := Q p) (m := i)
      (Or.inr ⟨by norm_num, hQpos.ne'⟩)]
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
    have hdiv_floor : ((Q p : ℕ) : ℝ) ≤ (p : ℝ) / P :=
      Nat.floor_le (div_nonneg (Nat.cast_nonneg p) hP.le)
    have hdiv_lt : (p : ℝ) / P < ((Q p : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hpow2 : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ']
    constructor
    · rintro ⟨h1, h2⟩
      have hdiv1 : (2 : ℝ) ^ i ≤ (p : ℝ) / P := by
        rw [le_div_iff₀ hP]
        nlinarith only [h1]
      have hdiv2 : (p : ℝ) / P < (2 : ℝ) ^ (i + 1) := by
        rw [hpow2]
        rw [div_lt_iff₀ hP]
        nlinarith only [h2]
      have hfloorlo : 2 ^ i ≤ Q p := Nat.le_floor (by simpa using hdiv1)
      have hfloorhi : Q p < 2 ^ (i + 1) := by
        have hle : ((Q p : ℕ) : ℝ) ≤ (p : ℝ) / P := hdiv_floor
        have hlt : (p : ℝ) / P < (2 : ℝ) ^ (i + 1) := hdiv2
        have hcast : ((2 ^ (i + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (i + 1) := by push_cast; ring
        have : ((Q p : ℕ) : ℝ) < ((2 ^ (i + 1) : ℕ) : ℝ) := by rw [hcast]; exact lt_of_le_of_lt hle hlt
        exact_mod_cast this
      exact ⟨hfloorlo, hfloorhi⟩
    · rintro ⟨h1, h2⟩
      have hpowlo : ((2 ^ i : ℕ) : ℝ) ≤ ((Q p : ℕ) : ℝ) := by exact_mod_cast h1
      have hpowhi : ((Q p : ℕ) : ℝ) + 1 ≤ ((2 ^ (i + 1) : ℕ) : ℝ) := by
        have : Q p + 1 ≤ 2 ^ (i + 1) := Nat.succ_le_of_lt h2
        exact_mod_cast this
      have hcastlo : ((2 ^ i : ℕ) : ℝ) = (2 : ℝ) ^ i := by push_cast; ring
      have hcasthi : ((2 ^ (i + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (i + 1) := by push_cast; ring
      have hdivlo : (2 : ℝ) ^ i ≤ (p : ℝ) / P := by
        rw [hcastlo] at hpowlo
        exact hpowlo.trans hdiv_floor
      have hdivup : (p : ℝ) / P < 2 * (2 : ℝ) ^ i := by
        have : (p : ℝ) / P < (2 : ℝ) ^ (i + 1) := by
          rw [hcasthi] at hpowhi
          exact lt_of_lt_of_le hdiv_lt hpowhi
        rwa [hpow2] at this
      refine ⟨?_, ?_⟩
      · have := (le_div_iff₀ hP).mp hdivlo
        nlinarith only [this]
      · have := (div_lt_iff₀ hP).mp hdivup
        nlinarith only [this]
  calc
    (∑ p ∈ T, g p) =
        ∑ i ∈ Finset.range (Nat.log 2 ⌊V / P⌋₊ + 1),
          ∑ p ∈ T.filter (fun p : ℕ => Nat.log 2 (Q p) = i), g p := by
      exact (Finset.sum_fiberwise_of_maps_to
        (s := T) (t := Finset.range (Nat.log 2 ⌊V / P⌋₊ + 1))
        (g := fun p : ℕ => Nat.log 2 (Q p))
        (fun p hp => Finset.mem_range.mpr (by
          have h1 : Nat.log 2 (Q p) ≤ Nat.log 2 ⌊V / P⌋₊ :=
            Nat.log_mono_right (hQle p hp)
          have h2 : Nat.log 2 ⌊V / P⌋₊ ≤ ⌊V / P⌋₊ := Nat.log_le_self 2 _
          omega)) g).symm
    _ = ∑ i ∈ Finset.range (Nat.log 2 ⌊V / P⌋₊ + 1),
          ∑ p ∈ T.filter (fun p : ℕ =>
            P * (2 : ℝ) ^ i ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (P * (2 : ℝ) ^ i)), g p := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hpT, hlog⟩
        exact ⟨hpT, (hmem p hpT i).mpr hlog⟩
      · rintro ⟨hpT, hblk⟩
        exact ⟨hpT, (hmem p hpT i).mp hblk⟩

private theorem kl34_dvd_reindex (N d m : ℕ) (hd : 0 < d) (hm : 0 < m) (W : ℕ → Prop) [DecidablePred W] (hW0 : ¬ W 0) (hWb : ∀ n : ℕ, W n → n ≤ N) (χ : ℕ → ℂ) : (∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => d ∣ k ∧ W (m * k)), χ (m * k)) = (∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ => W (m * d * j)), χ (m * d * j)) := by
  classical
  refine Finset.sum_nbij' (fun k => k / d) (fun j => d * j) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hkT, hdk, hWk⟩ := Finset.mem_filter.mp hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hW0 (by simpa using hWk)
    have hjle : k / d ≤ N := (Nat.div_le_self k d).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkT))
    have hprod : d * (k / d) = k := Nat.mul_div_cancel' hdk
    have hmul : m * d * (k / d) = m * k := by rw [Nat.mul_assoc, hprod]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), ?_⟩
    rw [hmul]
    exact hWk
  · intro j hj
    obtain ⟨hjT, hWj⟩ := Finset.mem_filter.mp hj
    have hle : m * d * j ≤ N := hWb (m * d * j) hWj
    have hmdpos : 0 < m * d := Nat.mul_pos hm hd
    have hdj_le : d * j ≤ N := by
      have h1 : d * j ≤ m * (d * j) := Nat.le_mul_of_pos_left (d * j) hm
      have h2 : m * (d * j) = m * d * j := by rw [Nat.mul_assoc]
      exact h1.trans (by rw [h2]; exact hle)
    have hWk : W (m * (d * j)) := by simpa only [Nat.mul_assoc] using hWj
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hdj_le), dvd_mul_right d j, hWk⟩
  · intro k hk
    obtain ⟨_, hdk, _⟩ := Finset.mem_filter.mp hk
    exact Nat.mul_div_cancel' hdk
  · intro j _
    exact Nat.mul_div_cancel_left j hd
  · intro k hk
    obtain ⟨_, hdk, _⟩ := Finset.mem_filter.mp hk
    have hmul : m * d * (k / d) = m * k := by rw [Nat.mul_assoc, Nat.mul_div_cancel' hdk]
    rw [hmul]

set_option maxHeartbeats 800000 in
/-- LEAF Estimate the small-divisor part and record its finite-step square-integrability. After convolution of the bounded coefficients, the short quadratic mean-square estimate applies with a logarithmic saving. -/
theorem lemma34_small_d (c : ℕ) (A : ℝ) (hA : 0 < A) : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∃ C x0 : ℝ, 0 < C ∧ ∀ x y : ℝ, x0 ≤ x → x ^ (1 / 2 : ℝ) ≤ y → y ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y * Real.log x ^ (-B) → |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 → ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ ((Nat.divisors m).card : ℝ) ^ c) → ∀ M z : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ (-2 * B) → 2 ≤ z → z ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) → (let F : ℝ → ℂ := fun t => ∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ (d : ℝ) ≤ Real.log x ^ B), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)); IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume x (2 * x) ∧ (∫ t in x..(2 * x), ‖F t‖ ^ 2) ≤ C * y ^ 2 * Real.log x ^ (-A)) := by
  classical
  obtain ⟨B0, hB0pos, h31⟩ :=
    kl34_lemma31_divisor_weighted_corrected (A + 20) ((c : ℝ) + 1)
      (by linarith) (by positivity)
  refine ⟨max (2 * B0) 8, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_right _ _), ?_⟩
  intro B hB
  have hBhalf : B0 ≤ B / 2 := by
    have := (le_max_left (2 * B0) 8).trans hB
    linarith
  have hB8 : 8 ≤ B := (le_max_right (2 * B0) 8).trans hB
  obtain ⟨C0, x00, hC0pos, hx004, hk31⟩ := h31 (B / 2) hBhalf
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨C0, max x00 (max T0 (Real.exp 3)), hC0pos, ?_⟩
  intro x y hx hxy hyx α q a hcop hqlo hqhi hα am ham M z hM1 hM2 hz2 hz
  have hx00 : x00 ≤ x := (le_max_left _ _).trans hx
  have hxT0 : T0 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxexp : Real.exp 3 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx4 : 4 ≤ x := (by linarith [Real.add_one_le_exp (3 : ℝ)] : (4 : ℝ) ≤ Real.exp 3).trans hxexp
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 3) hxexp
  have hL3 : 3 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxexp
  have hL1 : 1 ≤ Real.log x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hxsqrt : Real.sqrt x ≤ y := by rwa [Real.sqrt_eq_rpow]
  have hy0 : 0 ≤ y := le_trans (Real.sqrt_nonneg x) hxsqrt
  have hLpow_le : Real.log x ^ B ≤ x ^ (1 / 4 : ℝ) := by
    have hb := hT0 x hxT0
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hLpos B),
      abs_of_pos (Real.rpow_pos_of_pos hxpos (1 / 4 : ℝ)), one_mul] at hb
    exact hb
  let L : ℝ := Real.log x
  let P0 : ℝ := Real.log x ^ B
  let Q : ℝ := Real.log x ^ (B / 2)
  let Rmax : ℝ := x ^ (1 / 4 : ℝ) / Q
  let N : ℕ := ⌊Real.sqrt (3 * x)⌋₊
  let Tf : Finset ℕ := Finset.range (N + 1)
  let Sf : Finset ℕ := (Finset.range (⌊2 * M⌋₊ + 1)).filter
    (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let Df : Finset ℕ := Tf.filter
    (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ (d : ℝ) ≤ Real.log x ^ B)
  let χ : ℕ → ℂ := fun n : ℕ => fourier (((n ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))
  let W : ℝ → ℕ → Prop := fun (t : ℝ) (n : ℕ) => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  let TR : Finset ℕ := (Finset.range (⌊Rmax⌋₊ + 1)).filter (fun r : ℕ => r ≠ 0)
  let b : ℕ → ℂ := fun r : ℕ =>
    ∑ d ∈ r.divisors.filter (fun d : ℕ => d ∈ Df ∧ r / d ∈ Sf),
      (((ArithmeticFunction.moebius d : ℤ) : ℂ) * am (r / d))
  let J : ℕ := Nat.log 2 ⌊Rmax⌋₊ + 1
  let aj : ℕ → ℕ → ℂ := fun i r : ℕ =>
    if (2 : ℝ) ^ i ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (2 : ℝ) ^ i then b r else 0
  let Srange : ℕ → Finset ℕ := fun i : ℕ =>
    (Finset.range (⌊2 * ((2 : ℝ) ^ i)⌋₊ + 1)).filter
      (fun r : ℕ => (2 : ℝ) ^ i ≤ (r : ℝ) ∧ (r : ℝ) < 2 * ((2 : ℝ) ^ i))
  let Gi : ℕ → ℝ → ℂ := fun i t =>
    ∑ r ∈ Srange i, ∑ k ∈ Tf.filter (fun k : ℕ => W t (r * k)), aj i r * χ (r * k)
  let F : ℝ → ℂ := fun t : ℝ =>
    ∑ d ∈ Df, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), am m * χ (m * k)
  have hP0pos : 0 < P0 := by
    dsimp only [P0]
    exact Real.rpow_pos_of_pos hLpos B
  have hQpos : 0 < Q := by
    dsimp only [Q]
    exact Real.rpow_pos_of_pos hLpos (B / 2)
  have hLrpow_add : Real.log x ^ B = Q * Q := by
    dsimp only [Q]
    rw [← Real.rpow_add hLpos]
    congr 1
    ring
  have hQge2 : 2 ≤ Q := by
    have hBhalf_ge : (4 : ℝ) ≤ B / 2 := by linarith
    have hpow4 : (3 : ℝ) ^ (4 : ℕ) ≤ Real.log x ^ (B / 2) := by
      have h1 : (3 : ℝ) ^ (4 : ℕ) ≤ Real.log x ^ (4 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hL3 4
      have h2 : Real.log x ^ (4 : ℕ) ≤ Real.log x ^ (B / 2) := by
        have := Real.rpow_le_rpow_of_exponent_le hL1 hBhalf_ge
        simpa [Real.rpow_natCast] using this
      exact h1.trans h2
    dsimp only [Q]
    nlinarith [hpow4]
  have hQge1 : 1 ≤ Q := by linarith
  have hQleX : Q ≤ x ^ (1 / 4 : ℝ) := by
    have hQleP : Q ≤ P0 := by
      dsimp only [Q, P0]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    exact hQleP.trans hLpow_le
  have hRmax1 : 1 ≤ Rmax := by
    dsimp only [Rmax]
    exact (one_le_div hQpos).mpr hQleX
  have hNpos : 0 < ⌊Rmax⌋₊ := Nat.floor_pos.mpr (by linarith [hRmax1])
  have hMpos : 0 < M := by linarith [hM1]
  have hSpos : ∀ m ∈ Sf, 0 < m := by
    intro m hm
    have hle := (Finset.mem_filter.mp hm).2.1
    exact_mod_cast lt_of_lt_of_le hMpos hle
  have hDpos : ∀ d ∈ Df, 0 < d := by
    intro d hd
    by_contra hnot
    have hd0 : d = 0 := by omega
    subst d
    have hR : ∀ p : ℕ, p.Prime → p ∣ 0 → (p : ℝ) < z := (Finset.mem_filter.mp hd).2.1
    obtain ⟨p, hzp, hp⟩ := Nat.exists_infinite_primes ⌈z⌉₊
    have hzle : z ≤ (p : ℝ) := by
      have h1 : z ≤ (⌈z⌉₊ : ℝ) := Nat.le_ceil z
      have h2 : (⌈z⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast hzp
      linarith
    exact absurd (hR p hp (dvd_zero p)) (not_lt.mpr hzle)
  have hMP0 : M * P0 ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ (-B) := by
    calc
      M * P0 ≤ (x ^ (1 / 4 : ℝ) * Real.log x ^ (-2 * B)) * Real.log x ^ B := by
        dsimp only [P0]
        exact mul_le_mul_of_nonneg_right hM2 (Real.rpow_nonneg hLpos.le B)
      _ = x ^ (1 / 4 : ℝ) * (Real.log x ^ (-2 * B) * Real.log x ^ B) := by ring
      _ = x ^ (1 / 4 : ℝ) * Real.log x ^ (-B) := by
        congr 1
        rw [← Real.rpow_add hLpos]
        congr 1
        ring
  have hpoweq2 : 2 * Real.log x ^ (-B) ≤ Real.log x ^ (-(B / 2)) := by
    rw [Real.rpow_neg hLpos.le B, Real.rpow_neg hLpos.le (B / 2)]
    field_simp
    rw [hLrpow_add]
    nlinarith [hQpos, hQge2]
  have hRBound : 2 * M * P0 ≤ Rmax := by
    have hxqnonneg : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hxpos.le _
    have hmul : 2 * (M * P0) ≤ x ^ (1 / 4 : ℝ) * (2 * Real.log x ^ (-B)) := by
      calc
        2 * (M * P0) ≤ 2 * (x ^ (1 / 4 : ℝ) * Real.log x ^ (-B)) := by gcongr
        _ = x ^ (1 / 4 : ℝ) * (2 * Real.log x ^ (-B)) := by ring
    calc
      2 * M * P0 = 2 * (M * P0) := by ring
      _ ≤ x ^ (1 / 4 : ℝ) * (2 * Real.log x ^ (-B)) := hmul
      _ ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ (-(B / 2)) :=
        mul_le_mul_of_nonneg_left hpoweq2 hxqnonneg
      _ = Rmax := by
        dsimp only [Rmax, Q]
        rw [Real.rpow_neg hLpos.le (B / 2)]
        ring
  have hymargin : Real.sqrt x * Q ≤ y := by
    have hxhalf_pos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hL2Bpos : 0 < Real.log x ^ (2 * B) := Real.rpow_pos_of_pos hLpos _
    have h2le : (2 : ℝ) ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) := hz2.trans hz
    have hprod := mul_le_mul_of_nonneg_right h2le (mul_nonneg hxhalf_pos.le hL2Bpos.le)
    have hxmul : x ^ (-1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hxpos]
      norm_num
    have hLmul : Real.log x ^ (-2 * B) * Real.log x ^ (2 * B) = 1 := by
      rw [← Real.rpow_add hLpos]
      rw [show -2 * B + 2 * B = (0 : ℝ) by ring, Real.rpow_zero]
    have hsimp : (y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B)) * (x ^ (1 / 2 : ℝ) * Real.log x ^ (2 * B)) = y := by
      calc
        _ = y * (x ^ (-1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) *
              (Real.log x ^ (-2 * B) * Real.log x ^ (2 * B)) := by ring
        _ = y := by rw [hxmul, hLmul]; ring
    rw [hsimp] at hprod
    have h2y : 2 * x ^ (1 / 2 : ℝ) * Real.log x ^ (2 * B) ≤ y := by linarith
    have hLpow_ge : Q ≤ Real.log x ^ (2 * B) := by
      dsimp only [Q]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    calc
      Real.sqrt x * Q ≤ Real.sqrt x * Real.log x ^ (2 * B) :=
        mul_le_mul_of_nonneg_left hLpow_ge (Real.sqrt_nonneg x)
      _ = x ^ (1 / 2 : ℝ) * Real.log x ^ (2 * B) := by rw [Real.sqrt_eq_rpow]
      _ ≤ 2 * x ^ (1 / 2 : ℝ) * Real.log x ^ (2 * B) := by
        have hxhalf_nonneg : 0 ≤ x ^ (1 / 2 : ℝ) := Real.rpow_nonneg hxpos.le _
        have hL2B_nonneg : 0 ≤ Real.log x ^ (2 * B) := Real.rpow_nonneg hLpos.le _
        nlinarith [mul_nonneg hxhalf_nonneg hL2B_nonneg]
      _ ≤ y := h2y
  have hb_support : ∀ r : ℕ, ⌊Rmax⌋₊ < r → b r = 0 := by
    intro r hr
    dsimp only [b]
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨hddiv, hdDf, hquotSf⟩ := Finset.mem_filter.mp hd
    have hdvd : d ∣ r := Nat.dvd_of_mem_divisors hddiv
    have hdP : (d : ℝ) ≤ P0 := (Finset.mem_filter.mp hdDf).2.2
    have hm_lt : ((r / d : ℕ) : ℝ) < 2 * M := (Finset.mem_filter.mp hquotSf).2.2
    have hr_eq : (r : ℝ) = (d : ℝ) * ((r / d : ℕ) : ℝ) := by
      have h1 : d * (r / d) = r := Nat.mul_div_cancel' hdvd
      calc
        (r : ℝ) = ((d * (r / d) : ℕ) : ℝ) := by rw [h1]
        _ = (d : ℝ) * ((r / d : ℕ) : ℝ) := by push_cast; ring
    have hm_nonneg : 0 ≤ ((r / d : ℕ) : ℝ) := Nat.cast_nonneg _
    have hrle : (r : ℝ) ≤ Rmax := by
      rw [hr_eq]
      calc
        (d : ℝ) * ((r / d : ℕ) : ℝ) ≤ P0 * (2 * M) := by exact mul_le_mul hdP hm_lt.le hm_nonneg hP0pos.le
        _ ≤ Rmax := by
          have : P0 * (2 * M) = 2 * M * P0 := by ring
          rw [this]; exact hRBound
    have hrgt : Rmax < (r : ℝ) :=
      (Nat.floor_lt (by positivity : (0 : ℝ) ≤ Rmax)).mp hr
    linarith
  have himg_sub : (Df.product Sf).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ TR := by
    intro r hr
    obtain ⟨p, hpP, hprod⟩ := Finset.mem_image.mp hr
    obtain ⟨hpD, hpS⟩ := Finset.mem_product.mp hpP
    have hp1pos : 0 < p.1 := hDpos p.1 hpD
    have hp2pos : 0 < p.2 := hSpos p.2 hpS
    have hprodpos : 0 < r := by
      rw [← hprod]
      exact Nat.mul_pos hp1pos hp2pos
    have hp1P : (p.1 : ℝ) ≤ P0 := (Finset.mem_filter.mp hpD).2.2
    have hp2lt : (p.2 : ℝ) < 2 * M := (Finset.mem_filter.mp hpS).2.2
    have hp2nonneg : 0 ≤ (p.2 : ℝ) := Nat.cast_nonneg _
    have hrle : (r : ℝ) ≤ Rmax := by
      have hprodcast : (r : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by rw [← hprod]; push_cast; ring
      rw [hprodcast]
      calc
        (p.1 : ℝ) * (p.2 : ℝ) ≤ P0 * (2 * M) :=
          mul_le_mul hp1P hp2lt.le hp2nonneg hP0pos.le
        _ ≤ Rmax := by
          have : P0 * (2 * M) = 2 * M * P0 := by ring
          rw [this]; exact hRBound
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hrle)), hprodpos.ne'⟩
  have hb_zero_notimg : ∀ r ∈ TR, r ∉ (Df.product Sf).image (fun p : ℕ × ℕ => p.1 * p.2) → b r = 0 := by
    intro r hrTR hrnot
    dsimp only [b]
    refine Finset.sum_eq_zero fun d hd => ?_
    exfalso
    apply hrnot
    obtain ⟨hddiv, hdDf, hquotSf⟩ := Finset.mem_filter.mp hd
    have hdr : d ∣ r := Nat.dvd_of_mem_divisors hddiv
    refine Finset.mem_image.mpr ⟨(d, r / d), Finset.mem_product.mpr ⟨hdDf, hquotSf⟩, ?_⟩
    exact Nat.mul_div_cancel' hdr
  have hpoint (t : ℝ) (htx : x ≤ t) (ht2 : t ≤ 2 * x) : F t = ∑ r ∈ TR, b r * ∑ k ∈ Tf.filter (fun k : ℕ => W t (r * k)), χ (r * k) := by
    have htpos : 0 < t := lt_of_lt_of_le hxpos htx
    have hW0 : ¬ W t 0 := by
      dsimp only [W]
      rintro ⟨h1, -⟩
      norm_num at h1
      linarith
    have hWb : ∀ n : ℕ, W t n → n ≤ N := by
      intro n hn
      have hn' : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y := by simpa [W] using hn
      exact (Prep1122KLLemma31Cases.window_n_bound hxpos hyx htx ht2 n hn').2
    have h1 : F t = ∑ d ∈ Df, ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), ((((ArithmeticFunction.moebius d : ℤ) : ℂ) * am m) * χ (m * k)) := by
      dsimp only [F]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      ring
    have h2 : (∑ d ∈ Df, ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), ((((ArithmeticFunction.moebius d : ℤ) : ℂ) * am m) * χ (m * k))) = ∑ d ∈ Df, ∑ m ∈ Sf, ∑ j ∈ Tf, ((((ArithmeticFunction.moebius d : ℤ) : ℂ) * am m) * (if W t (d * m * j) then χ (d * m * j) else 0)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdposd : 0 < d := hDpos d hd
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmposm : 0 < m := hSpos m hm
      have hD := kl34_dvd_reindex N d m hdposd hmposm (W t) hW0 hWb
        (fun n : ℕ => ((((ArithmeticFunction.moebius d : ℤ) : ℂ) * am m) * χ n))
      rw [hD]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hWj : W t (d * m * j)
      · have hWj' : W t (m * d * j) := by
          have hmul : m * d * j = d * m * j := by ring
          rw [hmul]; exact hWj
        have hmul : d * m * j = m * d * j := by ring
        simp [hWj, hWj', hmul]
      · have hWj' : ¬ W t (m * d * j) := by
          intro h
          apply hWj
          have hmul : m * d * j = d * m * j := by ring
          rwa [hmul] at h
        simp [hWj, hWj']
    have h3 : (∑ d ∈ Df, ∑ m ∈ Sf, ∑ j ∈ Tf, ((((ArithmeticFunction.moebius d : ℤ) : ℂ) * am m) * (if W t (d * m * j) then χ (d * m * j) else 0))) = ∑ r ∈ (Df.product Sf).image (fun p : ℕ × ℕ => p.1 * p.2), b r * ∑ j ∈ Tf, (if W t (r * j) then χ (r * j) else 0) := by
      exact kl34_small_reindex Df Sf hDpos hSpos am Tf
        (fun n : ℕ => if W t n then χ n else 0)
    have h4 : (∑ r ∈ (Df.product Sf).image (fun p : ℕ × ℕ => p.1 * p.2), b r * ∑ j ∈ Tf, (if W t (r * j) then χ (r * j) else 0)) = ∑ r ∈ TR, b r * ∑ j ∈ Tf, (if W t (r * j) then χ (r * j) else 0) := by
      refine Finset.sum_subset himg_sub fun r hrTR hrnot => ?_
      simp [hb_zero_notimg r hrTR hrnot]
    have h5 : (∑ r ∈ TR, b r * ∑ j ∈ Tf, (if W t (r * j) then χ (r * j) else 0)) = ∑ r ∈ TR, b r * ∑ k ∈ Tf.filter (fun k : ℕ => W t (r * k)), χ (r * k) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      congr 1
      rw [Finset.sum_filter]
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  have hTRmem : ∀ r ∈ TR, (1 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ Rmax := by
    intro r hr
    obtain ⟨hrrange, hr0⟩ := Finset.mem_filter.mp hr
    have hrle : r ≤ ⌊Rmax⌋₊ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrrange)
    have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
    refine ⟨by exact_mod_cast hrpos, ?_⟩
    exact (by exact_mod_cast hrle : (r : ℝ) ≤ (⌊Rmax⌋₊ : ℝ)).trans (Nat.floor_le (by positivity : (0 : ℝ) ≤ Rmax))
  have hGi_blocksum : ∀ i : ℕ, ∀ t : ℝ, (∑ r ∈ TR.filter (fun r : ℕ => (2 : ℝ) ^ i ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (2 : ℝ) ^ i), b r * ∑ k ∈ Tf.filter (fun k : ℕ => W t (r * k)), χ (r * k)) = Gi i t := by
    intro i t
    dsimp only [Gi]
    simp_rw [← Finset.mul_sum]
    have hsub : TR.filter (fun r : ℕ => (2 : ℝ) ^ i ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (2 : ℝ) ^ i) ⊆ Srange i := by
      intro r hr
      obtain ⟨hrTR, hrblk⟩ := Finset.mem_filter.mp hr
      refine Finset.mem_filter.mpr ⟨?_, hrblk⟩
      refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hrblk.2.le))
    have hstep : (∑ r ∈ TR.filter (fun r : ℕ => (2 : ℝ) ^ i ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (2 : ℝ) ^ i), b r * ∑ k ∈ Tf.filter (fun k : ℕ => W t (r * k)), χ (r * k)) = ∑ r ∈ TR.filter (fun r : ℕ => (2 : ℝ) ^ i ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (2 : ℝ) ^ i), aj i r * ∑ k ∈ Tf.filter (fun k : ℕ => W t (r * k)), χ (r * k) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hblk := (Finset.mem_filter.mp hr).2
      dsimp only [aj]
      rw [if_pos hblk]
    rw [hstep]
    refine Finset.sum_subset hsub fun r hrS hrNot => ?_
    have hrblk := (Finset.mem_filter.mp hrS).2
    have hrTR : r ∉ TR := by
      intro hmem
      exact hrNot (Finset.mem_filter.mpr ⟨hmem, hrblk⟩)
    have hb0 : b r = 0 := by
      by_cases hle : r ≤ ⌊Rmax⌋₊
      · have hr0 : r ≠ 0 := by
          intro h0
          subst r
          have hpowpos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
          have hle0 : (2 : ℝ) ^ i ≤ 0 := by simpa using hrblk.1
          exact (not_le_of_gt hpowpos) hle0
        exact absurd (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hr0⟩) hrTR
      · exact hb_support r (by omega)
    dsimp only [aj]
    rw [if_pos hrblk, hb0, zero_mul]
  have hF_decomp : ∀ t : ℝ, x ≤ t → t ≤ 2 * x → F t = ∑ i ∈ Finset.range J, Gi i t := by
    intro t htx ht2
    rw [hpoint t htx ht2]
    have hpart := kl34_scaled_dyadic_partition 1 Rmax (by norm_num) hRmax1 TR hTRmem
      (fun r : ℕ => b r * ∑ k ∈ Tf.filter (fun k : ℕ => W t (r * k)), χ (r * k))
    have hpart' : (∑ r ∈ TR, b r * ∑ k ∈ Tf.filter (fun k : ℕ => W t (r * k)), χ (r * k)) = ∑ i ∈ Finset.range J, ∑ r ∈ TR.filter (fun r : ℕ => 1 * (2 : ℝ) ^ i ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (1 * (2 : ℝ) ^ i)), b r * ∑ k ∈ Tf.filter (fun k : ℕ => W t (r * k)), χ (r * k) := by
      simpa [J, one_div] using hpart
    rw [hpart']
    refine Finset.sum_congr rfl fun i hi => ?_
    simpa [one_mul] using hGi_blocksum i t
  have hGi_bound : ∀ i ∈ Finset.range J, IntervalIntegrable (fun t : ℝ => ‖Gi i t‖ ^ 2) volume x (2 * x) ∧ (∫ t in x..(2 * x), ‖Gi i t‖ ^ 2) ≤ C0 * y ^ 2 / Real.log x ^ (A + 20) := by
    intro i hiJ
    have hi : i < J := Finset.mem_range.mp hiJ
    have hMge1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    have hMleRmax : (2 : ℝ) ^ i ≤ Rmax := by
      have hi_le : i ≤ Nat.log 2 ⌊Rmax⌋₊ := by dsimp only [J] at hi; omega
      have hpowle : 2 ^ i ≤ 2 ^ Nat.log 2 ⌊Rmax⌋₊ :=
        Nat.pow_le_pow_right (by norm_num) hi_le
      have hlogle : 2 ^ Nat.log 2 ⌊Rmax⌋₊ ≤ ⌊Rmax⌋₊ :=
        Nat.pow_log_le_self 2 (Nat.ne_of_gt hNpos)
      have hfloor_le : ((⌊Rmax⌋₊ : ℕ) : ℝ) ≤ Rmax :=
        Nat.floor_le (by positivity : (0 : ℝ) ≤ Rmax)
      have hcast : ((2 : ℝ) ^ i) = ((2 ^ i : ℕ) : ℝ) := by push_cast; ring
      have hnat : 2 ^ i ≤ ⌊Rmax⌋₊ := hpowle.trans hlogle
      have hcast1 : ((2 ^ i : ℕ) : ℝ) ≤ ((⌊Rmax⌋₊ : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [hcast]
      exact hcast1.trans hfloor_le
    have hMleRmax' : (2 : ℝ) ^ i ≤ x ^ (1 / 4 : ℝ) / Real.log x ^ (B / 2) := by simpa [Rmax, Q] using hMleRmax
    have hxsqrtQ : Real.sqrt x * Real.log x ^ (B / 2) ≤ y := by simpa [Q] using hymargin
    have hqlo' : Real.log x ^ (B / 2) ≤ (q : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : B / 2 ≤ B)
      exact this.trans hqlo
    have hqhi' : (q : ℝ) ≤ y / Real.log x ^ (B / 2) := by
      have hexp : Real.log x ^ (-B) ≤ Real.log x ^ (-(B / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : -B ≤ -(B / 2))
      calc
        (q : ℝ) ≤ y * Real.log x ^ (-B) := hqhi
        _ ≤ y * Real.log x ^ (-(B / 2)) := mul_le_mul_of_nonneg_left hexp hy0
        _ = y / Real.log x ^ (B / 2) := by
             rw [Real.rpow_neg hLpos.le (B / 2)]
             ring
    have hai : ∀ r : ℕ, r ≠ 0 → ‖aj i r‖ ≤ ((Nat.divisors r).card : ℝ) ^ ((c : ℝ) + 1) := by
      intro r hr
      dsimp only [aj]
      by_cases hblk : (2 : ℝ) ^ i ≤ (r : ℝ) ∧ (r : ℝ) < 2 * (2 : ℝ) ^ i
      · rw [if_pos hblk]
        have hbnd := kl34_small_b_bound c am ham Df Sf r
        have hconv : ((Nat.divisors r).card : ℝ) ^ ((c : ℝ) + 1) = ((Nat.divisors r).card : ℝ) ^ (c + 1) := by
          rw [show (c : ℝ) + 1 = ((c + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        rw [hconv]
        exact hbnd
      · rw [if_neg hblk, norm_zero]
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hbound := hk31 x y hx00 hxsqrtQ hyx α q a hcop hqlo' hqhi' hα
      (fun r : ℕ => aj i r) hai ((2 : ℝ) ^ i) hMge1 hMleRmax'
    constructor
    · have hint := lemma34_moebius_sq_intervalIntegrable ({1} : Finset ℕ) (Srange i) Tf
        (fun r : ℕ => aj i r) α y x (2 * x)
      simpa [Gi, Srange, Tf, χ, W] using hint
    · simpa only [Gi, Srange, Tf, χ, W] using hbound
  obtain ⟨Jx, hJx, hJxlog⟩ := BlockSplit628.dyadic_count (by linarith : 3 ≤ x)
  have hRmax_le_x : Rmax ≤ x := by
    have h1 : Rmax ≤ x ^ (1 / 4 : ℝ) := by
      dsimp only [Rmax]
      exact div_le_self (Real.rpow_nonneg hxpos.le _) (by linarith [hQge2])
    have h2 : x ^ (1 / 4 : ℝ) ≤ x := by
      simpa [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
          (by norm_num : (1 / 4 : ℝ) ≤ 1)
    exact h1.trans h2
  have hfloor_lt : ⌊Rmax⌋₊ < 2 ^ Jx := by
    have hRmax_nonneg : 0 ≤ Rmax := by
      dsimp only [Rmax]
      exact div_nonneg (Real.rpow_nonneg hxpos.le _) hQpos.le
    have hreal : ((⌊Rmax⌋₊ : ℕ) : ℝ) < ((2 ^ Jx : ℕ) : ℝ) := by
      have hpowcast : ((2 ^ Jx : ℕ) : ℝ) = (2 : ℝ) ^ Jx := by push_cast; ring
      rw [hpowcast]
      exact lt_of_le_of_lt ((Nat.floor_le hRmax_nonneg).trans hRmax_le_x) hJx
    exact_mod_cast hreal
  have hlog_lt : Nat.log 2 ⌊Rmax⌋₊ < Jx :=
    Nat.log_lt_of_lt_pow (Nat.ne_of_gt hNpos) hfloor_lt
  have hJle : J ≤ Jx := by dsimp only [J]; omega
  have hJbound : (J : ℝ) ≤ 3 * Real.log x := by
    have h1 : (J : ℝ) ≤ (Jx : ℝ) := by exact_mod_cast hJle
    exact h1.trans hJxlog
  have hJsq : (J : ℝ) ^ 2 ≤ 9 * (Real.log x) ^ 2 := by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    nlinarith [hJbound, hL3]
  have hintF : IntervalIntegrable (fun t : ℝ => ‖F t‖ ^ 2) volume x (2 * x) := by
    have hint := lemma34_moebius_sq_intervalIntegrable Df Sf Tf am α y x (2 * x)
    simpa [F, Df, Sf, Tf, χ, W] using hint
  have hintsum : IntervalIntegrable (fun t : ℝ => ∑ i ∈ Finset.range J, ‖Gi i t‖ ^ 2) volume x (2 * x) := by
    have h := IntervalIntegrable.sum (Finset.range J) (fun i hi => (hGi_bound i hi).1)
    convert h using 1
    ext t
    rw [Finset.sum_apply]
  have hRint : IntervalIntegrable
      (fun t : ℝ => (J : ℝ) * ∑ i ∈ Finset.range J, ‖Gi i t‖ ^ 2) volume x (2 * x) :=
    hintsum.const_mul (J : ℝ)
  have hmono : (∫ t in x..(2 * x), ‖F t‖ ^ 2) ≤ ∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Gi i t‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith : x ≤ 2 * x) hintF hRint fun t ht => ?_
    have hcauchy : ‖F t‖ ^ 2 ≤ (J : ℝ) * ∑ i ∈ Finset.range J, ‖Gi i t‖ ^ 2 := by
      have hdecomp : F t = ∑ i ∈ Finset.range J, Gi i t := hF_decomp t ht.1 ht.2
      rw [hdecomp]
      calc
        ‖∑ i ∈ Finset.range J, Gi i t‖ ^ 2
            ≤ (∑ i ∈ Finset.range J, ‖Gi i t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ ((Finset.range J).card : ℝ) * ∑ i ∈ Finset.range J, ‖Gi i t‖ ^ 2 :=
          (by simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.range J) (f := fun i => ‖Gi i t‖)))
        _ = (J : ℝ) * ∑ i ∈ Finset.range J, ‖Gi i t‖ ^ 2 := by rw [Finset.card_range]
    exact hcauchy
  have hIntRHS : (∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Gi i t‖ ^ 2) = (J : ℝ) * ∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Gi i t‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_finsetSum (fun i hi => (hGi_bound i hi).1)
  have hsumBound : (∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Gi i t‖ ^ 2) ≤ (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by
    rw [hIntRHS]
    have hsumle : (∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Gi i t‖ ^ 2) ≤ (J : ℝ) * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by
      calc
        (∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Gi i t‖ ^ 2)
            ≤ ∑ _i ∈ Finset.range J, (C0 * y ^ 2 / Real.log x ^ (A + 20)) :=
          Finset.sum_le_sum fun i hi => (hGi_bound i hi).2
        _ = (J : ℝ) * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      (J : ℝ) * (∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Gi i t‖ ^ 2)
          ≤ (J : ℝ) * ((J : ℝ) * (C0 * y ^ 2 / Real.log x ^ (A + 20))) :=
        mul_le_mul_of_nonneg_left hsumle (Nat.cast_nonneg J)
      _ = (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by ring
  have hFinalK : (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) ≤ C0 * y ^ 2 * Real.log x ^ (-A) := by
    have hL2eq : (Real.log x) ^ 2 = Real.log x ^ (2 : ℝ) :=
      (Real.rpow_natCast (Real.log x) 2).symm
    have hratio : Real.log x ^ (2 : ℝ) / Real.log x ^ (A + 20) = Real.log x ^ (-A) * Real.log x ^ (-18 : ℝ) := by
      rw [← Real.rpow_sub hLpos]
      have hexp : (2 : ℝ) - (A + 20) = (-A) + (-18 : ℝ) := by ring
      rw [hexp, Real.rpow_add hLpos]
    have hL18ge : (9 : ℝ) ≤ Real.log x ^ (18 : ℝ) := by
      have h1 : (3 : ℝ) ^ (18 : ℕ) ≤ Real.log x ^ (18 : ℝ) := by
        have hcast : Real.log x ^ (18 : ℝ) = Real.log x ^ (18 : ℕ) :=
          Real.rpow_natCast (Real.log x) 18
        rw [hcast]
        exact pow_le_pow_left₀ (by norm_num) hL3 18
      exact (by norm_num : (9 : ℝ) ≤ (3 : ℝ) ^ (18 : ℕ)).trans h1
    have hpow18 : 9 * Real.log x ^ (-18 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hLpos.le (18 : ℝ)]
      rw [show (9 : ℝ) * (Real.log x ^ (18 : ℝ))⁻¹ =
          9 / Real.log x ^ (18 : ℝ) by ring]
      have hpos18 : 0 < Real.log x ^ (18 : ℝ) := Real.rpow_pos_of_pos hLpos _
      rw [div_le_one hpos18]
      exact hL18ge
    calc
      (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20))
          ≤ (9 * (Real.log x) ^ 2) * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by
        gcongr
      _ = 9 * C0 * y ^ 2 * (Real.log x ^ (2 : ℝ) / Real.log x ^ (A + 20)) := by
        rw [hL2eq]
        ring
      _ = 9 * C0 * y ^ 2 * (Real.log x ^ (-A) * Real.log x ^ (-18 : ℝ)) := by rw [hratio]
      _ = C0 * y ^ 2 * Real.log x ^ (-A) * (9 * Real.log x ^ (-18 : ℝ)) := by ring
      _ ≤ C0 * y ^ 2 * Real.log x ^ (-A) * 1 := by gcongr
      _ = C0 * y ^ 2 * Real.log x ^ (-A) := by ring
  refine ⟨hintF, ?_⟩
  calc
    (∫ t in x..(2 * x), ‖F t‖ ^ 2)
        ≤ ∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Gi i t‖ ^ 2 := hmono
    _ ≤ (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := hsumBound
    _ ≤ C0 * y ^ 2 * Real.log x ^ (-A) := hFinalK



private theorem kl34_product_sum_reindex (N : ℕ) (Sf : Finset ℕ) (hSf : ∀ m ∈ Sf, 0 < m) (D : ℕ) (hD : 0 < D) (am : ℕ → ℂ) (b : ℕ → ℂ) (hb : ∀ r : ℕ, b r = ∑ m ∈ r.divisors.filter (fun m : ℕ => m ∈ Sf), am m) (χ : ℕ → ℂ) (W : ℕ → Prop) [DecidablePred W] (hW0 : ¬ W 0) (hWb : ∀ n : ℕ, W n → n ≤ N) : (∑ m ∈ Sf, ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ => W (D * (m * j))), am m * χ (D * (m * j))) = ∑ r ∈ (Finset.range (N + 1)).filter (fun r : ℕ => W (D * r)), b r * χ (D * r) := by
  classical
  let g : ℕ → ℂ := fun r => if W (D * r) then χ (D * r) else 0
  have hR : ∀ m ∈ Sf, 0 < m := hSf
  have hP : ∀ n : ℕ, W (D * n) → 0 < n ∧ n ≤ N := by
    intro n hn
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hW0 (by simpa using hn)
    refine ⟨Nat.pos_of_ne_zero hn0, ?_⟩
    have hle : D * n ≤ N := hWb (D * n) hn
    have h1 : n ≤ D * n := Nat.le_mul_of_pos_left n hD
    exact h1.trans hle
  have h := LeanLab.KumchevLiu2007.BlockSplit628.upper_half_bilinear_reindex Sf N am
    (fun _ => (1 : ℂ)) g (fun r : ℕ => W (D * r)) hR hP
  have hLHS : (∑ m ∈ Sf, ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ => W (D * (m * j))), am m * χ (D * (m * j))) = ∑ m ∈ Sf, ∑ k ∈ (Finset.range (N + 1)).filter (fun k : ℕ => W (D * (m * k))), am m * (1 : ℂ) * g (m * k) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    have hWk := (Finset.mem_filter.mp hk).2
    have hgk : g (m * k) = χ (D * (m * k)) := by
      dsimp only [g]
      rw [if_pos hWk]
    rw [hgk]
    ring
  have hRHS : (∑ n ∈ (Finset.range (N + 1)).filter (fun n : ℕ => W (D * n)), (∑ m ∈ n.divisors.filter (fun m : ℕ => m ∈ Sf), am m * (1 : ℂ)) * g n) = ∑ r ∈ (Finset.range (N + 1)).filter (fun r : ℕ => W (D * r)), b r * χ (D * r) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hWr := (Finset.mem_filter.mp hr).2
    have hgr : g r = χ (D * r) := by
      dsimp only [g]
      rw [if_pos hWr]
    rw [hgr, hb r]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    ring
  rw [hLHS, h]
  exact hRHS

set_option maxHeartbeats 800000 in
/-- LEAF Estimate the middle-divisor part and record its finite-step square-integrability. The bilinear short-window estimate applies to the two divisor-bounded coefficient sequences with a logarithmic saving. -/
theorem lemma34_middle_d (c : ℕ) (A : ℝ) (hA : 0 < A) : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∃ C x0 : ℝ, 0 < C ∧ ∀ x y : ℝ, x0 ≤ x → x ^ (1 / 2 : ℝ) ≤ y → y ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y * Real.log x ^ (-B) → |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 → ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ ((Nat.divisors m).card : ℝ) ^ c) → ∀ M z : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ (-2 * B) → 2 ≤ z → z ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) → (let F : ℝ → ℂ := fun t => ∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ Real.log x ^ B < (d : ℝ) ∧ (d : ℝ) ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B)), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)); IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume x (2 * x) ∧ (∫ t in x..(2 * x), ‖F t‖ ^ 2) ≤ C * y ^ 2 * Real.log x ^ (-A)) := by
  classical
  obtain ⟨B0, hB0pos, h32⟩ :=
    BlockSplit628.lemma32_grouped (A + 20) ((c : ℝ) + 1)
      (by linarith) (by positivity)
  refine ⟨max (2 * B0) 8, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_right _ _), ?_⟩
  intro B hB
  have hBhalf : B0 ≤ B / 2 := by
    have := (le_max_left (2 * B0) 8).trans hB
    linarith
  have hB8 : 8 ≤ B := (le_max_right (2 * B0) 8).trans hB
  obtain ⟨C0, x00, hC0pos, hx00_2, hk32⟩ := h32 (B / 2) hBhalf
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨C0, max x00 (max T0 (Real.exp 3)), hC0pos, ?_⟩
  intro x y hx hxy hyx α q a hcop hqlo hqhi hα am ham M z hM1 hM2 hz2 hz
  have hx00 : x00 ≤ x := (le_max_left _ _).trans hx
  have hxT0 : T0 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxexp : Real.exp 3 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx4 : 4 ≤ x := (by linarith [Real.add_one_le_exp (3 : ℝ)] : (4 : ℝ) ≤ Real.exp 3).trans hxexp
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 3) hxexp
  have hL3 : 3 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxexp
  have hL1 : 1 ≤ Real.log x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hxsqrt : Real.sqrt x ≤ y := by rwa [Real.sqrt_eq_rpow]
  have hy0 : 0 ≤ y := le_trans (Real.sqrt_nonneg x) hxsqrt
  have hLpow_le : Real.log x ^ B ≤ x ^ (1 / 4 : ℝ) := by
    have hb := hT0 x hxT0
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hLpos B),
      abs_of_pos (Real.rpow_pos_of_pos hxpos (1 / 4 : ℝ)), one_mul] at hb
    exact hb
  let L : ℝ := Real.log x
  let P0 : ℝ := Real.log x ^ B
  let V : ℝ := y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B)
  let Wmid : ℕ := ⌊P0⌋₊ + 1
  let N : ℕ := ⌊Real.sqrt (3 * x)⌋₊
  let Tf : Finset ℕ := Finset.range (N + 1)
  let Sf : Finset ℕ := (Finset.range (⌊2 * M⌋₊ + 1)).filter
    (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let Dm : Finset ℕ := Tf.filter
    (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧
      Real.log x ^ B < (d : ℝ) ∧ (d : ℝ) ≤ V)
  let χ : ℕ → ℂ := fun n : ℕ => fourier (((n ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))
  let W : ℝ → ℕ → Prop := fun (t : ℝ) (n : ℕ) => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  let b : ℕ → ℂ := fun r : ℕ => ∑ m ∈ r.divisors.filter (fun m : ℕ => m ∈ Sf), am m
  let J : ℕ := Nat.log 2 ⌊V / (Wmid : ℝ)⌋₊ + 1
  let Mi : ℕ → ℝ := fun i : ℕ => (Wmid : ℝ) * (2 : ℝ) ^ i
  let ai : ℕ → ℕ → ℂ := fun i d : ℕ =>
    if d ∈ Dm ∧ Mi i ≤ (d : ℝ) ∧ (d : ℝ) < 2 * Mi i then
      (((ArithmeticFunction.moebius d : ℤ) : ℂ)) else 0
  let Ei : ℕ → ℝ → ℂ := fun i t =>
    ∑ n ∈ Tf.filter (fun n : ℕ => W t n),
      (∑ d ∈ n.divisors.filter (fun d : ℕ => Mi i ≤ (d : ℝ) ∧ (d : ℝ) < 2 * Mi i),
        ai i d * b (n / d)) * χ n
  let F : ℝ → ℂ := fun t : ℝ =>
    ∑ d ∈ Dm, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), am m * χ (m * k)
  have hP0pos : 0 < P0 := by
    dsimp only [P0]
    exact Real.rpow_pos_of_pos hLpos B
  have hP0ge1 : 1 ≤ P0 := by
    dsimp only [P0]
    exact Real.one_le_rpow hL1 (by linarith)
  have hP0gt1 : 1 < P0 := by
    dsimp only [P0]
    exact Real.one_lt_rpow (by linarith) (by linarith)
  have hWmid_gt : P0 < (Wmid : ℝ) := by
    dsimp only [Wmid]
    push_cast
    exact Nat.lt_floor_add_one P0
  have hWmid_le2P : (Wmid : ℝ) ≤ 2 * P0 := by
    have h1 : (Wmid : ℝ) ≤ P0 + 1 := by
      dsimp only [Wmid]
      push_cast
      have hfloor := Nat.floor_le hP0pos.le
      linarith
    linarith
  have hWmidpos : 0 < (Wmid : ℝ) := lt_trans hP0pos hWmid_gt
  have hVeq : V / P0 = y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) := by
    have hLBinv : Real.log x ^ (-B) / Real.log x ^ B = Real.log x ^ (-2 * B) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hLpos.le B, ← Real.rpow_add hLpos]
      congr 1
      ring
    calc
      V / P0 = y * x ^ (-1 / 2 : ℝ) * (Real.log x ^ (-B) / Real.log x ^ B) := by
        dsimp only [V, P0]
        ring
      _ = y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) := by rw [hLBinv]
  have hVge2P : 2 * P0 ≤ V := by
    have h2le : (2 : ℝ) ≤ V / P0 := by rw [hVeq]; exact hz2.trans hz
    exact (le_div_iff₀ hP0pos).mp h2le
  have hPVmid : (Wmid : ℝ) ≤ V := hWmid_le2P.trans hVge2P
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hVge2P
  have hVle_x : V ≤ x := by
    have hxinvsq : x ^ (-1 / 2 : ℝ) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
        (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      simpa using this
    have hLinv : Real.log x ^ (-B) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : (-B : ℝ) ≤ 0)
      simpa using this
    dsimp only [V]
    calc
      y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B) ≤ y * x ^ (-1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hLinv
          (mul_nonneg hy0 (Real.rpow_nonneg hxpos.le _))
      _ = y * x ^ (-1 / 2 : ℝ) := by ring
      _ ≤ x := by
        have h2 := mul_le_mul hyx hxinvsq (Real.rpow_nonneg hxpos.le _) (by linarith)
        simpa using h2
  have hV_upper : V ≤ y / Real.sqrt x / Real.log x ^ (B / 2) := by
    dsimp only [V]
    have hsqrt_eq : x ^ (-1 / 2 : ℝ) = 1 / Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hxpos.le]
      norm_num
    rw [hsqrt_eq]
    have hLle : Real.log x ^ (-B) ≤ Real.log x ^ (-(B / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : -B ≤ -(B / 2))
    calc
      y * (1 / Real.sqrt x) * Real.log x ^ (-B)
          ≤ y * (1 / Real.sqrt x) * Real.log x ^ (-(B / 2)) :=
        mul_le_mul_of_nonneg_left hLle (mul_nonneg hy0 (by positivity))
      _ = y / Real.sqrt x / Real.log x ^ (B / 2) := by
        rw [Real.rpow_neg hLpos.le (B / 2)]
        ring
  have hDm_mem : ∀ d ∈ Dm, (Wmid : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ V := by
    intro d hd
    obtain ⟨-, -, hP0d, hdV⟩ := Finset.mem_filter.mp hd
    refine ⟨?_, hdV⟩
    have hfloorlt : ⌊P0⌋₊ < d := (Nat.floor_lt hP0pos.le).mpr hP0d
    dsimp only [Wmid]
    exact_mod_cast Nat.succ_le_of_lt hfloorlt
  have hDm_pos : ∀ d ∈ Dm, 0 < d := by
    intro d hd
    obtain ⟨-, -, hP0d, -⟩ := Finset.mem_filter.mp hd
    exact_mod_cast (show (0 : ℝ) < d by linarith [hP0pos, hP0d])
  have hMpos : 0 < M := by linarith [hM1]
  have hSfpos : ∀ m ∈ Sf, 0 < m := by
    intro m hm
    have hle := (Finset.mem_filter.mp hm).2.1
    exact_mod_cast lt_of_lt_of_le hMpos hle
  have hSfN : ∀ m ∈ Sf, 0 < m := hSfpos
  have hb_bound : ∀ r : ℕ, r ≠ 0 → ‖b r‖ ≤ ((Nat.divisors r).card : ℝ) ^ ((c : ℝ) + 1) := by
    intro r hr
    dsimp only [b]
    have hfilter : r.divisors.filter (fun m : ℕ => m ∈ Sf) = r.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) := by
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hmdiv, hmS⟩
        exact ⟨hmdiv, (Finset.mem_filter.mp hmS).2⟩
      · rintro ⟨hmdiv, hmM⟩
        refine ⟨hmdiv, ?_⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hmM.2.le)), hmM⟩
    rw [hfilter]
    have hbnd := kl34_conv_bound c am ham M r
    have hconv : ((Nat.divisors r).card : ℝ) ^ ((c : ℝ) + 1) = ((Nat.divisors r).card : ℝ) ^ (c + 1) := by
      rw [show (c : ℝ) + 1 = ((c + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hconv]
    exact hbnd
  have hai_bound : ∀ i d : ℕ, d ≠ 0 → ‖ai i d‖ ≤ ((Nat.divisors d).card : ℝ) ^ ((c : ℝ) + 1) := by
    intro i d hd
    dsimp only [ai]
    by_cases hcond : d ∈ Dm ∧ Mi i ≤ (d : ℝ) ∧ (d : ℝ) < 2 * Mi i
    · rw [if_pos hcond]
      have hcard : 1 ≤ d.divisors.card :=
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hd⟩
      have hone : (1 : ℝ) ≤ ((Nat.divisors d).card : ℝ) ^ ((c : ℝ) + 1) :=
        Real.one_le_rpow (by exact_mod_cast hcard) (by positivity)
      refine le_trans ?_ hone
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    · rw [if_neg hcond, norm_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hF1 (t : ℝ) (htx : x ≤ t) (ht2 : t ≤ 2 * x) : F t = ∑ d ∈ Dm, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ r ∈ Tf.filter (fun r : ℕ => W t (d * r)), b r * χ (d * r) := by
    have hW0 : ¬ W t 0 := by
      dsimp only [W]
      rintro ⟨h1, -⟩
      norm_num at h1
      linarith [hxpos, htx]
    have hWb : ∀ n : ℕ, W t n → n ≤ N := by
      intro n hn
      have hn' : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y := by simpa [W] using hn
      exact (Prep1122KLLemma31Cases.window_n_bound hxpos hyx htx ht2 n hn').2
    dsimp only [F]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdpos : 0 < d := hDm_pos d hd
    have hWbD : ∀ n : ℕ, W t (d * n) → n ≤ N := by
      intro n hn
      have hn' : t < ((d * n : ℕ) : ℝ) ^ 2 ∧ ((d * n : ℕ) : ℝ) ^ 2 ≤ t + y := by simpa [W] using hn
      have hle := (Prep1122KLLemma31Cases.window_n_bound hxpos hyx htx ht2 (d * n) hn').2
      exact (Nat.le_mul_of_pos_left n hdpos).trans hle
    have hW0D : ¬ W t (d * 0) := by simpa using hW0
    congr 1
    have hinner : (∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), am m * χ (m * k)) = ∑ m ∈ Sf, ∑ j ∈ Tf.filter (fun j : ℕ => W t (m * d * j)), am m * χ (m * d * j) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmpos : 0 < m := hSfpos m hm
      exact kl34_dvd_reindex N d m hdpos hmpos (W t) hW0 hWb (fun n => am m * χ n)
    rw [hinner]
    have hinner2 : (∑ m ∈ Sf, ∑ j ∈ Tf.filter (fun j : ℕ => W t (m * d * j)), am m * χ (m * d * j)) = ∑ m ∈ Sf, ∑ j ∈ Tf.filter (fun j : ℕ => W t (d * (m * j))), am m * χ (d * (m * j)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      refine Finset.sum_congr ?_ (fun j _ => ?_)
      · ext j
        simp only [Finset.mem_filter]
        have hmul : m * d * j = d * (m * j) := by ring
        rw [hmul]
      · have hmul : m * d * j = d * (m * j) := by ring
        rw [hmul]
    rw [hinner2]
    exact kl34_product_sum_reindex N Sf hSfpos d hdpos am b (fun r => rfl)
      χ (fun n : ℕ => W t n) hW0 hWb
  have hF_bilin (t : ℝ) (htx : x ≤ t) (ht2 : t ≤ 2 * x) : F t = ∑ n ∈ Tf.filter (fun n : ℕ => W t n), (∑ d ∈ n.divisors.filter (fun d : ℕ => d ∈ Dm), (if d ∈ Dm then (((ArithmeticFunction.moebius d : ℤ) : ℂ)) else 0) * b (n / d)) * χ n := by
    have hPW : ∀ n : ℕ, W t n → 0 < n ∧ n ≤ N := by
      intro n hn
      have hn' : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y := by simpa [W] using hn
      obtain ⟨hn0, hnN⟩ := Prep1122KLLemma31Cases.window_n_bound hxpos hyx htx ht2 n hn'
      exact ⟨Nat.pos_of_ne_zero hn0, hnN⟩
    have h := BlockSplit628.upper_half_bilinear_reindex Dm N
      (fun d : ℕ => if d ∈ Dm then (((ArithmeticFunction.moebius d : ℤ) : ℂ)) else 0)
      b χ (W t) hDm_pos hPW
    rw [hF1 t htx ht2]
    rw [← h]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [if_pos hd]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    ring
  have hpoint_decomp (t : ℝ) (htx : x ≤ t) (ht2 : t ≤ 2 * x) : F t = ∑ i ∈ Finset.range J, Ei i t := by
    rw [hF1 t htx ht2]
    have hpart := kl34_scaled_dyadic_partition (Wmid : ℝ) V hWmidpos hPVmid Dm hDm_mem
      (fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ r ∈ Tf.filter (fun r : ℕ => W t (d * r)), b r * χ (d * r))
    have hpart' : (∑ d ∈ Dm, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ r ∈ Tf.filter (fun r : ℕ => W t (d * r)), b r * χ (d * r)) = ∑ i ∈ Finset.range J, ∑ d ∈ Dm.filter (fun d : ℕ => (Wmid : ℝ) * (2 : ℝ) ^ i ≤ (d : ℝ) ∧ (d : ℝ) < 2 * ((Wmid : ℝ) * (2 : ℝ) ^ i)), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ r ∈ Tf.filter (fun r : ℕ => W t (d * r)), b r * χ (d * r) := by
      simpa [J] using hpart
    rw [hpart']
    refine Finset.sum_congr rfl fun i hi => ?_
    have hPW : ∀ n : ℕ, W t n → 0 < n ∧ n ≤ N := by
      intro n hn
      have hn' : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y := by simpa [W] using hn
      obtain ⟨hn0, hnN⟩ := Prep1122KLLemma31Cases.window_n_bound hxpos hyx htx ht2 n hn'
      exact ⟨Nat.pos_of_ne_zero hn0, hnN⟩
    let R_i : Finset ℕ := Dm.filter (fun d : ℕ => Mi i ≤ (d : ℝ) ∧ (d : ℝ) < 2 * Mi i)
    have hRi_pos : ∀ d ∈ R_i, 0 < d := fun d hd => hDm_pos d (Finset.mem_filter.mp hd).1
    have hblock_eq : (∑ d ∈ Dm.filter (fun d : ℕ => (Wmid : ℝ) * (2 : ℝ) ^ i ≤ (d : ℝ) ∧ (d : ℝ) < 2 * ((Wmid : ℝ) * (2 : ℝ) ^ i)), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ r ∈ Tf.filter (fun r : ℕ => W t (d * r)), b r * χ (d * r)) = ∑ d ∈ R_i, ∑ r ∈ Tf.filter (fun r : ℕ => W t (d * r)), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * b r * χ (d * r) := by
      have hfilter : Dm.filter (fun d : ℕ => (Wmid : ℝ) * (2 : ℝ) ^ i ≤ (d : ℝ) ∧ (d : ℝ) < 2 * ((Wmid : ℝ) * (2 : ℝ) ^ i)) = R_i := by
        dsimp only [R_i, Mi]
      rw [hfilter]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      ring
    rw [hblock_eq]
    have hbilin := BlockSplit628.upper_half_bilinear_reindex R_i N
      (fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℂ)) b χ (W t) hRi_pos hPW
    rw [hbilin]
    refine Finset.sum_congr rfl fun n hn => ?_
    congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases hdDm : d ∈ Dm
    · by_cases hblk : Mi i ≤ (d : ℝ) ∧ (d : ℝ) < 2 * Mi i
      · have hmem : d ∈ R_i := Finset.mem_filter.mpr ⟨hdDm, hblk⟩
        simp [hdDm, hblk, hmem, ai]
      · have hmem : d ∉ R_i := fun h => hblk (Finset.mem_filter.mp h).2
        simp [hdDm, hblk, hmem, ai]
    · have hmem : d ∉ R_i := fun h => hdDm (Finset.mem_filter.mp h).1
      have hai0 : ai i d = 0 := by
        dsimp only [ai]
        rw [if_neg (fun h => hdDm h.1)]
      simp [hdDm, hmem, hai0]
  have hEi_bound : ∀ i ∈ Finset.range J, IntervalIntegrable (fun t : ℝ => ‖Ei i t‖ ^ 2) volume x (2 * x) ∧ (∫ t in x..(2 * x), ‖Ei i t‖ ^ 2) ≤ C0 * y ^ 2 / Real.log x ^ (A + 20) := by
    intro i hiJ
    have hi : i < J := Finset.mem_range.mp hiJ
    have hMi_ge1 : (1 : ℝ) ≤ Mi i := by
      dsimp only [Mi]
      have hW1 : (1 : ℝ) ≤ (Wmid : ℝ) := by
        have : 0 < Wmid := by dsimp only [Wmid]; omega
        exact_mod_cast this
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      nlinarith [hW1, h2ge1, hWmidpos]
    have hMi_ge_log : Real.log x ^ (B / 2) ≤ Mi i := by
      have hLle : Real.log x ^ (B / 2) ≤ P0 := by
        dsimp only [P0]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : B / 2 ≤ B)
      have hPleW : P0 ≤ (Wmid : ℝ) := le_of_lt hWmid_gt
      have hWleMi : (Wmid : ℝ) ≤ Mi i := by
        dsimp only [Mi]
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
        calc
          (Wmid : ℝ) = (Wmid : ℝ) * 1 := by ring
          _ ≤ (Wmid : ℝ) * (2 : ℝ) ^ i := mul_le_mul_of_nonneg_left h2ge1 hWmidpos.le
      exact hLle.trans (hPleW.trans hWleMi)
    have hMi_le_V : Mi i ≤ V := by
      have hdivge1 : (1 : ℝ) ≤ V / (Wmid : ℝ) := (one_le_div hWmidpos).mpr hPVmid
      have hfloorpos : 0 < ⌊V / (Wmid : ℝ)⌋₊ := Nat.floor_pos.mpr (by linarith)
      have hi_le : i ≤ Nat.log 2 ⌊V / (Wmid : ℝ)⌋₊ := by dsimp only [J] at hi; omega
      have hpowle : 2 ^ i ≤ 2 ^ Nat.log 2 ⌊V / (Wmid : ℝ)⌋₊ :=
        Nat.pow_le_pow_right (by norm_num) hi_le
      have hlogle : 2 ^ Nat.log 2 ⌊V / (Wmid : ℝ)⌋₊ ≤ ⌊V / (Wmid : ℝ)⌋₊ :=
        Nat.pow_log_le_self 2 (Nat.ne_of_gt hfloorpos)
      have hnat : 2 ^ i ≤ ⌊V / (Wmid : ℝ)⌋₊ := hpowle.trans hlogle
      have hcast : ((2 : ℝ) ^ i) = ((2 ^ i : ℕ) : ℝ) := by push_cast; ring
      have h2le : (2 : ℝ) ^ i ≤ V / (Wmid : ℝ) := by
        rw [hcast]
        exact (by exact_mod_cast hnat : ((2 ^ i : ℕ) : ℝ) ≤ (⌊V / (Wmid : ℝ)⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity : (0 : ℝ) ≤ V / (Wmid : ℝ)))
      dsimp only [Mi]
      calc
        (Wmid : ℝ) * (2 : ℝ) ^ i = (2 : ℝ) ^ i * (Wmid : ℝ) := by ring
        _ ≤ V := (le_div_iff₀ hWmidpos).mp h2le
    have hMi_le_upper : Mi i ≤ y / Real.sqrt x / Real.log x ^ (B / 2) :=
      hMi_le_V.trans hV_upper
    have hqlo' : Real.log x ^ (B / 2) ≤ (q : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : B / 2 ≤ B)
      exact this.trans hqlo
    have hqhi' : (q : ℝ) ≤ y / Real.log x ^ (B / 2) := by
      have hexp : Real.log x ^ (-B) ≤ Real.log x ^ (-(B / 2)) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : -B ≤ -(B / 2))
      calc
        (q : ℝ) ≤ y * Real.log x ^ (-B) := hqhi
        _ ≤ y * Real.log x ^ (-(B / 2)) := mul_le_mul_of_nonneg_left hexp hy0
        _ = y / Real.log x ^ (B / 2) := by
             rw [Real.rpow_neg hLpos.le (B / 2)]
             ring
    have hbound := hk32 x y hx00 hxsqrt hyx α q a hcop hqlo' hqhi' hα
      (ai i) b (hai_bound i) hb_bound (Mi i) hMi_ge_log hMi_le_upper
    constructor
    · have hint := short_sum_sq_intervalIntegrable Tf
        (fun n : ℕ => (∑ d ∈ n.divisors.filter
          (fun d : ℕ => Mi i ≤ (d : ℝ) ∧ (d : ℝ) < 2 * Mi i), ai i d * b (n / d)) * χ n)
        y x (2 * x)
      simpa only [Ei, Tf, χ, W] using hint
    · simpa only [Ei, Tf, χ, W] using hbound
  obtain ⟨Jx, hJx, hJxlog⟩ := BlockSplit628.dyadic_count (by linarith : 3 ≤ x)
  have hJV_le_x : V / (Wmid : ℝ) ≤ x := by
    have hWmid_ge1 : (1 : ℝ) ≤ (Wmid : ℝ) := by
      have : 0 < Wmid := by dsimp only [Wmid]; omega
      exact_mod_cast this
    calc
      V / (Wmid : ℝ) ≤ V / 1 := div_le_div_of_nonneg_left (le_of_lt hVpos) (by norm_num) hWmid_ge1
      _ = V := by ring
      _ ≤ x := hVle_x
  have hfloor_lt : ⌊V / (Wmid : ℝ)⌋₊ < 2 ^ Jx := by
    have hnonneg : 0 ≤ V / (Wmid : ℝ) := div_nonneg hVpos.le hWmidpos.le
    have hreal : ((⌊V / (Wmid : ℝ)⌋₊ : ℕ) : ℝ) < ((2 ^ Jx : ℕ) : ℝ) := by
      have hpowcast : ((2 ^ Jx : ℕ) : ℝ) = (2 : ℝ) ^ Jx := by push_cast; ring
      rw [hpowcast]
      exact lt_of_le_of_lt ((Nat.floor_le hnonneg).trans hJV_le_x) hJx
    exact_mod_cast hreal
  have hJposfloor : 0 < ⌊V / (Wmid : ℝ)⌋₊ := by
    have hdivge1 : (1 : ℝ) ≤ V / (Wmid : ℝ) := (one_le_div hWmidpos).mpr hPVmid
    exact Nat.floor_pos.mpr (by linarith)
  have hlog_lt : Nat.log 2 ⌊V / (Wmid : ℝ)⌋₊ < Jx :=
    Nat.log_lt_of_lt_pow (Nat.ne_of_gt hJposfloor) hfloor_lt
  have hJle : J ≤ Jx := by dsimp only [J]; omega
  have hJbound : (J : ℝ) ≤ 3 * Real.log x := by
    have h1 : (J : ℝ) ≤ (Jx : ℝ) := by exact_mod_cast hJle
    exact h1.trans hJxlog
  have hJsq : (J : ℝ) ^ 2 ≤ 9 * (Real.log x) ^ 2 := by
    have hJ0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    nlinarith [hJbound, hL3]
  have hintF : IntervalIntegrable (fun t : ℝ => ‖F t‖ ^ 2) volume x (2 * x) := by
    have hint := lemma34_moebius_sq_intervalIntegrable Dm Sf Tf am α y x (2 * x)
    simpa only [F, Dm, Sf, Tf, χ, W] using hint
  have hintsum : IntervalIntegrable (fun t : ℝ => ∑ i ∈ Finset.range J, ‖Ei i t‖ ^ 2) volume x (2 * x) := by
    have h := IntervalIntegrable.sum (Finset.range J) (fun i hi => (hEi_bound i hi).1)
    convert h using 1
    ext t
    rw [Finset.sum_apply]
  have hRint : IntervalIntegrable
      (fun t : ℝ => (J : ℝ) * ∑ i ∈ Finset.range J, ‖Ei i t‖ ^ 2) volume x (2 * x) :=
    hintsum.const_mul (J : ℝ)
  have hmono : (∫ t in x..(2 * x), ‖F t‖ ^ 2) ≤ ∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Ei i t‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith : x ≤ 2 * x) hintF hRint fun t ht => ?_
    have hcauchy : ‖F t‖ ^ 2 ≤ (J : ℝ) * ∑ i ∈ Finset.range J, ‖Ei i t‖ ^ 2 := by
      have hdecomp : F t = ∑ i ∈ Finset.range J, Ei i t := hpoint_decomp t ht.1 ht.2
      rw [hdecomp]
      calc
        ‖∑ i ∈ Finset.range J, Ei i t‖ ^ 2
            ≤ (∑ i ∈ Finset.range J, ‖Ei i t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ ((Finset.range J).card : ℝ) * ∑ i ∈ Finset.range J, ‖Ei i t‖ ^ 2 :=
          (by simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.range J) (f := fun i => ‖Ei i t‖)))
        _ = (J : ℝ) * ∑ i ∈ Finset.range J, ‖Ei i t‖ ^ 2 := by rw [Finset.card_range]
    exact hcauchy
  have hIntRHS : (∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Ei i t‖ ^ 2) = (J : ℝ) * ∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Ei i t‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_finsetSum (fun i hi => (hEi_bound i hi).1)
  have hsumBound : (∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Ei i t‖ ^ 2) ≤ (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by
    rw [hIntRHS]
    have hsumle : (∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Ei i t‖ ^ 2) ≤ (J : ℝ) * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by
      calc
        (∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Ei i t‖ ^ 2)
            ≤ ∑ _i ∈ Finset.range J, (C0 * y ^ 2 / Real.log x ^ (A + 20)) :=
          Finset.sum_le_sum fun i hi => (hEi_bound i hi).2
        _ = (J : ℝ) * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      (J : ℝ) * (∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Ei i t‖ ^ 2)
          ≤ (J : ℝ) * ((J : ℝ) * (C0 * y ^ 2 / Real.log x ^ (A + 20))) :=
        mul_le_mul_of_nonneg_left hsumle (Nat.cast_nonneg J)
      _ = (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by ring
  have hFinalK : (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) ≤ C0 * y ^ 2 * Real.log x ^ (-A) := by
    have hL2eq : (Real.log x) ^ 2 = Real.log x ^ (2 : ℝ) :=
      (Real.rpow_natCast (Real.log x) 2).symm
    have hratio : Real.log x ^ (2 : ℝ) / Real.log x ^ (A + 20) = Real.log x ^ (-A) * Real.log x ^ (-18 : ℝ) := by
      rw [← Real.rpow_sub hLpos]
      have hexp : (2 : ℝ) - (A + 20) = (-A) + (-18 : ℝ) := by ring
      rw [hexp, Real.rpow_add hLpos]
    have hL18ge : (9 : ℝ) ≤ Real.log x ^ (18 : ℝ) := by
      have h1 : (3 : ℝ) ^ (18 : ℕ) ≤ Real.log x ^ (18 : ℝ) := by
        have hcast : Real.log x ^ (18 : ℝ) = Real.log x ^ (18 : ℕ) :=
          Real.rpow_natCast (Real.log x) 18
        rw [hcast]
        exact pow_le_pow_left₀ (by norm_num) hL3 18
      exact (by norm_num : (9 : ℝ) ≤ (3 : ℝ) ^ (18 : ℕ)).trans h1
    have hpow18 : 9 * Real.log x ^ (-18 : ℝ) ≤ 1 := by
      rw [Real.rpow_neg hLpos.le (18 : ℝ)]
      rw [show (9 : ℝ) * (Real.log x ^ (18 : ℝ))⁻¹ =
          9 / Real.log x ^ (18 : ℝ) by ring]
      have hpos18 : 0 < Real.log x ^ (18 : ℝ) := Real.rpow_pos_of_pos hLpos _
      rw [div_le_one hpos18]
      exact hL18ge
    calc
      (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20))
          ≤ (9 * (Real.log x) ^ 2) * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by
        gcongr
      _ = 9 * C0 * y ^ 2 * (Real.log x ^ (2 : ℝ) / Real.log x ^ (A + 20)) := by
        rw [hL2eq]
        ring
      _ = 9 * C0 * y ^ 2 * (Real.log x ^ (-A) * Real.log x ^ (-18 : ℝ)) := by rw [hratio]
      _ = C0 * y ^ 2 * Real.log x ^ (-A) * (9 * Real.log x ^ (-18 : ℝ)) := by ring
      _ ≤ C0 * y ^ 2 * Real.log x ^ (-A) * 1 := by gcongr
      _ = C0 * y ^ 2 * Real.log x ^ (-A) := by ring
  refine ⟨hintF, ?_⟩
  calc
    (∫ t in x..(2 * x), ‖F t‖ ^ 2)
        ≤ ∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Ei i t‖ ^ 2 := hmono
    _ ≤ (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := hsumBound
    _ ≤ C0 * y ^ 2 * Real.log x ^ (-A) := hFinalK



private theorem kl34_weighted_b_bound (dB : ℕ) (B : ℕ → ℂ) (hB : ∀ u : ℕ, ‖B u‖ ≤ ((Nat.divisors u).card : ℝ) ^ dB) (b' : ℕ → ℂ) (hb' : ∀ f : ℕ, ‖b' f‖ ≤ 1) (u : ℕ) : ‖∑ f ∈ u.divisors, b' f * B (u / f)‖ ≤ ((Nat.divisors u).card : ℝ) ^ (dB + 1) := by
  classical
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · simp [Nat.divisors_zero]
  · have hsum : ‖∑ f ∈ u.divisors, b' f * B (u / f)‖ ≤
        ∑ _f ∈ u.divisors, ((Nat.divisors u).card : ℝ) ^ dB := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun f hf => ?_)
      have hfdiv : f ∈ u.divisors := hf
      have hfdvd : f ∣ u := Nat.dvd_of_mem_divisors hfdiv
      have hfpos : 0 < f := Nat.pos_of_mem_divisors hfdiv
      have hqpos : 0 < u / f := Nat.div_pos (Nat.le_of_dvd hu hfdvd) hfpos
      have hqdvd : u / f ∣ u := by
        refine ⟨f, ?_⟩
        rw [Nat.mul_comm]
        exact (Nat.mul_div_cancel' hfdvd).symm
      have hcard : ((Nat.divisors (u / f)).card : ℝ) ≤ ((Nat.divisors u).card : ℝ) := by exact_mod_cast kl34_divisor_card_le hqpos hu hqdvd
      calc
        ‖b' f * B (u / f)‖ = ‖b' f‖ * ‖B (u / f)‖ := norm_mul _ _
        _ ≤ 1 * ((Nat.divisors (u / f)).card : ℝ) ^ dB :=
          mul_le_mul (hb' f) (hB (u / f)) (norm_nonneg _) zero_le_one
        _ ≤ 1 * ((Nat.divisors u).card : ℝ) ^ dB :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcard dB) zero_le_one
        _ = ((Nat.divisors u).card : ℝ) ^ dB := one_mul _
    calc
      ‖∑ f ∈ u.divisors, b' f * B (u / f)‖
          ≤ ∑ _f ∈ u.divisors, ((Nat.divisors u).card : ℝ) ^ dB := hsum
      _ = (u.divisors.card : ℝ) * ((Nat.divisors u).card : ℝ) ^ dB := by simp
      _ = ((Nat.divisors u).card : ℝ) ^ (dB + 1) := by rw [pow_succ']
private theorem kl34_triple_weighted_reindex (N : ℕ) (w : ℕ → ℕ → ℂ) (B : ℕ → ℂ) (G : ℕ → ℂ) (hG : ∀ n ∉ Finset.Icc 1 N, G n = 0) : (∑ e ∈ Finset.Icc 1 N, ∑ f ∈ Finset.Icc 1 N, w e f * ∑ k ∈ Finset.Icc 1 N, B k * G (e * f * k)) = ∑ n ∈ Finset.Icc 1 N, ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, w e f * B (n / (e * f)) * G n := by
  classical
  let S := Finset.Icc 1 N
  have hstart : (∑ e ∈ S, ∑ f ∈ S, w e f * ∑ k ∈ S, B k * G (e * f * k)) = ∑ e ∈ S, ∑ f ∈ S, ∑ k ∈ S, w e f * B k * G (e * f * k) := by
    refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    ring
  have hstep1 : (∑ e ∈ S, ∑ f ∈ S, ∑ k ∈ S, w e f * B k * G (e * f * k)) = ∑ e ∈ S, ∑ u ∈ S, ∑ f ∈ u.divisors, w e f * B (u / f) * G (e * u) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hepos : 0 < e := by omega
    let F : ℕ → ℕ → ℂ := fun f u => w e f * B (u / f) * G (e * u)
    have hzero : ∀ f ∈ S, ∀ u ∉ S, F f u = 0 := by
      intro f hf u hu
      dsimp only [F]
      have heu_not : e * u ∉ S := by
        intro hmem
        have hle : e * u ≤ N := (Finset.mem_Icc.mp hmem).2
        rcases Nat.eq_zero_or_pos u with rfl | hupos
        · have h1 := (Finset.mem_Icc.mp hmem).1
          omega
        · have hupper : u ≤ N := (Nat.le_mul_of_pos_left u hepos).trans hle
          exact hu (Finset.mem_Icc.mpr ⟨hupos, hupper⟩)
      rw [hG (e * u) heu_not, mul_zero]
    have h := LeanLab.KumchevLiu2007.BlockSplit628.upper_half_divisor_reindex N F hzero
    have hL : (∑ f ∈ S, ∑ k ∈ S, w e f * B k * G (e * f * k)) = ∑ f ∈ S, ∑ k ∈ S, F f (f * k) := by
      refine Finset.sum_congr rfl fun f hf => Finset.sum_congr rfl fun k hk => ?_
      have hfpos : 0 < f := (Finset.mem_Icc.mp hf).1
      dsimp only [F]
      rw [Nat.mul_div_cancel_left k hfpos, Nat.mul_assoc]
    rw [hL, h]
  have hstep2 : (∑ e ∈ S, ∑ u ∈ S, ∑ f ∈ u.divisors, w e f * B (u / f) * G (e * u)) = ∑ n ∈ S, ∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, w e f * B (n / (e * f)) * G n := by
    let F' : ℕ → ℕ → ℂ := fun e n =>
      ∑ f ∈ (n / e).divisors, w e f * B ((n / e) / f) * G n
    have hzero : ∀ e ∈ S, ∀ n ∉ S, F' e n = 0 := by
      intro e he n hn
      dsimp only [F']
      simp [hG n hn]
    have h := LeanLab.KumchevLiu2007.BlockSplit628.upper_half_divisor_reindex N F' hzero
    have hL : (∑ e ∈ S, ∑ u ∈ S, ∑ f ∈ u.divisors, w e f * B (u / f) * G (e * u)) = ∑ e ∈ S, ∑ u ∈ S, F' e (e * u) := by
      refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun u hu => ?_
      have hepos : 0 < e := (Finset.mem_Icc.mp he).1
      dsimp only [F']
      rw [Nat.mul_div_cancel_left u hepos]
    rw [hL, h]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun e he => ?_
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Nat.div_div_eq_div_mul]
  rw [hstart]
  exact hstep1.trans hstep2

private theorem kl34_weighted_case3_remove {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (N J : ℕ) (hJ : N + 1 < 2 ^ J) (P z D V : ℝ) (hP : 1 < P) (hz : 0 < z) (hPV : P * z ≤ V) (B : ℕ → ℂ) (dB : ℕ) (hB : ∀ u : ℕ, ‖B u‖ ≤ ((Nat.divisors u).card : ℝ) ^ dB) (G : ℕ → Ω → ℂ) (hG : ∀ n, MemLp (G n) 2 μ) (hGzero : ∀ n ∉ Finset.Icc 1 N, ∀ t, G n t = 0) : ∃ a b : ℕ → ℂ, (∀ e, ‖a e‖ ≤ 1) ∧ (∀ e : ℕ, ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V) → a e = 0) ∧ (∀ u : ℕ, ‖b u‖ ≤ ((Nat.divisors u).card : ℝ) ^ (dB + 1)) ∧ (∫ t, ‖∑ n ∈ Finset.Icc 1 N, (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, (if (Squarefree e ∧ Squarefree f ∧ (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧ (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧ D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧ (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q) then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ) else 0) * B (n / (e * f))) * G n t‖ ^ 2 ∂μ) ≤ (J : ℝ) ^ 8 * (∫ t, ‖∑ n ∈ Finset.Icc 1 N, (∑ e ∈ n.divisors, a e * b (n / e)) * G n t‖ ^ 2 ∂μ) := by
  classical
  let S := Finset.Icc 1 N
  let mu (d : ℕ) := ((ArithmeticFunction.moebius d : ℤ) : ℂ)
  let small (d : ℕ) := ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z
  let a₀ (e : ℕ) := if Squarefree e ∧ small e ∧ P ≤ (e : ℝ) ∧ (e : ℝ) < V then mu e else 0
  let b₀ (f : ℕ) := if Squarefree f ∧ small f ∧ 1 < f then mu f else 0
  let F (e f : ℕ) (t : Ω) := ∑ k ∈ S, B k * G (e * f * k) t
  let cond (e f : ℕ) := Squarefree e ∧ Squarefree f ∧ small (e * f) ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
    D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
    (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q
  let c (e f : ℕ) := if cond e f then mu e * mu f else 0
  obtain ⟨cuts, hlength, hl, hr, hcuts⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.upper_half_case_three_coordinates N D V
  have hF (e f : ℕ) : MemLp (F e f) 2 μ := by
    refine memLp_finsetSum S (fun k _ => ?_)
    exact (hG (e * f * k)).const_mul (B k)
  obtain ⟨a, b', ha, hb', hE⟩ :=
    LeanLab.KumchevLiu2007.BlockSplit628.upper_half_order_cuts_energy μ S S F hF J cuts
      (fun p hp e he => (hl p hp e he).trans_lt hJ)
      (fun p hp f hf => (hr p hp f hf).trans_lt hJ) a₀ b₀
  let b (u : ℕ) := ∑ f ∈ u.divisors, b' f * B (u / f)
  have hmu (d : ℕ) : ‖mu d‖ ≤ 1 := by
    simpa [mu] using (show (↑|ArithmeticFunction.moebius d| : ℝ) ≤ 1 by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d))
  have haunit (e : ℕ) : ‖a e‖ ≤ 1 := (ha e).trans (by
    dsimp only [a₀]
    split
    · exact hmu e
    · simp)
  have hbunit (f : ℕ) : ‖b' f‖ ≤ 1 := (hb' f).trans (by
    dsimp only [b₀]
    split
    · exact hmu f
    · simp)
  have hsupport (e : ℕ) (h : ¬(P ≤ (e : ℝ) ∧ (e : ℝ) < V)) : a e = 0 := by
    have hh := ha e
    have hz0 : a₀ e = 0 := by
      dsimp only [a₀]
      exact ite_eq_right (fun hcond => h hcond.2.2)
    rw [hz0, norm_zero, norm_le_zero_iff] at hh
    exact hh
  have hb (u : ℕ) : ‖b u‖ ≤ ((Nat.divisors u).card : ℝ) ^ (dB + 1) := by
    dsimp only [b]
    exact kl34_weighted_b_bound dB B hB b' hbunit u
  refine ⟨a, b, haunit, hsupport, hb, ?_⟩
  have hc (e f : ℕ) (he : e ∈ S) (hf : f ∈ S) : c e f = if ∀ p ∈ cuts, p.1 e < p.2 f then a₀ e * b₀ f else 0 := by
    by_cases h : cond e f
    · have hOriginal := h
      obtain ⟨heS, hfS, hsmall, horder, hD, hD', heV, q, hq, hqf, hcq⟩ := h
      have heSmall : small e := fun p hp hd => hsmall p hp (dvd_mul_of_dvd_left hd f)
      have hfSmall : small f := fun p hp hd => hsmall p hp (dvd_mul_of_dvd_right hd e)
      have hepos : (0 : ℝ) < e := by exact_mod_cast (show 0 < e from (Finset.mem_Icc.mp he).1)
      have heP : P ≤ (e : ℝ) := by
        have hqz := hfSmall q hq hqf
        have hlt := mul_lt_mul_of_pos_left hqz hepos
        exact le_of_not_gt fun heP =>
          (not_lt_of_ge (hcq.trans hlt.le)) ((mul_lt_mul_of_pos_right heP hz).trans_le hPV)
      have he1 : 1 < e := by exact_mod_cast hP.trans_le heP
      have hf1 : 1 < f := hq.one_lt.trans_le (Nat.le_of_dvd (Finset.mem_Icc.mp hf).1 hqf)
      have hp := (hcuts e f he hf he1 hf1).mpr ⟨horder, hD, hD', q, hq, hqf, hcq⟩
      rw [ite_eq_left hp]
      simp [c, a₀, b₀, hOriginal, heS, hfS, heSmall, hfSmall, heP, heV, hf1]
    · dsimp only [c]
      rw [ite_eq_right h]
      by_cases hcut : ∀ p ∈ cuts, p.1 e < p.2 f
      · rw [ite_eq_left hcut]
        by_cases heC : Squarefree e ∧ small e ∧ P ≤ (e : ℝ) ∧ (e : ℝ) < V
        · by_cases hfC : Squarefree f ∧ small f ∧ 1 < f
          · have he1 : 1 < e := by exact_mod_cast hP.trans_le heC.2.2.1
            have ⟨hord, hD, hD', hcross⟩ := (hcuts e f he hf he1 hfC.2.2).mp hcut
            exfalso
            apply h
            refine ⟨heC.1, hfC.1, ?_, hord, hD, hD', heC.2.2.2, hcross⟩
            intro p hp hpd
            rcases hp.dvd_mul.mp hpd with hpe | hpf
            · exact heC.2.1 p hp hpe
            · exact hfC.2.1 p hp hpf
          · simp [b₀, hfC]
        · simp [a₀, heC]
      · rw [ite_eq_right hcut]
  have htriple (w : ℕ → ℕ → ℂ) (t : Ω) : (∑ e ∈ S, ∑ f ∈ S, w e f * F e f t) = ∑ n ∈ S, (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, w e f * B (n / (e * f))) * G n t := by
    have hh := kl34_triple_weighted_reindex N w B (fun n => G n t)
      (fun n hn => hGzero n hn t)
    simpa [S, F, Finset.sum_mul] using hh
  have hLeft (t : Ω) : (∑ n ∈ S, (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, c e f * B (n / (e * f))) * G n t) = ∑ e ∈ S, ∑ f ∈ S, if ∀ p ∈ cuts, p.1 e < p.2 f then a₀ e * b₀ f * F e f t else 0 := by
    rw [← htriple c t]
    exact Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => by
      rw [hc e f he hf, ite_mul, zero_mul]
  have hRight (t : Ω) : (∑ e ∈ S, ∑ f ∈ S, a e * b' f * F e f t) = ∑ n ∈ S, (∑ e ∈ n.divisors, a e * b (n / e)) * G n t := by
    rw [htriple (fun e f => a e * b' f) t]
    refine Finset.sum_congr rfl fun n hn => ?_
    congr 1
    refine Finset.sum_congr rfl fun e he => ?_
    have h1 : (∑ f ∈ (n / e).divisors, a e * b' f * B (n / (e * f))) = a e * ∑ f ∈ (n / e).divisors, b' f * B ((n / e) / f) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      rw [Nat.div_div_eq_div_mul]
      ring
    rw [h1]
  simp_rw [hRight, hlength] at hE
  change (∫ t, ‖∑ n ∈ S, (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
      c e f * B (n / (e * f))) * G n t‖ ^ 2 ∂μ) ≤ _
  simp_rw [hLeft]
  exact hE


private theorem kl34_large_block_reindex
    (x y z P0 V D α : ℝ) (am : ℕ → ℂ) (M : ℝ)
    (hxpos : 0 < x) (hyx : y ≤ x) (hz2 : 2 ≤ z)
    (hP0pos : 0 < P0) (hV : 1 < V) (hVD : V < D) (hP0z : P0 * z ≤ V)
    (hM : 1 ≤ M) (t : ℝ) (htx : x ≤ t) (ht2 : t ≤ 2 * x) :
    let N := ⌊Real.sqrt (3 * x)⌋₊
    let Tf := Finset.range (N + 1)
    let Sf := (Finset.range (⌊2 * M⌋₊ + 1)).filter
      (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
    let Dl := Tf.filter (fun d : ℕ =>
      (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ P0 < (d : ℝ) ∧ V < (d : ℝ))
    let Rblk := Dl.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D)
    let b := fun r : ℕ => ∑ m ∈ r.divisors.filter (fun m : ℕ => m ∈ Sf), am m
    let χ := fun n : ℕ => fourier (((n ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))
    let W := fun (t : ℝ) (n : ℕ) => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
    (∑ d ∈ Rblk, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), am m * χ (m * k)) =
      ∑ n ∈ Finset.Icc 1 N,
        (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
          (if (Squarefree e ∧ Squarefree f ∧
              (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
              (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
              D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
              (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
           then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ)
           else 0) * b (n / (e * f))) *
        (if n ∈ Finset.Icc 1 N ∧ W t n then χ n else 0) := by
  classical
  let N := ⌊Real.sqrt (3 * x)⌋₊
  let Tf := Finset.range (N + 1)
  let Sf := (Finset.range (⌊2 * M⌋₊ + 1)).filter
    (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let Dl := Tf.filter (fun d : ℕ =>
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ P0 < (d : ℝ) ∧ V < (d : ℝ))
  let Rblk := Dl.filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D)
  let b := fun r : ℕ => ∑ m ∈ r.divisors.filter (fun m : ℕ => m ∈ Sf), am m
  let χ := fun n : ℕ => fourier (((n ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))
  let W := fun (t : ℝ) (n : ℕ) => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  let G0 : ℕ → ℂ := fun n => if n ∈ Finset.Icc 1 N ∧ W t n then χ n else 0
  let w : ℕ → ℕ → ℂ := fun e f =>
    if (Squarefree e ∧ Squarefree f ∧
        (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
        (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
        D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
        (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
      then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ)
      else 0
  change (∑ d ∈ Rblk, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), am m * χ (m * k)) =
    ∑ n ∈ Finset.Icc 1 N,
      (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, w e f * b (n / (e * f))) * G0 n
  have hSfpos : ∀ m ∈ Sf, 0 < m := by
    intro m hm
    have hle := (Finset.mem_filter.mp hm).2.1
    exact_mod_cast lt_of_lt_of_le (by linarith : (0 : ℝ) < M) hle
  have hW0 : ¬ W t 0 := by
    dsimp only [W]
    rintro ⟨h1, -⟩
    norm_num at h1
    linarith [hxpos, htx]
  have hWb : ∀ n : ℕ, W t n → n ≤ N := by
    intro n hn
    have hn' : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y := by simpa [W] using hn
    exact (Prep1122KLLemma31Cases.window_n_bound hxpos hyx htx ht2 n hn').2
  have hP0V : P0 < V := by
    have h1 : P0 * 2 ≤ P0 * z := mul_le_mul_of_nonneg_left hz2 hP0pos.le
    nlinarith [h1, hP0z, hP0pos]
  have hT1 : (∑ d ∈ Rblk, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), am m * χ (m * k)) = ∑ m ∈ Sf, ∑ k ∈ Finset.Icc 1 N, am m * G0 (m * k) * (∑ d ∈ Rblk.filter (fun d : ℕ => d ∣ k), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) := by
    have hExp : (∑ d ∈ Rblk, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), am m * χ (m * k)) = ∑ d ∈ Rblk, ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (am m * χ (m * k)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      simp_rw [Finset.mul_sum]
    have hSwap : (∑ d ∈ Rblk, ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (am m * χ (m * k))) = ∑ k ∈ Tf, ∑ m ∈ Sf, (if W t (m * k) then am m * χ (m * k) else 0) * (∑ d ∈ Rblk.filter (fun d : ℕ => d ∣ k), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) := by
      calc
        (∑ d ∈ Rblk, ∑ m ∈ Sf, ∑ k ∈ Tf.filter
            (fun k : ℕ => d ∣ k ∧ W t (m * k)),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (am m * χ (m * k))) =
            ∑ d ∈ Rblk, ∑ m ∈ Sf, ∑ k ∈ Tf,
              if d ∣ k ∧ W t (m * k) then
                ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (am m * χ (m * k)) else 0 := by
          refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun m hm => ?_
          rw [Finset.sum_filter]
        _ = ∑ d ∈ Rblk, ∑ k ∈ Tf, ∑ m ∈ Sf,
              if d ∣ k ∧ W t (m * k) then
                ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (am m * χ (m * k)) else 0 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.sum_comm]
        _ = ∑ k ∈ Tf, ∑ d ∈ Rblk, ∑ m ∈ Sf,
              if d ∣ k ∧ W t (m * k) then
                ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (am m * χ (m * k)) else 0 :=
          Finset.sum_comm
        _ = ∑ k ∈ Tf, ∑ m ∈ Sf, ∑ d ∈ Rblk,
              if d ∣ k ∧ W t (m * k) then
                ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (am m * χ (m * k)) else 0 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.sum_comm]
        _ = ∑ k ∈ Tf, ∑ m ∈ Sf,
              (if W t (m * k) then am m * χ (m * k) else 0) *
                (∑ d ∈ Rblk.filter (fun d : ℕ => d ∣ k),
                  ((ArithmeticFunction.moebius d : ℤ) : ℂ)) := by
          refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
          have hRHS : (if W t (m * k) then am m * χ (m * k) else 0) * (∑ d ∈ Rblk.filter (fun d : ℕ => d ∣ k), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) = ∑ d ∈ Rblk, (if d ∣ k ∧ W t (m * k) then ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (am m * χ (m * k)) else 0) := by
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            by_cases hdk : d ∣ k <;> by_cases hW : W t (m * k) <;>
              simp [hdk, hW, mul_comm, mul_left_comm, mul_assoc]
          exact hRHS.symm
    have hRestrict : (∑ k ∈ Tf, ∑ m ∈ Sf, (if W t (m * k) then am m * χ (m * k) else 0) * (∑ d ∈ Rblk.filter (fun d : ℕ => d ∣ k), ((ArithmeticFunction.moebius d : ℤ) : ℂ))) = ∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Sf, (if W t (m * k) then am m * χ (m * k) else 0) * (∑ d ∈ Rblk.filter (fun d : ℕ => d ∣ k), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro k hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
      · intro k hkT hkNot
        have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkT)
        have hk0 : k = 0 := by
          by_contra hne
          exact hkNot (Finset.mem_Icc.mpr ⟨by omega, hkle⟩)
        subst k
        refine Finset.sum_eq_zero fun m hm => ?_
        simp [hW0]
    have hSwap2 : (∑ k ∈ Finset.Icc 1 N, ∑ m ∈ Sf, (if W t (m * k) then am m * χ (m * k) else 0) * (∑ d ∈ Rblk.filter (fun d : ℕ => d ∣ k), ((ArithmeticFunction.moebius d : ℤ) : ℂ))) = ∑ m ∈ Sf, ∑ k ∈ Finset.Icc 1 N, am m * G0 (m * k) * (∑ d ∈ Rblk.filter (fun d : ℕ => d ∣ k), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => ?_
      have hkI := Finset.mem_Icc.mp hk
      have hmpos : 0 < m := hSfpos m hm
      by_cases hW : W t (m * k)
      · have hmk_pos : 0 < m * k := Nat.mul_pos hmpos hkI.1
        have hmk_le : m * k ≤ N := hWb (m * k) hW
        have hmkI : m * k ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hmk_pos, hmk_le⟩
        have hG0eq : G0 (m * k) = χ (m * k) := by
          dsimp only [G0]
          rw [if_pos ⟨hmkI, hW⟩]
        rw [hG0eq]
        simp [hW]
      · simp [G0, hW]
    exact hExp.trans (hSwap.trans (hRestrict.trans hSwap2))
  have hDfactor : ∀ k ∈ Finset.Icc 1 N, (∑ d ∈ Rblk.filter (fun d : ℕ => d ∣ k), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) = ∑ e ∈ k.divisors, ∑ f ∈ (k / e).divisors, w e f := by
    intro k hk
    have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
    have hk0 : k ≠ 0 := Nat.ne_of_gt hkpos
    let RR : ℕ → Prop := fun d : ℕ => ∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z
    have hAeq : (∑ d ∈ Rblk.filter (fun d : ℕ => d ∣ k), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) = ∑ d ∈ k.divisors.filter (fun d : ℕ => RR d ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
      have hset : Rblk.filter (fun d : ℕ => d ∣ k) = k.divisors.filter (fun d : ℕ => RR d ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D) := by
        ext d
        simp only [Rblk, Dl, Tf, Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨⟨hdT, hdR, hdP0, hdV⟩, hD1, hD2⟩, hdvd⟩
          exact ⟨⟨hdvd, hk0⟩, hdR, hD1, hD2⟩
        · rintro ⟨⟨hdvd, -⟩, hdR, hD1, hD2⟩
          have hdle : d ≤ k := Nat.le_of_dvd hkpos hdvd
          have hdT : d < N + 1 := Nat.lt_succ_of_le (hdle.trans (Finset.mem_Icc.mp hk).2)
          have hdV' : V < (d : ℝ) := lt_of_lt_of_le hVD hD1
          have hdP0 : P0 < (d : ℝ) := lt_trans hP0V hdV'
          exact ⟨⟨⟨hdT, hdR, hdP0, hdV'⟩, hD1, hD2⟩, hdvd⟩
      rw [hset]
    have hBeq : (∑ d ∈ (k.divisors.filter (fun d : ℕ => Squarefree d ∧ RR d)).filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) = ∑ d ∈ k.divisors.filter (fun d : ℕ => RR d ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
      have h1 : (∑ d ∈ (k.divisors.filter (fun d : ℕ => Squarefree d ∧ RR d)).filter (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) = ∑ d ∈ k.divisors, if (Squarefree d ∧ RR d) ∧ (D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D) then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
        rw [Finset.filter_filter, Finset.sum_filter]
      have h2 : (∑ d ∈ k.divisors.filter (fun d : ℕ => RR d ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D), ((ArithmeticFunction.moebius d : ℤ) : ℂ)) = ∑ d ∈ k.divisors, if (RR d ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D) then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
        rw [Finset.sum_filter]
      rw [h1, h2]
      refine Finset.sum_congr rfl fun d hd => ?_
      by_cases hsq : Squarefree d
      · by_cases hp : RR d ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D <;> simp [hsq, hp]
      · have hmu0 : ((ArithmeticFunction.moebius d : ℤ) : ℂ) = 0 := by
          have h0 : ArithmeticFunction.moebius d = 0 :=
            ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq
          rw [h0]
          simp
        by_cases hp : RR d ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D <;> simp [hsq, hp, hmu0]
    calc
      (∑ d ∈ Rblk.filter (fun d : ℕ => d ∣ k),
          ((ArithmeticFunction.moebius d : ℤ) : ℂ))
          = ∑ d ∈ k.divisors.filter (fun d : ℕ => RR d ∧ D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
              ((ArithmeticFunction.moebius d : ℤ) : ℂ) := hAeq
      _ = ∑ d ∈ (k.divisors.filter (fun d : ℕ => Squarefree d ∧ RR d)).filter
            (fun d : ℕ => D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) := hBeq.symm
      _ = ∑ e ∈ k.divisors, ∑ f ∈ (k / e).divisors,
            if (Squarefree e ∧ Squarefree f ∧
                (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
                (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
                D ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * D ∧
                (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
              then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ)
              else 0 := by
          exact Eq33RouteD.Case3Core1122.moebius_block_case3_factor z V D hV hVD.le k hk0
      _ = ∑ e ∈ k.divisors, ∑ f ∈ (k / e).divisors, w e f := by
          refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
          dsimp only [w, RR]
  have hT2 : (∑ d ∈ Rblk, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), am m * χ (m * k)) = ∑ k ∈ Finset.Icc 1 N, (∑ m ∈ Sf, am m * G0 (m * k)) * (∑ e ∈ k.divisors, ∑ f ∈ (k / e).divisors, w e f) := by
    rw [hT1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hDfactor k hk, Finset.sum_mul]
  have hT3 : (∑ k ∈ Finset.Icc 1 N, (∑ m ∈ Sf, am m * G0 (m * k)) * (∑ e ∈ k.divisors, ∑ f ∈ (k / e).divisors, w e f)) = ∑ n ∈ Finset.Icc 1 N, (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, w e f * b (n / (e * f))) * G0 n := by
    let S := Finset.Icc 1 N
    let Fk : ℕ → ℂ := fun k => ∑ m ∈ Sf, am m * G0 (m * k)
    let Gbis : ℕ → ℂ := fun n => if n ∈ S then Fk n else 0
    have hGbis0 : ∀ n ∉ S, Gbis n = 0 := by
      intro n hn
      dsimp only [Gbis]
      rw [if_neg hn]
    have htr1 := kl34_triple_weighted_reindex N w (fun _ => (1 : ℂ)) Gbis hGbis0
    have hG0zero : ∀ n ∉ S, G0 n = 0 := by
      intro n hn
      dsimp only [G0, S] at hn ⊢
      rw [if_neg (fun h => hn h.1)]
    have htr2 := kl34_triple_weighted_reindex N w b G0 hG0zero
    have hEq1 : (∑ k ∈ S, Fk k * (∑ e ∈ k.divisors, ∑ f ∈ (k / e).divisors, w e f)) = ∑ e ∈ S, ∑ f ∈ S, w e f * ∑ k ∈ S, (1 : ℂ) * Gbis (e * f * k) := by
      rw [htr1]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hgn : Gbis n = Fk n := by
        dsimp only [Gbis]
        rw [if_pos hn]
      rw [hgn]
      simp only [mul_one]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f hf => ?_
      ring
    have hInner : ∀ e ∈ S, ∀ f ∈ S, (∑ k ∈ S, (1 : ℂ) * Gbis (e * f * k)) = ∑ r ∈ S, b r * G0 (e * f * r) := by
      intro e he f hf
      have hepos : 0 < e := (Finset.mem_Icc.mp he).1
      have hfpos : 0 < f := (Finset.mem_Icc.mp hf).1
      have hDpos : 0 < e * f := Nat.mul_pos hepos hfpos
      let Wfun : ℕ → Prop := fun n => n ∈ S ∧ W t n
      have hWfun0 : ¬ Wfun 0 := by
        dsimp only [Wfun]
        rintro ⟨h0, -⟩
        exact (by simp [S] at h0 : False)
      have hWfunb : ∀ n : ℕ, Wfun n → n ≤ N := by
        intro n hn
        exact (Finset.mem_Icc.mp hn.1).2
      have hprod := kl34_product_sum_reindex N Sf hSfpos (e * f) hDpos am b (fun r => rfl)
        G0 Wfun hWfun0 hWfunb
      have hLHS : (∑ k ∈ S, (1 : ℂ) * Gbis (e * f * k)) = ∑ m ∈ Sf, ∑ j ∈ Finset.range (N + 1), am m * G0 (e * f * (m * j)) := by
        have hstep1 : (∑ k ∈ S, (1 : ℂ) * Gbis (e * f * k)) = ∑ k ∈ S, Fk (e * f * k) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [one_mul]
          dsimp only [Gbis]
          by_cases hmem : e * f * k ∈ S
          · rw [if_pos hmem]
          · rw [if_neg hmem]
            dsimp only [Fk, G0]
            refine (Finset.sum_eq_zero fun m hm => ?_).symm
            have hmpos : 0 < m := hSfpos m hm
            have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
            have hmk_not : ¬ (m * (e * f * k) ∈ Finset.Icc 1 N ∧ W t (m * (e * f * k))) := by
              intro h
              have hle : m * (e * f * k) ≤ N := (Finset.mem_Icc.mp h.1).2
              have hprodpos : 0 < e * f * k := Nat.mul_pos hDpos hkpos
              have hge : e * f * k ≤ m * (e * f * k) :=
                Nat.le_mul_of_pos_left (e * f * k) hmpos
              exact hmem (Finset.mem_Icc.mpr ⟨hprodpos, hge.trans hle⟩)
            rw [if_neg hmk_not, mul_zero]
        have hstep2 : (∑ k ∈ S, Fk (e * f * k)) = ∑ m ∈ Sf, ∑ k ∈ S, am m * G0 (e * f * (m * k)) := by
          dsimp only [Fk]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => ?_
          have hmul : m * (e * f * k) = e * f * (m * k) := by ring
          rw [hmul]
        have hstep3 : (∑ m ∈ Sf, ∑ k ∈ S, am m * G0 (e * f * (m * k))) = ∑ m ∈ Sf, ∑ j ∈ Finset.range (N + 1), am m * G0 (e * f * (m * j)) := by
          refine Finset.sum_congr rfl fun m hm => ?_
          refine Finset.sum_subset ?_ ?_
          · intro k hk
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
          · intro k hkT hkNotS
            have hkle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkT)
            have hk0 : k = 0 := by
              by_contra hne
              exact hkNotS (Finset.mem_Icc.mpr ⟨by omega, hkle⟩)
            subst k
            dsimp only [G0]
            simp
        exact hstep1.trans (hstep2.trans hstep3)
      have hprodL : (∑ m ∈ Sf, ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ => Wfun (e * f * (m * j))), am m * G0 (e * f * (m * j))) = ∑ m ∈ Sf, ∑ j ∈ Finset.range (N + 1), am m * G0 (e * f * (m * j)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases hWj : Wfun (e * f * (m * j))
        · simp [hWj]
        · rw [if_neg hWj]
          have hG0j : G0 (e * f * (m * j)) = 0 := by
            dsimp only [G0]
            rw [if_neg]
            intro hc
            exact hWj ⟨hc.1, hc.2⟩
          simp [hG0j]
      have hprodR : (∑ r ∈ (Finset.range (N + 1)).filter (fun r : ℕ => Wfun (e * f * r)), b r * G0 (e * f * r)) = ∑ r ∈ S, b r * G0 (e * f * r) := by
        rw [Finset.sum_filter]
        have h1 : (∑ r ∈ Finset.range (N + 1), if Wfun (e * f * r) then b r * G0 (e * f * r) else 0) = ∑ r ∈ Finset.range (N + 1), b r * G0 (e * f * r) := by
          refine Finset.sum_congr rfl fun r hr => ?_
          by_cases hWr : Wfun (e * f * r)
          · simp [hWr]
          · rw [if_neg hWr]
            have hG0r : G0 (e * f * r) = 0 := by
              dsimp only [G0]
              rw [if_neg]
              intro hc
              exact hWr ⟨hc.1, hc.2⟩
            simp [hG0r]
        have h2 : (∑ r ∈ Finset.range (N + 1), b r * G0 (e * f * r)) = ∑ r ∈ S, b r * G0 (e * f * r) := by
          refine (Finset.sum_subset ?_ ?_).symm
          · intro r hr
            exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2)
          · intro r hrT hrNotS
            have hle : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrT)
            have hr0 : r = 0 := by
              by_contra hne
              exact hrNotS (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
            subst r
            dsimp only [G0]
            simp
        exact h1.trans h2
      rw [hLHS]
      rw [← hprodL, hprod, hprodR]
    have hEq2 : (∑ e ∈ S, ∑ f ∈ S, w e f * ∑ r ∈ S, b r * G0 (e * f * r)) = ∑ n ∈ S, (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors, w e f * b (n / (e * f))) * G0 n := by
      rw [htr2]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Finset.sum_mul]
    calc
      (∑ k ∈ S, Fk k * (∑ e ∈ k.divisors, ∑ f ∈ (k / e).divisors, w e f))
          = ∑ e ∈ S, ∑ f ∈ S, w e f * ∑ k ∈ S, (1 : ℂ) * Gbis (e * f * k) := hEq1
      _ = ∑ e ∈ S, ∑ f ∈ S, w e f * ∑ r ∈ S, b r * G0 (e * f * r) := by
          refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun f hf => ?_
          rw [hInner e he f hf]
      _ = ∑ n ∈ S, (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
            w e f * b (n / (e * f))) * G0 n := hEq2
  exact hT2.trans hT3

set_option maxHeartbeats 800000 in
/-- LEAF Estimate the large-divisor part and record its finite-step square-integrability. A prefix factorization and separation of the attached summation conditions reduce this range to the bilinear estimate, with logarithmic losses absorbed by the saving. -/
theorem lemma34_large_d (c : ℕ) (A : ℝ) (hA : 0 < A) : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∃ C x0 : ℝ, 0 < C ∧ ∀ x y : ℝ, x0 ≤ x → x ^ (1 / 2 : ℝ) ≤ y → y ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y * Real.log x ^ (-B) → |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 → ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ ((Nat.divisors m).card : ℝ) ^ c) → ∀ M z : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ (-2 * B) → 2 ≤ z → z ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) → (let F : ℝ → ℂ := fun t => ∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ Real.log x ^ B < (d : ℝ) ∧ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B) < (d : ℝ)), ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)); IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume x (2 * x) ∧ (∫ t in x..(2 * x), ‖F t‖ ^ 2) ≤ C * y ^ 2 * Real.log x ^ (-A)) := by
  classical
  obtain ⟨B0, hB0pos, h32⟩ :=
    BlockSplit628.lemma32_grouped (A + 60) ((c : ℝ) + 2)
      (by linarith) (by positivity)
  refine ⟨max (2 * B0) 8, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8) (le_max_right _ _), ?_⟩
  intro B hB
  have hBhalf : B0 ≤ B / 2 := by
    have := (le_max_left (2 * B0) 8).trans hB
    linarith
  have hB8 : 8 ≤ B := (le_max_right (2 * B0) 8).trans hB
  obtain ⟨C0, x00, hC0pos, hx00_2, hk32⟩ := h32 (B / 2) hBhalf
  obtain ⟨T0, hT0⟩ := Filter.eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 4)).bound
      (by norm_num : (0 : ℝ) < 1))
  refine ⟨C0, max x00 (max T0 (Real.exp 10)), hC0pos, ?_⟩
  intro x y hx hxy hyx α q a hcop hqlo hqhi hα am ham M z hM1 hM2 hz2 hz
  have hx00 : x00 ≤ x := (le_max_left _ _).trans hx
  have hxT0 : T0 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxexp : Real.exp 10 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx4 : 4 ≤ x := (by linarith only [Real.add_one_le_exp (10 : ℝ)] : (4 : ℝ) ≤ Real.exp 10).trans hxexp
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 10) hxexp
  have hL10 : 10 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hxexp
  have hL3 : 3 ≤ Real.log x := by linarith
  have hL1 : 1 ≤ Real.log x := by linarith
  have hLpos : 0 < Real.log x := by linarith
  have hxsqrt : Real.sqrt x ≤ y := by rwa [Real.sqrt_eq_rpow]
  have hy0 : 0 ≤ y := le_trans (Real.sqrt_nonneg x) hxsqrt
  have hLpow_le : Real.log x ^ B ≤ x ^ (1 / 4 : ℝ) := by
    have hb := hT0 x hxT0
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hLpos B),
      abs_of_pos (Real.rpow_pos_of_pos hxpos (1 / 4 : ℝ)), one_mul] at hb
    exact hb
  let L : ℝ := Real.log x
  let P0 : ℝ := Real.log x ^ B
  let V : ℝ := y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B)
  let Wmid : ℕ := ⌊V⌋₊ + 1
  let N : ℕ := ⌊Real.sqrt (3 * x)⌋₊
  let Tf : Finset ℕ := Finset.range (N + 1)
  let Sf : Finset ℕ := (Finset.range (⌊2 * M⌋₊ + 1)).filter
    (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)
  let Dl : Finset ℕ := Tf.filter (fun d : ℕ =>
    (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ P0 < (d : ℝ) ∧ V < (d : ℝ))
  let χ : ℕ → ℂ := fun n : ℕ => fourier (((n ^ 2 : ℕ) : ℤ)) (α : AddCircle (1 : ℝ))
  let W : ℝ → ℕ → Prop := fun (t : ℝ) (n : ℕ) => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y
  let b : ℕ → ℂ := fun r : ℕ => ∑ m ∈ r.divisors.filter (fun m : ℕ => m ∈ Sf), am m
  let Vbound : ℝ := max (N : ℝ) (Wmid : ℝ)
  let J : ℕ := Nat.log 2 ⌊Vbound / (Wmid : ℝ)⌋₊ + 1
  let Di : ℕ → ℝ := fun i : ℕ => (Wmid : ℝ) * (2 : ℝ) ^ i
  let Rblock : ℕ → Finset ℕ := fun i : ℕ =>
    Dl.filter (fun d : ℕ => Di i ≤ (d : ℝ) ∧ (d : ℝ) < 2 * Di i)
  let Fl : ℕ → ℝ → ℂ := fun i t =>
    ∑ d ∈ Rblock i, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), am m * χ (m * k)
  let F : ℝ → ℂ := fun t : ℝ =>
    ∑ d ∈ Dl, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
      ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), am m * χ (m * k)
  have hP0pos : 0 < P0 := by
    dsimp only [P0]
    exact Real.rpow_pos_of_pos hLpos B
  have hP0gt1 : 1 < P0 := by
    dsimp only [P0]
    exact Real.one_lt_rpow (by linarith) (by linarith)
  have hVeq : V / P0 = y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) := by
    have hLBinv : Real.log x ^ (-B) / Real.log x ^ B = Real.log x ^ (-2 * B) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hLpos.le B, ← Real.rpow_add hLpos]
      congr 1
      ring
    calc
      V / P0 = y * x ^ (-1 / 2 : ℝ) * (Real.log x ^ (-B) / Real.log x ^ B) := by
        dsimp only [V, P0]
        ring
      _ = y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) := by rw [hLBinv]
  have hVge2P : 2 * P0 ≤ V := by
    have h2le : (2 : ℝ) ≤ V / P0 := by rw [hVeq]; exact hz2.trans hz
    exact (le_div_iff₀ hP0pos).mp h2le
  have hP0z : P0 * z ≤ V := by
    have h2le : (2 : ℝ) ≤ V / P0 := by rw [hVeq]; exact hz2.trans hz
    have hzle : z ≤ V / P0 := by rw [hVeq]; exact hz
    have := (le_div_iff₀ hP0pos).mp hzle
    linarith
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hVge2P
  have hVgt1 : 1 < V := by
    have : 2 < V := by linarith only [hVge2P, hP0gt1]
    linarith
  have hWmid_gtV : V < (Wmid : ℝ) := by
    dsimp only [Wmid]
    push_cast
    exact Nat.lt_floor_add_one V
  have hWmidpos : 0 < (Wmid : ℝ) := lt_trans hVpos hWmid_gtV
  have hVle_x : V ≤ x := by
    have hxinvsq : x ^ (-1 / 2 : ℝ) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith only [hx4] : (1 : ℝ) ≤ x)
        (by norm_num : (-1 / 2 : ℝ) ≤ 0)
      simpa using this
    have hLinv : Real.log x ^ (-B) ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hB8] : (-B : ℝ) ≤ 0)
      simpa using this
    dsimp only [V]
    calc
      y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B) ≤ y * x ^ (-1 / 2 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hLinv (mul_nonneg hy0 (Real.rpow_nonneg hxpos.le _))
      _ = y * x ^ (-1 / 2 : ℝ) := by ring
      _ ≤ x := by
        have h2 := mul_le_mul hyx hxinvsq (Real.rpow_nonneg hxpos.le _) (by linarith)
        simpa using h2
  have hVbound_le : Vbound ≤ x + 2 := by
    have hNle : (N : ℝ) ≤ x := by
      have h1 : (N : ℝ) ≤ Real.sqrt (3 * x) := Nat.floor_le (Real.sqrt_nonneg _)
      have h2 : Real.sqrt (3 * x) ≤ x := by
        rw [Real.sqrt_le_left (by linarith only [hx4])]
        nlinarith only [hx4]
      exact h1.trans h2
    have hWle : (Wmid : ℝ) ≤ x + 1 := by
      have := Nat.floor_le hVpos.le
      dsimp only [Wmid]
      push_cast
      linarith
    dsimp only [Vbound]
    exact max_le (hNle.trans (by linarith)) (hWle.trans (by linarith))
  have hV_upper : V ≤ y / Real.sqrt x / Real.log x ^ (B / 2) := by
    dsimp only [V]
    have hsqrt_eq : x ^ (-1 / 2 : ℝ) = 1 / Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hxpos.le]
      norm_num
    rw [hsqrt_eq]
    have hLle : Real.log x ^ (-B) ≤ Real.log x ^ (-(B / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hB8] : -B ≤ -(B / 2))
    calc
      y * (1 / Real.sqrt x) * Real.log x ^ (-B)
          ≤ y * (1 / Real.sqrt x) * Real.log x ^ (-(B / 2)) :=
        mul_le_mul_of_nonneg_left hLle (mul_nonneg hy0 (by positivity))
      _ = y / Real.sqrt x / Real.log x ^ (B / 2) := by
        rw [Real.rpow_neg hLpos.le (B / 2)]
        ring
  have hPV : (Wmid : ℝ) ≤ Vbound := by
    dsimp only [Vbound]
    exact le_max_right _ _
  have hJpos : 0 < J := by
    dsimp only [J]
    omega
  have hDl_mem : ∀ d ∈ Dl, (Wmid : ℝ) ≤ (d : ℝ) ∧ (d : ℝ) ≤ Vbound := by
    intro d hd
    obtain ⟨hdT, -, -, hdV⟩ := Finset.mem_filter.mp hd
    have hVd : V < (d : ℝ) := hdV
    have hfloorlt : ⌊V⌋₊ < d := (Nat.floor_lt hVpos.le).mpr hVd
    refine ⟨?_, ?_⟩
    · dsimp only [Wmid]
      exact_mod_cast Nat.succ_le_of_lt hfloorlt
    · have hdN : d ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdT)
      dsimp only [Vbound]
      exact (by exact_mod_cast hdN : (d : ℝ) ≤ (N : ℝ)).trans (le_max_left _ _)
  have hMpos : 0 < M := by linarith only [hM1]
  have hSfpos : ∀ m ∈ Sf, 0 < m := by
    intro m hm
    have hle := (Finset.mem_filter.mp hm).2.1
    exact_mod_cast lt_of_lt_of_le hMpos hle
  have hSfpos' : ∀ m ∈ Sf, 0 < m := hSfpos
  have hb_bound : ∀ r : ℕ, r ≠ 0 → ‖b r‖ ≤ ((Nat.divisors r).card : ℝ) ^ ((c : ℝ) + 1) := by
    intro r hr
    dsimp only [b]
    have hfilter : r.divisors.filter (fun m : ℕ => m ∈ Sf) = r.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M) := by
      ext m
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hmdiv, hmS⟩
        exact ⟨hmdiv, (Finset.mem_filter.mp hmS).2⟩
      · rintro ⟨hmdiv, hmM⟩
        refine ⟨hmdiv, ?_⟩
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hmM.2.le)), hmM⟩
    rw [hfilter]
    have hbnd := kl34_conv_bound c am ham M r
    have hconv : ((Nat.divisors r).card : ℝ) ^ ((c : ℝ) + 1) = ((Nat.divisors r).card : ℝ) ^ (c + 1) := by
      rw [show (c : ℝ) + 1 = ((c + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rw [hconv]
    exact hbnd
  obtain ⟨Jx, hJx, hJxlog⟩ := BlockSplit628.dyadic_count (by linarith only [hx4] : 3 ≤ x)
  have hN1le : (N : ℝ) + 1 ≤ x := by
    have hx11 : (11 : ℝ) ≤ x := by
      have := Real.add_one_le_exp (10 : ℝ)
      linarith only [this, hxexp]
    have h1 : (N : ℝ) ≤ Real.sqrt (3 * x) := Nat.floor_le (Real.sqrt_nonneg _)
    have h2 : Real.sqrt (3 * x) ≤ x - 1 := by
      rw [Real.sqrt_le_iff]
      constructor
      · linarith only [hx11]
      · nlinarith only [hx11]
    linarith only [h1, h2]
  have hJxN : N + 1 < 2 ^ Jx := by
    have hreal : ((N + 1 : ℕ) : ℝ) < ((2 ^ Jx : ℕ) : ℝ) := by
      push_cast
      exact lt_of_le_of_lt hN1le hJx
    exact_mod_cast hreal
  have hJxle : (Jx : ℝ) ≤ 3 * Real.log x := hJxlog
  have hJx_sq : (Jx : ℝ) ^ 2 ≤ 9 * (Real.log x) ^ 2 := by
    have h0 : (0 : ℝ) ≤ Jx := Nat.cast_nonneg Jx
    calc
      (Jx : ℝ) ^ 2 ≤ (3 * Real.log x) ^ 2 := pow_le_pow_left₀ h0 hJxle 2
      _ = 9 * (Real.log x) ^ 2 := by ring
  have hJx_8 : (Jx : ℝ) ^ 8 ≤ Real.log x ^ 20 := by
    have h0 : (0 : ℝ) ≤ Jx := Nat.cast_nonneg Jx
    have h1 : (Jx : ℝ) ^ 8 ≤ (3 * Real.log x) ^ 8 :=
      pow_le_pow_left₀ h0 hJxle 8
    have h2 : (3 * Real.log x) ^ 8 ≤ Real.log x ^ 20 := by
      have hL2 : (1 : ℝ) ≤ Real.log x ^ 2 := by nlinarith only [hL3]
      calc
        (3 * Real.log x) ^ 8 = 3 ^ 8 * (Real.log x) ^ 8 := by ring
        _ ≤ (Real.log x) ^ 12 * (Real.log x) ^ 8 := by
          have h3 : (3 : ℝ) ^ 8 ≤ (Real.log x) ^ 12 := by
            have h4 : (3 : ℝ) ^ 12 ≤ (Real.log x) ^ 12 :=
              pow_le_pow_left₀ (by norm_num) hL3 12
            exact (by norm_num : (3 : ℝ) ^ 8 ≤ (3 : ℝ) ^ 12).trans h4
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = Real.log x ^ 20 := by ring
    exact h1.trans h2
  have hJx_2 : (Jx : ℝ) ^ 2 ≤ Real.log x ^ 20 := by
    have h0 : (0 : ℝ) ≤ Jx := Nat.cast_nonneg Jx
    have h1 : (Jx : ℝ) ^ 2 ≤ (3 * Real.log x) ^ 2 := pow_le_pow_left₀ h0 hJxle 2
    have h3 : (9 : ℝ) ≤ (Real.log x) ^ 18 := by
      have h4 : (3 : ℝ) ^ 18 ≤ (Real.log x) ^ 18 := pow_le_pow_left₀ (by norm_num) hL3 18
      exact (by norm_num : (9 : ℝ) ≤ (3 : ℝ) ^ 18).trans h4
    calc
      (Jx : ℝ) ^ 2 ≤ 9 * (Real.log x) ^ 2 := by
        calc
          (Jx : ℝ) ^ 2 ≤ (3 * Real.log x) ^ 2 := h1
          _ = 9 * (Real.log x) ^ 2 := by ring
      _ ≤ (Real.log x) ^ 18 * (Real.log x) ^ 2 := by exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = Real.log x ^ 20 := by ring
  have hJbound : (J : ℝ) ≤ 4 * Real.log x := by
    have hdivle : Vbound / (Wmid : ℝ) ≤ Vbound := by
      have hW1 : (1 : ℝ) ≤ (Wmid : ℝ) := by
        have : 0 < Wmid := by dsimp only [Wmid]; omega
        exact_mod_cast this
      calc
        Vbound / (Wmid : ℝ) ≤ Vbound / 1 :=
          div_le_div_of_nonneg_left (by dsimp only [Vbound]; positivity) (by norm_num) hW1
        _ = Vbound := by ring
    have hle2 : Vbound / (Wmid : ℝ) ≤ x + 2 := hdivle.trans hVbound_le
    have hx2lt : x + 2 < 2 ^ (Jx + 1) := by
      have hpow2 : (2 : ℝ) ^ (Jx + 1) = 2 * (2 : ℝ) ^ Jx := by rw [pow_succ]; ring
      rw [hpow2]
      nlinarith only [hJx, hx4]
    have hfloor_lt : ⌊Vbound / (Wmid : ℝ)⌋₊ < 2 ^ (Jx + 1) := by
      have hnonneg : 0 ≤ Vbound / (Wmid : ℝ) := by
        dsimp only [Vbound]
        exact div_nonneg (le_trans (by positivity) (le_max_right _ _)) hWmidpos.le
      have hreal : ((⌊Vbound / (Wmid : ℝ)⌋₊ : ℕ) : ℝ) < ((2 ^ (Jx + 1) : ℕ) : ℝ) := by
        have hcast : ((2 ^ (Jx + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (Jx + 1) := by push_cast; ring
        rw [hcast]
        exact lt_of_le_of_lt ((Nat.floor_le hnonneg).trans hle2) hx2lt
      exact_mod_cast hreal
    have hfloorpos : 0 < ⌊Vbound / (Wmid : ℝ)⌋₊ := by
      have h1 : (1 : ℝ) ≤ Vbound / (Wmid : ℝ) := (one_le_div hWmidpos).mpr hPV
      exact Nat.floor_pos.mpr (by linarith)
    have hloglt : Nat.log 2 ⌊Vbound / (Wmid : ℝ)⌋₊ < Jx + 1 :=
      Nat.log_lt_of_lt_pow (Nat.ne_of_gt hfloorpos) hfloor_lt
    have hJle : J ≤ Jx + 1 := by dsimp only [J]; omega
    have hJxle' : (Jx : ℝ) + 1 ≤ 4 * Real.log x := by linarith only [hJxle, hL3]
    exact (by exact_mod_cast hJle : (J : ℝ) ≤ (Jx : ℝ) + 1).trans hJxle'
  have hJsq : (J : ℝ) ^ 2 ≤ Real.log x ^ 20 := by
    have h0 : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h1 : (J : ℝ) ^ 2 ≤ (4 * Real.log x) ^ 2 := pow_le_pow_left₀ h0 hJbound 2
    have h4 : (4 : ℝ) ^ 2 ≤ (Real.log x) ^ 18 := by
      have h5 : (4 : ℝ) ^ 18 ≤ (Real.log x) ^ 18 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [hL10] : (4 : ℝ) ≤ Real.log x) 18
      exact (by norm_num : (4 : ℝ) ^ 2 ≤ (4 : ℝ) ^ 18).trans h5
    calc
      (J : ℝ) ^ 2 ≤ (4 * Real.log x) ^ 2 := h1
      _ = 16 * (Real.log x) ^ 2 := by ring
      _ ≤ (Real.log x) ^ 18 * (Real.log x) ^ 2 := by
        have h16 : (16 : ℝ) ≤ (Real.log x) ^ 18 := by exact (by norm_num : (16 : ℝ) ≤ (4 : ℝ) ^ 2).trans h4
        exact mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = Real.log x ^ 20 := by ring
  let μ : Measure ℝ := volume.restrict (Set.Ioc x (2 * x))
  let Gfun : ℕ → ℝ → ℂ := fun n t =>
    if n ∈ Finset.Icc 1 N ∧ W t n then χ n else 0
  have hWmeas : ∀ n : ℕ, MeasurableSet {t : ℝ | W t n} := by
    intro n
    dsimp only [W]
    exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add_const y))
  have hGmem : ∀ n : ℕ, MemLp (Gfun n) 2 μ := by
    intro n
    by_cases hn : n ∈ Finset.Icc 1 N
    · have hM : MeasurableSet {t : ℝ | W t n} := hWmeas n
      have hEq : Gfun n = Set.indicator {t : ℝ | W t n} (fun _ : ℝ => χ n) := by
        funext t
        dsimp only [Gfun, Set.indicator]
        by_cases h : W t n
        · have hL : n ∈ Finset.Icc 1 N ∧ W t n := ⟨hn, h⟩
          have hR : t ∈ {t : ℝ | W t n} := h
          rw [if_pos hL, if_pos hR]
        · have hL : ¬ (n ∈ Finset.Icc 1 N ∧ W t n) := fun hc => h hc.2
          have hR : t ∉ {t : ℝ | W t n} := h
          rw [if_neg hL, if_neg hR]
      rw [hEq]
      exact (memLp_const (μ := μ) (p := (2 : ENNReal)) (χ n)).indicator hM.nullMeasurableSet
    · have hEq : Gfun n = fun _ : ℝ => 0 := by
        funext t
        dsimp only [Gfun]
        rw [if_neg]
        intro hc
        exact hn hc.1
      rw [hEq]
      simp
  have hGzero : ∀ n ∉ Finset.Icc 1 N, ∀ t : ℝ, Gfun n t = 0 := by
    intro n hn t
    dsimp only [Gfun]
    rw [if_neg]
    intro hc
    exact hn hc.1
  have hqlo' : Real.log x ^ (B / 2) ≤ (q : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hB8] : B / 2 ≤ B)
    exact this.trans hqlo
  have hqhi' : (q : ℝ) ≤ y / Real.log x ^ (B / 2) := by
    have hexp : Real.log x ^ (-B) ≤ Real.log x ^ (-(B / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith only [hB8] : -B ≤ -(B / 2))
    calc
      (q : ℝ) ≤ y * Real.log x ^ (-B) := hqhi
      _ ≤ y * Real.log x ^ (-(B / 2)) := mul_le_mul_of_nonneg_left hexp hy0
      _ = y / Real.log x ^ (B / 2) := by
           rw [Real.rpow_neg hLpos.le (B / 2)]
           ring
  have hb_nat : ∀ r : ℕ, r ≠ 0 → ‖b r‖ ≤ ((Nat.divisors r).card : ℝ) ^ (c + 1) := by
    intro r hr
    have hb := hb_bound r hr
    have hconv : ((Nat.divisors r).card : ℝ) ^ ((c : ℝ) + 1) = ((Nat.divisors r).card : ℝ) ^ (c + 1) := by
      rw [show (c : ℝ) + 1 = ((c + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    rwa [hconv] at hb
  have hbN : ∀ u : ℕ, ‖b u‖ ≤ ((Nat.divisors u).card : ℝ) ^ (c + 1) := by
    intro u
    rcases Nat.eq_zero_or_pos u with rfl | hu
    · dsimp only [b]
      simp [Nat.divisors_zero]
    · exact hb_nat u (Nat.ne_of_gt hu)
  have hBlockBound : ∀ i ∈ Finset.range J, IntervalIntegrable (fun t : ℝ => ‖Fl i t‖ ^ 2) volume x (2 * x) ∧ (∫ t in x..(2 * x), ‖Fl i t‖ ^ 2) ≤ C0 * y ^ 2 / Real.log x ^ (A + 20) := by
    intro i hiJ
    have hi : i < J := Finset.mem_range.mp hiJ
    have hDi_gtV : V < Di i := by
      dsimp only [Di]
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
      have hWle : (Wmid : ℝ) ≤ (Wmid : ℝ) * (2 : ℝ) ^ i := by
        calc
          (Wmid : ℝ) = (Wmid : ℝ) * 1 := by ring
          _ ≤ (Wmid : ℝ) * (2 : ℝ) ^ i :=
            mul_le_mul_of_nonneg_left h2ge1 hWmidpos.le
      exact hWmid_gtV.trans_le hWle
    have hDi_pos : 0 < Di i := lt_trans hVpos hDi_gtV
    have hVDi : V ≤ Di i := le_of_lt hDi_gtV
    obtain ⟨aseq, b'', ha_unit, ha_supp, hb'', hrem⟩ :=
      kl34_weighted_case3_remove (μ := μ) N Jx hJxN P0 z (Di i) V hP0gt1 (by linarith)
        hP0z b (c + 1) hbN Gfun hGmem hGzero
    let LHSrem : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc 1 N,
        (∑ e ∈ n.divisors, ∑ f ∈ (n / e).divisors,
          (if (Squarefree e ∧ Squarefree f ∧
              (∀ p : ℕ, p.Prime → p ∣ e * f → (p : ℝ) < z) ∧
              (∀ p q : ℕ, p.Prime → q.Prime → p ∣ e → q ∣ f → q < p) ∧
              Di i ≤ ((e * f : ℕ) : ℝ) ∧ ((e * f : ℕ) : ℝ) < 2 * Di i ∧
              (e : ℝ) < V ∧ ∃ q : ℕ, q.Prime ∧ q ∣ f ∧ V ≤ (e : ℝ) * q)
           then ((ArithmeticFunction.moebius e : ℤ) : ℂ) * ((ArithmeticFunction.moebius f : ℤ) : ℂ)
           else 0) * b (n / (e * f))) * Gfun n t
    let RHSrem : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc 1 N,
        (∑ e ∈ n.divisors, aseq e * b'' (n / e)) * Gfun n t
    have hFl_eq_LHS : ∀ t : ℝ, x ≤ t → t ≤ 2 * x → Fl i t = LHSrem t := by
      intro t htx ht2
      have hbr := kl34_large_block_reindex x y z P0 V (Di i) α am M
        hxpos hyx hz2 hP0pos hVgt1 hDi_gtV hP0z hM1 t htx ht2
      simpa [N, Tf, Sf, Dl, Rblock, Di, b, χ, W, Gfun, Fl, LHSrem] using hbr
    have hFl_LHS : (∫ t in x..(2 * x), ‖Fl i t‖ ^ 2) = ∫ t, ‖LHSrem t‖ ^ 2 ∂μ := by
      rw [intervalIntegral.integral_of_le (by linarith only [hxpos] : x ≤ 2 * x)]
      change (∫ t in Set.Ioc x (2 * x), ‖Fl i t‖ ^ 2 ∂volume) =
        ∫ t, ‖LHSrem t‖ ^ 2 ∂μ
      change (∫ t, ‖Fl i t‖ ^ 2 ∂μ) = ∫ t, ‖LHSrem t‖ ^ 2 ∂μ
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [hFl_eq_LHS t (le_of_lt ht.1) ht.2]
    have hFl_int : IntervalIntegrable (fun t : ℝ => ‖Fl i t‖ ^ 2) volume x (2 * x) := by
      have hint := lemma34_moebius_sq_intervalIntegrable (Rblock i) Sf Tf am α y x (2 * x)
      simpa [Fl, Rblock, Sf, Tf, χ, W] using hint
    have hrem_int : (∫ t, ‖LHSrem t‖ ^ 2 ∂μ) ≤
        (Jx : ℝ) ^ 8 * ∫ t, ‖RHSrem t‖ ^ 2 ∂μ := hrem
    -- pointwise dyadic expansion of RHSrem
    let aj : ℕ → ℕ → ℂ := fun j e =>
      if (2 : ℝ) ^ j ≤ (e : ℝ) ∧ (e : ℝ) < 2 * (2 : ℝ) ^ j then aseq e else 0
    let Rj : ℕ → ℝ → ℂ := fun j t =>
      ∑ n ∈ Tf.filter (fun n : ℕ => W t n),
        (∑ e ∈ n.divisors, aj j e * b'' (n / e)) * χ n
    have hRHS_eq_sumfilter : ∀ t : ℝ, x ≤ t → t ≤ 2 * x → RHSrem t = ∑ n ∈ Tf.filter (fun n : ℕ => W t n), (∑ e ∈ n.divisors, aseq e * b'' (n / e)) * χ n := by
      intro t htx ht2
      have htpos : 0 < t := lt_of_lt_of_le hxpos htx
      have hW0t : ¬ W t 0 := by
        dsimp only [W]
        rintro ⟨h1, -⟩
        norm_num at h1
        linarith
      have hWbt : ∀ n : ℕ, W t n → n ≤ N := by
        intro n hn
        have hn' : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y := by simpa [W] using hn
        exact (Prep1122KLLemma31Cases.window_n_bound hxpos hyx htx ht2 n hn').2
      have hfilter : (Finset.Icc 1 N).filter (fun n : ℕ => W t n) = Tf.filter (fun n : ℕ => W t n) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Tf, Finset.mem_range]
        constructor
        · rintro ⟨⟨hn1, hnN⟩, hWn⟩
          exact ⟨Nat.lt_succ_of_le hnN, hWn⟩
        · rintro ⟨hnT, hWn⟩
          have hnN := hWbt n hWn
          have hn0 : n ≠ 0 := by intro h0; subst n; exact hW0t hWn
          exact ⟨⟨by omega, hnN⟩, hWn⟩
      dsimp only [RHSrem, Gfun]
      have hrew : (∑ n ∈ Finset.Icc 1 N, (∑ e ∈ n.divisors, aseq e * b'' (n / e)) * (if n ∈ Finset.Icc 1 N ∧ W t n then χ n else 0)) = ∑ n ∈ Finset.Icc 1 N, (∑ e ∈ n.divisors, aseq e * b'' (n / e)) * (if W t n then χ n else 0) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        simp [hn]
      rw [hrew]
      simp_rw [mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      rw [hfilter]
    have hRHS_decomp : ∀ t : ℝ, x ≤ t → t ≤ 2 * x → RHSrem t = ∑ j ∈ Finset.range Jx, Rj j t := by
      intro t htx ht2
      rw [hRHS_eq_sumfilter t htx ht2]
      have hpoint : ∀ n ∈ Tf.filter (fun n : ℕ => W t n), (∑ e ∈ n.divisors, aseq e * b'' (n / e)) = ∑ j ∈ Finset.range Jx, ∑ e ∈ n.divisors, aj j e * b'' (n / e) := by
        intro n hn
        have hnW := (Finset.mem_filter.mp hn).2
        have hnle : n ≤ N := by
          have hn' : t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y := by simpa [W] using hnW
          exact (Prep1122KLLemma31Cases.window_n_bound hxpos hyx htx ht2 n hn').2
        have hn0 : n ≠ 0 := by
          intro h0; subst n
          dsimp only [W] at hnW
          rcases hnW with ⟨h1, -⟩
          norm_num at h1
          linarith
        have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
        have hn_lt : n < 2 ^ Jx := by
          have hnle' : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnle
          have hnx : (n : ℝ) < x := by linarith only [hnle', hN1le]
          have hx2 : x < (2 : ℝ) ^ Jx := hJx
          have hreal : (n : ℝ) < ((2 ^ Jx : ℕ) : ℝ) := by
            rw [show ((2 ^ Jx : ℕ) : ℝ) = (2 : ℝ) ^ Jx by push_cast; ring]
            exact hnx.trans hx2
          exact_mod_cast hreal
        have hdp := Eq33RouteD.dyadic_partition n.divisors Jx (fun e => aseq e * b'' (n / e))
          (by
            intro p hp
            have hpdvd : p ∣ n := Nat.dvd_of_mem_divisors hp
            have hppos : 0 < p := Nat.pos_of_dvd_of_pos hpdvd hnpos
            refine ⟨Nat.ne_of_gt hppos, ?_⟩
            have hple : p ≤ n := Nat.le_of_dvd hnpos hpdvd
            exact hple.trans_lt hn_lt)
        rw [hdp]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        dsimp only [aj]
        by_cases hblk : (2 : ℝ) ^ j ≤ (e : ℝ) ∧ (e : ℝ) < 2 * (2 : ℝ) ^ j
        · rw [if_pos hblk, if_pos hblk]
        · rw [if_neg hblk, if_neg hblk, zero_mul]
      calc
        (∑ n ∈ Tf.filter (fun n : ℕ => W t n),
            (∑ e ∈ n.divisors, aseq e * b'' (n / e)) * χ n) =
            ∑ n ∈ Tf.filter (fun n : ℕ => W t n),
              (∑ j ∈ Finset.range Jx, ∑ e ∈ n.divisors, aj j e * b'' (n / e)) * χ n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [hpoint n hn]
        _ = ∑ n ∈ Tf.filter (fun n : ℕ => W t n),
              ∑ j ∈ Finset.range Jx,
                (∑ e ∈ n.divisors, aj j e * b'' (n / e)) * χ n := by
          refine Finset.sum_congr rfl fun n hn => ?_
          rw [Finset.sum_mul]
        _ = ∑ j ∈ Finset.range Jx, ∑ n ∈ Tf.filter (fun n : ℕ => W t n),
              (∑ e ∈ n.divisors, aj j e * b'' (n / e)) * χ n := Finset.sum_comm
        _ = ∑ j ∈ Finset.range Jx, Rj j t := rfl
    have hQ2ge2 : 2 ≤ Real.log x ^ (B / 2) := by
      have hBhalf_ge : (4 : ℝ) ≤ B / 2 := by linarith
      have hpow4 : (3 : ℝ) ^ (4 : ℕ) ≤ Real.log x ^ (B / 2) := by
        have h1 : (3 : ℝ) ^ (4 : ℕ) ≤ Real.log x ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by linarith only [hL3] : (3 : ℝ) ≤ Real.log x) 4
        have h2 : Real.log x ^ (4 : ℕ) ≤ Real.log x ^ (B / 2) := by
          have := Real.rpow_le_rpow_of_exponent_le hL1 hBhalf_ge
          simpa [Real.rpow_natCast] using this
        exact h1.trans h2
      nlinarith only [hpow4]
    have hP0_eqQ : P0 = Real.log x ^ (B / 2) * Real.log x ^ (B / 2) := by
      dsimp only [P0]
      rw [← Real.rpow_add hLpos]
      congr 1
      ring
    have hRj_int : ∀ j : ℕ, IntervalIntegrable (fun t : ℝ => ‖Rj j t‖ ^ 2) volume x (2 * x) := by
      intro j
      have hint := short_sum_sq_intervalIntegrable Tf
        (fun n : ℕ => (∑ e ∈ n.divisors, aj j e * b'' (n / e)) * χ n) y x (2 * x)
      simpa [Rj, Tf, W] using hint
    have hRj_bound : ∀ j : ℕ, (∫ t in x..(2 * x), ‖Rj j t‖ ^ 2) ≤ C0 * y ^ 2 / Real.log x ^ (A + 60) := by
      intro j
      let Mj : ℝ := (2 : ℝ) ^ j
      by_cases hgood : Real.log x ^ (B / 2) ≤ Mj ∧ Mj ≤ V
      · have hMj_ge : Real.log x ^ (B / 2) ≤ Mj := hgood.1
        have hMj_le_upper : Mj ≤ y / Real.sqrt x / Real.log x ^ (B / 2) :=
          hgood.2.trans hV_upper
        have haj_bound : ∀ e : ℕ, e ≠ 0 → ‖aj j e‖ ≤ ((Nat.divisors e).card : ℝ) ^ ((c : ℝ) + 2) := by
          intro e he
          dsimp only [aj]
          by_cases hblk : (2 : ℝ) ^ j ≤ (e : ℝ) ∧ (e : ℝ) < 2 * (2 : ℝ) ^ j
          · rw [if_pos hblk]
            have hcard : 1 ≤ e.divisors.card :=
              Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr he⟩
            have hone : (1 : ℝ) ≤ ((Nat.divisors e).card : ℝ) ^ ((c : ℝ) + 2) :=
              Real.one_le_rpow (by exact_mod_cast hcard) (by positivity)
            exact (ha_unit e).trans hone
          · rw [if_neg hblk, norm_zero]
            exact Real.rpow_nonneg (Nat.cast_nonneg _) _
        have hb''_bound : ∀ u : ℕ, u ≠ 0 → ‖b'' u‖ ≤ ((Nat.divisors u).card : ℝ) ^ ((c : ℝ) + 2) := by
          intro u hu
          have hb := hb'' u
          have hconv : ((Nat.divisors u).card : ℝ) ^ (c + 1 + 1) = ((Nat.divisors u).card : ℝ) ^ ((c : ℝ) + 2) := by
            rw [show ((c : ℝ) + 2) = ((c + 2 : ℕ) : ℝ) by push_cast; ring,
              Real.rpow_natCast]
          rwa [hconv] at hb
        have hbound := hk32 x y hx00 hxsqrt hyx α q a hcop hqlo' hqhi' hα
          (aj j) b'' haj_bound hb''_bound Mj hMj_ge hMj_le_upper
        have hEqRj : (∫ t in x..(2 * x), ‖Rj j t‖ ^ 2) = (∫ t in x..(2 * x), ‖∑ n ∈ Tf.filter (fun n : ℕ => W t n), (∑ m ∈ n.divisors.filter (fun m : ℕ => Mj ≤ (m : ℝ) ∧ (m : ℝ) < 2 * Mj), aj j m * b'' (n / m)) * χ n‖ ^ 2) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          dsimp only [Rj]
          congr 1
          congr 1
          refine Finset.sum_congr rfl fun n hn => ?_
          congr 1
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e he => ?_
          dsimp only [aj]
          have hblk' : ((2 : ℝ) ^ j ≤ (e : ℝ) ∧ (e : ℝ) < 2 * (2 : ℝ) ^ j) ↔ (Mj ≤ (e : ℝ) ∧ (e : ℝ) < 2 * Mj) := by
            simp [Mj]
          by_cases hblk : (2 : ℝ) ^ j ≤ (e : ℝ) ∧ (e : ℝ) < 2 * (2 : ℝ) ^ j
          · rw [if_pos hblk, if_pos (hblk'.mp hblk)]
          · rw [if_neg hblk, if_neg (mt hblk'.mpr hblk), zero_mul]
        rw [hEqRj]
        exact hbound
      · have hzero : ∀ e : ℕ, aj j e = 0 := by
          intro e
          dsimp only [aj]
          by_cases hblk : (2 : ℝ) ^ j ≤ (e : ℝ) ∧ (e : ℝ) < 2 * (2 : ℝ) ^ j
          · rw [if_pos hblk]
            apply ha_supp e
            intro hs
            by_cases hQm : Real.log x ^ (B / 2) ≤ Mj
            · have hVm : ¬ Mj ≤ V := fun hVle => hgood ⟨hQm, hVle⟩
              have hMV : V < Mj := lt_of_not_ge hVm
              have hVlt : V < (e : ℝ) := lt_of_lt_of_le hMV hblk.1
              linarith only [hs.2, hVlt]
            · have hm : Mj < Real.log x ^ (B / 2) := lt_of_not_ge hQm
              have h2Q : 2 * Real.log x ^ (B / 2) ≤ P0 := by
                rw [hP0_eqQ]
                nlinarith only [hQ2ge2, Real.rpow_pos_of_pos hLpos (B / 2)]
              have hblk2M : (e : ℝ) < 2 * Mj := hblk.2
              linarith only [hs.1, hblk2M, hm, h2Q]
          · rw [if_neg hblk]
        have hRj_zero : ∀ t : ℝ, Rj j t = 0 := by
          intro t
          dsimp only [Rj]
          refine Finset.sum_eq_zero fun n hn => ?_
          have hinner : (∑ e ∈ n.divisors, aj j e * b'' (n / e)) = 0 :=
            Finset.sum_eq_zero fun e he => by rw [hzero e, zero_mul]
          rw [hinner, zero_mul]
        have hzero_fun : (fun t : ℝ => ‖Rj j t‖ ^ 2) = fun _ : ℝ => 0 := by
          funext t
          rw [hRj_zero t]
          simp
        rw [hzero_fun]
        simp
        positivity
    have htRHS : IntervalIntegrable (fun t : ℝ => ‖RHSrem t‖ ^ 2) volume x (2 * x) := by
      have hint := short_sum_sq_intervalIntegrable Tf
        (fun n : ℕ => (∑ e ∈ n.divisors, aseq e * b'' (n / e)) * χ n) y x (2 * x)
      refine hint.congr ?_
      intro t ht
      rw [Set.uIoc_of_le (by linarith only [hxpos] : x ≤ 2 * x)] at ht
      dsimp only
      rw [← hRHS_eq_sumfilter t (le_of_lt ht.1) ht.2]
    have hRj_sum_int : IntervalIntegrable (fun t : ℝ => ∑ j ∈ Finset.range Jx, ‖Rj j t‖ ^ 2) volume x (2 * x) := by
      have h := IntervalIntegrable.sum (Finset.range Jx) (fun j hj => hRj_int j)
      convert h using 1
      ext t
      rw [Finset.sum_apply]
    have hRj_sum_rhs_int : IntervalIntegrable
        (fun t : ℝ => (Jx : ℝ) * ∑ j ∈ Finset.range Jx, ‖Rj j t‖ ^ 2) volume x (2 * x) :=
      hRj_sum_int.const_mul (Jx : ℝ)
    have hRHS_energy : (∫ t in x..(2 * x), ‖RHSrem t‖ ^ 2) ≤ (Jx : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 60)) := by
      have hpt_cauchy : ∀ t ∈ Set.Icc x (2 * x), ‖RHSrem t‖ ^ 2 ≤ (Jx : ℝ) * ∑ j ∈ Finset.range Jx, ‖Rj j t‖ ^ 2 := by
        intro t ht
        rw [hRHS_decomp t ht.1 ht.2]
        calc
          ‖∑ j ∈ Finset.range Jx, Rj j t‖ ^ 2
              ≤ (∑ j ∈ Finset.range Jx, ‖Rj j t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
          _ ≤ ((Finset.range Jx).card : ℝ) * ∑ j ∈ Finset.range Jx, ‖Rj j t‖ ^ 2 := by
            simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.range Jx)
              (f := fun j => ‖Rj j t‖))
          _ = (Jx : ℝ) * ∑ j ∈ Finset.range Jx, ‖Rj j t‖ ^ 2 := by rw [Finset.card_range]
      have hmono := intervalIntegral.integral_mono_on (by linarith only [hxpos] : x ≤ 2 * x)
        htRHS hRj_sum_rhs_int fun t ht => hpt_cauchy t ht
      calc
        (∫ t in x..(2 * x), ‖RHSrem t‖ ^ 2)
            ≤ ∫ t in x..(2 * x), (Jx : ℝ) * ∑ j ∈ Finset.range Jx, ‖Rj j t‖ ^ 2 := hmono
        _ = (Jx : ℝ) * ∑ j ∈ Finset.range Jx, ∫ t in x..(2 * x), ‖Rj j t‖ ^ 2 := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          exact intervalIntegral.integral_finsetSum (fun j hj => hRj_int j)
        _ ≤ (Jx : ℝ) * ∑ j ∈ Finset.range Jx, (C0 * y ^ 2 / Real.log x ^ (A + 60)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg Jx)
          exact Finset.sum_le_sum fun j hj => hRj_bound j
        _ = (Jx : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 60)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
    have hRHS_mu : (∫ t, ‖RHSrem t‖ ^ 2 ∂μ) = ∫ t in x..(2 * x), ‖RHSrem t‖ ^ 2 := by rw [intervalIntegral.integral_of_le (by linarith only [hxpos] : x ≤ 2 * x)]
    have hBlock_energy : (∫ t in x..(2 * x), ‖Fl i t‖ ^ 2) ≤ C0 * y ^ 2 / Real.log x ^ (A + 20) := by
      rw [hFl_LHS]
      calc
        (∫ t, ‖LHSrem t‖ ^ 2 ∂μ) ≤ (Jx : ℝ) ^ 8 * ∫ t, ‖RHSrem t‖ ^ 2 ∂μ := hrem
        _ = (Jx : ℝ) ^ 8 * ∫ t in x..(2 * x), ‖RHSrem t‖ ^ 2 := by rw [hRHS_mu]
        _ ≤ (Jx : ℝ) ^ 8 * ((Jx : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 60))) := by gcongr
        _ = ((Jx : ℝ) ^ 8 * (Jx : ℝ) ^ 2) * (C0 * y ^ 2 / Real.log x ^ (A + 60)) := by ring
        _ ≤ (Real.log x ^ 20 * Real.log x ^ 20) * (C0 * y ^ 2 / Real.log x ^ (A + 60)) := by
          have hprod : (Jx : ℝ) ^ 8 * (Jx : ℝ) ^ 2 ≤ Real.log x ^ 20 * Real.log x ^ 20 := by
            exact mul_le_mul hJx_8 hJx_2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = C0 * y ^ 2 / Real.log x ^ (A + 20) := by
          have hpow40 : Real.log x ^ (A + 60) = Real.log x ^ (A + 20) * Real.log x ^ (40 : ℕ) := by
            rw [show A + 60 = (A + 20) + (40 : ℝ) by ring, Real.rpow_add hLpos]
            congr 1
            simpa using (Real.rpow_natCast (Real.log x) 40)
          have h2 : Real.log x ^ 20 * Real.log x ^ 20 = Real.log x ^ (40 : ℕ) := by rw [← pow_add]
          rw [hpow40, h2]
          have hA20pos : Real.log x ^ (A + 20) ≠ 0 :=
            (Real.rpow_pos_of_pos hLpos _).ne'
          have h40pos : Real.log x ^ (40 : ℕ) ≠ 0 := by positivity
          field_simp [hA20pos, h40pos]
    exact ⟨hFl_int, hBlock_energy⟩
  have hF_decomp : ∀ t : ℝ, x ≤ t → t ≤ 2 * x → F t = ∑ i ∈ Finset.range J, Fl i t := by
    intro t htx ht2
    dsimp only [F]
    have hpart := kl34_scaled_dyadic_partition (Wmid : ℝ) Vbound hWmidpos hPV Dl hDl_mem
      (fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
        ∑ m ∈ Sf, ∑ k ∈ Tf.filter (fun k : ℕ => d ∣ k ∧ W t (m * k)), am m * χ (m * k))
    simpa [J, Di, Rblock, Fl] using hpart
  have hintF : IntervalIntegrable (fun t : ℝ => ‖F t‖ ^ 2) volume x (2 * x) := by
    have hint := lemma34_moebius_sq_intervalIntegrable Dl Sf Tf am α y x (2 * x)
    simpa [F, Dl, Sf, Tf, χ, W] using hint
  have hintsum : IntervalIntegrable (fun t : ℝ => ∑ i ∈ Finset.range J, ‖Fl i t‖ ^ 2) volume x (2 * x) := by
    have h := IntervalIntegrable.sum (Finset.range J) (fun i hi => (hBlockBound i hi).1)
    convert h using 1
    ext t
    rw [Finset.sum_apply]
  have hRint : IntervalIntegrable
      (fun t : ℝ => (J : ℝ) * ∑ i ∈ Finset.range J, ‖Fl i t‖ ^ 2) volume x (2 * x) :=
    hintsum.const_mul (J : ℝ)
  have hmono : (∫ t in x..(2 * x), ‖F t‖ ^ 2) ≤ ∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Fl i t‖ ^ 2 := by
    refine intervalIntegral.integral_mono_on (by linarith only [hxpos] : x ≤ 2 * x) hintF hRint fun t ht => ?_
    have hcauchy : ‖F t‖ ^ 2 ≤ (J : ℝ) * ∑ i ∈ Finset.range J, ‖Fl i t‖ ^ 2 := by
      have hdecomp : F t = ∑ i ∈ Finset.range J, Fl i t := hF_decomp t ht.1 ht.2
      rw [hdecomp]
      calc
        ‖∑ i ∈ Finset.range J, Fl i t‖ ^ 2
            ≤ (∑ i ∈ Finset.range J, ‖Fl i t‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ ((Finset.range J).card : ℝ) * ∑ i ∈ Finset.range J, ‖Fl i t‖ ^ 2 := by
          simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.range J)
            (f := fun i => ‖Fl i t‖))
        _ = (J : ℝ) * ∑ i ∈ Finset.range J, ‖Fl i t‖ ^ 2 := by rw [Finset.card_range]
    exact hcauchy
  have hIntRHS : (∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Fl i t‖ ^ 2) = (J : ℝ) * ∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Fl i t‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul]
    congr 1
    exact intervalIntegral.integral_finsetSum (fun i hi => (hBlockBound i hi).1)
  have hsumBound : (∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Fl i t‖ ^ 2) ≤ (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by
    rw [hIntRHS]
    have hsumle : (∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Fl i t‖ ^ 2) ≤ (J : ℝ) * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by
      calc
        (∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Fl i t‖ ^ 2)
            ≤ ∑ _i ∈ Finset.range J, (C0 * y ^ 2 / Real.log x ^ (A + 20)) :=
          Finset.sum_le_sum fun i hi => (hBlockBound i hi).2
        _ = (J : ℝ) * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc
      (J : ℝ) * (∑ i ∈ Finset.range J, ∫ t in x..(2 * x), ‖Fl i t‖ ^ 2)
          ≤ (J : ℝ) * ((J : ℝ) * (C0 * y ^ 2 / Real.log x ^ (A + 20))) :=
        mul_le_mul_of_nonneg_left hsumle (Nat.cast_nonneg J)
      _ = (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by ring
  have hFinalK : (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) ≤ C0 * y ^ 2 * Real.log x ^ (-A) := by
    calc
      (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20))
          ≤ (Real.log x ^ 20) * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := by
        gcongr
      _ = C0 * y ^ 2 * Real.log x ^ (-A) := by
        have h20r : Real.log x ^ (20 : ℕ) = Real.log x ^ (20 : ℝ) :=
          (Real.rpow_natCast (Real.log x) 20).symm
        have hdiv : Real.log x ^ (20 : ℝ) / Real.log x ^ (A + 20) = Real.log x ^ (-A) := by
          rw [← Real.rpow_sub hLpos]
          congr 1
          ring
        calc
          (Real.log x ^ 20) * (C0 * y ^ 2 / Real.log x ^ (A + 20))
              = C0 * y ^ 2 * (Real.log x ^ (20 : ℝ) / Real.log x ^ (A + 20)) := by
            rw [h20r]
            ring
          _ = C0 * y ^ 2 * Real.log x ^ (-A) := by rw [hdiv]
  refine ⟨hintF, ?_⟩
  calc
    (∫ t in x..(2 * x), ‖F t‖ ^ 2)
        ≤ ∫ t in x..(2 * x), (J : ℝ) * ∑ i ∈ Finset.range J, ‖Fl i t‖ ^ 2 := hmono
    _ ≤ (J : ℝ) ^ 2 * (C0 * y ^ 2 / Real.log x ^ (A + 20)) := hsumBound
    _ ≤ C0 * y ^ 2 * Real.log x ^ (-A) := hFinalK


/-- LEAF Recombine three pointwise pieces in mean square. Cauchy's inequality
bounds the square of a three-term sum by three times the sum of the squares. The
finite-step side conditions rule out zero-valued nonintegrable integrals, and
integration then gives the factor nine. -/
theorem lemma34_three_part_mean_square (x K : ℝ) (f g h l : ℝ → ℂ) (hx : 0 ≤ x) (hK : 0 ≤ K) (hparts : ∀ t : ℝ, x ≤ t → t ≤ 2 * x → f t = g t + h t + l t) (hgi : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume x (2 * x)) (hhi : IntervalIntegrable (fun t => ‖h t‖ ^ 2) volume x (2 * x)) (hli : IntervalIntegrable (fun t => ‖l t‖ ^ 2) volume x (2 * x)) (hg : (∫ t in x..(2 * x), ‖g t‖ ^ 2) ≤ K) (hh : (∫ t in x..(2 * x), ‖h t‖ ^ 2) ≤ K) (hl : (∫ t in x..(2 * x), ‖l t‖ ^ 2) ≤ K) : (∫ t in x..(2 * x), ‖f t‖ ^ 2) ≤ 9 * K := by
  have horder : x ≤ 2 * x := by linarith
  by_cases hfi : IntervalIntegrable (fun t => ‖f t‖ ^ 2) volume x (2 * x)
  · have hI := ((hgi.add hhi).add hli).const_mul (3 : ℝ)
    calc
      _ ≤ ∫ t in x..(2 * x), 3 * (‖g t‖ ^ 2 + ‖h t‖ ^ 2 + ‖l t‖ ^ 2) := by
        refine intervalIntegral.integral_mono_on horder hfi hI fun t ht => ?_
        rw [hparts t ht.1 ht.2]
        have hnorm := (norm_add_le (g t + h t) (l t)).trans
          (add_le_add (norm_add_le (g t) (h t)) le_rfl)
        refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
        nlinarith [sq_nonneg (‖g t‖ - ‖h t‖), sq_nonneg (‖g t‖ - ‖l t‖),
          sq_nonneg (‖h t‖ - ‖l t‖)]
      _ ≤ 9 * K := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (hgi.add hhi) hli, intervalIntegral.integral_add hgi hhi]
        linarith
  · rw [intervalIntegral.integral_undef hfi]
    positivity

/-- The assembled statement, using only the five leaves above. -/
theorem lemma34_split (c : ℕ) (A : ℝ) (hA : 0 < A) : ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B → ∃ C x0 : ℝ, 0 < C ∧ ∀ x y : ℝ, x0 ≤ x → x ^ (1 / 2 : ℝ) ≤ y → y ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y * Real.log x ^ (-B) → |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 → ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ ((Nat.divisors m).card : ℝ) ^ c) → ∀ M z : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ (-2 * B) → 2 ≤ z → z ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) → (∫ t in x..(2 * x), ‖∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * roughWeight z k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ C * y ^ 2 * Real.log x ^ (-A) := by
  obtain ⟨Bs, hBs, hs⟩ := lemma34_small_d c A hA
  obtain ⟨Bm, hBm, hm⟩ := lemma34_middle_d c A hA
  obtain ⟨Bl, hBl, hl⟩ := lemma34_large_d c A hA
  refine ⟨Bs + Bm + Bl + 1, by linarith, ?_⟩
  intro B hB
  have hBs' : Bs ≤ B := by linarith
  have hBm' : Bm ≤ B := by linarith
  have hBl' : Bl ≤ B := by linarith
  obtain ⟨Cs, xs, hCs, hs'⟩ := hs B hBs'
  obtain ⟨Cm, xm, hCm, hm'⟩ := hm B hBm'
  obtain ⟨Cl, xl, hCl, hl'⟩ := hl B hBl'
  refine ⟨9 * (Cs + Cm + Cl), 1 + |xs| + |xm| + |xl|, by positivity, ?_⟩
  intro x y hx hxy hyx α q a hcop hqlo hqhi hα am ham M z hMone hMtwo hzOne hzTwo
  have hxs : xs ≤ x := by
    calc
      xs ≤ |xs| := le_abs_self xs
      _ ≤ 1 + |xs| + |xm| + |xl| := by nlinarith [abs_nonneg xs, abs_nonneg xm, abs_nonneg xl]
      _ ≤ x := hx
  have hxm : xm ≤ x := by
    calc
      xm ≤ |xm| := le_abs_self xm
      _ ≤ 1 + |xs| + |xm| + |xl| := by nlinarith [abs_nonneg xs, abs_nonneg xm, abs_nonneg xl]
      _ ≤ x := hx
  have hxl : xl ≤ x := by
    calc
      xl ≤ |xl| := le_abs_self xl
      _ ≤ 1 + |xs| + |xm| + |xl| := by nlinarith [abs_nonneg xs, abs_nonneg xm, abs_nonneg xl]
      _ ≤ x := hx
  have hx1 : (1 : ℝ) ≤ x := by
    calc
      (1 : ℝ) ≤ 1 + |xs| + |xm| + |xl| := by nlinarith [abs_nonneg xs, abs_nonneg xm, abs_nonneg xl]
      _ ≤ x := hx
  have hsmall := hs' x y hxs hxy hyx α q a hcop hqlo hqhi hα am ham M z
    hMone hMtwo hzOne hzTwo
  have hmiddle := hm' x y hxm hxy hyx α q a hcop hqlo hqhi hα am ham M z
    hMone hMtwo hzOne hzTwo
  have hlarge := hl' x y hxl hxy hyx α q a hcop hqlo hqhi hα am ham M z
    hMone hMtwo hzOne hzTwo
  let f : ℝ → ℂ := fun t => ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
            ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
              am m * roughWeight z k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let fs : ℝ → ℂ := fun t => ∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ (d : ℝ) ≤ Real.log x ^ B),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                  am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let fm : ℝ → ℂ := fun t => ∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ Real.log x ^ B < (d : ℝ) ∧ (d : ℝ) ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B)),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                  am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let fl : ℝ → ℂ := fun t => ∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ Real.log x ^ B < (d : ℝ) ∧ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B) < (d : ℝ)),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                  am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  change IntervalIntegrable (fun t => ‖fs t‖ ^ 2) volume x (2 * x) ∧
    (∫ t in x..(2 * x), ‖fs t‖ ^ 2) ≤ Cs * y ^ 2 * Real.log x ^ (-A) at hsmall
  change IntervalIntegrable (fun t => ‖fm t‖ ^ 2) volume x (2 * x) ∧
    (∫ t in x..(2 * x), ‖fm t‖ ^ 2) ≤ Cm * y ^ 2 * Real.log x ^ (-A) at hmiddle
  change IntervalIntegrable (fun t => ‖fl t‖ ^ 2) volume x (2 * x) ∧
    (∫ t in x..(2 * x), ‖fl t‖ ^ 2) ≤ Cl * y ^ 2 * Real.log x ^ (-A) at hlarge
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
  have hsmallK : (∫ t in x..(2 * x), ‖fs t‖ ^ 2) ≤ (Cs + Cm + Cl) * y ^ 2 * Real.log x ^ (-A) := by
    refine hsmall.2.trans ?_
    apply mul_le_mul_of_nonneg_right _ hpow
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
    linarith
  have hmiddleK : (∫ t in x..(2 * x), ‖fm t‖ ^ 2) ≤ (Cs + Cm + Cl) * y ^ 2 * Real.log x ^ (-A) := by
    refine hmiddle.2.trans ?_
    apply mul_le_mul_of_nonneg_right _ hpow
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
    linarith
  have hlargeK : (∫ t in x..(2 * x), ‖fl t‖ ^ 2) ≤ (Cs + Cm + Cl) * y ^ 2 * Real.log x ^ (-A) := by
    refine hlarge.2.trans ?_
    apply mul_le_mul_of_nonneg_right _ hpow
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
    linarith
  have hK : 0 ≤ (Cs + Cm + Cl) * y ^ 2 * Real.log x ^ (-A) := by
    have hCs' : 0 ≤ Cs + Cm + Cl := by linarith
    exact mul_nonneg (mul_nonneg hCs' (sq_nonneg y)) hpow
  have hparts : ∀ t : ℝ, x ≤ t → t ≤ 2 * x → f t = fs t + fm t + fl t := by
    intro t hxt _
    dsimp [f, fs, fm, fl]
    exact lemma34_moebius_three_parts x y z M B t α am (by linarith)
  have hfinal := lemma34_three_part_mean_square x
    ((Cs + Cm + Cl) * y ^ 2 * Real.log x ^ (-A)) f fs fm fl (by linarith) hK
    hparts hsmall.1 hmiddle.1 hlarge.1 hsmallK hmiddleK hlargeK
  calc
    (∫ t in x..(2 * x), ‖f t‖ ^ 2) ≤
        9 * ((Cs + Cm + Cl) * y ^ 2 * Real.log x ^ (-A)) := hfinal
    _ = 9 * (Cs + Cm + Cl) * y ^ 2 * Real.log x ^ (-A) := by ring

/-- PROVED. P0088 page 15, the sentence after display 52: Lemma 3.4 is
applied to the second sum with (m, k) = (p, m / p). For one dyadic block of
primes M <= p < 2M between z1 and z0, the lab form of the short sum, over m in
the square root window with t < m^2 <= t + H of the sum over the primes p of
the block dividing m of Phi(m / p, w) e(alpha m^2), equals the double sum of
Lemma 3.4 over p ~ M and k with a_p the indicator of the primes of the block.
The two side conditions say that every m with t < m^2 <= t + H lies in the
window and is at most (3x)^(1/2); both hold for t in [Y/4, Y/2] and
H <= Y/4 with x = Y/4. -/
theorem block_sum_reindex (Y x t H z1 z0 M w α : ℝ) (ht : 0 ≤ t)
    (hwin : ∀ n : ℕ, t < (n : ℝ) ^ 2 → (n : ℝ) ^ 2 ≤ t + H → n ∈ squareWindow Y)
    (hk : ∀ n : ℕ, (n : ℝ) ^ 2 ≤ t + H → n ≤ ⌊Real.sqrt (3 * x)⌋₊) :
    (∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
      (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
          z1 ≤ (p : ℝ) ∧ (p : ℝ) < z0 ∧ p ∣ m)).filter
          (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
        roughWeight w (m / p)) *
        fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) =
    ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter
        (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
      ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + H),
        (if m.Prime ∧ z1 ≤ (m : ℝ) ∧ (m : ℝ) < z0 then (1 : ℂ) else 0) *
          roughWeight w k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
  have hR : (∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter
        (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
      ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + H),
        (if m.Prime ∧ z1 ≤ (m : ℝ) ∧ (m : ℝ) < z0 then (1 : ℂ) else 0) *
          roughWeight w k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) =
      ∑ m ∈ ((Finset.range (⌊2 * M⌋₊ + 1)).filter
        (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M)).filter
          (fun m : ℕ => m.Prime ∧ z1 ≤ (m : ℝ) ∧ (m : ℝ) < z0),
      ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + H),
          roughWeight w k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
    rw [Finset.sum_filter (fun m : ℕ => m.Prime ∧ z1 ≤ (m : ℝ) ∧ (m : ℝ) < z0)]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [hR]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ))
    (fun y _ => (⟨y.1 * y.2, y.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, p⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx ⊢
    obtain ⟨⟨_, htn, hnH⟩, ⟨⟨_, hpr, hz1, hz0, hd⟩, hM, hM2⟩⟩ := hx
    have hpk : p * (n / p) = n := Nat.mul_div_cancel' hd
    refine ⟨⟨⟨?_, hM, hM2⟩, hpr, hz1, hz0⟩, ?_, ?_⟩
    · have : p ≤ ⌊2 * M⌋₊ := Nat.le_floor hM2.le
      omega
    · have h1 := hk n hnH
      have h2 : n / p ≤ n := Nat.div_le_self n p
      omega
    · rw [hpk]; exact ⟨htn, hnH⟩
  · rintro ⟨p, k⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hy ⊢
    obtain ⟨⟨⟨_, hM, hM2⟩, hpr, hz1, hz0⟩, _, htn, hnH⟩ := hy
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp at htn
      linarith
    refine ⟨⟨hwin _ htn hnH, htn, hnH⟩, ⟨?_, hpr, hz1, hz0, dvd_mul_right p k⟩, hM, hM2⟩
    have : p ≤ p * k := Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hk0)
    omega
  · rintro ⟨n, p⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    have hpk : p * (n / p) = n := Nat.mul_div_cancel' hx.2.1.2.2.2.2
    simp [hpk]
  · rintro ⟨p, k⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hy
    have hp : 0 < p := hy.1.2.1.pos
    simp [Nat.mul_div_cancel_left k hp]
  · rintro ⟨n, p⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hx
    have hpk : p * (n / p) = n := Nat.mul_div_cancel' hx.2.1.2.2.2.2
    simp only [hpk]

end LeanLab.KumchevLiu2007.Eq33RouteD.LeftHalf1122

namespace LeanLab.KumchevLiu2007.Eq33RouteD

open Real Complex MeasureTheory Task556a
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 11 Lemma 3.4 applied on page 15 to the second sum of display 52,
with x = Y / 4, y = H, (m, k) = (p, m / p), a_p the indicator of the primes of one
dyadic block between z1 and z0, and z = w, on the left half [Y / 4, Y / 2] of the t window,
which is the range [x, 2 x] of the lemma. The hypotheses are those of
Lemma 3.4 with L = log x: x^(1/2) at most y at most x, display 41, M at most
x^(1/4) L^(-2B) and 2 at most z at most y x^(-1/2) L^(-2B).
Class HARD. -/
theorem leaf_left_half_lemma34_instance (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ Y z1 z0 w H α : ℝ, ∀ q : ℕ, ∀ a : ℤ, ∀ M : ℝ,
        x0 ≤ Y / 4 → Real.sqrt (Y / 4) ≤ H → H ≤ Y / 4 →
        IsCoprime a (q : ℤ) → Real.log (Y / 4) ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log (Y / 4) ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        1 ≤ M → M ≤ (Y / 4) ^ (1 / 4 : ℝ) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        2 ≤ w → w ≤ H / Real.sqrt (Y / 4) * (Real.log (Y / 4) ^ B) ^ (-2 : ℤ) →
        (∫ t in (Y / 4)..(Y / 2),
          ‖∑ m ∈ (squareWindow (Y)).filter
              (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + H),
            (∑ p ∈ ((Finset.range (m + 1)).filter (fun p : ℕ => p.Prime ∧
                z1 ≤ (p : ℝ) ∧
                (p : ℝ) < z0 ∧
                p ∣ m)).filter
                (fun p : ℕ => M ≤ (p : ℝ) ∧ (p : ℝ) < 2 * M),
              roughWeight (w) (m / p)) *
              fourier ((m ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
            C * H ^ 2 / Real.log (Y / 4) ^ A := by
  obtain ⟨B0, hB0, h⟩ := LeftHalf1122.lemma34_split 0 A hA
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hk⟩ := h B hB
  refine ⟨C, max x0 2, hC, le_max_right _ _, ?_⟩
  intro Y z1 z0 w H α q a M hY hHlo hHhi hcop hqlo hqhi happ hM hMcap hw hwcap
  let x := Y / 4
  let L := Real.log x
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hY
  have hx0 : 0 < x := by linarith
  have hL : 0 < L := Real.log_pos (by linarith)
  have hLz : (L ^ B) ^ (-2 : ℤ) = L ^ (-2 * B) := by
    rw [← Real.rpow_mul_intCast hL.le]
    norm_num
    ring_nf
  rw [hLz] at hMcap hwcap
  have ham : ∀ m : ℕ, ‖if m.Prime ∧ z1 ≤ (m : ℝ) ∧ (m : ℝ) < z0 then (1 : ℂ) else 0‖ ≤
      (m.divisors.card : ℝ) ^ (0 : ℕ) := by
    intro m
    simp only [pow_zero]
    split_ifs <;> simp
  have hcut : w ≤ H * x ^ (-1 / 2 : ℝ) * L ^ (-2 * B) := by
    rw [show (-1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hx0.le, ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv]
    exact hwcap
  have hkey := hk x H ((le_max_left _ _).trans hY)
    (by rw [← Real.sqrt_eq_rpow]; exact hHlo) hHhi α q a hcop hqlo
    (by rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]; exact hqhi)
    happ _ ham M w hM hMcap hw hcut
  have hright : 2 * x = Y / 2 := by dsimp [x]; ring
  rw [hright] at hkey
  refine (le_of_eq ?_).trans (hkey.trans_eq ?_)
  · apply intervalIntegral.integral_congr
    have hab : Y / 4 ≤ Y / 2 := by dsimp [x] at hx0; linarith
    rw [Set.uIcc_of_le hab]
    intro t ht
    have hroot : Real.sqrt Y / 2 = Real.sqrt x := by
      rw [show Y = 4 * x by dsimp [x]; ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      rw [show Real.sqrt (4 : ℝ) = 2 by norm_num]
      ring
    have hwin (n : ℕ) (hlo : t < (n : ℝ) ^ 2) (hhi : (n : ℝ) ^ 2 ≤ t + H) : n ∈ squareWindow Y := by
      have hlow : Real.sqrt x ≤ (n : ℝ) := (Real.sqrt_le_left (Nat.cast_nonneg n)).2
        (by linarith [ht.1, hlo])
      have hu : (n : ℝ) < Real.sqrt Y := by
        rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
        apply Real.sqrt_lt_sqrt (sq_nonneg _)
        dsimp [x] at hx0 hHhi
        linarith [ht.2, hhi]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hu.le)),
        hroot.trans_le hlow, hu⟩
    have hk (n : ℕ) (hn : (n : ℝ) ^ 2 ≤ t + H) : n ≤ ⌊Real.sqrt (3 * x)⌋₊ := by
      apply Nat.le_floor
      rw [← Real.sqrt_sq (Nat.cast_nonneg n)]
      exact Real.sqrt_le_sqrt (by dsimp [x] at hHhi ⊢; linarith [ht.2])
    exact congrArg (fun v : ℂ => ‖v‖ ^ (2 : ℕ))
      (LeftHalf1122.block_sum_reindex Y x t H z1 z0 M w α (by linarith [ht.1]) hwin hk)
  · rw [Real.rpow_neg hL.le, ← div_eq_mul_inv]

end LeanLab.KumchevLiu2007.Eq33RouteD
