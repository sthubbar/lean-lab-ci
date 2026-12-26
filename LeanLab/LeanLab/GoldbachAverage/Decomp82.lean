import LeanLab.GoldbachAverage.GallagherConsequence82
import LeanLab.GoldbachAverage.GallagherReduction124
import LeanLab.DERZ1997.Decomp1529b2

/-!
Decomposition of P0051 Corollary 2, arXiv 2110.14250v2 pages 19 and 20.
The final assembly has exactly the cited proposition. Its cited leaves remain explicit.
AI wrote this Lean code. Goldbach is open.
-/

noncomputable section
namespace LeanLab.GoldbachAverage.Decomp82
open Complex Finset MeasureTheory
open MeasureTheory Set Filter FourierTransform SchwartzMap
open scoped SchwartzMap Topology ContDiff ENNReal
open WeightedPrefix82 WeightedIncrement124 I2Bound124 GallagherReduction124
open GSInputs
open LeanLab.PNTPort.Selberg LeanLab.PNTPort.ExplicitPsi1 LeanLab.PNTPort.ZetaZeros
open ContinuousLinearMap
open LeanLab.DERZ1997.Decomp1529a (zetaZeros zetaMult zetaZeros_finite one_le_zetaMult)
open scoped Convolution ArithmeticFunction.vonMangoldt

/-- LEAF. P0051 page 19 eq. 82. External input: Grosswald 1965,
Sur l'ordre de grandeur des differences psi x minus x et pi x minus li x.
This leaf asserts the published bound and remains cited. -/
theorem grosswald_82 : GrosswaldPsiTheta := by
  sorry

theorem centered_reciprocal_sum_k7q2 (M : ℕ) (y : ℝ) :
    (∑ n ∈ range (M + 1), 1 / (1 + |(n : ℝ) - y|)) ≤
      2 * (1 + Real.log ((M : ℝ) + 1)) := by
  let f : ℕ → ℝ := fun n => 1 / (1 + |(n : ℝ) - y|)
  let b : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let B : ℝ := ∑ n ∈ range (M + 1), b n
  have hb0 (n : ℕ) : 0 ≤ b n := by dsimp [b]; positivity
  have hB0 : 0 ≤ B := sum_nonneg (fun n _ => hb0 n)
  have hrev (K : ℕ) : (∑ n ∈ range (K + 1), b (K - n)) =
      ∑ n ∈ range (K + 1), b n := by
    simpa using sum_range_reflect b (K + 1)
  have hprefix {K : ℕ} (hK : K ≤ M + 1) : (∑ n ∈ range K, b n) ≤ B :=
    sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hK) (fun n _ _ => hb0 n)
  have hsum : (∑ n ∈ range (M + 1), f n) ≤ 2 * B := by
    by_cases hy0 : y ≤ 0
    · have hp : ∀ n : ℕ, f n ≤ b n := by
        intro n
        dsimp [f, b]
        apply one_div_le_one_div_of_le (by positivity)
        linarith [le_abs_self ((n : ℝ) - y)]
      have hs := sum_le_sum (fun n (_ : n ∈ range (M + 1)) => hp n)
      change (∑ n ∈ range (M + 1), f n) ≤ 2 * B
      exact hs.trans (by dsimp [B] at *; linarith)
    by_cases hyM : (M : ℝ) ≤ y
    · have hp : ∀ n ∈ range (M + 1), f n ≤ b (M - n) := by
        intro n hn
        have hnm : n ≤ M := by have := Finset.mem_range.mp hn; omega
        dsimp [f, b]
        apply one_div_le_one_div_of_le (by positivity)
        rw [Nat.cast_sub hnm]
        linarith [neg_le_abs ((n : ℝ) - y)]
      have hs := sum_le_sum hp
      rw [hrev M] at hs
      exact hs.trans (by dsimp [B] at *; linarith)
    have hypos : 0 ≤ y := le_of_lt (lt_of_not_ge hy0)
    let K : ℕ := ⌊y⌋₊
    have hKy : (K : ℝ) ≤ y := Nat.floor_le hypos
    have hyK : y < (K : ℝ) + 1 := Nat.lt_floor_add_one y
    have hKM : K ≤ M := by
      have : (K : ℝ) ≤ M := hKy.trans (le_of_lt (lt_of_not_ge hyM))
      exact_mod_cast this
    have hl : (∑ n ∈ range (K + 1), f n) ≤ B := by
      have hp : ∀ n ∈ range (K + 1), f n ≤ b (K - n) := by
        intro n hn
        have hnK : n ≤ K := by have := Finset.mem_range.mp hn; omega
        dsimp [f, b]
        apply one_div_le_one_div_of_le (by positivity)
        rw [Nat.cast_sub hnK]
        linarith [neg_le_abs ((n : ℝ) - y)]
      have hs := sum_le_sum hp
      rw [hrev K] at hs
      exact hs.trans (hprefix (by omega))
    have hr : (∑ n ∈ Finset.Ico (K + 1) (M + 1), f n) ≤ B := by
      have hp : ∀ n ∈ Finset.Ico (K + 1) (M + 1), f n ≤ b (n - (K + 1)) := by
        intro n hn
        have hKn : K + 1 ≤ n := (Finset.mem_Ico.mp hn).1
        dsimp [f, b]
        apply one_div_le_one_div_of_le (by positivity)
        rw [Nat.cast_sub hKn, Nat.cast_add, Nat.cast_one]
        linarith [le_abs_self ((n : ℝ) - y)]
      have hs := sum_le_sum hp
      have he : (∑ n ∈ Finset.Ico (K + 1) (M + 1), b (n - (K + 1))) =
          ∑ n ∈ range (M - K), b n := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_add_right, Nat.add_sub_cancel_left]
      rw [he] at hs
      exact hs.trans (hprefix (by omega))
    have hsplit := Finset.sum_Ico_eq_sub f (show K + 1 ≤ M + 1 by omega)
    linarith
  have hH : B = (harmonic (M + 1) : ℝ) := by
    simp only [B, b, harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_add, Rat.cast_one, Rat.cast_natCast,
      Nat.cast_add, Nat.cast_one, one_div]
  change (∑ n ∈ range (M + 1), f n) ≤ _
  calc _ ≤ 2 * B := hsum
    _ = 2 * (harmonic (M + 1) : ℝ) := by rw [hH]
    _ ≤ 2 * (1 + Real.log ((M : ℝ) + 1)) := by
      have hh := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log (M + 1))
        (by norm_num : (0 : ℝ) ≤ 2)
      simpa only [Nat.cast_add, Nat.cast_one] using hh
theorem low_ordinate_count_k7q2 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ x / h) →
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        C * (x / h) * Real.log x := by
  obtain ⟨H, hH, hcount⟩ := head_count
  refine ⟨90 * H, by positivity, ?_⟩
  intro x h hx hh hhx S hS
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hT1 : 1 ≤ x / h := (le_div_iff₀ hh0).mpr (by simpa using hhx)
  have hT0 : 0 < x / h := by positivity
  have hTx : x / h ≤ x := div_le_self hx0.le (by linarith)
  have hc := hcount (6 * (x / h)) (by linarith) S (by
    intro ρ hρ
    obtain ⟨hz, hre0, hre1, him⟩ := hS ρ hρ
    have hn := norm_le_of_NZ (show NZ ρ from ⟨hz, hre0, hre1⟩)
    exact ⟨⟨hz, hre0, hre1⟩, by linarith⟩)
  have hlogx : (1 : ℝ) / 2 ≤ Real.log x := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith
  have hlog : Real.log (6 * (x / h)) + 2 ≤ 15 * Real.log x := by
    rw [Real.log_mul (by norm_num : (6 : ℝ) ≠ 0) hT0.ne']
    have h6 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
    have hT := Real.log_le_log hT0 hTx
    linarith
  change (∑ ρ ∈ S, mz ρ) ≤ _
  calc (∑ ρ ∈ S, mz ρ) ≤ H * (6 * (x / h)) * (Real.log (6 * (x / h)) + 2) := hc
    _ ≤ H * (6 * (x / h)) * (15 * Real.log x) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by ring
theorem reciprocal_ceil_k7q2 (r y : ℝ) :
    1 / (1 + |r - y|) ≤ 2 / (1 + |(⌈|r|⌉₊ : ℝ) - (|y|)|) := by
  have hlow : |r| ≤ (⌈|r|⌉₊ : ℝ) := Nat.le_ceil _
  have hhigh := Nat.ceil_lt_add_one (abs_nonneg r)
  have hs : |(⌈|r|⌉₊ : ℝ) - (|y|)| ≤ 1 + |r - y| := by
    calc _ ≤ |(⌈|r|⌉₊ : ℝ) - (|r|)| + |(|r|) - (|y|)| := abs_sub_le _ _ _
      _ ≤ 1 + |r - y| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
        linarith [abs_abs_sub_abs_le_abs_sub r y]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [abs_nonneg (r - y)]
theorem reciprocal_ordinate_sum_k7q2 : ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : ℝ, 2 ≤ x → ∀ y : ℝ, ∀ S : Finset ℂ,
      (∀ ρ ∈ S, NZ ρ ∧ |ρ.im| ≤ x) →
      (∑ ρ ∈ S, mz ρ / (1 + |ρ.im - y|)) ≤ K * Real.log x ^ 2 := by
  classical
  obtain ⟨C, hC, hfib⟩ := fiber_count
  obtain ⟨B, hB, hlow⟩ := sum_mz_low
  refine ⟨120 * B + 128 * C, by positivity, ?_⟩
  intro x hx y S hS
  have hx0 : 0 < x := by linarith
  have hlog : (1 : ℝ) / 2 ≤ Real.log x := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith
  let L := S.filter (fun ρ => |ρ.im| ≤ 4)
  let H := S.filter (fun ρ => ¬ |ρ.im| ≤ 4)
  let M := ⌈x⌉₊
  have hM : (M : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have hMx : (M : ℝ) + 1 ≤ x ^ 2 := by nlinarith
  have hLM : Real.log ((M : ℝ) + 1) ≤ 2 * Real.log x := by
    calc _ ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) hMx
      _ = _ := by rw [Real.log_pow]; norm_num
  have hl : (∑ ρ ∈ L, mz ρ / (1 + |ρ.im - y|)) ≤ 120 * B * Real.log x ^ 2 := by
    have hm := hlow 4 (by norm_num) L (by
      intro ρ hρ
      exact ⟨(hS ρ (Finset.mem_filter.mp hρ).1).1, (Finset.mem_filter.mp hρ).2⟩)
    have hs : (∑ ρ ∈ L, mz ρ / (1 + |ρ.im - y|)) ≤ ∑ ρ ∈ L, mz ρ := by
      apply sum_le_sum
      intro ρ _
      exact div_le_self (mz_nonneg _) (by linarith [abs_nonneg (ρ.im - y)])
    have hsquare : (1 : ℝ) / 4 ≤ Real.log x ^ 2 := by nlinarith [sq_nonneg (Real.log x - 1 / 2)]
    nlinarith [mul_le_mul_of_nonneg_left hsquare hB]
  have hmap : ∀ ρ ∈ H, ⌈|ρ.im|⌉₊ ∈ range (M + 1) := by
    intro ρ hρ
    rw [Finset.mem_range]
    have := Nat.ceil_mono (hS ρ (Finset.mem_filter.mp hρ).1).2
    change ⌈|ρ.im|⌉₊ ≤ M at this
    omega
  have hband (n : ℕ) : (∑ ρ ∈ H.filter (fun ρ => ⌈|ρ.im|⌉₊ = n), mz ρ) ≤
      8 * C * Real.log x := by
    by_cases hn : 5 ≤ n
    · have hb := hfib n hn (H.filter (fun ρ => ⌈|ρ.im|⌉₊ = n)) (by
        intro ρ hρ
        obtain ⟨hh, he⟩ := Finset.mem_filter.mp hρ
        have hN := (hS ρ (Finset.mem_filter.mp hh).1).1
        have hu : |ρ.im| ≤ (n : ℝ) := by rw [← he]; exact Nat.le_ceil _
        have hlo : (n : ℝ) - 1 < |ρ.im| := by
          have := Nat.ceil_lt_add_one (abs_nonneg ρ.im)
          rw [he] at this
          linarith
        exact ⟨hN.1, hlo, hu⟩)
      by_cases hne : (H.filter (fun ρ => ⌈|ρ.im|⌉₊ = n)).Nonempty
      · obtain ⟨ρ, hρ⟩ := hne
        obtain ⟨hh, he⟩ := Finset.mem_filter.mp hρ
        have hnM : n ≤ M := by simpa only [he, Finset.mem_range, Nat.lt_succ_iff] using hmap ρ hh
        have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
        have hnlog : Real.log n ≤ 2 * Real.log x := by
          apply le_trans (Real.log_le_log hn0 (show (n : ℝ) ≤ (M : ℝ) + 1 by exact_mod_cast (show n ≤ M + 1 by omega))) hLM
        change (∑ ρ ∈ H.filter (fun ρ => ⌈|ρ.im|⌉₊ = n), (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ _
        nlinarith [mul_le_mul_of_nonneg_left hnlog hC.le]
      · simp only [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]
        positivity
    · have he : H.filter (fun ρ => ⌈|ρ.im|⌉₊ = n) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro ρ hρ
        obtain ⟨hh, he⟩ := Finset.mem_filter.mp hρ
        have hlo : 4 < |ρ.im| := lt_of_not_ge (Finset.mem_filter.mp hh).2
        have hu : |ρ.im| ≤ (n : ℝ) := by rw [← he]; exact Nat.le_ceil _
        have hn4 : (n : ℝ) ≤ 4 := by exact_mod_cast (show n ≤ 4 by omega)
        linarith
      rw [he, sum_empty]
      positivity
  have hh : (∑ ρ ∈ H, mz ρ / (1 + |ρ.im - y|)) ≤ 128 * C * Real.log x ^ 2 := by
    have hf := sum_fiberwise_of_maps_to hmap (fun ρ => mz ρ / (1 + |ρ.im - y|))
    rw [← hf]
    calc
      _ ≤ ∑ n ∈ range (M + 1),
          (2 / (1 + |(n : ℝ) - (|y|)|)) * (∑ ρ ∈ H.filter (fun ρ => ⌈|ρ.im|⌉₊ = n), mz ρ) := by
        apply sum_le_sum
        intro n _
        rw [mul_sum]
        apply sum_le_sum
        intro ρ hρ
        have he := (Finset.mem_filter.mp hρ).2
        have hc := mul_le_mul_of_nonneg_left (reciprocal_ceil_k7q2 ρ.im y) (mz_nonneg ρ)
        rw [he] at hc
        simpa only [div_eq_mul_inv, mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc] using hc
      _ ≤ ∑ n ∈ range (M + 1), (2 / (1 + |(n : ℝ) - (|y|)|)) * (8 * C * Real.log x) := by
        apply sum_le_sum
        intro n _
        exact mul_le_mul_of_nonneg_left (hband n) (by positivity)
      _ = (16 * C * Real.log x) * ∑ n ∈ range (M + 1), 1 / (1 + |(n : ℝ) - (|y|)|) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        ring
      _ ≤ (16 * C * Real.log x) * (2 * (1 + Real.log ((M : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (centered_reciprocal_sum_k7q2 M |y|) (by positivity)
      _ ≤ 128 * C * Real.log x ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left (show 2 * (1 + Real.log ((M : ℝ) + 1)) ≤ 8 * Real.log x by linarith) (show 0 ≤ 16 * C * Real.log x by positivity)
        nlinarith only [hm]
  have hsplit := Finset.sum_filter_add_sum_filter_not S (fun ρ => |ρ.im| ≤ 4)
    (f := fun ρ => mz ρ / (1 + |ρ.im - y|))
  change (∑ ρ ∈ L, mz ρ / (1 + |ρ.im - y|)) +
    (∑ ρ ∈ H, mz ρ / (1 + |ρ.im - y|)) = _ at hsplit
  rw [← hsplit]
  nlinarith only [hl, hh]
theorem finite_low_pair_count_k7q2 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, NZ ρ ∧ |ρ.im| ≤ x / h) →
      (∑ ρ ∈ S, ∑ σ ∈ S, mz ρ * mz σ / (1 + |ρ.im - σ.im|)) ≤
        C * (x / h) * Real.log x ^ 4 := by
  obtain ⟨K, hK, hk⟩ := reciprocal_ordinate_sum_k7q2
  obtain ⟨H, hH, hhcount⟩ := low_ordinate_count_k7q2
  refine ⟨2 * K * H, by positivity, ?_⟩
  intro x h hx hh hhx S hS
  have hx0 : 0 < x := by linarith
  have hcut : x / h ≤ x := div_le_self hx0.le (by linarith)
  have hlog : (1 : ℝ) / 2 ≤ Real.log x := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith
  have hmass := hhcount x h hx hh hhx S (by
    intro ρ hρ
    exact ⟨(hS ρ hρ).1.1, (hS ρ hρ).1.2.1, (hS ρ hρ).1.2.2, (hS ρ hρ).2⟩)
  have hinner (ρ : ℂ) :
      (∑ σ ∈ S, mz σ / (1 + |ρ.im - σ.im|)) ≤ K * Real.log x ^ 2 := by
    have hb := hk x hx ρ.im S (fun σ hσ => ⟨(hS σ hσ).1, (hS σ hσ).2.trans hcut⟩)
    simpa only [abs_sub_comm] using hb
  calc _ = ∑ ρ ∈ S, mz ρ * (∑ σ ∈ S, mz σ / (1 + |ρ.im - σ.im|)) := by
        apply sum_congr rfl
        intro ρ _
        rw [mul_sum]
        apply sum_congr rfl
        intro σ _
        ring
    _ ≤ ∑ ρ ∈ S, mz ρ * (K * Real.log x ^ 2) :=
      sum_le_sum (fun ρ _ => mul_le_mul_of_nonneg_left (hinner ρ) (mz_nonneg ρ))
    _ = (∑ ρ ∈ S, mz ρ) * (K * Real.log x ^ 2) := by rw [sum_mul]
    _ ≤ (H * (x / h) * Real.log x) * (K * Real.log x ^ 2) :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ ≤ (2 * K * H) * (x / h) * Real.log x ^ 4 := by
      have hp : Real.log x ^ 3 ≤ 2 * Real.log x ^ 4 := by
        have hm := mul_le_mul_of_nonneg_right hlog (show 0 ≤ Real.log x ^ 3 by positivity)
        nlinarith only [hm]
      have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ K * H * (x / h) by positivity)
      nlinarith only [hm]
theorem low_zeros_finite_k7q2 (T : ℝ) (hT : 0 ≤ T) :
    Set.Finite {ρ : NontrivialZero | |ρ.1.im| ≤ T} := by
  have hf := (zeros_rect_finite 2 T).preimage
    (f := fun ρ : NontrivialZero => ρ.1) Subtype.val_injective.injOn
  apply hf.subset
  intro ρ hρ
  refine ⟨(mem_rect (by norm_num : (-1 : ℝ) / 2 ≤ 2) hT).mpr ?_, ρ.2.1⟩
  exact ⟨⟨by linarith [ρ.2.2.1], by linarith [ρ.2.2.2]⟩, abs_le.mp hρ⟩
theorem low_pair_sum_eq_finite_k7q2 (T : ℝ) (S : Finset NontrivialZero)
    (hS : ∀ ρ : NontrivialZero, ρ ∈ S ↔ |ρ.1.im| ≤ T) :
    (∑' ρ : NontrivialZero, ∑' σ : NontrivialZero,
      if |ρ.1.im| ≤ T ∧ |σ.1.im| ≤ T then
        (analyticOrderNatAt riemannZeta ρ.1 : ℝ) *
          (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|)
      else 0) =
    ∑ ρ ∈ S, ∑ σ ∈ S, mz ρ.1 * mz σ.1 / (1 + |ρ.1.im - σ.1.im|) := by
  rw [tsum_eq_sum (s := S) (fun ρ hρ => by
    have hn : ¬ |ρ.1.im| ≤ T := fun hh => hρ ((hS ρ).mpr hh)
    simp only [hn, false_and, ite_false, tsum_zero])]
  apply sum_congr rfl
  intro ρ hρ
  rw [tsum_eq_sum (s := S) (fun σ hσ => by
    have hn : ¬ |σ.1.im| ≤ T := fun hh => hσ ((hS σ).mpr hh)
    simp only [hn, and_false, ite_false])]
  apply sum_congr rfl
  intro σ hσ
  rw [if_pos ⟨(hS ρ).mp hρ, (hS σ).mp hσ⟩]
  rfl
theorem low_pair_count_ts_k7q2 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x →
      (∑' ρ : NontrivialZero, ∑' σ : NontrivialZero,
        if |ρ.1.im| ≤ x / h ∧ |σ.1.im| ≤ x / h then
          (analyticOrderNatAt riemannZeta ρ.1 : ℝ) *
            (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|)
        else 0) ≤ C * (x / h) * Real.log x ^ 4 := by
  classical
  obtain ⟨C, hC, hc⟩ := finite_low_pair_count_k7q2
  refine ⟨C, hC, ?_⟩
  intro x h hx hh hhx
  have hT : 0 ≤ x / h := by positivity
  let S := (low_zeros_finite_k7q2 (x / h) hT).toFinset
  have hS (ρ : NontrivialZero) : ρ ∈ S ↔ |ρ.1.im| ≤ x / h :=
    Set.Finite.mem_toFinset _
  rw [low_pair_sum_eq_finite_k7q2 (x / h) S hS]
  have hb := hc x h hx hh hhx (S.image (fun ρ => ρ.1)) (by
    intro ρ hρ
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hρ
    exact ⟨σ.2, (hS σ).mp hσ⟩)
  unfold NontrivialZero at *
  have he : (∑ ρ ∈ S.image (fun ρ => ρ.1), ∑ σ ∈ S.image (fun σ => σ.1),
      mz ρ * mz σ / (1 + |ρ.im - σ.im|)) =
      ∑ ρ ∈ S, ∑ σ ∈ S, mz ρ.1 * mz σ.1 / (1 + |ρ.1.im - σ.1.im|) := by
    rw [sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro ρ _
    exact sum_image Subtype.val_injective.injOn
  rw [he] at hb
  exact hb
theorem reciprocal_square_comparison_k7q2 (ρ : ℂ) (hρ : NZ ρ) (hi : 1 ≤ |ρ.im|) :
    mz ρ / |ρ.im| ^ 2 ≤ 4 * (mz ρ / ‖ρ‖ ^ 2) := by
  have him : 0 < |ρ.im| := by linarith
  have hn0 : 0 < ‖ρ‖ := lt_of_lt_of_le him (Complex.abs_im_le_norm ρ)
  have hn := norm_le_of_NZ hρ
  have hnorm : ‖ρ‖ ≤ 2 * |ρ.im| := by linarith
  have hs := pow_le_pow_left₀ (norm_nonneg ρ) hnorm 2
  apply (div_le_iff₀ (by positivity : 0 < |ρ.im| ^ 2)).mpr
  have hm := mul_le_mul_of_nonneg_left hs (mz_nonneg ρ)
  have he : (4 * (mz ρ / ‖ρ‖ ^ 2) * |ρ.im| ^ 2) * ‖ρ‖ ^ 2 =
      4 * mz ρ * |ρ.im| ^ 2 := by field_simp
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < ‖ρ‖ ^ 2)).mp
  rw [he]
  nlinarith only [hm]
theorem reciprocal_ordinate_tail_k7q2 : ∃ D : ℝ, 0 ≤ D ∧
    ∀ T : ℝ, 1 ≤ T → ∀ S : Finset ℂ,
      (∀ ρ ∈ S, NZ ρ ∧ T < |ρ.im|) →
      (∑ ρ ∈ S, mz ρ / |ρ.im| ^ 2) ≤ D * (Real.log T + 2) / T := by
  classical
  obtain ⟨C, hC, htail⟩ := tail_count
  obtain ⟨B, hB, hlow⟩ := sum_mz_low
  refine ⟨168 * B + 16 * C, by positivity, ?_⟩
  intro T hT S hS
  have hT0 : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT
  have hlarge (R : ℝ) (hR : 6 ≤ R) (U : Finset ℂ)
      (hU : ∀ ρ ∈ U, NZ ρ ∧ R < |ρ.im|) :
      (∑ ρ ∈ U, mz ρ / |ρ.im| ^ 2) ≤ 4 * C * (Real.log R + 1) / R := by
    have ht := htail R hR U (by
      intro ρ hρ
      obtain ⟨hz, hi⟩ := hU ρ hρ
      exact ⟨hz.1, hz.2.1, hz.2.2, hi.trans_le (Complex.abs_im_le_norm ρ)⟩)
    have hs : (∑ ρ ∈ U, mz ρ / |ρ.im| ^ 2) ≤
        4 * ∑ ρ ∈ U, mz ρ / ‖ρ‖ ^ 2 := by
      rw [mul_sum]
      exact sum_le_sum (fun ρ hρ => reciprocal_square_comparison_k7q2 ρ (hU ρ hρ).1
        (by linarith [(hU ρ hρ).2]))
    have ht' : (∑ ρ ∈ U, mz ρ / ‖ρ‖ ^ 2) ≤ C * (Real.log R + 1) / R := ht
    calc _ ≤ 4 * ∑ ρ ∈ U, mz ρ / ‖ρ‖ ^ 2 := hs
      _ ≤ 4 * (C * (Real.log R + 1) / R) := by gcongr
      _ = _ := by ring
  by_cases h6 : 6 ≤ T
  · have ht := hlarge T h6 S hS
    have hc : 4 * C ≤ 168 * B + 16 * C := by linarith
    calc _ ≤ 4 * C * (Real.log T + 1) / T := ht
      _ ≤ (168 * B + 16 * C) * (Real.log T + 2) / T := by gcongr <;> linarith
  · let L := S.filter (fun ρ => |ρ.im| ≤ 6)
    let H := S.filter (fun ρ => ¬ |ρ.im| ≤ 6)
    have hl : (∑ ρ ∈ L, mz ρ / |ρ.im| ^ 2) ≤ 56 * B := by
      have hb := hlow 6 (by norm_num) L (by
        intro ρ hρ
        exact ⟨(hS ρ (Finset.mem_filter.mp hρ).1).1, (Finset.mem_filter.mp hρ).2⟩)
      have hs : (∑ ρ ∈ L, mz ρ / |ρ.im| ^ 2) ≤ ∑ ρ ∈ L, mz ρ := by
        apply sum_le_sum
        intro ρ hρ
        have hi : 1 ≤ |ρ.im| := le_trans hT (hS ρ (Finset.mem_filter.mp hρ).1).2.le
        apply div_le_self (mz_nonneg ρ)
        nlinarith
      norm_num at hb
      exact hs.trans hb
    have hh : (∑ ρ ∈ H, mz ρ / |ρ.im| ^ 2) ≤ 4 * C := by
      have ht := hlarge 6 (by norm_num) H (by
        intro ρ hρ
        exact ⟨(hS ρ (Finset.mem_filter.mp hρ).1).1, lt_of_not_ge (Finset.mem_filter.mp hρ).2⟩)
      have hlog6 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 6)
      have hc := mul_le_mul_of_nonneg_left hlog6 hC
      nlinarith only [ht, hc]
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun ρ => |ρ.im| ≤ 6)
      (f := fun ρ => mz ρ / |ρ.im| ^ 2)
    have hmass : (∑ ρ ∈ S, mz ρ / |ρ.im| ^ 2) ≤ 56 * B + 4 * C := by
      change (∑ ρ ∈ L, mz ρ / |ρ.im| ^ 2) + (∑ ρ ∈ H, mz ρ / |ρ.im| ^ 2) = _ at hsplit
      linarith
    apply hmass.trans
    apply (le_div_iff₀ hT0).mpr
    have hmul := mul_le_mul_of_nonneg_left (show T ≤ 6 by linarith) (show 0 ≤ 56 * B + 4 * C by positivity)
    nlinarith [mul_nonneg hB hlog, mul_nonneg hC hlog]
theorem finite_high_pair_count_k7q2 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x → ∀ U V : Finset ℂ,
      (∀ ρ ∈ U, NZ ρ ∧ x / h < |ρ.im|) →
      (∀ σ ∈ V, NZ σ ∧ |σ.im| ≤ x) →
      (∑ ρ ∈ U, (mz ρ / |ρ.im| ^ 2) *
        (∑ σ ∈ V, mz σ / (1 + |ρ.im - σ.im|))) ≤
        C * (h / x) * Real.log x ^ 4 := by
  obtain ⟨K, hK, hk⟩ := reciprocal_ordinate_sum_k7q2
  obtain ⟨D, hD, hd⟩ := reciprocal_ordinate_tail_k7q2
  refine ⟨10 * K * D, by positivity, ?_⟩
  intro x h hx hh hhx U V hU hV
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hT : 1 ≤ x / h := (le_div_iff₀ hh0).mpr (by simpa using hhx)
  have hlog : (1 : ℝ) / 2 ≤ Real.log x := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith
  have hlogT : Real.log (x / h) + 2 ≤ 5 * Real.log x := by
    have hTx : x / h ≤ x := div_le_self hx0.le (by linarith)
    have := Real.log_le_log (show 0 < x / h by positivity) hTx
    linarith
  have ht := hd (x / h) hT U hU
  have htail : (∑ ρ ∈ U, mz ρ / |ρ.im| ^ 2) ≤ 5 * D * (h / x) * Real.log x := by
    calc _ ≤ D * (Real.log (x / h) + 2) / (x / h) := ht
      _ ≤ D * (5 * Real.log x) / (x / h) := by gcongr
      _ = _ := by field_simp
  have hi (ρ : ℂ) : (∑ σ ∈ V, mz σ / (1 + |ρ.im - σ.im|)) ≤ K * Real.log x ^ 2 := by
    simpa only [abs_sub_comm] using hk x hx ρ.im V hV
  calc _ ≤ ∑ ρ ∈ U, (mz ρ / |ρ.im| ^ 2) * (K * Real.log x ^ 2) :=
      sum_le_sum (fun ρ _ => mul_le_mul_of_nonneg_left (hi ρ) (div_nonneg (mz_nonneg ρ) (sq_nonneg _)))
    _ = (∑ ρ ∈ U, mz ρ / |ρ.im| ^ 2) * (K * Real.log x ^ 2) := by rw [sum_mul]
    _ ≤ (5 * D * (h / x) * Real.log x) * (K * Real.log x ^ 2) :=
      mul_le_mul_of_nonneg_right htail (by positivity)
    _ ≤ (10 * K * D) * (h / x) * Real.log x ^ 4 := by
      have hp : Real.log x ^ 3 ≤ 2 * Real.log x ^ 4 := by
        have hm := mul_le_mul_of_nonneg_right hlog (show 0 ≤ Real.log x ^ 3 by positivity)
        nlinarith only [hm]
      have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 5 * K * D * (h / x) by positivity)
      nlinarith only [hm]
theorem power_integral_bound_k7q2 (w : ℂ) (hw : w.re ≤ 2) (x : ℝ) (hx : 0 < x) :
    ‖∫ u in x..(3 * x), (u : ℂ) ^ w‖ ≤
      56 * x ^ (w.re + 1) / (1 + |w.im|) := by
  have hden : 0 < 1 + |w.im| := by positivity
  have hX : 0 < x ^ (w.re + 1) := Real.rpow_pos_of_pos hx _
  have hxp : x ^ w.re * x = x ^ (w.re + 1) := (Real.rpow_add_one hx.ne' _).symm
  have hpt (u : ℝ) (hu : u ∈ Set.uIoc x (3 * x)) :
      ‖(u : ℂ) ^ w‖ ≤ 9 * x ^ w.re := by
    rw [Set.uIoc_of_le (by linarith : x ≤ 3 * x)] at hu
    have hu0 : 0 < u := lt_trans hx hu.1
    have hratio1 : 1 ≤ u / x := (le_div_iff₀ hx).mpr (by linarith [hu.1])
    have hratio3 : u / x ≤ 3 := (div_le_iff₀ hx).mpr hu.2
    have hr := Real.rpow_le_rpow_of_exponent_le hratio1 hw
    have hsq : (u / x) ^ (2 : ℝ) ≤ 9 := by
      rw [Real.rpow_two]
      nlinarith
    rw [Real.div_rpow hu0.le hx.le] at hr
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu0]
    have hq : u ^ w.re / x ^ w.re ≤ 9 := hr.trans hsq
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hx _)).mp hq
  have hrough := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [abs_of_pos (by linarith : 0 < 3 * x - x)] at hrough
  have hrough' : ‖∫ u in x..(3 * x), (u : ℂ) ^ w‖ ≤ 18 * x ^ (w.re + 1) := by
    calc _ ≤ 9 * x ^ w.re * (3 * x - x) := hrough
      _ = 18 * (x ^ w.re * x) := by ring
      _ = _ := by rw [hxp]
  by_cases him : |w.im| ≤ 1
  · apply hrough'.trans
    apply (le_div_iff₀ hden).mpr
    nlinarith [mul_nonneg hX.le (sub_nonneg.mpr him)]
  · have him1 : 1 < |w.im| := lt_of_not_ge him
    have him0 : 0 < |w.im| := by linarith
    have hne : w ≠ -1 := by
      intro he
      norm_num [he] at him1
    have hzero : (0 : ℝ) ∉ Set.uIcc x (3 * x) := by
      rw [Set.uIcc_of_le (by linarith : x ≤ 3 * x)]
      simp only [Set.mem_Icc, not_and]
      intro h
      linarith
    rw [integral_cpow (Or.inr ⟨hne, hzero⟩), norm_div]
    have hscale : (3 * x) ^ (w.re + 1) ≤ 27 * x ^ (w.re + 1) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hx.le]
      have hb : (3 : ℝ) ^ (w.re + 1) ≤ 27 := by
        calc _ ≤ (3 : ℝ) ^ (3 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 27 := by norm_num
      exact mul_le_mul_of_nonneg_right hb hX.le
    have hnum : ‖(↑(3 * x) : ℂ) ^ (w + 1) - (x : ℂ) ^ (w + 1)‖ ≤
        28 * x ^ (w.re + 1) := by
      have hn := norm_sub_le ((↑(3 * x) : ℂ) ^ (w + 1)) ((x : ℂ) ^ (w + 1))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.add_re, Complex.one_re] at hn
      linarith
    have hnorm : |w.im| ≤ ‖w + 1‖ := by
      simpa only [Complex.add_im, Complex.one_im, add_zero] using Complex.abs_im_le_norm (w + 1)
    have hnpos : 0 < ‖w + 1‖ := lt_of_lt_of_le him0 hnorm
    calc _ ≤ (28 * x ^ (w.re + 1)) / ‖w + 1‖ :=
          div_le_div_of_nonneg_right hnum hnpos.le
      _ ≤ (28 * x ^ (w.re + 1)) / |w.im| :=
          div_le_div_of_nonneg_left (by positivity) him0 hnorm
      _ ≤ _ := by
        apply (div_le_div_iff₀ him0 hden).mpr
        nlinarith [mul_nonneg hX.le (sub_nonneg.mpr him1.le)]
theorem square_integral_le_pairs_k7q2 {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hab : a ≤ b)
    (hf : ∀ i ∈ S, ContinuousOn (f i) (Icc a b)) :
    (∫ u in a..b, ‖∑ i ∈ S, f i u‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S, ‖∫ u in a..b, f i u * star (f j u)‖ := by
  classical
  have hfull (u : ℝ) : ‖∑ i ∈ S, f i u‖ ^ 2 =
      ∑ i ∈ S, ∑ j ∈ S, (f i u * star (f j u)).re := by
    rw [Complex.sq_norm]
    have h := congrArg Complex.re (Complex.mul_conj (∑ i ∈ S, f i u))
    simp only [Complex.ofReal_re] at h
    rw [← h]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_comm]
    rfl
  have hp (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      IntervalIntegrable (fun u => f i u * star (f j u)) volume a b :=
    ((hf i hi).mul (hf j hj).star).intervalIntegrable_of_Icc hab
  have hpr (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      IntervalIntegrable (fun u => (f i u * star (f j u)).re) volume a b :=
    (Complex.continuous_re.comp_continuousOn ((hf i hi).mul (hf j hj).star)).intervalIntegrable_of_Icc hab
  calc _ = ∫ u in a..b, ∑ i ∈ S, ∑ j ∈ S, (f i u * star (f j u)).re := by
        apply intervalIntegral.integral_congr
        intro u _
        exact hfull u
    _ = ∑ i ∈ S, ∑ j ∈ S, (∫ u in a..b, f i u * star (f j u)).re := by
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [intervalIntegral.integral_finsetSum (fun j hj => hpr i hi j hj)]
        apply Finset.sum_congr rfl
        intro j hj
        exact Complex.reCLM.intervalIntegral_comp_comm (hp i hi j hj)
      · intro i hi
        convert IntervalIntegrable.sum S (fun j hj => hpr i hi j hj) using 1
        funext u
        simp
    _ ≤ _ := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => Complex.re_le_norm _
theorem power_pair_integral_bound_k7q2 (c d e f : ℂ) (he : e.re ≤ 1) (hf : f.re ≤ 1)
    (x : ℝ) (hx : 0 < x) :
    ‖∫ u in x..(3 * x), (c * (u : ℂ) ^ e) * star (d * (u : ℂ) ^ f)‖ ≤
      56 * ‖c‖ * ‖d‖ * x ^ (e.re + f.re + 1) / (1 + |e.im - f.im|) := by
  have hform (u : ℝ) (hu : u ∈ Set.uIcc x (3 * x)) :
      (c * (u : ℂ) ^ e) * star (d * (u : ℂ) ^ f) =
        (c * star d) * (u : ℂ) ^ (e + star f) := by
    rw [Set.uIcc_of_le (by linarith : x ≤ 3 * x)] at hu
    have hu0 : 0 < u := lt_of_lt_of_le hx hu.1
    have hc : star ((u : ℂ) ^ f) = (u : ℂ) ^ star f := by
      have hc := Complex.cpow_conj (u : ℂ) f (by
        rw [Complex.arg_ofReal_of_nonneg hu0.le]
        exact Real.pi_ne_zero.symm)
      change star ((u : ℂ) ^ f) = (u : ℂ) ^ (starRingEnd ℂ) f
      rw [Complex.conj_ofReal] at hc
      exact hc.symm
    rw [star_mul, hc, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu0.ne')]
    ring
  rw [intervalIntegral.integral_congr hform, intervalIntegral.integral_const_mul,
    norm_mul, norm_mul, norm_star]
  have hb := power_integral_bound_k7q2 (e + star f) (by
    simp only [Complex.add_re, Complex.star_def, Complex.conj_re]
    linarith) x hx
  have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg c) (norm_nonneg d))
  simp only [Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, ← sub_eq_add_neg] at hb'
  simp only [starRingEnd_apply] at hb'
  convert hb' using 1 <;> ring
theorem finite_power_energy_k7q2 {ι : Type*} (S : Finset ι) (c e : ι → ℂ)
    (he : ∀ i ∈ S, (e i).re ≤ 1) (x : ℝ) (hx : 0 < x) :
    (∫ u in x..(3 * x), ‖∑ i ∈ S, c i * (u : ℂ) ^ e i‖ ^ 2) ≤
      ∑ i ∈ S, ∑ j ∈ S,
        56 * ‖c i‖ * ‖c j‖ * x ^ ((e i).re + (e j).re + 1) /
          (1 + |(e i).im - (e j).im|) := by
  have hc (i : ι) : ContinuousOn (fun u : ℝ => c i * (u : ℂ) ^ e i) (Icc x (3 * x)) := by
    intro u hu
    exact ((Complex.continuousAt_ofReal_cpow_const u (e i)
      (Or.inr (ne_of_gt (lt_of_lt_of_le hx hu.1)))).const_mul (c i)).continuousWithinAt
  refine (square_integral_le_pairs_k7q2 S (fun i u => c i * (u : ℂ) ^ e i) x (3 * x)
    (by linarith) (fun i _ => hc i)).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  apply Finset.sum_le_sum
  intro j hj
  exact power_pair_integral_bound_k7q2 (c i) (c j) (e i) (e j) (he i hi) (he j hj) x hx
theorem reciprocal_pair_k7q2 (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 / (a * b) ≤ 1 / a ^ 2 + 1 / b ^ 2 := by
  apply (div_le_iff₀ (mul_pos ha hb)).mpr
  have hab : a ≠ 0 := ha.ne'
  have hbb : b ≠ 0 := hb.ne'
  field_simp
  nlinarith [sq_nonneg (a - b)]
theorem window_eq_convolution_k7q2 (f : ℝ → ℝ) {h : ℝ} (hh : 0 ≤ h) (x : ℝ) :
    (f ⋆ ((Set.Ico (-h) 0).indicator (fun _ => (1 : ℝ)))) x = ∫ u in x..(x + h), f u := by
  classical
  rw [convolution_def]
  simp only [lsmul_apply, smul_eq_mul]
  have heq : (fun u : ℝ => f u * (Set.Ico (-h) 0).indicator (fun _ => (1 : ℝ)) (x - u)) =
      (Set.Ioc x (x + h)).indicator f := by
    funext u
    by_cases hu : u ∈ Set.Ioc x (x + h)
    · have ht : x - u ∈ Set.Ico (-h) 0 := by
        obtain ⟨h1, h2⟩ := hu
        constructor <;> linarith
      simp only [indicator_of_mem ht, indicator_of_mem hu, mul_one]
    · have ht : x - u ∉ Set.Ico (-h) 0 := by
        intro ht
        apply hu
        obtain ⟨h1, h2⟩ := ht
        constructor <;> linarith
      simp only [indicator_of_notMem ht, indicator_of_notMem hu, mul_zero]
  rw [heq, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
theorem backward_window_mass_k7q2 {h : ℝ} (hh : 0 ≤ h) :
    (∫ t : ℝ, (Set.Ico (-h) 0).indicator (fun _ => (1 : ℝ)) t) = h := by
  rw [integral_indicator measurableSet_Ico]
  simp [measureReal_def, Real.volume_Ico, hh]
theorem sliding_integral_le_k7q2 {f : ℝ → ℝ} (hf : Integrable f)
    (hf0 : ∀ u : ℝ, 0 ≤ f u) {h : ℝ} (hh : 0 ≤ h) :
    (∫ x : ℝ in Set.Ioi 0, ∫ u in x..(x + h), f u) ≤ h * ∫ u : ℝ, f u := by
  classical
  let k : ℝ → ℝ := (Set.Ico (-h) 0).indicator (fun _ => (1 : ℝ))
  have hk : Integrable k := by
    rw [show k = (Set.Ico (-h) 0).indicator (fun _ => (1 : ℝ)) from rfl,
      integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hk0 : ∀ t, 0 ≤ k t := by
    intro t
    by_cases ht : t ∈ Set.Ico (-h) 0 <;> simp [k, ht]
  have hconv : Integrable (f ⋆ k) := hf.integrable_convolution (L := lsmul ℝ ℝ) hk
  have hconv0 : ∀ x : ℝ, 0 ≤ (f ⋆ k) x := by
    intro x
    rw [convolution_def]
    simp only [lsmul_apply, smul_eq_mul]
    exact integral_nonneg (fun u => mul_nonneg (hf0 u) (hk0 (x - u)))
  have hi := setIntegral_le_integral (s := Set.Ioi (0 : ℝ)) hconv (Eventually.of_forall hconv0)
  have he : ∫ x : ℝ, (f ⋆ k) x = (∫ u : ℝ, f u) * h := by
    rw [integral_convolution (lsmul ℝ ℝ) hf hk]
    simp only [lsmul_apply, smul_eq_mul]
    rw [show (∫ t : ℝ, k t) = h from backward_window_mass_k7q2 hh]
  calc (∫ x : ℝ in Set.Ioi 0, ∫ u in x..(x + h), f u) =
        ∫ x : ℝ in Set.Ioi 0, (f ⋆ k) x := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x _
          exact (window_eq_convolution_k7q2 f hh x).symm
    _ ≤ ∫ x : ℝ, (f ⋆ k) x := hi
    _ = h * ∫ u : ℝ, f u := by rw [he]; ring
theorem positive_sliding_integral_le_k7q2 {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    (hf0 : ∀ u : ℝ, 0 < u → 0 ≤ f u) {h : ℝ} (hh : 0 ≤ h) :
    (∫ x : ℝ in Set.Ioi 0, ∫ u in x..(x + h), f u) ≤ h * ∫ u : ℝ in Set.Ioi 0, f u := by
  classical
  let g : ℝ → ℝ := (Set.Ioi 0).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hg0 : ∀ u : ℝ, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ Set.Ioi (0 : ℝ)
    · simpa only [g, indicator_of_mem hu] using hf0 u hu
    · simp [g, hu]
  have hb := sliding_integral_le_k7q2 hg hg0 hh
  have heq : (∫ x : ℝ in Set.Ioi 0, ∫ u in x..(x + h), g u) =
      ∫ x : ℝ in Set.Ioi 0, ∫ u in x..(x + h), f u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith : x ≤ x + h)] at hu
    have hu0 : u ∈ Set.Ioi (0 : ℝ) := by have := hx; simp only [Set.mem_Ioi] at *; linarith [hu.1]
    exact indicator_of_mem hu0 f
  rw [heq] at hb
  simpa only [g, integral_indicator measurableSet_Ioi] using hb
theorem positive_shift_integrable_k7q2 {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    {h : ℝ} (hh : 0 ≤ h) : IntegrableOn (fun x => f (x + h)) (Set.Ioi 0) := by
  classical
  let g : ℝ → ℝ := (Set.Ioi 0).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hs := (hg.comp_add_right h).integrableOn (s := Set.Ioi (0 : ℝ))
  apply hs.congr_fun _ measurableSet_Ioi
  intro x hx
  have hxh : x + h ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at *; linarith
  exact indicator_of_mem hxh f
theorem positive_shift_integral_le_k7q2 {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    (hf0 : ∀ u : ℝ, 0 < u → 0 ≤ f u) {h : ℝ} (hh : 0 ≤ h) :
    (∫ x : ℝ in Set.Ioi 0, f (x + h)) ≤ ∫ u : ℝ in Set.Ioi 0, f u := by
  classical
  let g : ℝ → ℝ := (Set.Ioi 0).indicator f
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hg0 : ∀ u : ℝ, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ Set.Ioi (0 : ℝ)
    · simpa only [g, indicator_of_mem hu] using hf0 u hu
    · simp [g, hu]
  have hs := setIntegral_le_integral (s := Set.Ioi (0 : ℝ)) (hg.comp_add_right h)
    (Eventually.of_forall fun x => hg0 (x + h))
  have heq : (∫ x : ℝ in Set.Ioi 0, g (x + h)) = ∫ x : ℝ in Set.Ioi 0, f (x + h) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hxh : x + h ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at *; linarith
    exact indicator_of_mem hxh f
  rw [heq, integral_add_right_eq_self (μ := volume) g h] at hs
  simpa only [g, integral_indicator measurableSet_Ioi] using hs
theorem positive_sliding_integrable_k7q2 {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioi 0))
    {h : ℝ} (hh : 0 ≤ h) :
    IntegrableOn (fun x : ℝ => ∫ u in x..(x + h), f u) (Set.Ioi 0) := by
  classical
  let g : ℝ → ℝ := (Set.Ioi 0).indicator f
  let k : ℝ → ℝ := (Set.Ico (-h) 0).indicator (fun _ => (1 : ℝ))
  have hg : Integrable g := (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hk : Integrable k := by
    rw [show k = (Set.Ico (-h) 0).indicator (fun _ => (1 : ℝ)) from rfl,
      integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  have hc : IntegrableOn (g ⋆ k) (Set.Ioi 0) :=
    (hg.integrable_convolution (L := lsmul ℝ ℝ) hk).integrableOn
  apply hc.congr_fun _ measurableSet_Ioi
  intro x hx
  rw [show (g ⋆ k) x = ∫ u in x..(x + h), g u from window_eq_convolution_k7q2 g hh x]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [Set.uIcc_of_le (by linarith : x ≤ x + h)] at hu
  have hu0 : u ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi] at *; linarith [hu.1]
  exact indicator_of_mem hu0 f
theorem norm_integral_square_le_k7q2 (f : ℝ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hf : MemLp f 2 (volume.restrict (Set.Ioc a b))) :
    ‖∫ u in a..b, f u‖ ^ 2 ≤ (b - a) * ∫ u in a..b, ‖f u‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a b)
  have hg : MemLp (fun u => ‖f u‖) (ENNReal.ofReal 2) μ := by
    simpa only [ENNReal.ofReal_ofNat] using hf.norm
  have hone : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    exact MemLp.of_bound measurable_const.aestronglyMeasurable 1
      (Eventually.of_forall fun _ => by simp)
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (p := 2) (q := 2)
    (by norm_num [Real.holderConjugate_iff])
    (Eventually.of_forall fun u => norm_nonneg (f u))
    (Eventually.of_forall fun _ => (by norm_num : (0 : ℝ) ≤ 1)) hg hone
  norm_num only [Real.rpow_two, one_pow, mul_one] at hHolder
  have hOneInt : (∫ _u, (1 : ℝ) ∂μ) = b - a := by
    change (∫ _u in Set.Ioc a b, (1 : ℝ)) = b - a
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul,
      mul_one]
  rw [hOneInt, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hHolder
  have hcs : (∫ u in a..b, ‖f u‖) ≤
      Real.sqrt (∫ u in a..b, ‖f u‖ ^ 2) * Real.sqrt (b - a) := by
    simpa only [intervalIntegral.integral_of_le hab, μ] using hHolder
  have hI0 : 0 ≤ ∫ u in a..b, ‖f u‖ ^ 2 :=
    intervalIntegral.integral_nonneg hab (fun _ _ => sq_nonneg _)
  have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hab
  have hmain := pow_le_pow_left₀ (norm_nonneg _) (hn.trans hcs) 2
  rw [mul_pow, Real.sq_sqrt hI0, Real.sq_sqrt (sub_nonneg.mpr hab)] at hmain
  simpa only [mul_comm] using hmain
theorem low_sum_finite_k7q2 (x h : ℝ) (hx : 0 ≤ x) (hh : 0 < h) :
    ∃ S : Finset NontrivialZero,
      (∀ ρ : NontrivialZero, ρ ∈ S ↔ |ρ.1.im| ≤ x / h) ∧
      ∀ f : ℂ → ℂ,
        zeroSum (fun ρ => if |ρ.im| ≤ x / h then f ρ else 0) =
          ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * f ρ.1 := by
  classical
  have hf := low_zeros_finite_k7q2 (x / h) (div_nonneg hx hh.le)
  refine ⟨hf.toFinset, fun ρ => hf.mem_toFinset, ?_⟩
  intro f
  unfold zeroSum
  rw [tsum_eq_sum (s := hf.toFinset)]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    have hp : |ρ.1.im| ≤ x / h := hf.mem_toFinset.mp hρ
    change (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * (if |ρ.1.im| ≤ x / h then f ρ.1 else 0) = _
    rw [if_pos hp]
  · intro ρ hρ
    have hp : ¬ (|ρ.1.im| ≤ x / h) := fun hc => hρ (hf.mem_toFinset.mpr hc)
    change (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * (if |ρ.1.im| ≤ x / h then f ρ.1 else 0) = 0
    rw [if_neg hp, mul_zero]
theorem lowDerivative_continuousOn_k7q2 (x h : ℝ) (hx : 0 ≤ x) (hh : 0 < h) :
    ContinuousOn (fun u : ℝ => (zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))) (Set.Ioi 0) := by
  obtain ⟨S, _, he⟩ := low_sum_finite_k7q2 x h hx hh
  have heq : (fun u : ℝ => (zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))) =
      (fun u : ℝ => ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
        ((u : ℂ) ^ (ρ.1 - 1))) := by
    funext u
    exact he (fun ρ => (u : ℂ) ^ (ρ - 1))
  rw [heq]
  apply continuousOn_finsetSum
  intro ρ hρ u hu
  exact ((Complex.continuousAt_ofReal_cpow_const u (ρ.1 - 1)
    (Or.inr (ne_of_gt hu))).const_mul _).continuousWithinAt
theorem lowZeros_eq_integral_k7q2 (x h t : ℝ) (hx : 0 ≤ x) (hh : 0 < h) :
    (zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0)) = ∫ u in t..(t + h), (zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0)) := by
  obtain ⟨S, _, he⟩ := low_sum_finite_k7q2 x h hx hh
  have hD (u : ℝ) : (zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0)) =
      ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * ((u : ℂ) ^ (ρ.1 - 1)) :=
    he (fun ρ => (u : ℂ) ^ (ρ - 1))
  rw [he]
  simp_rw [hD]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    rw [intervalIntegral.integral_const_mul, integral_cpow
      (Or.inl (by simp only [Complex.sub_re, Complex.one_re]; linarith [ρ.2.2.1])),
      sub_add_cancel]
  · intro ρ hρ
    exact (intervalIntegral.intervalIntegrable_cpow'
      (by simp only [Complex.sub_re, Complex.one_re]; linarith [ρ.2.2.1])).const_mul _
theorem lowZeros_continuous_k7q2 (x h : ℝ) (hx : 0 ≤ x) (hh : 0 < h) :
    Continuous (fun t : ℝ => (zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))) := by
  obtain ⟨S, _, he⟩ := low_sum_finite_k7q2 x h hx hh
  have heq : (fun t : ℝ => (zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))) =
      (fun t : ℝ => ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
        (((t + h : ℝ) : ℂ) ^ ρ.1 - (t : ℂ) ^ ρ.1) / ρ.1) := by
    funext t
    simpa only [mul_div_assoc] using he (fun ρ =>
      (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ)
  rw [heq]
  apply continuous_finsetSum
  intro ρ hρ
  have hc := Complex.continuous_ofReal_cpow_const ρ.2.2.1
  exact (((hc.comp (continuous_id.add continuous_const)).sub hc).const_mul _).div_const _
theorem low_increment_average_k7q2 (x h : ℝ) (hx : 2 ≤ x) (hh : 2 ≤ h) (hhx : h ≤ x) :
    IntervalIntegrable (fun t => ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) volume x (2 * x) ∧
    (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) ≤
      h ^ 2 * ∫ u in x..(3 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))‖ ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  have hcont := (lowZeros_continuous_k7q2 x h hx0.le hh0).norm.pow 2
  have hD := lowDerivative_continuousOn_k7q2 x h hx0.le hh0
  have hDc : ContinuousOn (fun u : ℝ => (zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))) (Set.Icc x (3 * x)) :=
    hD.mono (fun u hu => lt_of_lt_of_le hx0 hu.1)
  let g : ℝ → ℝ := (Set.Icc x (3 * x)).indicator (fun u => ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))‖ ^ 2)
  have hg : Integrable g :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hDc.norm.pow 2).integrableOn_Icc
  have hg0 (u : ℝ) : 0 ≤ g u := by
    exact Set.indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hgi : (∫ u : ℝ, g u) = ∫ u in x..(3 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))‖ ^ 2 := by
    rw [show g = (Set.Icc x (3 * x)).indicator (fun u => ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))‖ ^ 2) from rfl,
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : x ≤ 3 * x)]
  have hgshort (t : ℝ) (ht : t ∈ Set.Icc x (2 * x)) :
      (∫ u in t..(t + h), g u) = ∫ u in t..(t + h), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le (by linarith : t ≤ t + h)] at hu
    exact Set.indicator_of_mem (show u ∈ Set.Icc x (3 * x) from
      ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩) _
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc x (2 * x)) :
      ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2 ≤ h * ∫ u in t..(t + h), g u := by
    have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
    have hDt : ContinuousOn (fun u : ℝ => (zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))) (Set.Icc t (t + h)) :=
      hD.mono (fun u hu => lt_of_lt_of_le ht0 hu.1)
    have hDi : IntervalIntegrable (fun u : ℝ => (zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))) volume t (t + h) :=
      hDt.intervalIntegrable_of_Icc (by linarith)
    have hDsq : IntervalIntegrable (fun u : ℝ => ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))‖ ^ 2) volume t (t + h) :=
      (hDt.norm.pow 2).intervalIntegrable_of_Icc (by linarith)
    have hLp : MemLp (fun u : ℝ => (zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))) 2
        (volume.restrict (Set.Ioc t (t + h))) :=
      (memLp_two_iff_integrable_sq_norm hDi.1.aestronglyMeasurable).mpr hDsq.1
    rw [lowZeros_eq_integral_k7q2 x h t hx0.le hh0, hgshort t ht]
    convert norm_integral_square_le_k7q2 (fun u => (zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0)))
      t (t + h) (by linarith) hLp using 1 <;> congr 1 <;> ring
  have hsli := positive_sliding_integrable_k7q2 hg.integrableOn hh0.le
  have hsmall : IntegrableOn (fun t : ℝ => ∫ u in t..(t + h), g u) (Set.Ioc x (2 * x)) :=
    hsli.mono_set (fun t ht => lt_of_lt_of_le hx0 ht.1.le)
  have hsquare := intervalIntegral.integral_mono_on (μ := volume)
    (by linarith : x ≤ 2 * x) (hcont.intervalIntegrable _ _)
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : x ≤ 2 * x) |>.mpr
      (hsmall.const_mul h)) hpoint
  rw [intervalIntegral.integral_const_mul] at hsquare
  have hsl0 (t : ℝ) : 0 ≤ ∫ u in t..(t + h), g u :=
    intervalIntegral.integral_nonneg (by linarith) (fun u _ => hg0 u)
  have hsub : (Set.Ioc x (2 * x) : Set ℝ) ⊆ Set.Ioi 0 :=
    fun t ht => lt_of_lt_of_le hx0 ht.1.le
  have hdom := setIntegral_mono_set hsli (Filter.Eventually.of_forall hsl0) hsub.eventuallySubset
  have hsl := sliding_integral_le_k7q2 hg hg0 hh0.le
  rw [hgi] at hsl
  have hdom' : (∫ t in x..(2 * x), ∫ u in t..(t + h), g u) ≤
      h * ∫ u in x..(3 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith : x ≤ 2 * x)]
    exact hdom.trans hsl
  refine ⟨hcont.intervalIntegrable _ _, ?_⟩
  have hlast := mul_le_mul_of_nonneg_left hdom' hh0.le
  calc _ ≤ h * ∫ t in x..(2 * x), ∫ u in t..(t + h), g u := hsquare
    _ ≤ h * (h * ∫ u in x..(3 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))‖ ^ 2) := hlast
    _ = _ := by ring
theorem low_derivative_pair_energy_k7q2 : 1 / 2 < Theta → Theta < 1 → ∃ K : ℝ, 0 ≤ K ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x →
      (∫ u in x..(3 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))‖ ^ 2) ≤
        K * x ^ (2 * Theta - 1) * (∑' ρ : NontrivialZero, ∑' σ : NontrivialZero, if |ρ.1.im| ≤ x / h ∧ |σ.1.im| ≤ x / h then (analyticOrderNatAt riemannZeta ρ.1 : ℝ) * (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0) := by
  intro hlo hhi
  refine ⟨56, by norm_num, ?_⟩
  intro x h hx hh hhx
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  obtain ⟨S, hS, he⟩ := low_sum_finite_k7q2 x h hx0.le hh0
  have hD (u : ℝ) : (zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0)) =
      ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * (u : ℂ) ^ (ρ.1 - 1) :=
    he (fun ρ => (u : ℂ) ^ (ρ - 1))
  have hb := finite_power_energy_k7q2 S
    (fun ρ => (analyticOrderNatAt riemannZeta ρ.1 : ℂ)) (fun ρ => ρ.1 - 1)
    (fun ρ _ => by simp only [Complex.sub_re, Complex.one_re]; linarith [ρ.2.2.2]) x hx0
  simp only [Complex.norm_natCast, Complex.sub_re, Complex.one_re, Complex.sub_im,
    Complex.one_im, sub_zero] at hb
  have hweight : (∑' ρ : NontrivialZero, ∑' σ : NontrivialZero, if |ρ.1.im| ≤ x / h ∧ |σ.1.im| ≤ x / h then (analyticOrderNatAt riemannZeta ρ.1 : ℝ) * (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0) = ∑ ρ ∈ S, ∑ σ ∈ S,
      (analyticOrderNatAt riemannZeta ρ.1 : ℝ) * (analyticOrderNatAt riemannZeta σ.1 : ℝ) /
        (1 + |ρ.1.im - σ.1.im|) := by
    simpa only [LeanLab.PNTPort.Selberg.mz] using
      low_pair_sum_eq_finite_k7q2 (x / h) S hS
  calc (∫ u in x..(3 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))‖ ^ 2)
      = ∫ u in x..(3 * x), ‖∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
          (u : ℂ) ^ (ρ.1 - 1)‖ ^ 2 := by simp_rw [hD]
    _ ≤ _ := hb
    _ ≤ ∑ ρ ∈ S, ∑ σ ∈ S, (56 * x ^ (2 * Theta - 1)) *
        ((analyticOrderNatAt riemannZeta ρ.1 : ℝ) *
          (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|)) := by
      apply Finset.sum_le_sum
      intro ρ hρ
      apply Finset.sum_le_sum
      intro σ hσ
      have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
        (show ρ.1.re - 1 + (σ.1.re - 1) + 1 ≤ 2 * Theta - 1 from by
          linarith [GSCor2.re_le_Theta ρ, GSCor2.re_le_Theta σ])
      have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤
        56 * (analyticOrderNatAt riemannZeta ρ.1 : ℝ) *
          (analyticOrderNatAt riemannZeta σ.1 : ℝ) by positivity)
      have hd := div_le_div_of_nonneg_right hm (show 0 ≤ 1 + |ρ.1.im - σ.1.im| by positivity)
      convert hd using 1 <;> ring
    _ = _ := by simp_rw [← Finset.mul_sum]; rw [← hweight]
theorem low_pair_integral_assembled_k7q2 : 1 / 2 < Theta → Theta < 1 → ∃ K : ℝ, 0 ≤ K ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x →
      IntervalIntegrable (fun t => ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) volume x (2 * x) ∧
      (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) ≤
        K * h ^ 2 * x ^ (2 * Theta - 1) * (∑' ρ : NontrivialZero, ∑' σ : NontrivialZero, if |ρ.1.im| ≤ x / h ∧ |σ.1.im| ≤ x / h then (analyticOrderNatAt riemannZeta ρ.1 : ℝ) * (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0) := by
  intro hlo hhi
  obtain ⟨K, hK, hE⟩ := low_derivative_pair_energy_k7q2 hlo hhi
  refine ⟨K, hK, ?_⟩
  intro x h hx hh hhx
  obtain ⟨hi, hb⟩ := low_increment_average_k7q2 x h hx hh hhx
  refine ⟨hi, hb.trans ?_⟩
  calc h ^ 2 * (∫ u in x..(3 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then ((u : ℝ) : ℂ) ^ (ρ - 1) else 0))‖ ^ 2)
      ≤ h ^ 2 * (K * x ^ (2 * Theta - 1) * (∑' ρ : NontrivialZero, ∑' σ : NontrivialZero, if |ρ.1.im| ≤ x / h ∧ |σ.1.im| ≤ x / h then (analyticOrderNatAt riemannZeta ρ.1 : ℝ) * (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0)) :=
        mul_le_mul_of_nonneg_left (hE x h hx hh hhx) (sq_nonneg h)
    _ = _ := by ring
theorem high_sum_finite_k7q2 (x h : ℝ) (hx : 0 ≤ x) :
    ∃ S : Finset NontrivialZero,
      (∀ ρ : NontrivialZero, ρ ∈ S ↔ x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x) ∧
      ∀ f : ℂ → ℂ,
        zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then f ρ else 0) =
          ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * f ρ.1 := by
  classical
  have hf : {ρ : NontrivialZero | x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x}.Finite :=
    (low_zeros_finite_k7q2 x hx).subset (fun _ hp => hp.2)
  refine ⟨hf.toFinset, fun ρ => hf.mem_toFinset, ?_⟩
  intro f
  unfold zeroSum
  rw [tsum_eq_sum (s := hf.toFinset)]
  · apply Finset.sum_congr rfl
    intro ρ hρ
    have hp : x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x := hf.mem_toFinset.mp hρ
    change (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * (if x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x then f ρ.1 else 0) = _
    rw [if_pos hp]
  · intro ρ hρ
    have hp : ¬ (x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x) := fun hc => hρ (hf.mem_toFinset.mpr hc)
    change (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * (if x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x then f ρ.1 else 0) = 0
    rw [if_neg hp, mul_zero]
theorem highPrimitive_continuous_k7q2 (x h : ℝ) (hx : 0 ≤ x) :
    Continuous (fun u : ℝ => (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))) := by
  obtain ⟨S, _, he⟩ := high_sum_finite_k7q2 x h hx
  have heq : (fun u : ℝ => (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))) =
      (fun u : ℝ => ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
        ((u : ℂ) ^ ρ.1 / ρ.1)) := by
    funext u
    exact he (fun ρ => (u : ℂ) ^ ρ / ρ)
  rw [heq]
  apply continuous_finsetSum
  intro ρ hρ
  exact ((Complex.continuous_ofReal_cpow_const ρ.2.2.1).div_const _).const_mul _
theorem highZeros_eq_difference_k7q2 (x h t : ℝ) (hx : 0 ≤ x) :
    (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0)) = (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0)) - (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0)) := by
  obtain ⟨S, _, he⟩ := high_sum_finite_k7q2 x h hx
  rw [he, he, he, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro ρ hρ
  ring
theorem high_difference_energy_k7q2 (x h : ℝ) (hx : 2 ≤ x) (hh : 2 ≤ h) (hhx : h ≤ x) :
    IntervalIntegrable (fun t => ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) volume x (2 * x) ∧
    (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) ≤
      4 * ∫ u in x..(3 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2 := by
  have hc := highPrimitive_continuous_k7q2 x h (by linarith)
  have hsq := hc.norm.pow 2
  have hcont : Continuous (fun t : ℝ => ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) := by
    have he : (fun t : ℝ => (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))) =
        (fun t : ℝ => (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0)) - (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0))) := by
      funext t
      exact highZeros_eq_difference_k7q2 x h t (by linarith)
    change Continuous ((fun t : ℂ => ‖t‖ ^ 2) ∘ (fun t : ℝ => (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))))
    rw [he]
    exact ((hc.comp (continuous_id.add continuous_const)).sub hc).norm.pow 2
  refine ⟨hcont.intervalIntegrable _ _, ?_⟩
  have hb (t : ℝ) : ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2 ≤
      2 * ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2 + 2 * ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2 := by
    rw [highZeros_eq_difference_k7q2 x h t (by linarith)]
    have hn := norm_sub_le ((zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0))) ((zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0)))
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [norm_nonneg ((zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0))),
      norm_nonneg ((zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0))), sq_nonneg (‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0))‖ -
        ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0))‖)]
  have hbound := intervalIntegral.integral_mono_on (μ := volume) (by linarith : x ≤ 2 * x)
    (hcont.intervalIntegrable _ _) ((hsq.comp (continuous_id.add continuous_const)).const_mul 2
      |>.add (hsq.const_mul 2) |>.intervalIntegrable x (2 * x)) (fun t _ => hb t)
  have hi1 : (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2) ≤
      ∫ t in x..(3 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_add_right (fun u : ℝ => ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2) h]
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t => sq_nonneg _)) (hsq.intervalIntegrable _ _)
  have hi2 : (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2) ≤
      ∫ t in x..(3 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2 := by
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall (fun t => sq_nonneg _)) (hsq.intervalIntegrable _ _)
  change (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) ≤
    (∫ t in x..(2 * x), 2 * ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2 +
      2 * ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2) at hbound
  have hiA : IntervalIntegrable (fun t : ℝ => 2 * ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2)
      volume x (2 * x) := by
    exact ((hsq.comp (continuous_id.add continuous_const)).const_mul 2).intervalIntegrable _ _
  have hiB : IntervalIntegrable (fun t : ℝ => 2 * ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2)
      volume x (2 * x) := (hsq.const_mul 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hiA hiB,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hbound
  linarith
theorem high_primitive_pair_energy_k7q2 : 1 / 2 < Theta → Theta < 1 → ∃ K : ℝ, 0 ≤ K ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x →
      (∫ u in x..(3 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2) ≤
        K * x ^ (2 * Theta + 1) * (∑' ρ : NontrivialZero, if x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x then ((analyticOrderNatAt riemannZeta ρ.1 : ℝ) / |ρ.1.im| ^ 2) * ∑' σ : NontrivialZero, if |σ.1.im| ≤ x then (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0 else 0) := by
  intro hlo hhi
  refine ⟨112, by norm_num, ?_⟩
  intro x h hx hh hhx
  classical
  have hx0 : 0 < x := by linarith
  have hh0 : 0 < h := by linarith
  obtain ⟨H, hH, he⟩ := high_sum_finite_k7q2 x h hx0.le
  let S := (low_zeros_finite_k7q2 x hx0.le).toFinset
  have hS (ρ : NontrivialZero) : ρ ∈ S ↔ |ρ.1.im| ≤ x := Set.Finite.mem_toFinset _
  have hsub : H ⊆ S := fun ρ hρ => (hS ρ).mpr ((hH ρ).mp hρ).2
  let m : NontrivialZero → ℝ := fun ρ => analyticOrderNatAt riemannZeta ρ.1
  let g : NontrivialZero → ℝ := fun ρ => |ρ.1.im|
  let T : NontrivialZero → NontrivialZero → ℝ := fun ρ σ =>
    (m ρ / g ρ ^ 2) * (m σ / (1 + |ρ.1.im - σ.1.im|))
  have hg (ρ : NontrivialZero) (hρ : ρ ∈ H) : 0 < g ρ := by
    have hcut := ((hH ρ).mp hρ).1
    have hxh : 0 < x / h := div_pos hx0 hh0
    exact lt_trans hxh hcut
  have hn (ρ : NontrivialZero) (hρ : ρ ∈ H) : 0 < ‖ρ.1‖ :=
    lt_of_lt_of_le (hg ρ hρ) (Complex.abs_im_le_norm ρ.1)
  have hin (ρ : NontrivialZero) :
      (∑' σ : NontrivialZero, if |σ.1.im| ≤ x then
        (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0) =
        ∑ σ ∈ S, m σ / (1 + |ρ.1.im - σ.1.im|) := by
    rw [tsum_eq_sum (s := S) (fun σ hσ => if_neg (fun hc => hσ ((hS σ).mpr hc)))]
    apply Finset.sum_congr rfl
    intro σ hσ
    rw [if_pos ((hS σ).mp hσ)]
  have hweight : (∑' ρ : NontrivialZero, if x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x then ((analyticOrderNatAt riemannZeta ρ.1 : ℝ) / |ρ.1.im| ^ 2) * ∑' σ : NontrivialZero, if |σ.1.im| ≤ x then (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0 else 0) = ∑ ρ ∈ H,
      (m ρ / g ρ ^ 2) * (∑ σ ∈ S, m σ / (1 + |ρ.1.im - σ.1.im|)) := by
    rw [tsum_eq_sum (s := H) (fun ρ hρ => if_neg (fun hc => hρ ((hH ρ).mpr hc)))]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [if_pos ((hH ρ).mp hρ), hin]
  have hpartial : (∑ ρ ∈ H, ∑ σ ∈ H, T ρ σ) ≤ (∑' ρ : NontrivialZero, if x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x then ((analyticOrderNatAt riemannZeta ρ.1 : ℝ) / |ρ.1.im| ^ 2) * ∑' σ : NontrivialZero, if |σ.1.im| ≤ x then (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0 else 0) := by
    rw [hweight]
    apply Finset.sum_le_sum
    intro ρ hρ
    dsimp only [T]
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by dsimp [m]; positivity)
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro σ _ _
    dsimp [m]
    positivity
  have hswap : (∑ ρ ∈ H, ∑ σ ∈ H, T σ ρ) = ∑ ρ ∈ H, ∑ σ ∈ H, T ρ σ := by
    rw [Finset.sum_comm]
  have hP (u : ℝ) : (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0)) =
      ∑ ρ ∈ H, ((analyticOrderNatAt riemannZeta ρ.1 : ℂ) / ρ.1) * (u : ℂ) ^ ρ.1 := by
    rw [he]
    apply Finset.sum_congr rfl
    intro ρ hρ
    ring
  have hb := finite_power_energy_k7q2 H
    (fun ρ => (analyticOrderNatAt riemannZeta ρ.1 : ℂ) / ρ.1) (fun ρ => ρ.1)
    (fun ρ _ => ρ.2.2.2.le) x hx0
  simp only [norm_div, Complex.norm_natCast] at hb
  have hterm (ρ : NontrivialZero) (hρ : ρ ∈ H) (σ : NontrivialZero) (hσ : σ ∈ H) :
      56 * ((analyticOrderNatAt riemannZeta ρ.1 : ℝ) / ‖ρ.1‖) *
        ((analyticOrderNatAt riemannZeta σ.1 : ℝ) / ‖σ.1‖) *
        x ^ (ρ.1.re + σ.1.re + 1) / (1 + |ρ.1.im - σ.1.im|) ≤
      (56 * x ^ (2 * Theta + 1)) * (T ρ σ + T σ ρ) := by
    have hnorm : g ρ * g σ ≤ ‖ρ.1‖ * ‖σ.1‖ := mul_le_mul
      (Complex.abs_im_le_norm ρ.1) (Complex.abs_im_le_norm σ.1)
      (hg σ hσ).le (norm_nonneg _)
    have hinv : 1 / (‖ρ.1‖ * ‖σ.1‖) ≤ 1 / g ρ ^ 2 + 1 / g σ ^ 2 :=
      (one_div_le_one_div_of_le (mul_pos (hg ρ hρ) (hg σ hσ)) hnorm).trans
        (reciprocal_pair_k7q2 (g ρ) (g σ) (hg ρ hρ) (hg σ hσ))
    have hp := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x)
      (show ρ.1.re + σ.1.re + 1 ≤ 2 * Theta + 1 from by
        linarith [GSCor2.re_le_Theta ρ, GSCor2.re_le_Theta σ])
    have hm := mul_le_mul hp hinv (by positivity) (by positivity : 0 ≤ x ^ (2 * Theta + 1))
    have hw := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 56 * m ρ * m σ / (1 + |ρ.1.im - σ.1.im|) by dsimp [m]; positivity)
    dsimp only [T, m] at *
    have hsep : |σ.1.im - ρ.1.im| = |ρ.1.im - σ.1.im| := abs_sub_comm _ _
    rw [hsep]
    convert hw using 1 <;>
      field_simp [(hn ρ hρ).ne', (hn σ hσ).ne', (hg ρ hρ).ne', (hg σ hσ).ne',
        show 1 + |ρ.1.im - σ.1.im| ≠ 0 by positivity] <;> ring
  calc (∫ u in x..(3 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2)
      = ∫ u in x..(3 * x), ‖∑ ρ ∈ H,
          ((analyticOrderNatAt riemannZeta ρ.1 : ℂ) / ρ.1) * (u : ℂ) ^ ρ.1‖ ^ 2 := by
        simp_rw [hP]
    _ ≤ _ := hb
    _ ≤ ∑ ρ ∈ H, ∑ σ ∈ H, (56 * x ^ (2 * Theta + 1)) * (T ρ σ + T σ ρ) :=
      Finset.sum_le_sum fun ρ hρ => Finset.sum_le_sum fun σ hσ => hterm ρ hρ σ hσ
    _ = (112 * x ^ (2 * Theta + 1)) * (∑ ρ ∈ H, ∑ σ ∈ H, T ρ σ) := by
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hswap]
      ring
    _ ≤ _ := by
      have hm := mul_le_mul_of_nonneg_left hpartial
        (show 0 ≤ 112 * x ^ (2 * Theta + 1) by positivity)
      simpa only [mul_assoc] using hm
theorem high_pair_integral_assembled_k7q2 : 1 / 2 < Theta → Theta < 1 → ∃ K : ℝ, 0 ≤ K ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x →
      IntervalIntegrable (fun t => ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) volume x (2 * x) ∧
      (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) ≤
        K * x ^ (2 * Theta + 1) * (∑' ρ : NontrivialZero, if x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x then ((analyticOrderNatAt riemannZeta ρ.1 : ℝ) / |ρ.1.im| ^ 2) * ∑' σ : NontrivialZero, if |σ.1.im| ≤ x then (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0 else 0) := by
  intro hlo hhi
  obtain ⟨K, hK, hE⟩ := high_primitive_pair_energy_k7q2 hlo hhi
  refine ⟨4 * K, by positivity, ?_⟩
  intro x h hx hh hhx
  obtain ⟨hi, hb⟩ := high_difference_energy_k7q2 x h hx hh hhx
  refine ⟨hi, hb.trans ?_⟩
  calc 4 * (∫ u in x..(3 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ^ 2)
      ≤ 4 * (K * x ^ (2 * Theta + 1) * (∑' ρ : NontrivialZero, if x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x then ((analyticOrderNatAt riemannZeta ρ.1 : ℝ) / |ρ.1.im| ^ 2) * ∑' σ : NontrivialZero, if |σ.1.im| ≤ x then (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0 else 0)) :=
        mul_le_mul_of_nonneg_left (hE x h hx hh hhx) (by norm_num)
    _ = _ := by ring
theorem cutoff_sum_finite_k7q2 (T : ℝ) (hT : 0 ≤ T) :
    ∃ S : Finset NontrivialZero,
      (∀ ρ : NontrivialZero, ρ ∈ S ↔ |ρ.1.im| ≤ T) ∧
      ∀ f : ℂ → ℂ,
        zeroSum (fun ρ => if |ρ.im| ≤ T then f ρ else 0) =
          ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * f ρ.1 := by
  simpa only [div_one] using low_sum_finite_k7q2 T 1 hT (by norm_num)
theorem cutoff_difference_k7q2 (x h t : ℝ) (hx : 0 ≤ x) (hh : 1 ≤ h) :
    (zeroSum (fun ρ => if |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0)) - (zeroSum (fun ρ => if |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0)) = (zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0)) + (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0)) := by
  classical
  have hh0 : 0 < h := by linarith
  have hcut : x / h ≤ x := (div_le_iff₀ hh0).mpr (by nlinarith)
  obtain ⟨S, hS, he⟩ := cutoff_sum_finite_k7q2 x hx
  have hl : (zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0)) = ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
      (if |ρ.1.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ.1 - (t : ℂ) ^ ρ.1) / ρ.1 else 0) := by
    unfold zeroSum
    apply tsum_eq_sum (s := S)
    intro ρ hρ
    have hn : ¬ |ρ.1.im| ≤ x / h := fun hp => hρ ((hS ρ).mpr (hp.trans hcut))
    change (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * (if |ρ.1.im| ≤ x / h then _ else 0) = 0
    rw [if_neg hn, mul_zero]
  have hu : (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0)) = ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
      (if x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x then
        (((t + h : ℝ) : ℂ) ^ ρ.1 - (t : ℂ) ^ ρ.1) / ρ.1 else 0) := by
    unfold zeroSum
    apply tsum_eq_sum (s := S)
    intro ρ hρ
    have hn : ¬ (x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x) := fun hp => hρ ((hS ρ).mpr hp.2)
    change (analyticOrderNatAt riemannZeta ρ.1 : ℂ) *
        (if x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x then _ else 0) = 0
    rw [if_neg hn, mul_zero]
  rw [he, he, hl, hu, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ρ hρ
  have hρx := (hS ρ).mp hρ
  by_cases hρcut : |ρ.1.im| ≤ x / h
  · simp only [hρcut, true_and, not_lt_of_ge hρcut, false_and, if_true, if_false, mul_zero, add_zero]
    ring
  · have hgt : x / h < |ρ.1.im| := lt_of_not_ge hρcut
    simp only [hρcut, hgt, hρx, and_self, if_true, if_false, mul_zero, zero_add]
    ring
private lemma zetaZeros_mono_k7q2 {T T' : ℝ} (h : T ≤ T') : zetaZeros T ⊆ zetaZeros T' :=
  fun _ hρ => ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.trans h⟩
private lemma zetaZeros_toFinset_mono_k7q2 {T T' : ℝ} (h : T ≤ T') :
    (zetaZeros_finite T).toFinset ⊆ (zetaZeros_finite T').toFinset :=
  Set.Finite.toFinset_subset_toFinset.mpr (zetaZeros_mono_k7q2 h)
private lemma cutoffPrimitive_eq_finset_k7q2 {T u : ℝ} (hT : 0 ≤ T) :
    (zeroSum (fun ρ => if |ρ.im| ≤ T then ((u : ℝ) : ℂ) ^ ρ / ρ else 0)) =
      ∑ ρ ∈ (zetaZeros_finite T).toFinset, (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ := by
  classical
  obtain ⟨S, hS, hsum⟩ := cutoff_sum_finite_k7q2 T hT
  have h1 : (zeroSum (fun ρ => if |ρ.im| ≤ T then ((u : ℝ) : ℂ) ^ ρ / ρ else 0)) =
      ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ.1 : ℂ) * (u : ℂ) ^ ρ.1 / ρ.1 := by
    simpa only [mul_div_assoc] using hsum (fun ρ => (u : ℂ) ^ ρ / ρ)
  rw [h1]
  apply Finset.sum_bij (i := fun (ρ : NontrivialZero) (_ : ρ ∈ S) => ρ.1)
    (t := (zetaZeros_finite T).toFinset)
    (g := fun ρ => (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ)
  · intro a ha
    have h := (hS a).mp ha
    rw [Set.Finite.mem_toFinset]
    exact ⟨a.2.1, a.2.2.1, a.2.2.2, h⟩
  · intro a1 _ a2 _ he
    exact Subtype.ext he
  · intro b hb
    rw [Set.Finite.mem_toFinset] at hb
    exact ⟨⟨b, hb.1, hb.2.1, hb.2.2.1⟩, (hS _).mpr hb.2.2.2, rfl⟩
  · intro a ha
    have h := (hS a).mp ha
    show (analyticOrderNatAt riemannZeta a.1 : ℂ) * (u : ℂ) ^ a.1 / a.1
        = (zetaMult a.1 : ℂ) * (u : ℂ) ^ a.1 / a.1
    rw [zetaMult]
open LeanLab.PNTPort.ZetaZeros in
private lemma zw_finite_k7q2 {t : ℝ} (ht : 3 ≤ |t|) : (ZW t).Finite := by
  apply (zetaZeros_finite (|t| + 1)).subset
  intro ρ hρ
  obtain ⟨hz, hre, him⟩ := hρ
  refine ⟨hz, by linarith, ?_, ?_⟩
  · exact lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
  · calc |ρ.im| = |ρ.im - t + t| := by rw [sub_add_cancel]
      _ ≤ |ρ.im - t| + |t| := abs_add_le (ρ.im - t) t
      _ ≤ 2 / 5 + |t| := by linarith
      _ ≤ |t| + 1 := by linarith
open LeanLab.PNTPort.ZetaZeros in
private lemma zw_count_add_k7q2 :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 3 ≤ |t| → ∀ hfin : (ZW t).Finite,
      (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        (1 / Real.log (29 / 22)) * Real.log |t| + B := by
  classical
  refine ⟨|Real.log (41 / m0)| / Real.log (29 / 22), by positivity, fun t ht hfin => ?_⟩
  have hl22 : 0 < Real.log (29 / 22) := Real.log_pos (by norm_num)
  have hfinZ := finiteSetOfZeros_mono (by norm_num : (11 / 15 : ℝ) < 1) (fz_finite_zeros ht)
  have hinj : Set.InjOn (affInv t) (hfin.toFinset : Set ℂ) := by
    intro a _ b _ hab
    have h := congr_arg (aff t) hab
    rwa [aff_affInv, aff_affInv] at h
  have hsub : hfin.toFinset.image (affInv t) ⊆ hfinZ.toFinset := by
    intro z hz
    rw [Finset.mem_image] at hz
    obtain ⟨ρ, hρ, rfl⟩ := hz
    rw [Set.Finite.mem_toFinset] at hρ ⊢
    exact affInv_mem ht hρ
  have hsum : (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
      ∑ z ∈ hfin.toFinset.image (affInv t), (analyticOrderNatAt (LeanLab.PNTPort.ZetaZeros.fz t) z : ℝ) := by
    rw [Finset.sum_image hinj]
    apply Finset.sum_congr rfl
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    have hm := (affInv_mem ht hρ).1
    rw [ord_fz ht (by linarith), aff_affInv]
  rw [hsum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  refine (fz_count ht).trans ?_
  have ht0 : 0 < |t| := by linarith
  have hm0 := m0_pos
  have hB : Real.log (Bz t) ≤ Real.log |t| + |Real.log (41 / m0)| := by
    have h1 : Bz t ≤ |t| * (41 / m0) := by
      unfold Bz
      rw [div_le_iff₀ hm0]
      field_simp
      linarith
    have hBpos : 0 < Bz t := by unfold Bz; exact div_pos (by positivity) hm0
    calc Real.log (Bz t) ≤ Real.log (|t| * (41 / m0)) := Real.log_le_log hBpos h1
      _ = Real.log |t| + Real.log (41 / m0) := Real.log_mul ht0.ne' (by positivity)
      _ ≤ Real.log |t| + |Real.log (41 / m0)| := by
          gcongr
          exact le_abs_self _
  rw [div_le_iff₀ hl22]
  have he : (1 / Real.log (29 / 22) * Real.log |t| + |Real.log (41 / m0)| / Real.log (29 / 22))
      * Real.log (29 / 22) = Real.log |t| + |Real.log (41 / m0)| := by
    field_simp
  rw [he]
  exact hB
open LeanLab.PNTPort.ZetaZeros in
private lemma za_count_add_k7q2 :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 3 ≤ |t| → ∃ hfin : (ZA t).Finite,
      (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        (2 / Real.log (29 / 22)) * Real.log |t| + B := by
  classical
  obtain ⟨B, hB, hW⟩ := zw_count_add_k7q2
  refine ⟨2 * B, by positivity, fun t ht => ?_⟩
  have ht' : 3 ≤ |-t| := by rwa [abs_neg]
  have hfW : (ZW t).Finite := zw_finite_k7q2 ht
  have hfW' : (ZW (-t)).Finite := zw_finite_k7q2 ht'
  have hWa := hW t ht hfW
  have hWb := hW (-t) ht' hfW'
  rw [abs_neg] at hWb
  have hfL : (ZL t).Finite := by
    apply (hfW'.image (fun z => 1 - z)).subset
    intro ρ hρ
    exact ⟨1 - ρ, ZL_map ht hρ, by ring⟩
  have hfA : (ZA t).Finite := by rw [ZA_eq]; exact hfW.union hfL
  refine ⟨hfA, ?_⟩
  have hsplit : hfA.toFinset ⊆ hfW.toFinset ∪ hfL.toFinset := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset, ZA_eq, Set.mem_union] at hρ
    rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    exact hρ
  have hL : (∑ ρ ∈ hfL.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      (1 / Real.log (29 / 22)) * Real.log |t| + B := by
    have hinj : Set.InjOn (fun z : ℂ => 1 - z) (hfL.toFinset : Set ℂ) := by
      intro a _ b _ hab
      simpa using hab
    have hsubB : hfL.toFinset.image (fun z : ℂ => 1 - z) ⊆ hfW'.toFinset := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨ρ, hρ, rfl⟩ := hz
      rw [Set.Finite.mem_toFinset] at hρ ⊢
      exact ZL_map ht hρ
    have heq : (∑ ρ ∈ hfL.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) =
        ∑ z ∈ hfL.toFinset.image (fun z : ℂ => 1 - z),
          (analyticOrderNatAt riemannZeta z : ℝ) := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      have h0 := ZL_re_pos ht hρ
      rw [ord_one_sub h0 (by linarith [hρ.2.1])]
    rw [heq]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsubB (fun _ _ _ => Nat.cast_nonneg _)).trans hWb
  calc (∑ ρ ∈ hfA.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ))
      ≤ ∑ ρ ∈ hfW.toFinset ∪ hfL.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ (∑ ρ ∈ hfW.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) +
        ∑ ρ ∈ hfL.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
        have hu := Finset.sum_union_inter (s₁ := hfW.toFinset) (s₂ := hfL.toFinset)
          (f := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ))
        have hi : 0 ≤ ∑ ρ ∈ hfW.toFinset ∩ hfL.toFinset,
            (analyticOrderNatAt riemannZeta ρ : ℝ) :=
          Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
        linarith
    _ ≤ ((1 / Real.log (29 / 22)) * Real.log |t| + B) +
        ((1 / Real.log (29 / 22)) * Real.log |t| + B) := add_le_add hWa hL
    _ = (2 / Real.log (29 / 22)) * Real.log |t| + 2 * B := by
        field_simp
        ring
open LeanLab.PNTPort.ZetaZeros in
private lemma exists_good_height_k7q2 {A B : ℝ} (hA : 0 < A) (hA10 : A ≤ 10) (hB : 0 ≤ B)
    (hcnt : ∀ t : ℝ, 3 ≤ |t| → ∃ hfin : (ZA t).Finite,
      (∑ ρ ∈ hfin.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤ A * Real.log |t| + B)
    {x : ℝ} (hx : Real.exp (2 * B + 16) ≤ x) :
    ∃ H ∈ Set.Icc (x - 1 / 2) x,
      ∀ ρ ∈ zetaZeros (H + 1), 1 / (100 * Real.log H) ≤ |ρ.im - H| := by
  classical
  have hexp2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hxlog : 2 * B + 16 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (2 * B + 16)) hx
    rwa [Real.log_exp] at h
  have hx4 : 4 ≤ x := by
    have h1 : Real.exp 3 ≤ Real.exp (2 * B + 16) :=
      Real.exp_le_exp.mpr (show (3 : ℝ) ≤ 2 * B + 16 by linarith)
    have h2 : (4 : ℝ) ≤ Real.exp 3 := by
      have h3 := Real.add_one_le_exp (3 : ℝ)
      linarith
    linarith
  set r : ℝ := 1 / (100 * Real.log (x - 1 / 2)) with hr
  have hhalf3 : 3 ≤ x - 1 / 2 := by linarith
  have hloghalf : Real.log (x - 1 / 2) ≥ Real.log x - 1 := by
    have h1 : Real.log (x / 2) ≤ Real.log (x - 1 / 2) := by
      apply Real.log_le_log (by linarith)
      linarith
    rw [Real.log_div hxpos.ne' (by norm_num)] at h1
    linarith [Real.log_two_lt_d9]
  have hloghalfpos : 0 < Real.log (x - 1 / 2) := by linarith
  have h100 : 0 < 100 * Real.log (x - 1 / 2) := by linarith
  have hr0 : 0 < r := by rw [hr]; exact div_pos one_pos h100
  have hr1 : r ≤ 1 / 10 := by
    rw [hr, div_le_iff₀ (by positivity)]
    nlinarith
  set Zf : Finset ℂ := (zetaZeros_finite (x + 1)).toFinset.filter
    (fun ρ => x - 3 / 5 ≤ ρ.im ∧ ρ.im ≤ x + 1 / 10) with hZf
  have hZcount : (∑ ρ ∈ Zf, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
      2 * (A * Real.log (x + 1) + B) := by
    obtain ⟨hf1, hb1⟩ := hcnt (x - 1 / 4) (by
      rw [abs_of_pos (by linarith)]; linarith)
    have hsub1 : Zf ⊆ hf1.toFinset := by
      intro ρ hρ
      rw [hZf, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
      obtain ⟨hρz, h1, h2⟩ := hρ
      rw [Set.Finite.mem_toFinset]
      refine ⟨hρz.1, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    have h1' : (∑ ρ ∈ Zf, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        A * Real.log |x - 1 / 4| + B :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub1
        (fun _ _ _ => Nat.cast_nonneg _)).trans hb1
    have h2' : A * Real.log |x - 1 / 4| + B ≤ A * Real.log (x + 1) + B := by
      rw [abs_of_pos (by linarith : (0:ℝ) < x - 1 / 4)]
      have hle : Real.log (x - 1 / 4) ≤ Real.log (x + 1) :=
        Real.log_le_log (by linarith) (by linarith)
      nlinarith
    have hnn : 0 ≤ A * Real.log (x + 1) + B := by
      have h1 : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
      nlinarith
    linarith
  have hcard : (Zf.card : ℝ) ≤ 2 * (A * Real.log (x + 1) + B) := by
    refine le_trans ?_ hZcount
    calc (Zf.card : ℝ) = ∑ ρ ∈ Zf, (1 : ℝ) := by simp
      _ ≤ ∑ ρ ∈ Zf, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
          apply Finset.sum_le_sum
          intro ρ hρ
          rw [hZf, Finset.mem_filter, Set.Finite.mem_toFinset] at hρ
          exact_mod_cast one_le_zetaMult hρ.1
  by_contra hcon
  push_neg at hcon
  have hcov : Set.Icc (x - 1 / 2) x ⊆
      ⋃ i : ↥Zf, Set.Ioo ((i : ℂ).im - r) ((i : ℂ).im + r) := by
    intro H hHI
    have hH1 : x - 1 / 2 ≤ H := hHI.1
    have hH2 : H ≤ x := hHI.2
    obtain ⟨ρ, hρz, hρd⟩ := hcon H hHI
    have hlogH : Real.log (x - 1 / 2) ≤ Real.log H :=
      Real.log_le_log (by linarith) hH1
    have hrH : 1 / (100 * Real.log H) ≤ r := by
      rw [hr, div_le_div_iff₀ (by linarith) h100]
      nlinarith
    have hd : |ρ.im - H| < r := lt_of_lt_of_le hρd hrH
    have hd' := abs_lt.mp hd
    have him1 : x - 3 / 5 ≤ ρ.im := by linarith
    have him2 : ρ.im ≤ x + 1 / 10 := by linarith
    have him0 : ρ.im ≠ 0 := by linarith
    obtain ⟨hzlo, hzhi⟩ := abs_le.mp hρz.2.2.2
    have hmem : ρ ∈ Zf := by
      rw [hZf, Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨hρz.1, ?_, ?_, ?_⟩, him1, him2⟩
      · by_contra hneg
        exact zeta_ne_zero_of_re_nonpos (le_of_not_gt hneg) him0 hρz.1
      · exact lt_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hρz.1)
      · rw [abs_le]
        constructor <;> linarith
    refine Set.mem_iUnion.mpr ⟨⟨ρ, hmem⟩, ?_⟩
    rw [Set.mem_Ioo]
    constructor <;> linarith
  have hvol : ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal ((Zf.card : ℝ) * (2 * r)) := by
    have h1 : volume (Set.Icc (x - 1 / 2) x) ≤
        volume (⋃ i : ↥Zf, Set.Ioo ((i : ℂ).im - r) ((i : ℂ).im + r)) :=
      measure_mono hcov
    have h2 : volume (⋃ i : ↥Zf, Set.Ioo ((i : ℂ).im - r) ((i : ℂ).im + r)) ≤
        ∑' i : ↥Zf, volume (Set.Ioo ((i : ℂ).im - r) ((i : ℂ).im + r)) :=
      measure_iUnion_le _
    have h3 : (∑' i : ↥Zf, volume (Set.Ioo ((i : ℂ).im - r) ((i : ℂ).im + r)))
        = ENNReal.ofReal ((Zf.card : ℝ) * (2 * r)) := by
      rw [tsum_fintype]
      have hvi : ∀ i : ↥Zf, volume (Set.Ioo ((i : ℂ).im - r) ((i : ℂ).im + r))
          = ENNReal.ofReal (2 * r) := by
        intro i
        rw [Real.volume_Ioo]
        congr 1
        ring
      simp only [hvi, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_mul (by positivity)]
    calc ENNReal.ofReal (1 / 2) = volume (Set.Icc (x - 1 / 2) x) := by
          rw [Real.volume_Icc]
          congr 1
          ring
      _ ≤ _ := h1
      _ ≤ _ := h2
      _ = _ := h3
  have hkey : (1 / 2 : ℝ) ≤ (Zf.card : ℝ) * (2 * r) := by
    rwa [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol
  have hbound : (Zf.card : ℝ) * (2 * r) ≤ (2 * (A * Real.log (x + 1) + B)) * (2 * r) :=
    mul_le_mul_of_nonneg_right hcard (by positivity)
  have hlt : (2 * (A * Real.log (x + 1) + B)) * (2 * r) < 1 / 2 := by
    rw [hr]
    have he : (2 * (A * Real.log (x + 1) + B)) * (2 * (1 / (100 * Real.log (x - 1 / 2))))
        = 4 * (A * Real.log (x + 1) + B) / (100 * Real.log (x - 1 / 2)) := by
      field_simp
      ring
    rw [he, div_lt_iff₀ (by positivity)]
    have hlogx1 : Real.log (x + 1) ≤ Real.log x + 1 := by
      have h1 : Real.log (x + 1) ≤ Real.log (2 * x) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hxpos.ne'] at h1
      linarith [Real.log_two_lt_d9]
    have hAL : A * Real.log (x + 1) ≤ 10 * (Real.log x + 1) := by
      have h1 : A * Real.log (x + 1) ≤ A * (Real.log x + 1) :=
        mul_le_mul_of_nonneg_left hlogx1 (le_of_lt hA)
      have h2 : A * (Real.log x + 1) ≤ 10 * (Real.log x + 1) :=
        mul_le_mul_of_nonneg_right hA10 (by linarith)
      linarith
    have h4B : 4 * B ≤ 2 * Real.log x - 32 := by linarith
    nlinarith [hAL, h4B, hB, hxlog]
  linarith
set_option maxHeartbeats 2000000 in
open LeanLab.PNTPort.ZetaZeros in
private theorem endpoint_main_k7q2 : ∃ A : ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x u : ℝ,
    2 ≤ x → u ∈ Set.Icc x (3 * x) →
      ‖((Chebyshev.psi u - u : ℝ) : ℂ) + (zeroSum (fun ρ => if |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0)) - A‖ ≤ C * Real.log x ^ 2 := by
  classical
  obtain ⟨C1, hC1⟩ := LeanLab.DERZ1997.Decomp1529b2.explicit_formula_good266
  obtain ⟨B2, hB2, hcnt⟩ := za_count_add_k7q2
  set A2 : ℝ := 2 / Real.log (29 / 22) with hA2def
  have hlog22 : 0 < Real.log (29 / 22) := Real.log_pos (by norm_num)
  have hA2 : 0 < A2 := by rw [hA2def]; positivity
  have hA2le : A2 ≤ 10 := by
    have hl : (1 : ℝ) / 5 ≤ Real.log (29 / 22) := by
      have h1 : 1 - (29 / 22)⁻¹ ≤ Real.log (29 / 22) :=
        Real.one_sub_inv_le_log_of_pos (by norm_num)
      have h2 : (1 : ℝ) - (29 / 22)⁻¹ = 7 / 29 := by norm_num
      rw [h2] at h1
      linarith
    rw [hA2def, div_le_iff₀ hlog22]
    linarith
  set T0 : ℝ := Real.exp (2 * B2 + 16) with hT0
  have hT0pos : 0 < T0 := Real.exp_pos _
  have hT0ge4 : 4 ≤ T0 := by
    have h1 : Real.exp 3 ≤ Real.exp (2 * B2 + 16) :=
      Real.exp_le_exp.mpr (show (3 : ℝ) ≤ 2 * B2 + 16 by linarith)
    have h2 : (4 : ℝ) ≤ Real.exp 3 := by
      have h3 := Real.add_one_le_exp (3 : ℝ)
      linarith
    rw [hT0]
    linarith
  set M : ℝ := (Real.log 4 + 5) * (3 * T0) + 3 * T0 * (∑ ρ ∈ (zetaZeros_finite T0).toFinset,
      (zetaMult ρ : ℝ) / ‖ρ‖) with hM
  have hMnn : 0 ≤ M := by
    rw [hM]
    have h1 : 0 ≤ ∑ ρ ∈ (zetaZeros_finite T0).toFinset, (zetaMult ρ : ℝ) / ‖ρ‖ :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    have h2 : 0 ≤ 3 * T0 := by positivity
    have h3 : 0 ≤ 3 * T0 * (∑ ρ ∈ (zetaZeros_finite T0).toFinset, (zetaMult ρ : ℝ) / ‖ρ‖) :=
      mul_nonneg h2 h1
    have h4 : 0 ≤ (Real.log 4 + 5) * (3 * T0) := by positivity
    linarith
  set Cbig : ℝ := 1000 * (A2 + B2 + |C1| + 1) with hCbig
  have hCbignn : 0 ≤ Cbig := by rw [hCbig]; positivity
  refine ⟨0, max (M / (Real.log 2) ^ 2 + 1) Cbig, ?_, ?_⟩
  · have h1 : 0 ≤ M / (Real.log 2) ^ 2 := by positivity
    have : (0:ℝ) ≤ M / (Real.log 2) ^ 2 + 1 := by linarith
    exact le_trans this (le_max_left _ _)
  intro x u hx hu
  have hx0 : 0 < x := by linarith
  have hu2 : 2 ≤ u := le_trans hx hu.1
  have hu0 : 0 < u := by linarith
  have hlogx2 : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogxpos : 0 < Real.log x := by linarith
  have hcp : (zeroSum (fun ρ => if |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0)) =
      ∑ ρ ∈ (zetaZeros_finite x).toFinset, (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ :=
    cutoffPrimitive_eq_finset_k7q2 hx0.le
  by_cases hsmall : x ≤ T0
  ·
    have hu3 : u ≤ 3 * T0 := by linarith [hu.2]
    have hpsi_nn : 0 ≤ Chebyshev.psi u := by
      unfold Chebyshev.psi
      exact Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
    have hpsi_le : Chebyshev.psi u ≤ (Real.log 4 + 4) * u :=
      Chebyshev.psi_le_const_mul_self hu0.le
    have hpsi : |Chebyshev.psi u - u| ≤ (Real.log 4 + 5) * (3 * T0) := by
      have h1 : Chebyshev.psi u - u ≤ (Real.log 4 + 5) * u := by
        nlinarith
      have h2 : u - Chebyshev.psi u ≤ (Real.log 4 + 5) * u := by
        have h3 : 0 ≤ (Real.log 4 + 4) * u := by positivity
        nlinarith
      rw [abs_le]
      constructor <;> nlinarith
    have hterm_le : ∀ ρ ∈ (zetaZeros_finite x).toFinset,
        ‖(zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ‖ ≤ u * ((zetaMult ρ : ℝ) / ‖ρ‖) := by
      intro ρ hρ
      rw [Set.Finite.mem_toFinset] at hρ
      have hnorm : ‖(u : ℂ) ^ ρ‖ = u ^ ρ.re := Complex.norm_cpow_eq_rpow_re_of_pos hu0 ρ
      have hrpow : u ^ ρ.re ≤ u := by
        have h1 : u ^ ρ.re ≤ u ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ u) hρ.2.2.1.le
        simpa using h1
      have hmul : ‖(zetaMult ρ : ℂ)‖ = (zetaMult ρ : ℝ) := by
        first
        | rw [Complex.norm_natCast]
        | rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Nat.cast_nonneg _)]
      have hm0 : (0 : ℝ) ≤ (zetaMult ρ : ℝ) := Nat.cast_nonneg _
      calc ‖(zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ‖
          = ‖(zetaMult ρ : ℂ)‖ * ‖(u : ℂ) ^ ρ‖ / ‖ρ‖ := by rw [norm_div, norm_mul]
        _ = (zetaMult ρ : ℝ) * u ^ ρ.re / ‖ρ‖ := by rw [hnorm, hmul]
        _ ≤ (zetaMult ρ : ℝ) * u / ‖ρ‖ := by
            have h0 : (0 : ℝ) < ‖ρ‖ := by
              have h1 := Complex.abs_re_le_norm ρ
              rw [abs_of_pos hρ.2.1] at h1
              have hre : (0 : ℝ) < ρ.re := hρ.2.1
              linarith
            gcongr
        _ = u * ((zetaMult ρ : ℝ) / ‖ρ‖) := by ring
    have hS : ‖(zeroSum (fun ρ => if |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ≤
        3 * T0 * (∑ ρ ∈ (zetaZeros_finite T0).toFinset, (zetaMult ρ : ℝ) / ‖ρ‖) := by
      rw [hcp]
      have hsum1 : (∑ ρ ∈ (zetaZeros_finite x).toFinset,
            (zetaMult ρ : ℝ) / ‖ρ‖) ≤
          ∑ ρ ∈ (zetaZeros_finite T0).toFinset, (zetaMult ρ : ℝ) / ‖ρ‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (zetaZeros_toFinset_mono_k7q2 hsmall)
        intro _ _ _
        positivity
      calc ‖∑ ρ ∈ (zetaZeros_finite x).toFinset, (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ‖
          ≤ ∑ ρ ∈ (zetaZeros_finite x).toFinset,
              ‖(zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ (zetaZeros_finite x).toFinset, u * ((zetaMult ρ : ℝ) / ‖ρ‖) :=
            Finset.sum_le_sum hterm_le
        _ = u * ∑ ρ ∈ (zetaZeros_finite x).toFinset, (zetaMult ρ : ℝ) / ‖ρ‖ := by
            rw [Finset.mul_sum]
        _ ≤ 3 * T0 * ∑ ρ ∈ (zetaZeros_finite x).toFinset, (zetaMult ρ : ℝ) / ‖ρ‖ := by
            have h0 : 0 ≤ ∑ ρ ∈ (zetaZeros_finite x).toFinset, (zetaMult ρ : ℝ) / ‖ρ‖ :=
              Finset.sum_nonneg (fun _ _ => by positivity)
            nlinarith
        _ ≤ 3 * T0 * ∑ ρ ∈ (zetaZeros_finite T0).toFinset, (zetaMult ρ : ℝ) / ‖ρ‖ := by
            have h0 : 0 ≤ 3 * T0 := by positivity
            exact mul_le_mul_of_nonneg_left hsum1 h0
    have hE : ‖((Chebyshev.psi u - u : ℝ) : ℂ) + (zeroSum (fun ρ => if |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ≤ M := by
      calc ‖((Chebyshev.psi u - u : ℝ) : ℂ) + (zeroSum (fun ρ => if |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))‖
          ≤ ‖((Chebyshev.psi u - u : ℝ) : ℂ)‖ + ‖(zeroSum (fun ρ => if |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))‖ := norm_add_le _ _
        _ = |Chebyshev.psi u - u| + ‖(zeroSum (fun ρ => if |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (Real.log 4 + 5) * (3 * T0) +
              3 * T0 * (∑ ρ ∈ (zetaZeros_finite T0).toFinset, (zetaMult ρ : ℝ) / ‖ρ‖) :=
            add_le_add hpsi hS
        _ = M := by rw [hM]
    rw [sub_zero]
    refine le_trans hE ?_
    have hstep : M ≤ (M / (Real.log 2) ^ 2 + 1) * (Real.log x) ^ 2 := by
      have h1 : M = (M / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by
        field_simp
      have h2 : (Real.log 2) ^ 2 ≤ (Real.log x) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hlog2pos) hlogx2 2
      have h3 : 0 ≤ M / (Real.log 2) ^ 2 := by positivity
      calc M = (M / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := h1
        _ ≤ (M / (Real.log 2) ^ 2) * (Real.log x) ^ 2 := by gcongr
        _ ≤ (M / (Real.log 2) ^ 2 + 1) * (Real.log x) ^ 2 := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact le_trans hstep (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  ·
    push_neg at hsmall
    obtain ⟨H, hHI, hHgood⟩ := exists_good_height_k7q2 hA2 hA2le hB2 hcnt (le_of_lt hsmall)
    have hHlo : x - 1 / 2 ≤ H := hHI.1
    have hHhi : H ≤ x := hHI.2
    have hHge2 : 2 ≤ H := by linarith
    have hHpos : 0 < H := by linarith
    have hHhalf : x / 2 ≤ H := by linarith
    have hHle : H ≤ u := le_trans hHhi hu.1
    have hx3' : (3 : ℝ) ≤ x := by linarith
    have hxlog16 : 16 ≤ Real.log x := by
      have h := Real.log_le_log (Real.exp_pos (2 * B2 + 16)) (le_of_lt hsmall)
      rw [Real.log_exp] at h
      linarith
    have hlogx1 : 1 ≤ Real.log x := by linarith
    have hexp := hC1 u H hu2 hHge2 hHle hHgood (zetaZeros_finite H)
    have hcast : ((Chebyshev.psi u - u : ℝ) : ℂ) = (Chebyshev.psi u : ℂ) - (u : ℂ) := by
      push_cast
      ring
    have hdiff : (zeroSum (fun ρ => if |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0)) -
        (∑ ρ ∈ (zetaZeros_finite H).toFinset, (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ) =
        ∑ ρ ∈ (zetaZeros_finite x).toFinset,
          (if ρ ∈ (zetaZeros_finite H).toFinset then 0 else (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ) := by
      rw [hcp]
      have hsub : (zetaZeros_finite H).toFinset ⊆ (zetaZeros_finite x).toFinset :=
        zetaZeros_toFinset_mono_k7q2 hHhi
      have h2 : (∑ ρ ∈ (zetaZeros_finite H).toFinset, (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ) =
          ∑ ρ ∈ (zetaZeros_finite x).toFinset,
            (if ρ ∈ (zetaZeros_finite H).toFinset then (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ else 0) := by
        rw [← Finset.sum_subset hsub
          (f := fun ρ => if ρ ∈ (zetaZeros_finite H).toFinset then
            (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ else 0)
          (fun x' _ hx'not => by rw [if_neg hx'not])]
        apply Finset.sum_congr rfl
        intro ρ hρ
        rw [if_pos hρ]
      rw [h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro ρ hρ
      by_cases h : ρ ∈ (zetaZeros_finite H).toFinset <;> simp [h]
    have hterm2 : ∀ ρ ∈ (zetaZeros_finite x).toFinset,
        ‖(if ρ ∈ (zetaZeros_finite H).toFinset then 0 else (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ)‖ ≤
          6 * (if ρ ∈ (zetaZeros_finite H).toFinset then 0 else (zetaMult ρ : ℝ)) := by
      intro ρ hρ
      by_cases hH : ρ ∈ (zetaZeros_finite H).toFinset
      · simp [hH]
      · rw [Set.Finite.mem_toFinset] at hρ
        rw [if_neg hH, if_neg hH]
        have himH : H < |ρ.im| := by
          by_contra hle
          exact hH (by
            rw [Set.Finite.mem_toFinset]
            exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, le_of_not_gt hle⟩)
        have hρnorm : H ≤ ‖ρ‖ := le_trans (le_of_lt himH) (Complex.abs_im_le_norm ρ)
        have hnorm : ‖(u : ℂ) ^ ρ‖ = u ^ ρ.re := Complex.norm_cpow_eq_rpow_re_of_pos hu0 ρ
        have hrpow : u ^ ρ.re ≤ u := by
          have h1 : u ^ ρ.re ≤ u ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ u) hρ.2.2.1.le
          simpa using h1
        have hmul : ‖(zetaMult ρ : ℂ)‖ = (zetaMult ρ : ℝ) := by
          first
          | rw [Complex.norm_natCast]
          | rw [← Complex.ofReal_natCast, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (Nat.cast_nonneg _)]
        have hm0 : (0 : ℝ) ≤ (zetaMult ρ : ℝ) := Nat.cast_nonneg _
        have huH : u / H ≤ 6 := by
          rw [div_le_iff₀ hHpos]
          nlinarith [hHhalf, hu.2, hu.1, hHpos]
        calc ‖(zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ‖
            = ‖(zetaMult ρ : ℂ)‖ * ‖(u : ℂ) ^ ρ‖ / ‖ρ‖ := by rw [norm_div, norm_mul]
          _ = (zetaMult ρ : ℝ) * u ^ ρ.re / ‖ρ‖ := by rw [hnorm, hmul]
          _ ≤ (zetaMult ρ : ℝ) * u / H := by
              have h1 : (0 : ℝ) < ‖ρ‖ := lt_of_lt_of_le hHpos hρnorm
              rw [div_le_div_iff₀ h1 hHpos]
              have hstep : u ^ ρ.re * H ≤ u * ‖ρ‖ := by
                have hA : u ^ ρ.re * H ≤ u * H := by
                  have h2 : (0 : ℝ) ≤ H := le_of_lt hHpos
                  exact mul_le_mul_of_nonneg_right hrpow h2
                have hB : u * H ≤ u * ‖ρ‖ := by
                  have h2 : (0 : ℝ) ≤ u := le_of_lt hu0
                  exact mul_le_mul_of_nonneg_left hρnorm h2
                linarith
              calc (zetaMult ρ : ℝ) * u ^ ρ.re * H
                  = (zetaMult ρ : ℝ) * (u ^ ρ.re * H) := by ring
                _ ≤ (zetaMult ρ : ℝ) * (u * ‖ρ‖) := by
                    exact mul_le_mul_of_nonneg_left hstep hm0
                _ = (zetaMult ρ : ℝ) * u * ‖ρ‖ := by ring
          _ = (zetaMult ρ : ℝ) * (u / H) := by ring
          _ ≤ (zetaMult ρ : ℝ) * 6 := by
              apply mul_le_mul_of_nonneg_left huH hm0
          _ = 6 * (zetaMult ρ : ℝ) := by ring
    have hcount : (∑ ρ ∈ (zetaZeros_finite x).toFinset,
        (if ρ ∈ (zetaZeros_finite H).toFinset then 0 else (zetaMult ρ : ℝ))) ≤
        2 * (A2 * Real.log (x + 1) + B2) := by
      obtain ⟨hf1, hb1⟩ := hcnt (x - 1 / 4) (by
        rw [abs_of_pos (by linarith)]; linarith)
      obtain ⟨hf2, hb2⟩ := hcnt (-(x - 1 / 4)) (by
        rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      have hb1' : (∑ ρ ∈ hf1.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          A2 * Real.log (x + 1) + B2 := by
        refine hb1.trans ?_
        rw [abs_of_pos (by linarith : (0:ℝ) < x - 1 / 4)]
        have hle : Real.log (x - 1 / 4) ≤ Real.log (x + 1) :=
          Real.log_le_log (by linarith) (by linarith)
        nlinarith
      have hb2' : (∑ ρ ∈ hf2.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          A2 * Real.log (x + 1) + B2 := by
        refine hb2.trans ?_
        rw [abs_neg, abs_of_pos (by linarith : (0:ℝ) < x - 1 / 4)]
        have hle : Real.log (x - 1 / 4) ≤ Real.log (x + 1) :=
          Real.log_le_log (by linarith) (by linarith)
        nlinarith
      have hsupp : ∀ ρ ∈ (zetaZeros_finite x).toFinset, ρ ∉ (zetaZeros_finite H).toFinset →
          ρ ∈ hf1.toFinset ∪ hf2.toFinset := by
        intro ρ hρ hnot
        rw [Set.Finite.mem_toFinset] at hρ hnot
        have himH : H < |ρ.im| := by
          by_contra hle
          exact hnot ⟨hρ.1, hρ.2.1, hρ.2.2.1, le_of_not_gt hle⟩
        obtain ⟨hzlo, hzhi⟩ := abs_le.mp hρ.2.2.2
        rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        rcases lt_trichotomy ρ.im 0 with hneg | hzero | hpos
        · right
          refine ⟨hρ.1, ?_⟩
          rw [abs_le]
          rw [abs_of_neg hneg] at himH
          constructor <;> linarith
        · rw [hzero] at himH
          simp at himH
          linarith
        · left
          refine ⟨hρ.1, ?_⟩
          rw [abs_le]
          rw [abs_of_pos hpos] at himH
          constructor <;> linarith
      calc (∑ ρ ∈ (zetaZeros_finite x).toFinset,
            (if ρ ∈ (zetaZeros_finite H).toFinset then 0 else (zetaMult ρ : ℝ)))
          = ∑ ρ ∈ (zetaZeros_finite x).toFinset.filter
              (fun ρ => ρ ∉ (zetaZeros_finite H).toFinset), (zetaMult ρ : ℝ) := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro ρ _
            by_cases h : ρ ∈ (zetaZeros_finite H).toFinset <;> simp [h]
        _ ≤ ∑ ρ ∈ hf1.toFinset ∪ hf2.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro ρ hρ
              rw [Finset.mem_filter] at hρ
              exact hsupp ρ hρ.1 hρ.2
            · intro _ _ _
              exact Nat.cast_nonneg _
        _ ≤ (∑ ρ ∈ hf1.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ)) +
              ∑ ρ ∈ hf2.toFinset, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
            have hu := Finset.sum_union_inter (s₁ := hf1.toFinset) (s₂ := hf2.toFinset)
              (f := fun ρ => (analyticOrderNatAt riemannZeta ρ : ℝ))
            have hi : 0 ≤ ∑ ρ ∈ hf1.toFinset ∩ hf2.toFinset,
                (analyticOrderNatAt riemannZeta ρ : ℝ) :=
              Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
            linarith
        _ ≤ (A2 * Real.log (x + 1) + B2) + (A2 * Real.log (x + 1) + B2) :=
            add_le_add hb1' hb2'
        _ = 2 * (A2 * Real.log (x + 1) + B2) := by ring
    have htransfer : ‖∑ ρ ∈ (zetaZeros_finite x).toFinset,
        (if ρ ∈ (zetaZeros_finite H).toFinset then 0 else (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ)‖ ≤
        12 * (A2 * Real.log (x + 1) + B2) := by
      calc ‖∑ ρ ∈ (zetaZeros_finite x).toFinset,
            (if ρ ∈ (zetaZeros_finite H).toFinset then 0 else (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ)‖
          ≤ ∑ ρ ∈ (zetaZeros_finite x).toFinset,
              ‖if ρ ∈ (zetaZeros_finite H).toFinset then 0 else (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ‖ :=
            norm_sum_le _ _
        _ ≤ ∑ ρ ∈ (zetaZeros_finite x).toFinset,
              6 * (if ρ ∈ (zetaZeros_finite H).toFinset then 0 else (zetaMult ρ : ℝ)) :=
            Finset.sum_le_sum hterm2
        _ = 6 * ∑ ρ ∈ (zetaZeros_finite x).toFinset,
              (if ρ ∈ (zetaZeros_finite H).toFinset then 0 else (zetaMult ρ : ℝ)) := by
            rw [Finset.mul_sum]
        _ ≤ 6 * (2 * (A2 * Real.log (x + 1) + B2)) := by
            apply mul_le_mul_of_nonneg_left hcount (by norm_num)
        _ = 12 * (A2 * Real.log (x + 1) + B2) := by ring
    have hexp' : ‖((Chebyshev.psi u - u : ℝ) : ℂ) +
        ∑ ρ ∈ (zetaZeros_finite H).toFinset, (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ‖ ≤
        |C1| * (u * Real.log u ^ 2 / H + Real.log u) := by
      rw [hcast]
      refine hexp.trans ?_
      have h0 : 0 ≤ u * Real.log u ^ 2 / H + Real.log u := by
        have h1 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
        have h2 : 0 ≤ u * Real.log u ^ 2 / H := by positivity
        linarith
      exact mul_le_mul_of_nonneg_right (le_abs_self C1) h0
    have hEq : ((Chebyshev.psi u - u : ℝ) : ℂ) + (zeroSum (fun ρ => if |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0)) =
        (((Chebyshev.psi u - u : ℝ) : ℂ) +
          ∑ ρ ∈ (zetaZeros_finite H).toFinset, (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ) +
        ∑ ρ ∈ (zetaZeros_finite x).toFinset,
          (if ρ ∈ (zetaZeros_finite H).toFinset then 0 else (zetaMult ρ : ℂ) * (u : ℂ) ^ ρ / ρ) := by
      linear_combination hdiff
    have hupper : ‖((Chebyshev.psi u - u : ℝ) : ℂ) + (zeroSum (fun ρ => if |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0))‖ ≤
        |C1| * (u * Real.log u ^ 2 / H + Real.log u) +
          12 * (A2 * Real.log (x + 1) + B2) := by
      rw [hEq]
      exact le_trans (norm_add_le _ _) (add_le_add hexp' htransfer)
    rw [sub_zero]
    refine le_trans hupper ?_
    have hlogu : Real.log u ≤ 2 * Real.log x := by
      have h1 : Real.log u ≤ Real.log (3 * x) := Real.log_le_log hu0 (by linarith [hu.2])
      rw [Real.log_mul (by norm_num) hx0.ne'] at h1
      have hlog3 : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) hx3'
      linarith
    have hratio : u * Real.log u ^ 2 / H ≤ 24 * Real.log x ^ 2 := by
      have hlogu0 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
      have hlogxnn : 0 ≤ Real.log x := le_of_lt hlogxpos
      have hsqu : Real.log u ^ 2 ≤ (2 * Real.log x) ^ 2 :=
        pow_le_pow_left₀ hlogu0 hlogu 2
      have h1 : u / H ≤ 6 := by
        rw [div_le_iff₀ hHpos]
        nlinarith [hHhalf, hu.2, hu.1, hHpos]
      have h2 : u * Real.log u ^ 2 / H = (u / H) * Real.log u ^ 2 := by ring
      rw [h2]
      have h3 : (u / H) * Real.log u ^ 2 ≤ 6 * (2 * Real.log x) ^ 2 :=
        mul_le_mul h1 hsqu (by positivity) (by norm_num)
      nlinarith
    have hlog3x : Real.log (x + 1) ≤ Real.log x + 1 := by
      have h1 : Real.log (x + 1) ≤ Real.log (2 * x) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hx0.ne'] at h1
      linarith [Real.log_two_lt_d9]
    have hb1 : |C1| * (u * Real.log u ^ 2 / H + Real.log u) ≤
        26 * |C1| * Real.log x ^ 2 := by
      have h1 : u * Real.log u ^ 2 / H + Real.log u ≤ 26 * Real.log x ^ 2 := by
        have h2 : 2 * Real.log x ≤ 2 * Real.log x ^ 2 := by nlinarith
        linarith
      have h3 : 0 ≤ |C1| := abs_nonneg _
      nlinarith [h1]
    have hA2x : A2 * Real.log (x + 1) ≤ 10 * (Real.log x + 1) := by
      have h1 : A2 * Real.log (x + 1) ≤ A2 * (Real.log x + 1) :=
        mul_le_mul_of_nonneg_left hlog3x (le_of_lt hA2)
      have h2 : A2 * (Real.log x + 1) ≤ 10 * (Real.log x + 1) :=
        mul_le_mul_of_nonneg_right hA2le (by linarith)
      linarith
    have hb2 : 12 * (A2 * Real.log (x + 1) + B2) ≤
        200 * (A2 + B2 + 1) * Real.log x ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ Real.log x ^ 2 := by nlinarith
      have hB2sq : B2 ≤ B2 * Real.log x ^ 2 := by nlinarith
      have hkey : A2 * Real.log (x + 1) + B2 ≤ 16 * (A2 + B2 + 1) * Real.log x ^ 2 := by
        have h4 : 0 ≤ Real.log x ^ 2 := sq_nonneg _
        nlinarith
      nlinarith
    have hfin : |C1| * (u * Real.log u ^ 2 / H + Real.log u) +
        12 * (A2 * Real.log (x + 1) + B2) ≤ Cbig * Real.log x ^ 2 := by
      have hl2 : 0 ≤ Real.log x ^ 2 := sq_nonneg _
      rw [hCbig]
      nlinarith [hb1, hb2, hl2, abs_nonneg C1, hA2, hB2]
    exact le_trans hfin (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
theorem truncated_endpoint_k7q2 : ∃ A : ℂ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x u : ℝ,
    2 ≤ x → u ∈ Set.Icc x (3 * x) →
      ‖((Chebyshev.psi u - u : ℝ) : ℂ) + (zeroSum (fun ρ => if |ρ.im| ≤ x then ((u : ℝ) : ℂ) ^ ρ / ρ else 0)) - A‖ ≤ C * Real.log x ^ 2 :=
  endpoint_main_k7q2
theorem truncated_increment_assembled_k7q2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ x h t : ℝ,
    2 ≤ x → 2 ≤ h → h ≤ x → t ∈ Set.Icc x (2 * x) →
      ‖((Chebyshev.psi (t + h) - Chebyshev.psi t - h : ℝ) : ℂ) +
        (zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0)) + (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ≤ C * Real.log x ^ 2 := by
  obtain ⟨A, C, hC, hE⟩ := truncated_endpoint_k7q2
  refine ⟨2 * C, by positivity, ?_⟩
  intro x h t hx hh hhx ht
  have h1 := hE x (t + h) hx ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 := hE x t hx ⟨ht.1, by linarith [ht.2]⟩
  have hid : ((Chebyshev.psi (t + h) - Chebyshev.psi t - h : ℝ) : ℂ) +
        (zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0)) + (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0)) =
      (((Chebyshev.psi (t + h) - (t + h) : ℝ) : ℂ) + (zeroSum (fun ρ => if |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0)) - A) -
        (((Chebyshev.psi t - t : ℝ) : ℂ) + (zeroSum (fun ρ => if |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0)) - A) := by
    have hs := cutoff_difference_k7q2 x h t (by linarith) (by linarith)
    push_cast at *
    linear_combination -hs
  rw [hid]
  have hn := norm_sub_le
    (((Chebyshev.psi (t + h) - (t + h) : ℝ) : ℂ) + (zeroSum (fun ρ => if |ρ.im| ≤ x then (((t + h) : ℝ) : ℂ) ^ ρ / ρ else 0)) - A)
    (((Chebyshev.psi t - t : ℝ) : ℂ) + (zeroSum (fun ρ => if |ρ.im| ≤ x then ((t : ℝ) : ℂ) ^ ρ / ρ else 0)) - A)
  nlinarith
theorem truncated_increment_k7q2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ x h t : ℝ,
    2 ≤ x → 2 ≤ h → h ≤ x → t ∈ Set.Icc x (2 * x) →
      ‖((Chebyshev.psi (t + h) - Chebyshev.psi t - h : ℝ) : ℂ) +
        (zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0)) + (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ≤ C * Real.log x ^ 2 := by
  exact truncated_increment_assembled_k7q2
theorem explicit_variance_split_assembled_k7q2 : ∃ K : ℝ, 0 ≤ K ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x →
      (∫ t in x..(2 * x), (Chebyshev.psi (t + h) - Chebyshev.psi t - h) ^ 2) ≤
        K * ((∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) +
          (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) + x * Real.log x ^ 4) := by
  obtain ⟨C, hC, hT⟩ := truncated_increment_k7q2
  refine ⟨3 * (C ^ 2 + 1), by positivity, ?_⟩
  intro x h hx hh hhx
  have hx0 : 0 ≤ x := by linarith
  have hh0 : 0 ≤ h := by linarith
  have hfull := short_error_integrable (x := 2 * x) (by linarith) hh0
  have hi := hfull.mono_set (show Set.uIcc x (2 * x) ⊆ Set.uIcc 0 (2 * x) by
    rw [Set.uIcc_of_le (by linarith : x ≤ 2 * x), Set.uIcc_of_le (by linarith : 0 ≤ 2 * x)]
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩)
  have hL := (low_increment_average_k7q2 x h hx hh hhx).1
  have hH := (high_difference_energy_k7q2 x h hx hh hhx).1
  have hpt (t : ℝ) (ht : t ∈ Set.Icc x (2 * x)) :
      (Chebyshev.psi (t + h) - Chebyshev.psi t - h) ^ 2 ≤
        3 * (‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2 + ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2 + C ^ 2 * Real.log x ^ 4) := by
    let r : ℝ := Chebyshev.psi (t + h) - Chebyshev.psi t - h
    let l : ℂ := (zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))
    let u : ℂ := (zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))
    have hn : |r| ≤ C * Real.log x ^ 2 + ‖l‖ + ‖u‖ := by
      have heq : (r : ℂ) = ((r : ℂ) + l + u) - l - u := by ring
      calc |r| = ‖(r : ℂ)‖ := by simp
        _ = ‖((r : ℂ) + l + u) - l - u‖ := congrArg norm heq
        _ ≤ ‖(r : ℂ) + l + u‖ + ‖l‖ + ‖u‖ := by
          have h1 := norm_sub_le ((r : ℂ) + l + u - l) u
          have h2 := norm_sub_le ((r : ℂ) + l + u) l
          linarith
        _ ≤ _ := by
          have hbound : ‖(r : ℂ) + l + u‖ ≤ C * Real.log x ^ 2 := hT x h t hx hh hhx ht
          linarith
    have hs := pow_le_pow_left₀ (abs_nonneg r) hn 2
    rw [sq_abs] at hs
    dsimp only [r, l, u] at *
    nlinarith [sq_nonneg (C * Real.log x ^ 2 - ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖),
      sq_nonneg (C * Real.log x ^ 2 - ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖),
      sq_nonneg (‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ - ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖)]
  have hb := intervalIntegral.integral_mono_on (μ := volume) (by linarith : x ≤ 2 * x) hi
    (((hL.add hH).add intervalIntegrable_const).const_mul 3) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hL.add hH) intervalIntegrable_const,
    intervalIntegral.integral_add hL hH, intervalIntegral.integral_const, smul_eq_mul] at hb
  have hLn : 0 ≤ ∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hHn : 0 ≤ ∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
  have hR : 0 ≤ x * Real.log x ^ 4 := by positivity
  nlinarith [mul_nonneg (sq_nonneg C) (add_nonneg hLn hHn)]
theorem psi_increment_sum_k7q2 {t h : ℝ} (hh : 0 ≤ h) :
    Chebyshev.psi (t + h) - Chebyshev.psi t =
      ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + h⌋₊, Λ n := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.psi_eq_sum_Icc]
  have hlo : ⌊t⌋₊ ≤ ⌊t + h⌋₊ := Nat.floor_mono (by linarith : t ≤ t + h)
  have hs := Finset.sum_Ico_eq_sub (fun n : ℕ => (Λ n : ℝ)) (Nat.succ_le_succ hlo)
  have hsets : Finset.Ico (⌊t⌋₊ + 1) (⌊t + h⌋₊ + 1) = Finset.Ioc ⌊t⌋₊ ⌊t + h⌋₊ := by
    ext n
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [hsets] at hs
  simpa only [← Nat.range_succ_eq_Icc_zero] using hs.symm
theorem short_window_card_k7q2 {t h : ℝ} (ht : 0 ≤ t) (hh : h ≤ 2) :
    (Finset.Ioc ⌊t⌋₊ ⌊t + h⌋₊).card ≤ 2 := by
  have hf := Nat.floor_mono (show t + h ≤ t + (2 : ℕ) by norm_num; linarith)
  rw [Nat.floor_add_natCast ht] at hf
  rw [Nat.card_Ioc]
  omega
theorem short_psi_increment_k7q2 {x t h : ℝ} (hx : 2 ≤ x) (ht : t ∈ Set.Icc x (2 * x))
    (hh : 0 ≤ h) (hh2 : h ≤ 2) :
    Chebyshev.psi (t + h) - Chebyshev.psi t ≤ 6 * Real.log x := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hcoeff : ∀ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + h⌋₊, (Λ n : ℝ) ≤ 3 * Real.log x := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := (Finset.mem_Ioc.mp hn).1; omega)
    have hnu : (n : ℝ) ≤ t + h :=
      (by exact_mod_cast (Finset.mem_Ioc.mp hn).2 : (n : ℝ) ≤ ⌊t + h⌋₊).trans
        (Nat.floor_le (by linarith))
    have hnx : (n : ℝ) ≤ x ^ 3 := by
      have hsq : 3 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 2)]
      have hxx : 3 * x ≤ x ^ 3 := by
        have hm := mul_le_mul_of_nonneg_left hsq hx0.le
        nlinarith only [hm]
      linarith [ht.2]
    calc (Λ n : ℝ) ≤ Real.log n := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (x ^ 3) := Real.log_le_log hn0 hnx
      _ = 3 * Real.log x := by rw [Real.log_pow]; norm_num
  rw [psi_increment_sum_k7q2 hh]
  calc _ ≤ ∑ n ∈ Finset.Ioc ⌊t⌋₊ ⌊t + h⌋₊, 3 * Real.log x := sum_le_sum hcoeff
    _ = ((Finset.Ioc ⌊t⌋₊ ⌊t + h⌋₊).card : ℝ) * (3 * Real.log x) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (3 * Real.log x) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast short_window_card_k7q2 ht0 hh2) (by positivity)
    _ = _ := by ring
theorem short_error_square_k7q2 {x t h : ℝ} (hx : 2 ≤ x) (ht : t ∈ Set.Icc x (2 * x))
    (hh : 0 ≤ h) (hh2 : h ≤ 2) :
    (Chebyshev.psi (t + h) - Chebyshev.psi t - h) ^ 2 ≤ 144 * Real.log x ^ 4 := by
  have hlog : (1 : ℝ) / 2 ≤ Real.log x := by
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    linarith
  have hu := short_psi_increment_k7q2 hx ht hh hh2
  have hl := Chebyshev.psi_mono (show t ≤ t + h by linarith)
  have habs : |Chebyshev.psi (t + h) - Chebyshev.psi t - h| ≤ 6 * Real.log x := by
    rw [abs_le]
    constructor <;> linarith
  have hs := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs] at hs
  have hl2 : (1 : ℝ) / 4 ≤ Real.log x ^ 2 := by nlinarith [sq_nonneg (Real.log x - 1 / 2)]
  have hm := mul_le_mul_of_nonneg_right hl2 (sq_nonneg (Real.log x))
  nlinarith
theorem bounded_window_variance_proved_k7q2 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x h : ℝ, 2 ≤ x → 1 ≤ h → h ≤ 2 →
      (∫ t in x..(2 * x), (Chebyshev.psi (t + h) - Chebyshev.psi t - h) ^ 2) ≤
        C * x * Real.log x ^ 4 := by
  refine ⟨144, by norm_num, ?_⟩
  intro x h hx hh hh2
  have hfull := short_error_integrable (by linarith : (0 : ℝ) ≤ 2 * x)
    (by linarith : 0 ≤ h)
  have hi := hfull.mono_set (show Set.uIcc x (2 * x) ⊆ Set.uIcc 0 (2 * x) by
    rw [Set.uIcc_of_le (by linarith : x ≤ 2 * x), Set.uIcc_of_le (by linarith : 0 ≤ 2 * x)]
    intro t ht
    exact ⟨by linarith [ht.1], ht.2⟩)
  have hb := intervalIntegral.integral_mono_on (by linarith : x ≤ 2 * x) hi
    (intervalIntegrable_const (c := 144 * Real.log x ^ 4))
    (fun t ht => short_error_square_k7q2 hx ht (by linarith) hh2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  nlinarith only [hb]
theorem low_pair_count_k7q2 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x →
      (∑' ρ : NontrivialZero, ∑' σ : NontrivialZero, if |ρ.1.im| ≤ x / h ∧ |σ.1.im| ≤ x / h then (analyticOrderNatAt riemannZeta ρ.1 : ℝ) * (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0) ≤ C * (x / h) * Real.log x ^ 4 := by
  simpa only [LeanLab.PNTPort.Selberg.mz] using low_pair_count_ts_k7q2
theorem high_pair_count_k7q2 : ∃ C : ℝ, 0 ≤ C ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x →
      (∑' ρ : NontrivialZero, if x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x then ((analyticOrderNatAt riemannZeta ρ.1 : ℝ) / |ρ.1.im| ^ 2) * ∑' σ : NontrivialZero, if |σ.1.im| ≤ x then (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0 else 0) ≤ C * (h / x) * Real.log x ^ 4 := by
  classical
  obtain ⟨C, hC, hc⟩ := finite_high_pair_count_k7q2
  refine ⟨C, hC, ?_⟩
  intro x h hx hh hhx
  let S := (low_zeros_finite_k7q2 x (by linarith : 0 ≤ x)).toFinset
  let H := S.filter (fun ρ => x / h < |ρ.1.im|)
  have hS (ρ : NontrivialZero) : ρ ∈ S ↔ |ρ.1.im| ≤ x := Set.Finite.mem_toFinset _
  have hH (ρ : NontrivialZero) : ρ ∈ H ↔ x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x := by
    simp only [H, mem_filter, hS, and_comm]
  have hin (ρ : NontrivialZero) :
      (∑' σ : NontrivialZero, if |σ.1.im| ≤ x then
          (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0) =
      ∑ σ ∈ S, mz σ.1 / (1 + |ρ.1.im - σ.1.im|) := by
    rw [tsum_eq_sum (s := S) (fun σ hσ => by
      have hn : ¬ |σ.1.im| ≤ x := fun hh => hσ ((hS σ).mpr hh)
      exact if_neg hn)]
    apply sum_congr rfl
    intro σ hσ
    rw [if_pos ((hS σ).mp hσ)]
    rfl
  have he : (∑' ρ : NontrivialZero, if x / h < |ρ.1.im| ∧ |ρ.1.im| ≤ x then ((analyticOrderNatAt riemannZeta ρ.1 : ℝ) / |ρ.1.im| ^ 2) * ∑' σ : NontrivialZero, if |σ.1.im| ≤ x then (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0 else 0) = ∑ ρ ∈ H, (mz ρ.1 / |ρ.1.im| ^ 2) *
      (∑ σ ∈ S, mz σ.1 / (1 + |ρ.1.im - σ.1.im|)) := by
    rw [tsum_eq_sum (s := H) (fun ρ hρ => if_neg (fun hh => hρ ((hH ρ).mpr hh)))]
    apply sum_congr rfl
    intro ρ hρ
    rw [if_pos ((hH ρ).mp hρ), hin]
    rfl
  rw [he]
  have hb := hc x h hx hh hhx (H.image (fun ρ => ρ.1)) (S.image (fun ρ => ρ.1))
    (by
      intro ρ hρ
      obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hρ
      exact ⟨σ.2, ((hH σ).mp hσ).1⟩)
    (by
      intro ρ hρ
      obtain ⟨σ, hσ, rfl⟩ := mem_image.mp hρ
      exact ⟨σ.2, (hS σ).mp hσ⟩)
  unfold NontrivialZero at *
  have h1 : (∑ ρ ∈ H.image (fun ρ => ρ.1), (mz ρ / |ρ.im| ^ 2) *
      ∑ σ ∈ S.image (fun σ => σ.1), mz σ / (1 + |ρ.im - σ.im|)) =
      ∑ ρ ∈ H, (mz ρ.1 / |ρ.1.im| ^ 2) *
      (∑ σ ∈ S, mz σ.1 / (1 + |ρ.1.im - σ.1.im|)) := by
    rw [sum_image Subtype.val_injective.injOn]
    apply sum_congr rfl
    intro ρ _
    rw [sum_image Subtype.val_injective.injOn]
  rw [h1] at hb
  exact hb
theorem low_zero_variance_proved_k7q2 : 1 / 2 < Theta → Theta < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x →
      IntervalIntegrable (fun t => ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) volume x (2 * x) ∧
      (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) ≤
        C * h * x ^ (2 * Theta) * Real.log x ^ 4 := by
  intro hlo hhi
  obtain ⟨K, hK, hk⟩ := low_pair_integral_assembled_k7q2 hlo hhi
  obtain ⟨C, hC, hc⟩ := low_pair_count_k7q2
  refine ⟨K * C, by positivity, ?_⟩
  intro x h hx hh hhx
  obtain ⟨hi, hb⟩ := hk x h hx hh hhx
  refine ⟨hi, hb.trans ?_⟩
  have hmul := mul_le_mul_of_nonneg_left (hc x h hx hh hhx)
    (show 0 ≤ K * h ^ 2 * x ^ (2 * Theta - 1) by positivity)
  have hx0 : 0 < x := by linarith
  have hh0 : h ≠ 0 := by linarith
  have hp : x ^ (2 * Theta - 1) * x = x ^ (2 * Theta) := by
    have he := Real.rpow_add hx0 (2 * Theta - 1) 1
    have hexp : 2 * Theta - 1 + 1 = 2 * Theta := by ring
    rw [hexp, Real.rpow_one] at he
    exact he.symm
  calc K * h ^ 2 * x ^ (2 * Theta - 1) * (∑' ρ : NontrivialZero, ∑' σ : NontrivialZero, if |ρ.1.im| ≤ x / h ∧ |σ.1.im| ≤ x / h then (analyticOrderNatAt riemannZeta ρ.1 : ℝ) * (analyticOrderNatAt riemannZeta σ.1 : ℝ) / (1 + |ρ.1.im - σ.1.im|) else 0)
      ≤ (K * h ^ 2 * x ^ (2 * Theta - 1)) * (C * (x / h) * Real.log x ^ 4) := hmul
    _ = (K * C) * h * (x ^ (2 * Theta - 1) * x) * Real.log x ^ 4 := by
      field_simp [hh0]
      <;> ring
    _ = _ := by rw [hp]
theorem high_zero_variance_proved_k7q2 : 1 / 2 < Theta → Theta < 1 → ∃ C : ℝ, 0 ≤ C ∧
    ∀ x h : ℝ, 2 ≤ x → 2 ≤ h → h ≤ x →
      IntervalIntegrable (fun t => ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) volume x (2 * x) ∧
      (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) ≤
        C * h * x ^ (2 * Theta) * Real.log x ^ 4 := by
  intro hlo hhi
  obtain ⟨K, hK, hk⟩ := high_pair_integral_assembled_k7q2 hlo hhi
  obtain ⟨C, hC, hc⟩ := high_pair_count_k7q2
  refine ⟨K * C, by positivity, ?_⟩
  intro x h hx hh hhx
  obtain ⟨hi, hb⟩ := hk x h hx hh hhx
  refine ⟨hi, hb.trans ?_⟩
  have hx0 : 0 < x := by linarith
  have hp : x ^ (2 * Theta + 1) = x ^ (2 * Theta) * x := by
    rw [Real.rpow_add hx0, Real.rpow_one]
  have hm := mul_le_mul_of_nonneg_left (hc x h hx hh hhx)
    (show 0 ≤ K * x ^ (2 * Theta + 1) by positivity)
  calc _ ≤ (K * x ^ (2 * Theta + 1)) * (C * (h / x) * Real.log x ^ 4) := hm
    _ = _ := by rw [hp]; field_simp
theorem bhms_84_supplied_k7q2 : GSInputs.BHMSShortIntervalVariance := by
  intro hlo hhi
  obtain ⟨K, hK, hs⟩ := explicit_variance_split_assembled_k7q2
  obtain ⟨C₁, hC₁, hl⟩ := low_zero_variance_proved_k7q2 hlo hhi
  obtain ⟨C₂, hC₂, hu⟩ := high_zero_variance_proved_k7q2 hlo hhi
  obtain ⟨C₀, hC₀, hb⟩ := bounded_window_variance_proved_k7q2
  refine ⟨C₀ + K * (C₁ + C₂ + 1), by positivity, ?_⟩
  intro x h hx hh hhx
  let B : ℝ := h * x ^ (2 * Theta) * Real.log x ^ 4
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hxp : x ≤ h * x ^ (2 * Theta) :=
    (Real.self_le_rpow_of_one_le (by linarith : 1 ≤ x)
      (by linarith : 1 ≤ 2 * Theta)).trans
        (le_mul_of_one_le_left (by positivity) hh)
  have hrem : x * Real.log x ^ 4 ≤ B :=
    mul_le_mul_of_nonneg_right hxp (by positivity)
  suffices hmain : (∫ t in x..(2 * x), (Chebyshev.psi (t + h) - Chebyshev.psi t - h) ^ 2) ≤
      (C₀ + K * (C₁ + C₂ + 1)) * B by
    simpa only [B, mul_assoc] using hmain
  by_cases hh2 : 2 ≤ h
  · have hlb := (hl x h hx hh2 hhx).2
    have hub := (hu x h hx hh2 hhx).2
    have hsum : (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) +
        (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) + x * Real.log x ^ 4 ≤
        (C₁ + C₂ + 1) * B := by
      dsimp [B] at *
      nlinarith only [hlb, hub, hrem]
    calc _ ≤ K * ((∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if |ρ.im| ≤ x / h then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) +
          (∫ t in x..(2 * x), ‖(zeroSum (fun ρ => if x / h < |ρ.im| ∧ |ρ.im| ≤ x then (((t + h : ℝ) : ℂ) ^ ρ - (t : ℂ) ^ ρ) / ρ else 0))‖ ^ 2) + x * Real.log x ^ 4) :=
        hs x h hx hh2 hhx
      _ ≤ K * ((C₁ + C₂ + 1) * B) := mul_le_mul_of_nonneg_left hsum hK
      _ ≤ (C₀ + K * (C₁ + C₂ + 1)) * B := by
        nlinarith only [mul_nonneg hC₀ hB]
  · have hsml := hb x h hx hh (le_of_lt (lt_of_not_ge hh2))
    calc _ ≤ C₀ * x * Real.log x ^ 4 := hsml
      _ ≤ C₀ * B := by nlinarith only [mul_le_mul_of_nonneg_left hrem hC₀]
      _ ≤ (C₀ + K * (C₁ + C₂ + 1)) * B := by
        have hp : 0 ≤ K * (C₁ + C₂ + 1) := by positivity
        nlinarith only [mul_nonneg hp hB]


/-- LEAF. P0051 page 20 eq. 84. External input: BHMS19 Lemma 8,
Bhowmik, Halupczok, Matsumoto and Suzuki, Mathematika 65, q equal to one.
This leaf asserts the published dyadic variance bound and remains cited. -/
theorem bhms_84 : BHMSShortIntervalVariance := by
  exact bhms_84_supplied_k7q2

/-- LEAF. P0051 page 20 eqs. 83 to 85. The edge bound and dyadic summation
extend the cited short interval estimate to the full interval from zero. -/
theorem full_variance_85 (hG : GrosswaldPsiTheta)
    (hD : BHMSShortIntervalVariance) : GSFullVariance := by
  exact full_variance_of_inputs hG hD

/-- LEAF. P0051 page 4 Theorem 2 eq. 19, proved on pages 8 to 10.
Gallagher's lemma bounds the local Fourier mean square by H and J. -/
theorem gallagher_19 : GSGallagherVarianceBound := by
  let fseries : (ℕ → ℂ) → ℝ → ℂ := fun a α => ∑' n : ℕ, a n * eAdd (α * n)
  let msum : (ℕ → ℂ) → ℝ → ℝ → ℂ :=
    fun a x h => ∑' n : ℕ, if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0
  let coeffs : ℕ → ℕ → ℂ :=
    fun N n => cf n * (Real.exp (-(1 / (N : ℝ))) : ℂ) ^ n
  have h_fourier_pairing (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2)
      (g : 𝓢(ℝ, ℂ)) :
      ∫ x : ℝ, g x * 𝓕 f x =
        ∫ x : ℝ, g x * (𝓕 (h₂.toLp f) : Lp ℂ 2) x := by
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (μ := volume) (ν := volume)
      Real.continuous_fourierChar (L := (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
      (by fun_prop) g.integrable h₁
    have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
      exact flip_innerₗ ℝ
    rw [hflip] at hswap
    have hd := congrArg (fun d : 𝓢'(ℝ, ℂ) => d g)
      (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hd
    calc
      _ = ∫ x : ℝ, (𝓕 g) x * f x := by
        simpa only [SchwartzMap.fourier_coe, Real.fourier_eq,
          VectorFourier.fourierIntegral, innerₗ_apply_apply, smul_eq_mul] using hswap.symm
      _ = ∫ x : ℝ, (𝓕 g) x * (h₂.toLp f) x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx]
      _ = _ := by simpa only [smul_eq_mul] using hd
  have h_fourierIntegral_ae_eq (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
      𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2) := by
    have hcont : Continuous (𝓕 f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ h₁
    apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
      ((Lp.memLp (𝓕 (h₂.toLp f))).locallyIntegrable (by norm_num))
    intro g hg hc
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
    have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    simpa using h_fourier_pairing f h₁ h₂ (hc'.toSchwartzMap hg')
  have h_integral_norm_sq_coe (u : Lp (α := ℝ) ℂ 2) :
      ∫ x : ℝ, ‖u x‖ ^ 2 = ‖u‖ ^ 2 := by
    have hi := congrArg (RCLike.re : ℂ → ℝ) (L2.inner_def (𝕜 := ℂ) u u)
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) u u)] at hi
    simpa only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
      using hi.symm
  have h_integral_norm_sq_fourier (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
      ∫ t : ℝ, ‖𝓕 f t‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
    calc
      _ = ∫ t : ℝ, ‖(𝓕 (h₂.toLp f) : Lp ℂ 2 volume) t‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [h_fourierIntegral_ae_eq f h₁ h₂] with t ht
        rw [ht]
      _ = ‖𝓕 (h₂.toLp f)‖ ^ 2 := h_integral_norm_sq_coe _
      _ = ‖h₂.toLp f‖ ^ 2 := by rw [Lp.norm_fourier_eq]
      _ = ∫ x : ℝ, ‖f x‖ ^ 2 := by
        rw [← h_integral_norm_sq_coe]
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [hx]
  have h_fourierIntegral_memLp (f : ℝ → ℂ) (h₁ : Integrable f) (h₂ : MemLp f 2) :
      MemLp (𝓕 f) 2 :=
    (memLp_congr_ae (h_fourierIntegral_ae_eq f h₁ h₂)).mpr (Lp.memLp _)
  have h_fourier_interval (b c : ℝ) (hbc : b ≤ c) (z : ℂ) (t : ℝ) :
      𝓕 ((Set.Ico b c).indicator (fun _ : ℝ => z)) t =
        (∫ x in b..c, Complex.exp ((-2 * Real.pi * t * Complex.I) * x)) * z := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [smul_eq_mul]
    have he (x : ℝ) : Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I) =
        Complex.exp ((-2 * Real.pi * t * Complex.I) * x) := by
      congr 1
      push_cast
      ring
    simp_rw [he]
    have hind : (fun x : ℝ => Complex.exp ((-2 * Real.pi * t * Complex.I) * x) *
        (Set.Ico b c).indicator (fun _ => z) x) =
        (Set.Ico b c).indicator (fun x => Complex.exp ((-2 * Real.pi * t * Complex.I) * x) * z) := by
      funext x
      by_cases hx : x ∈ Set.Ico b c <;> simp [Set.indicator, hx]
    rw [hind]
    rw [integral_indicator measurableSet_Ico, integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hbc, intervalIntegral.integral_mul_const]
  have h_kernel_norm (h t : ℝ) :
      ‖(1 - Complex.exp ((2 * Real.pi * t * h : ℝ) * Complex.I)) /
        (-2 * Real.pi * t * Complex.I)‖ =
        |Real.sin (Real.pi * t * h)| / (Real.pi * |t|) := by
    rw [norm_div, norm_sub_rev]
    have he : ((2 * Real.pi * t * h : ℝ) : ℂ) * Complex.I =
        Complex.I * ((2 * Real.pi * t * h : ℝ) : ℂ) := mul_comm _ _
    rw [he, Complex.norm_exp_I_mul_ofReal_sub_one]
    have ha : 2 * Real.pi * t * h / 2 = Real.pi * t * h := by ring
    rw [ha]
    simp only [Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
    norm_num
    ring
  have h_fseries_continuous (a : ℕ → ℂ)
      (ha : Summable (fun n => ‖a n‖)) : Continuous (fseries a) := by
    change Continuous (fun α : ℝ => ∑' n : ℕ, a n * eAdd (α * n))
    apply continuous_tsum (fun n : ℕ => (continuous_const : Continuous (fun _ : ℝ => a n)).mul
      (continuous_eAdd_mul (n : ℝ))) ha
    intro n α
    change ‖a n * eAdd (α * (n : ℝ))‖ ≤ ‖a n‖
    simp only [norm_mul, norm_eAdd, mul_one, le_refl]
  have h_sinc_lower {u : ℝ} (hu : 0 ≤ u) (huπ : u ≤ Real.pi / 2) :
      2 / Real.pi ≤ Real.sinc u := by
    by_cases hu0 : u = 0
    · subst u
      rw [Real.sinc_zero]
      exact (div_le_one Real.pi_pos).mpr Real.two_le_pi
    · rw [Real.sinc_of_ne_zero hu0, le_div_iff₀ (lt_of_le_of_ne hu (Ne.symm hu0))]
      exact Real.mul_le_sin hu huπ
  have h_sinc_square_comparison {h α : ℝ} (hh : 0 < h)
      (hα : α ∈ Icc 0 (1 / (2 * h))) :
      1 ≤ (Real.pi ^ 2 / 4) * Real.sinc (Real.pi * h * α) ^ 2 := by
    have ha0 : 0 ≤ α := hα.1
    have hu : 0 ≤ Real.pi * h * α := by positivity
    have hup : Real.pi * h * α ≤ Real.pi / 2 := by
      have ht := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * h)).mp hα.2
      nlinarith [Real.pi_pos]
    have hl := h_sinc_lower hu hup
    have hr : 0 ≤ 2 / Real.pi := by positivity
    have hs := pow_le_pow_left₀ hr hl 2
    have he : (Real.pi ^ 2 / 4) * (2 / Real.pi) ^ 2 = 1 := by
      field_simp
      norm_num
    have hc := mul_le_mul_of_nonneg_left hs (show 0 ≤ Real.pi ^ 2 / 4 by positivity)
    rw [he] at hc
    exact hc
  have h_msum_eq_indicators (a : ℕ → ℂ) (h x : ℝ) :
      msum a x h = ∑' n : ℕ,
        (Set.Ico ((n : ℝ) - h) n).indicator (fun _ : ℝ => a n) x := by
    dsimp only [msum]
    apply tsum_congr
    intro n
    have hw : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h ↔ x ∈ Set.Ico ((n : ℝ) - h) n := by
      simp only [Set.mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hx : x ∈ Set.Ico ((n : ℝ) - h) n
    · rw [if_pos (hw.mpr hx), Set.indicator_of_mem hx]
    · rw [if_neg (hw.not.mpr hx), Set.indicator_of_notMem hx]
  have h_msum_measurable (a : ℕ → ℂ) (h : ℝ) :
      Measurable (fun x : ℝ => msum a x h) := by
    classical
    have he : (fun x : ℝ => msum a x h) = fun x : ℝ => ∑' n : ℕ,
        (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n) x := by
      funext x
      exact h_msum_eq_indicators a h x
    rw [he]
    exact Measurable.tsum (fun n => measurable_const.indicator measurableSet_Ico)
  have h_msum_bound (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖)) (h : ℝ) :
      ∀ x : ℝ, ‖msum a x h‖ ≤ ∑' n : ℕ, ‖a n‖ := by
    intro x
    have hs : Summable (fun n : ℕ =>
        ‖if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0‖) := by
      refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) ha
      split_ifs <;> simp
    calc ‖∑' n : ℕ, (if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0)‖
        ≤ ∑' n : ℕ, ‖if x < (n : ℝ) ∧ (n : ℝ) ≤ x + h then a n else 0‖ :=
          norm_tsum_le_tsum_norm hs
      _ ≤ ∑' n : ℕ, ‖a n‖ :=
          hs.tsum_le_tsum (fun n => by split_ifs <;> simp [norm_nonneg]) ha
  have h_msum_integrable (a : ℕ → ℂ)
      (ha : Summable (fun n => ‖a n‖)) (h : ℝ) (hh : 0 < h) :
      Integrable (fun x : ℝ => msum a x h) := by
    classical
    let u : ℕ → ℝ → ℝ := fun n => (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => ‖a n‖)
    let v : ℕ → ℝ → ℂ := fun n => (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => a n)
    let M : ℝ → ℝ := fun x => ∑' n, u n x
    let A : ℝ := ∑' n, ‖a n‖
    have hu0 (n : ℕ) (x : ℝ) : 0 ≤ u n x := by
      simp only [u, Set.indicator_apply]
      split_ifs <;> positivity
    have hub (n : ℕ) (x : ℝ) : u n x ≤ ‖a n‖ := by
      simp only [u, Set.indicator_apply]
      split_ifs <;> simp
    have hus (x : ℝ) : Summable (fun n => u n x) :=
      Summable.of_nonneg_of_le (fun n => hu0 n x) (fun n => hub n x) ha
    have hum (n : ℕ) : Measurable (u n) := measurable_const.indicator measurableSet_Ico
    have hM : Measurable M := Measurable.tsum hum
    have hM0 (x : ℝ) : 0 ≤ M x := tsum_nonneg (fun n => hu0 n x)
    have hMA (x : ℝ) : M x ≤ A := (hus x).tsum_le_tsum (fun n => hub n x) ha
    have hiM : Integrable M := by
      refine ⟨hM.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hM0)]
      have hconv (x : ℝ) : ENNReal.ofReal (M x) = ∑' n, ENNReal.ofReal (u n x) :=
        ENNReal.ofReal_tsum_of_nonneg (fun n => hu0 n x) (hus x)
      simp_rw [hconv]
      rw [lintegral_tsum (fun n => ((hum n).ennreal_ofReal).aemeasurable)]
      have hterm (n : ℕ) : (∫⁻ x : ℝ, ENNReal.ofReal (u n x)) =
          ENNReal.ofReal ‖a n‖ * ENNReal.ofReal h := by
        have he : (fun x => ENNReal.ofReal (u n x)) =
            (Set.Ico ((n : ℝ) - h) n).indicator (fun _ => ENNReal.ofReal ‖a n‖) := by
          funext x
          simp only [u, Set.indicator_apply]
          split_ifs <;> simp_all
        rw [he, lintegral_indicator_const measurableSet_Ico, Real.volume_Ico]
        congr 2
        ring
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n => norm_nonneg (a n)) ha]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hvnorm (n : ℕ) (x : ℝ) : ‖v n x‖ = u n x := by
      simp only [u, v, Set.indicator_apply]
      split_ifs <;> simp_all
    have hvm (n : ℕ) : Measurable (v n) := measurable_const.indicator measurableSet_Ico
    have hv : Measurable (fun x => ∑' n, v n x) := Measurable.tsum hvm
    have heq (x : ℝ) : msum a x h = ∑' n, v n x := by
      apply tsum_congr
      intro n
      have hw : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h ↔
          x ∈ Set.Ico ((n : ℝ) - h) n := by
        simp only [Set.mem_Ico]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      dsimp only [v]
      by_cases hx : x ∈ Set.Ico ((n : ℝ) - h) n
      · rw [if_pos (hw.mpr hx), Set.indicator_of_mem hx]
      · rw [if_neg (hw.not.mpr hx), Set.indicator_of_notMem hx]
    have hms : Measurable (msum a · h) := by
      convert hv using 1
      funext x
      exact heq x
    have hn (x : ℝ) : ‖msum a x h‖ ≤ M x := by
      rw [heq]
      have hs : Summable (fun n => ‖v n x‖) := by simpa only [hvnorm] using hus x
      simpa only [hvnorm] using norm_tsum_le_tsum_norm hs
    exact hiM.mono' hms.aestronglyMeasurable (Eventually.of_forall hn)
  have h_msum_square_integrable (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
      (h : ℝ) (hh : 0 < h) :
      Integrable (fun x : ℝ => ‖msum a x h‖ ^ 2) := by
    have hI := h_msum_integrable a ha h hh
    have hb := h_msum_bound a ha h
    have hA0 : 0 ≤ ∑' n : ℕ, ‖a n‖ := tsum_nonneg (fun _ => norm_nonneg _)
    refine (hI.norm.const_mul (∑' n : ℕ, ‖a n‖)).mono' ?_ ?_
    · exact ((h_msum_measurable a h).norm.pow_const 2).aestronglyMeasurable
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hbx := hb x
      have hn0 : 0 ≤ ‖msum a x h‖ := norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hbx hn0]
  have h_msum_memLp (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
      (h : ℝ) (hh : 0 < h) : MemLp (fun x : ℝ => msum a x h) 2 :=
    (memLp_two_iff_integrable_sq_norm (h_msum_measurable a h).aestronglyMeasurable).mpr
      (h_msum_square_integrable a ha h hh)
  have h_indicator_norm_integral (n : ℕ) (z : ℂ) (h : ℝ) (hh : 0 ≤ h) :
      (∫ x : ℝ, ‖(Set.Ico ((n : ℝ) - h) n).indicator (fun _ : ℝ => z) x‖) = h * ‖z‖ := by
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ico]
    simp [measureReal_def, Real.volume_Ico, hh, mul_comm]
  have h_msum_fourier (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
      (h : ℝ) (hh : 0 < h) (t : ℝ) (ht : t ≠ 0) :
      𝓕 (fun x : ℝ => msum a x h) t =
        ((1 - Complex.exp ((2 * Real.pi * t * h : ℝ) * Complex.I)) /
          (-2 * Real.pi * t * Complex.I)) * fseries a (-t) := by
    classical
    let v : ℕ → ℝ → ℂ := fun n =>
      (Set.Ico ((n : ℝ) - h) n).indicator (fun _ : ℝ => a n)
    let E : ℝ → ℂ := fun x => Complex.exp (↑(-2 * Real.pi * x * t) * Complex.I)
    let F : ℕ → ℝ → ℂ := fun n x => E x * v n x
    have hE (x : ℝ) : ‖E x‖ = 1 := by
      simp [E, Complex.norm_exp]
    have hv (n : ℕ) : Integrable (v n) :=
      memLp_one_iff_integrable.mp (memLp_indicator_const 1 measurableSet_Ico.nullMeasurableSet
        (a n) (Or.inr (by simp)))
    have hFn (n : ℕ) (x : ℝ) : ‖F n x‖ = ‖v n x‖ := by
      simp only [F, norm_mul, hE, one_mul]
    have hF (n : ℕ) : Integrable (F n) := by
      apply (hv n).norm.mono'
      · exact ((by fun_prop : Continuous E).measurable.mul
          (measurable_const.indicator measurableSet_Ico)).aestronglyMeasurable
      · exact Eventually.of_forall (fun x => (hFn n x).le)
    have hmass (n : ℕ) : (∫ x : ℝ, ‖F n x‖) = h * ‖a n‖ := by
      simp_rw [hFn]
      exact h_indicator_norm_integral n (a n) h hh.le
    have hsum : Summable (fun n => ∫ x : ℝ, ‖F n x‖) := by
      simp_rw [hmass]
      exact ha.mul_left h
    have hinter : 𝓕 (fun x : ℝ => msum a x h) t =
        ∑' n : ℕ, 𝓕 (v n) t := by
      simp only [Real.fourier_real_eq_integral_exp_smul, smul_eq_mul]
      change (∫ x : ℝ, E x * msum a x h) = ∑' n : ℕ, ∫ x : ℝ, F n x
      simp_rw [show ∀ x : ℝ, E x * msum a x h =
          E x * (∑' n : ℕ, (Set.Ico ((n : ℝ) - h) n).indicator (fun _ : ℝ => a n) x) from
          fun x => by rw [h_msum_eq_indicators a h x]]
      simp_rw [← tsum_mul_left]
      exact (integral_tsum_of_summable_integral_norm hF hsum).symm
    have hterm (n : ℕ) : 𝓕 (v n) t =
        ((1 - Complex.exp ((2 * Real.pi * t * h : ℝ) * Complex.I)) /
          (-2 * Real.pi * t * Complex.I)) * (a n * eAdd (-t * n)) := by
      have hc : (-2 * Real.pi * t * Complex.I : ℂ) ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
          (by exact_mod_cast Real.pi_ne_zero)) (by exact_mod_cast ht)) Complex.I_ne_zero
      have hfi := h_fourier_interval ((n : ℝ) - h) (n : ℝ)
        (by linarith : (n : ℝ) - h ≤ n) (a n) t
      have hv' : v n = (Set.Ico ((n : ℝ) - h) (n : ℝ)).indicator (fun _ : ℝ => a n) := rfl
      rw [hv', hfi]
      change (∫ x in (n : ℝ) - h..(n : ℝ),
          Complex.exp ((-2 * Real.pi * t * Complex.I) * x)) * a n = _
      rw [integral_exp_mul_complex hc]
      have he : Complex.exp ((-2 * Real.pi * t * Complex.I) * ((n : ℝ) - h)) =
          Complex.exp ((-2 * Real.pi * t * Complex.I) * (n : ℝ)) *
            Complex.exp ((-(-2 * Real.pi * t * Complex.I)) * h) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have he' : (-(-2 * Real.pi * t * Complex.I)) * (h : ℂ) =
          ((2 * Real.pi * t * h : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [Complex.ofReal_sub, he, he']
      have hp : Complex.exp ((-2 * Real.pi * t * Complex.I) * (n : ℝ)) = eAdd (-t * n) := by
        unfold eAdd
        congr 1
        push_cast
        ring
      simp only [hp]
      ring
    rw [hinter]
    simp_rw [hterm]
    rw [tsum_mul_left]
  have h_msum_parseval (a : ℕ → ℂ) (ha : Summable (fun n => ‖a n‖))
      (h : ℝ) (hh : 0 < h) :
      Integrable (fun t : ℝ => ‖𝓕 (fun x : ℝ => msum a x h) t‖ ^ 2) ∧
      (∫ t : ℝ, ‖𝓕 (fun x : ℝ => msum a x h) t‖ ^ 2) =
        ∫ x : ℝ, ‖msum a x h‖ ^ 2 := by
    have h1 := h_msum_integrable a ha h hh
    have h2 := h_msum_memLp a ha h hh
    have hf := h_fourierIntegral_memLp _ h1 h2
    exact ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf,
      h_integral_norm_sq_fourier _ h1 h2⟩
  have h_kernel_sinc_square (h t : ℝ) (ht : t ≠ 0) :
      ‖(1 - Complex.exp ((2 * Real.pi * t * h : ℝ) * Complex.I)) /
        (-2 * Real.pi * t * Complex.I)‖ ^ 2 = h ^ 2 * Real.sinc (Real.pi * t * h) ^ 2 := by
    rw [h_kernel_norm]
    by_cases hh : h = 0
    · simp [hh]
    rw [Real.sinc_of_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero ht) hh),
      div_pow, sq_abs, mul_pow, sq_abs]
    field_simp
    <;> ring
  have h_moving_plancherel (a : ℕ → ℂ)
      (ha : Summable (fun n => ‖a n‖)) (h : ℝ) (hh : 0 < h)
      (hi : Integrable (fun x : ℝ => ‖msum a x h‖ ^ 2)) :
      Integrable (fun α : ℝ => Real.sinc (Real.pi * h * α) ^ 2 *
        ‖fseries a α‖ ^ 2) ∧
      (∫ α : ℝ, Real.sinc (Real.pi * h * α) ^ 2 * ‖fseries a α‖ ^ 2) =
        (∫ x : ℝ, ‖msum a x h‖ ^ 2) / h ^ 2 := by
    obtain ⟨hF, he⟩ := h_msum_parseval a ha h hh
    have heval : (fun t : ℝ => ‖𝓕 (fun x : ℝ => msum a x h) (-t)‖ ^ 2 / h ^ 2) =ᵐ[volume]
        (fun t : ℝ => Real.sinc (Real.pi * h * t) ^ 2 * ‖fseries a t‖ ^ 2) := by
      have hn : ∀ᵐ t : ℝ, t ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [hn] with t ht
      rw [h_msum_fourier a ha h hh (-t) (neg_ne_zero.mpr ht), norm_mul, mul_pow,
        h_kernel_sinc_square h (-t) (neg_ne_zero.mpr ht), neg_neg]
      have hs : Real.pi * (-t) * h = -(Real.pi * h * t) := by ring
      rw [hs, Real.sinc_neg]
      field_simp
    refine ⟨(hF.comp_neg.div_const (h ^ 2)).congr heval, ?_⟩
    rw [← integral_congr_ae heval, integral_div]
    have href := integral_neg_eq_self (fun t : ℝ => ‖𝓕 (fun x : ℝ => msum a x h) t‖ ^ 2)
    rw [href, he]
  have h_continuous_gallagher (a : ℕ → ℂ)
      (ha : Summable (fun n => ‖a n‖)) (h : ℝ) (hh : 0 < h) :
      Integrable (fun x : ℝ => ‖msum a x h‖ ^ 2) ∧
        (∫ α in (0 : ℝ)..(1 / (2 * h)), ‖fseries a α‖ ^ 2) ≤
          (Real.pi ^ 2 / 4) * ((∫ x : ℝ, ‖msum a x h‖ ^ 2) / h ^ 2) := by
    have hi := h_msum_square_integrable a ha h hh
    refine ⟨hi, ?_⟩
    obtain ⟨hw, he⟩ := h_moving_plancherel a ha h hh hi
    have hc := (h_fseries_continuous a ha).norm.pow 2
    have hsc : Continuous (fun α : ℝ =>
        Real.sinc (Real.pi * h * α) ^ 2 * ‖fseries a α‖ ^ 2) :=
      ((Real.continuous_sinc.comp (by fun_prop)).pow 2).mul hc
    have hb : (0 : ℝ) ≤ 1 / (2 * h) := by positivity
    have hpt (α : ℝ) (hα : α ∈ Icc 0 (1 / (2 * h))) :
        ‖fseries a α‖ ^ 2 ≤ (Real.pi ^ 2 / 4) *
          (Real.sinc (Real.pi * h * α) ^ 2 * ‖fseries a α‖ ^ 2) := by
      have hs := mul_le_mul_of_nonneg_right (h_sinc_square_comparison hh hα)
        (sq_nonneg ‖fseries a α‖)
      simpa only [one_mul, mul_assoc] using hs
    have hl := intervalIntegral.integral_mono_on hb
      (hc.intervalIntegrable (μ := volume) _ _)
      ((hsc.const_mul (Real.pi ^ 2 / 4)).intervalIntegrable (μ := volume) _ _) hpt
    rw [intervalIntegral.integral_const_mul] at hl
    have hall := setIntegral_le_integral hw (Eventually.of_forall fun α =>
      mul_nonneg (sq_nonneg _) (sq_nonneg _)) (s := Ioc 0 (1 / (2 * h)))
    rw [← intervalIntegral.integral_of_le hb] at hall
    exact hl.trans (by rw [← he]; exact mul_le_mul_of_nonneg_left hall (by positivity))
  have h_coeffs_summable (N : ℕ) (hN : 2 ≤ N) :
      Summable (fun n => ‖coeffs N n‖) := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hr : Real.exp (-(1 / (N : ℝ))) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hN0))
    simpa [coeffs, tm, eAdd] using summable_norm_tm (Real.exp_pos _).le hr 0
  have h_fseries_eq (N : ℕ) (hN : 2 ≤ N) (α : ℝ) :
      fseries (coeffs N) α =
        PsiGen (Real.exp (-(1 / (N : ℝ)))) α -
          IGen (Real.exp (-(1 / (N : ℝ)))) α := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    simpa only [fseries, coeffs, tm] using (psi_sub_I (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (one_div_pos.mpr hN0))) α).symm
  have h_coefficients_eq_real (N n : ℕ) :
      coeffs N n = ((Real.exp (-(n : ℝ) / N) * cfr n : ℝ) : ℂ) := by
    have he : Real.exp (-(n : ℝ) / N) = Real.exp (-(1 / (N : ℝ))) ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have hc : cf n = (cfr n : ℂ) := by
      unfold cf cfr
      push_cast
      split_ifs <;> simp
    dsimp only [coeffs]
    rw [hc, he]
    push_cast
    ring
  have h_weighted_prefix_nonpos (N : ℕ) {u : ℝ} (hu : u ≤ 0) :
      weightedPrefix N u = 0 := by
    simp [weightedPrefix, Nat.floor_of_nonpos hu, cfr]
  have h_msum_eq_increment (N : ℕ) {x h : ℝ} (hx : 0 ≤ x) (hh : 0 ≤ h) :
      msum (coeffs N) x h = (weightedIncrement N x h : ℂ) := by
    classical
    rw [weighted_increment_eq_sum N hh]
    push_cast
    have he (n : ℕ) : x < (n : ℝ) ∧ (n : ℝ) ≤ x + h ↔
        n ∈ Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊ := by
      rw [Finset.mem_Ioc, Nat.floor_lt hx, Nat.le_floor_iff (by linarith : 0 ≤ x + h)]
    dsimp only [msum]
    rw [tsum_eq_sum (s := Finset.Ioc ⌊x⌋₊ ⌊x + h⌋₊) (fun n hn => by
      rw [if_neg (by simpa only [he] using hn)] )]
    apply sum_congr rfl
    intro n hn
    rw [if_pos ((he n).mpr hn), h_coefficients_eq_real]
    push_cast
    rfl
  have h_positive_mass_eq_I2 (N : ℕ) {h : ℝ} (hh : 0 ≤ h) :
      (∫ x : ℝ in Set.Ioi 0, ‖msum (coeffs N) x h‖ ^ 2) = I2 N h := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    change ‖msum (coeffs N) x h‖ ^ 2 = weightedIncrement N x h ^ 2
    rw [h_msum_eq_increment N hx.le hh, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h_msum_eq_prefix_nonpos (N : ℕ) {x h : ℝ} (hx : x ≤ 0) :
      msum (coeffs N) x h = (weightedPrefix N (x + h) : ℂ) := by
    classical
    dsimp only [msum]
    unfold weightedPrefix
    push_cast
    rw [tsum_eq_sum (s := Finset.Icc 0 ⌊x + h⌋₊) (fun n hn => by
      by_cases hn0 : n = 0
      · subst n
        simp [coeffs, cf]
      · have hu : ¬(n : ℝ) ≤ x + h := by
          intro hu
          apply hn
          exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_floor_iff' hn0).mpr hu⟩
        exact if_neg (fun hw => hu hw.2))]
    apply sum_congr rfl
    intro n hn
    by_cases hn0 : n = 0
    · subst n
      simp [coeffs, cf, cfr]
    · have hlo : x < (n : ℝ) :=
        lt_of_le_of_lt hx (by exact_mod_cast Nat.pos_of_ne_zero hn0)
      have hup : (n : ℝ) ≤ x + h := (Nat.le_floor_iff' hn0).mp (Finset.mem_Icc.mp hn).2
      rw [if_pos ⟨hlo, hup⟩, h_coefficients_eq_real]
      push_cast
      rfl
  have h_negative_mass_eq_I1 (N : ℕ) (hN : 2 ≤ N) (h : ℝ)
      (hh : 1 ≤ h) (hhN : h ≤ N) :
      (∫ x : ℝ in Set.Iic 0, ‖msum (coeffs N) x h‖ ^ 2) = I1 N h := by
    have hs : Set.Icc (-h) 0 ⊆ Set.Iic (0 : ℝ) := fun _ hx => hx.2
    have he := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
      (f := fun x : ℝ => ‖msum (coeffs N) x h‖ ^ 2) measurableSet_Iic hs (by
        intro x hx
        have hx0 : x ≤ 0 := hx.1
        have hxu : x + h ≤ 0 := by
          have hxnot := hx.2
          simp only [Set.mem_Icc, not_and_or, not_le] at hxnot
          rcases hxnot with hxlo | hxhi <;> linarith
        change ‖msum (coeffs N) x h‖ ^ 2 = 0
        rw [h_msum_eq_prefix_nonpos N hx0, h_weighted_prefix_nonpos N hxu]
        simp)
    calc (∫ x : ℝ in Set.Iic 0, ‖msum (coeffs N) x h‖ ^ 2)
        = ∫ x : ℝ in Set.Icc (-h) 0, ‖msum (coeffs N) x h‖ ^ 2 := he
      _ = ∫ x : ℝ in Set.Icc (-h) 0, weightedPrefix N (x + h) ^ 2 := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro x hx
        change ‖msum (coeffs N) x h‖ ^ 2 = weightedPrefix N (x + h) ^ 2
        rw [h_msum_eq_prefix_nonpos N hx.2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ = ∫ x in (-h)..(0 : ℝ), weightedPrefix N (x + h) ^ 2 := by
        rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by linarith : -h ≤ 0)]
      _ = I1 N h := by
        have hc := intervalIntegral.integral_comp_add_right
          (f := fun t : ℝ => weightedPrefix N t ^ 2) (a := -h) (b := 0) h
        simpa only [neg_add_cancel, zero_add, I1] using hc
  have h_moving_mass_split (N : ℕ) (hN : 2 ≤ N) (h : ℝ)
      (hh : 1 ≤ h) (hhN : h ≤ N) :
      (∫ x : ℝ, ‖msum (coeffs N) x h‖ ^ 2) = I1 N h + I2 N h := by
    have hi := h_msum_square_integrable (coeffs N) (h_coeffs_summable N hN) h (by linarith)
    have hs := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic hi
    rw [Set.compl_Iic, h_negative_mass_eq_I1 N hN h hh hhN,
      h_positive_mass_eq_I2 N (by linarith)] at hs
    exact hs.symm
  apply GallagherReduction124.gallagher_of_fourier
  refine ⟨Real.pi ^ 2 / 4, by positivity, ?_⟩
  intro N hN h hh hhN
  have hb := (h_continuous_gallagher (coeffs N) (h_coeffs_summable N hN) h (by linarith)).2
  rw [h_moving_mass_split N hN h hh hhN] at hb
  have hfun : fseries (coeffs N) =
      fun α => PsiGen (Real.exp (-(1 / (N : ℝ)))) α -
        IGen (Real.exp (-(1 / (N : ℝ)))) α := by
    funext α
    exact h_fseries_eq N hN α
  rw [hfun] at hb
  simpa only [GSInputs.W] using hb

/-- LEAF. P0051 page 20, last line of the proof of Theorem 6.
Insert eqs. 83 and 85 in Theorem 2 and sum the geometric tails and Fourier layers.
The existing BHMSTheorem6E records the norm consequence of the majorant bound. -/
theorem error_from_variances (hG : GrosswaldPsiTheta) (hJ : GSFullVariance)
    (hW : GSGallagherVarianceBound) : GSCor2.BHMSTheorem6E := by
  exact error_of_variance_inputs hG hJ hW

/-- Corollary 2 eq. 34, page 6, assembled from its leaves with no sorry here.
CONDITIONAL ON the cited analytic leaves. This is not an unconditional proof. -/
theorem gs_corollary2_assembled : 1 / 2 ≤ Theta → Theta < 3 / 4 → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ,
    N₀ ≤ N → ‖((∑ n ∈ range (N + 1), G n : ℝ) : ℂ) - (N : ℂ) ^ 2 / 2
      + 2 * zeroSum (fun ρ => if 1 / 2 ≤ ρ.re then (N : ℂ) ^ (ρ + 1) / (ρ * (ρ + 1)) else 0)‖
      ≤ ε * (N : ℝ) ^ ((3 : ℝ) / 2) := by
  exact GSCor2.gs_corollary2_of_bhms
    (error_from_variances grosswald_82 (full_variance_85 grosswald_82 bhms_84) gallagher_19)

example : type_of% gs_corollary2 := gs_corollary2_assembled

end LeanLab.GoldbachAverage.Decomp82
