/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.Lemma3Geometry786
import LeanLab.Song2020.Lemma3MinorArcs786
import LeanLab.Zhan1991.SingIntTailProof1122d
import Mathlib.Analysis.SpecialFunctions.Log.Sum

namespace LeanLab.Song2020.Lemma3WeightedGeometry786

open LeanLab.Zhan1991

noncomputable section

/-- Song page 3, Lemma 3. The total logarithmic deviation from the target on the
closed window is at most a constant times its radius. -/
theorem window_log_deviation786 (n : ℕ) (hn : 4 ≤ n) (y : ℝ)
    (hy : 1 ≤ y) (hy3 : y ≤ (n : ℝ) / 3) :
    ∑ m ∈ Finset.Icc ⌈(n : ℝ) / 3 - y⌉₊ ⌊(n : ℝ) / 3 + y⌋₊,
      (Real.log n - Real.log m) ≤ (3 * Real.log 4 + 24) * y := by
  let s := Finset.Icc ⌈(n : ℝ) / 3 - y⌉₊ ⌊(n : ℝ) / 3 + y⌋₊
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hsupper (m : ℕ) (hm : m ∈ s) : m ≤ n := by
    have hu := (Finset.mem_Icc.mp hm).2
    have huf := (Nat.le_floor_iff (by positivity : 0 ≤ (n : ℝ) / 3 + y)).mp hu
    exact_mod_cast (show (m : ℝ) ≤ n by linarith)
  have hD0 (m : ℕ) (hm : m ≤ n) : 0 ≤ Real.log (n : ℝ) - Real.log m := by
    rcases m.eq_zero_or_pos with rfl | hm0
    · simp only [Nat.cast_zero, Real.log_zero, sub_zero]
      exact Real.log_nonneg (by linarith)
    exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hm))
  change (∑ m ∈ s, (Real.log n - Real.log m)) ≤ _
  by_cases h : y ≤ (n : ℝ) / 12
  · have hs (m : ℕ) (hm : m ∈ s) : Real.log (n : ℝ) - Real.log m ≤ Real.log 4 := by
      have hl := (Finset.mem_Icc.mp hm).1
      have hm4 := (Nat.ceil_le.mp hl)
      have hb := Real.log_le_log (by positivity : 0 < (n : ℝ) / 4)
        (show (n : ℝ) / 4 ≤ m by linarith)
      rw [Real.log_div hn0.ne' (by norm_num)] at hb
      linarith
    have hsCard : (s.card : ℝ) ≤ 3 * y := (sitail_card n (by linarith)).trans (by linarith)
    calc
      _ ≤ ∑ _m ∈ s, Real.log 4 := Finset.sum_le_sum hs
      _ = (s.card : ℝ) * Real.log 4 := by simp
      _ ≤ 3 * y * Real.log 4 := mul_le_mul_of_nonneg_right hsCard (Real.log_nonneg (by norm_num))
      _ ≤ _ := by linarith
  · have hss : s ⊆ Finset.Icc 0 n := fun m hm =>
      Finset.mem_Icc.mpr ⟨Nat.zero_le m, hsupper m hm⟩
    have hzero : 0 ∉ Finset.Ioc 0 n := by simp
    have hIcc : Finset.Icc 0 n = insert 0 (Finset.Ioc 0 n) := by
      ext m
      simp only [Finset.mem_Icc, Nat.zero_le, true_and, Finset.mem_insert, Finset.mem_Ioc]
      omega
    calc
      _ ≤ ∑ m ∈ Finset.Icc 0 n, (Real.log (n : ℝ) - Real.log m) :=
        Finset.sum_le_sum_of_subset_of_nonneg hss fun m hm _ => hD0 m (Finset.mem_Icc.mp hm).2
      _ = Real.log (n : ℝ) + ((n : ℝ) * Real.log n - ∑ m ∈ Finset.Ioc 0 n, Real.log m) := by
        rw [hIcc, Finset.sum_insert hzero, Finset.sum_sub_distrib]
        simp
      _ ≤ Real.log (n : ℝ) + n := by linarith [Real.le_sum_log_nat (N := n)]
      _ ≤ 24 * y := by linarith [Real.log_le_sub_one_of_pos hn0]
      _ ≤ _ := by nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]

/-- Song page 3, Lemma 3. For three entries above the square root, the inverse
log weight differs from the constant model by the sum of the log deviations. -/
theorem inverse_log_product_error786 (L x₁ x₂ x₃ : ℝ) (hL : 0 < L)
    (h₁ : L / 2 ≤ x₁) (h₂ : L / 2 ≤ x₂) (h₃ : L / 2 ≤ x₃)
    (b₁ : x₁ ≤ L) (b₂ : x₂ ≤ L) (b₃ : x₃ ≤ L) :
    |1 / (x₁ * x₂ * x₃) - 1 / L ^ 3| ≤
      8 * ((L - x₁) + (L - x₂) + (L - x₃)) / L ^ 4 := by
  have h₁0 : 0 < x₁ := by linarith
  have h₂0 : 0 < x₂ := by linarith
  have h₃0 : 0 < x₃ := by linarith
  have hp0 : 0 < x₁ * x₂ * x₃ := by positivity
  have hlow : L ^ 3 / 8 ≤ x₁ * x₂ * x₃ := by
    calc
      _ = (L / 2) * (L / 2) * (L / 2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul h₁ h₂ (by positivity) h₁0.le) h₃
        (by positivity) (by positivity)
  have hup : x₁ * x₂ * x₃ ≤ L ^ 3 := by
    calc
      _ ≤ L * L * L := mul_le_mul (mul_le_mul b₁ b₂ h₂0.le hL.le) b₃ h₃0.le (by positivity)
      _ = _ := by ring
  have hsum0 : 0 ≤ (L - x₁) + (L - x₂) + (L - x₃) := by linarith
  have hdiff : L ^ 3 - x₁ * x₂ * x₃ ≤
      L ^ 2 * ((L - x₁) + (L - x₂) + (L - x₃)) := by
    calc
      _ = L ^ 2 * (L - x₁) + (x₁ * L) * (L - x₂) + (x₁ * x₂) * (L - x₃) := by ring
      _ ≤ L ^ 2 * (L - x₁) + L ^ 2 * (L - x₂) + L ^ 2 * (L - x₃) := by
        have h₁L : x₁ * L ≤ L ^ 2 := by
          simpa [pow_two] using mul_le_mul_of_nonneg_right b₁ hL.le
        have h₁₂ : x₁ * x₂ ≤ L ^ 2 := by
          simpa [pow_two] using mul_le_mul b₁ b₂ h₂0.le hL.le
        exact add_le_add
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁L (sub_nonneg.mpr b₂)))
          (mul_le_mul_of_nonneg_right h₁₂ (sub_nonneg.mpr b₃))
      _ = _ := by ring
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hup)),
    div_sub_div _ _ hp0.ne' (by positivity : L ^ 3 ≠ 0)]
  calc
    _ ≤ (L ^ 2 * ((L - x₁) + (L - x₂) + (L - x₃))) /
        ((x₁ * x₂ * x₃) * L ^ 3) := div_le_div_of_nonneg_right (by simpa using hdiff) (by positivity)
    _ ≤ (L ^ 2 * ((L - x₁) + (L - x₂) + (L - x₃))) / ((L ^ 3 / 8) * L ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right hlow (by positivity))
    _ = _ := by field_simp

/-- Song page 3, Lemma 3. Fixing one coordinate leaves at most one completion
for each choice of a second coordinate. This bounds the sum of the three
marginal errors on the lattice triples. -/
theorem window_triples_marginal_bound786 (s : Finset ℕ) (n : ℕ) (f : ℕ → ℝ)
    (hf : ∀ m ∈ s, 0 ≤ f m) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
      if i + j + k = n then f i + f j + f k else 0) ≤
      3 * (s.card : ℝ) * ∑ i ∈ s, f i := by
  have hsingle (i j : ℕ) (hi : i ∈ s) :
      (∑ k ∈ s, if i + j + k = n then f i else 0) ≤ f i := by
    rw [← Finset.sum_filter]
    have hc : (s.filter fun k => i + j + k = n).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => by
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        omega
    rw [Finset.sum_const, nsmul_eq_mul]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (_ : ℝ) ≤ 1 by exact_mod_cast hc) (hf i hi)
  have hfirst :
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, if i + j + k = n then f i else 0) ≤
        (s.card : ℝ) * ∑ i ∈ s, f i := by
    calc
      _ ≤ ∑ i ∈ s, ∑ _j ∈ s, f i :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j _ => hsingle i j hi
      _ = _ := by simp [Finset.mul_sum]
  have hsecond :
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, if i + j + k = n then f j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, if i + j + k = n then f i else 0 := by
    rw [Finset.sum_comm]
    simp only [add_comm]
  have hthird :
      (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, if i + j + k = n then f k else 0) =
        ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, if i + j + k = n then f i else 0 := by
    trans ∑ i ∈ s, ∑ k ∈ s, ∑ j ∈ s, if i + j + k = n then f k else 0
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => if_congr (by omega) rfl rfl
  have hsplit (i j k : ℕ) :
      (if i + j + k = n then f i + f j + f k else 0) =
        (if i + j + k = n then f i else 0) +
        (if i + j + k = n then f j else 0) +
        (if i + j + k = n then f k else 0) := by
    split_ifs <;> simp
  simp only [hsplit, Finset.sum_add_distrib, hsecond, hthird]
  linarith

/-- Song page 3, Lemma 3. The constant logarithm model for the weighted lattice
count has fourth-logarithm error on the entire seven-eighths window range. -/
theorem weighted_lattice_uniform786 : ∃ K : ℝ, ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ y : ℝ,
    (n : ℝ) ^ ((7 : ℝ) / 8) ≤ y → y ≤ (n : ℝ) / 3 →
    |weightedTriples n y - 3 * y ^ 2 / Real.log (n : ℝ) ^ 3| ≤
      K * (y ^ 2 / Real.log (n : ℝ) ^ 4) := by
  obtain ⟨C, hC⟩ := Lemma3Geometry786.windowTriples_count_to_third786
  obtain ⟨N₀, hN₀⟩ := Lemma3MinorArcs786.seven_eighths_log_budget786 0 0
  let D := 3 * Real.log 4 + 24
  let E := 2 / Real.log 2 ^ 3
  have hd0 : 0 ≤ D := by dsimp [D]; nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he0 : 0 ≤ E := by positivity
  refine ⟨72 * D + 18 * E + |C|, max 4 N₀, fun n hn y hy hy3 => ?_⟩
  obtain ⟨_, hL1, _, _, hrootbudget⟩ := hN₀ n ((le_max_right 4 N₀).trans hn)
  have hn4 : 4 ≤ n := (le_max_left 4 N₀).trans hn
  have hn4R : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hn0 : (0 : ℝ) < n := by linarith
  have hroot1 : 1 ≤ Real.sqrt (n : ℝ) := (Real.le_sqrt (by norm_num) (by linarith)).mpr
    (by linarith)
  have hy1 : 1 ≤ y := (Real.one_le_rpow (by linarith : (1 : ℝ) ≤ n)
    (by norm_num : (0 : ℝ) ≤ 7 / 8)).trans hy
  let L := Real.log (n : ℝ)
  let P := 1 / L ^ 3
  let s := Finset.Icc ⌈(n : ℝ) / 3 - y⌉₊ ⌊(n : ℝ) / 3 + y⌋₊
  let f (m : ℕ) := 8 * (L - Real.log m) / L ^ 4 +
    if (m : ℝ) < Real.sqrt (n : ℝ) then E else 0
  have hL0 : 0 < L := by linarith
  have hsupper (m : ℕ) (hm : m ∈ s) : (m : ℝ) ≤ n := by
    have hu := (Finset.mem_Icc.mp hm).2
    have huf := (Nat.le_floor_iff (by positivity : 0 ≤ (n : ℝ) / 3 + y)).mp hu
    linarith
  have hD0 (m : ℕ) (hm : m ∈ s) : 0 ≤ L - Real.log m := by
    rcases m.eq_zero_or_pos with rfl | hm0
    · simpa [L] using hL0.le
    exact sub_nonneg.mpr (Real.log_le_log (by positivity) (hsupper m hm))
  have hf (m : ℕ) (hm : m ∈ s) : 0 ≤ f m := by
    dsimp [f]
    exact add_nonneg (div_nonneg (mul_nonneg (by norm_num) (hD0 m hm)) (by positivity))
      (by split_ifs <;> positivity)
  have hlower (m : ℕ) (hm : Real.sqrt (n : ℝ) ≤ m) : L / 2 ≤ Real.log m := by
    have hh := Real.log_le_log (Real.sqrt_pos.2 hn0) hm
    rw [Real.log_sqrt hn0.le] at hh
    linarith
  have hp0 : 0 ≤ P := by positivity
  have hpmax : P ≤ 1 / Real.log 2 ^ 3 :=
    one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hlog2.le
        (Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ n)) 3)
  have hweight (i j k : ℕ) :
      0 ≤ 1 / (Real.log i * Real.log j * Real.log k) ∧
      1 / (Real.log i * Real.log j * Real.log k) ≤ 1 / Real.log 2 ^ 3 := by
    by_cases hi : 2 ≤ i
    · by_cases hj : 2 ≤ j
      · by_cases hk : 2 ≤ k
        · have hle (m : ℕ) (hm : 2 ≤ m) : Real.log 2 ≤ Real.log (m : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast hm)
          have hmul : Real.log 2 ^ 3 ≤ Real.log i * Real.log j * Real.log k := by
            rw [pow_succ, pow_two]
            exact mul_le_mul (mul_le_mul (hle i hi) (hle j hj) hlog2.le
              (hlog2.le.trans (hle i hi))) (hle k hk) hlog2.le
              (mul_nonneg (hlog2.le.trans (hle i hi)) (hlog2.le.trans (hle j hj)))
          exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) hmul⟩
        · interval_cases k <;> simp [hlog2.le]
      · interval_cases j <;> simp [hlog2.le]
    · interval_cases i <;> simp [hlog2.le]
  have hpoint (i j k : ℕ) (hi : i ∈ s) (hj : j ∈ s) (hk : k ∈ s) :
      |1 / (Real.log i * Real.log j * Real.log k) - P| ≤ f i + f j + f k := by
    by_cases hall : Real.sqrt (n : ℝ) ≤ i ∧ Real.sqrt (n : ℝ) ≤ j ∧ Real.sqrt (n : ℝ) ≤ k
    · have hlarge := inverse_log_product_error786 L (Real.log i) (Real.log j) (Real.log k)
        hL0 (hlower i hall.1) (hlower j hall.2.1) (hlower k hall.2.2)
        (sub_nonneg.mp (hD0 i hi)) (sub_nonneg.mp (hD0 j hj)) (sub_nonneg.mp (hD0 k hk))
      simp only [f, not_lt.mpr hall.1, not_lt.mpr hall.2.1, not_lt.mpr hall.2.2,
        ite_false, add_zero]
      convert hlarge using 1
      ring
    · have hcharge (m : ℕ) (hm : m ∈ s) (hsmall : (m : ℝ) < Real.sqrt (n : ℝ)) : E ≤ f m := by
        simp only [f, hsmall, ite_true, le_add_iff_nonneg_left]
        exact div_nonneg (mul_nonneg (by norm_num) (hD0 m hm)) (by positivity)
      have hh : E ≤ f i + f j + f k := by
        push Not at hall
        by_cases hsmall : (i : ℝ) < Real.sqrt (n : ℝ)
        · linarith [hcharge i hi hsmall, hf j hj, hf k hk]
        by_cases hsmall' : (j : ℝ) < Real.sqrt (n : ℝ)
        · linarith [hcharge j hj hsmall', hf i hi, hf k hk]
        · linarith [hcharge k hk (hall (not_lt.mp hsmall) (not_lt.mp hsmall')), hf i hi, hf j hj]
      obtain ⟨hw0, hwU⟩ := hweight i j k
      have hEbound : 1 / Real.log 2 ^ 3 ≤ E := by
        dsimp [E]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans hh
  have hcut :
      (∑ m ∈ s, if (m : ℝ) < Real.sqrt (n : ℝ) then E else 0) ≤
        2 * E * Real.sqrt (n : ℝ) := by
    let r := ⌈Real.sqrt (n : ℝ)⌉₊
    have hsub : s.filter (fun m : ℕ => (m : ℝ) < Real.sqrt (n : ℝ)) ⊆ Finset.range r := by
      intro m hm
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (Finset.mem_filter.mp hm).2)
    have hcard : ((s.filter (fun m : ℕ => (m : ℝ) < Real.sqrt (n : ℝ))).card : ℝ) ≤ r :=
      by exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range r)
    have hr : (r : ℝ) < Real.sqrt (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [← Finset.sum_filter]
    calc
      _ = ((s.filter (fun m : ℕ => (m : ℝ) < Real.sqrt (n : ℝ))).card : ℝ) * E := by simp
      _ ≤ (r : ℝ) * E := mul_le_mul_of_nonneg_right hcard he0
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ 2 * Real.sqrt n by linarith) he0]
  have hrpow : Real.sqrt (n : ℝ) * L ^ 4 ≤ y := hrootbudget.trans hy
  have hsum : (∑ m ∈ s, f m) ≤ (8 * D + 2 * E) * (y / L ^ 4) := by
    have hd := window_log_deviation786 n hn4 y hy1 hy3
    change ∑ m ∈ s, (L - Real.log m) ≤ D * y at hd
    simp only [f, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    calc
      _ ≤ 8 * (D * y) / L ^ 4 + 2 * E * Real.sqrt (n : ℝ) :=
        add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num))
          (by positivity)) hcut
      _ ≤ 8 * (D * y) / L ^ 4 + 2 * E * (y / L ^ 4) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr hrpow)
          (show 0 ≤ 2 * E by positivity))
      _ = _ := by ring
  have hweighted :
      |weightedTriples n y - windowTriples n y * P| ≤
        (72 * D + 18 * E) * (y ^ 2 / L ^ 4) := by
    have heq : weightedTriples n y - windowTriples n y * P =
        ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
          if i + j + k = n then 1 / (Real.log i * Real.log j * Real.log k) - P else 0 := by
      unfold weightedTriples windowTriples
      simp only [s, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    rw [heq]
    have hsCard : (s.card : ℝ) ≤ 3 * y := (sitail_card n (by linarith)).trans (by linarith)
    calc
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s,
          |if i + j + k = n then 1 / (Real.log i * Real.log j * Real.log k) - P else 0| := by
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
            Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, if i + j + k = n then f i + f j + f k else 0 := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj =>
          Finset.sum_le_sum fun k hk => ?_
        split_ifs
        · exact hpoint i j k hi hj hk
        · exact (abs_zero : |(0 : ℝ)| = 0).le
      _ ≤ 3 * (s.card : ℝ) * ∑ m ∈ s, f m := window_triples_marginal_bound786 s n f hf
      _ ≤ (3 * (3 * y)) * ((8 * D + 2 * E) * (y / L ^ 4)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsCard (by norm_num)) hsum
          (Finset.sum_nonneg hf) (by positivity)
      _ = _ := by ring
  have hcount := (hC n y hy1 hy3).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
  have hLy : L ≤ y := by
    calc
      L = L * 1 := by ring
      _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) hL0.le
      _ = L ^ 4 := by ring
      _ ≤ _ := (le_mul_of_one_le_left (by positivity) hroot1).trans hrpow
  have hcubic : |windowTriples n y * P - 3 * y ^ 2 / L ^ 3| ≤ |C| * (y ^ 2 / L ^ 4) := by
    rw [show windowTriples n y * P - 3 * y ^ 2 / L ^ 3 =
      (windowTriples n y - 3 * y ^ 2) * P by dsimp [P]; ring, abs_mul, abs_of_nonneg hp0]
    calc
      _ ≤ (|C| * y) * P := mul_le_mul_of_nonneg_right hcount hp0
      _ ≤ _ := by
        dsimp [P]
        rw [show |C| * y * (1 / L ^ 3) = |C| * (y * L / L ^ 4) by field_simp]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hLy (zero_le_one.trans hy1)]) (by positivity))
          (abs_nonneg C)
  exact (abs_sub_le (weightedTriples n y) (windowTriples n y * P) (3 * y ^ 2 / L ^ 3)).trans
    ((add_le_add hweighted hcubic).trans_eq (by ring))

end

end LeanLab.Song2020.Lemma3WeightedGeometry786
