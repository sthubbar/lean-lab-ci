/-
P0088 page 15, the prime powers term `leaf_weight_removal_prime_powers` of S5-KG1 p2, split into the
pointwise support and size of the coefficient, the count of prime powers with exponent at least two
in a window t < m^2 at most t + u, and the final power saving. burst-20261210 S6.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_prime_weight_remainder_parts

namespace LeanLab.KumchevLiu2007.BlockSplit628.S6PrimePowers

open LeanLab.KumchevLiu2007.BlockSplit628
open LeanLab.KumchevLiu2007.BlockSplit628.S5WeightRemoval
open Real MeasureTheory Task556a Filter Asymptotics
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- LEAF: P0088 page 15, the coefficient of the prime powers term has size at most one, since
Lambda m is at most log m and chi has norm at most one, and is supported on the prime powers p^k with
k at least two. Class EASY. -/
theorem leaf_pp_coeff_support {q : ℕ} (χ : DirichletCharacter ℂ q) (m : ℕ) :
    ‖(if m.Prime then (0 : ℂ) else
        -(χ m * ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ)))‖ ≤ 1 ∧
    ((if m.Prime then (0 : ℂ) else
        -(χ m * ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ))) ≠ 0 →
      ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k) := by
  by_cases hm : m.Prime
  · simp [hm]
  · simp only [hm, ite_false]
    have hΛ : ArithmeticFunction.vonMangoldt m ≤ Real.log m := ArithmeticFunction.vonMangoldt_le_log
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt m := ArithmeticFunction.vonMangoldt_nonneg
    constructor
    · rw [norm_neg, norm_mul]
      have h1 : ‖χ m‖ ≤ 1 := DirichletCharacter.norm_le_one χ m
      have h2 : ‖((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hΛ0 (Real.log_natCast_nonneg m))]
        exact div_le_one_of_le₀ hΛ (Real.log_natCast_nonneg m)
      calc ‖χ m‖ * ‖((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ)‖
          ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · intro h
      have hne : ArithmeticFunction.vonMangoldt m ≠ 0 := by
        intro h0
        apply h
        simp [h0]
      rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hne
      obtain ⟨p, k, hp, hk, hpk⟩ := hne
      have hp' : p.Prime := Nat.prime_iff.mpr hp
      refine ⟨p, k, hp', ?_, hpk.symm⟩
      by_contra hk2
      have hk1 : k = 1 := by omega
      subst hk1
      apply hm
      rw [← hpk, pow_one]
      exact hp'

theorem pp_pow_sub (e : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ (e + 1) + (b - a) * a ^ e ≤ b ^ (e + 1) := by
  induction e with
  | zero => simp
  | succ n ih =>
    have hb : 0 ≤ b := ha.trans hab
    have h1 : 0 ≤ (b - a) := by linarith
    have h2 : 0 ≤ a ^ n := pow_nonneg ha n
    have h3 : 0 ≤ a ^ (n + 1) := pow_nonneg ha _
    calc a ^ (n + 1 + 1) + (b - a) * a ^ (n + 1)
        ≤ b * (a ^ (n + 1) + (b - a) * a ^ n) := by
          have : 0 ≤ b * ((b - a) * a ^ n) := by positivity
          have e1 : b * (a ^ (n + 1) + (b - a) * a ^ n) =
              a ^ (n + 1 + 1) + (b - a) * a ^ (n + 1) + b * ((b - a) * a ^ n) := by ring
          linarith
      _ ≤ b * b ^ (n + 1) := mul_le_mul_of_nonneg_left ih hb
      _ = b ^ (n + 1 + 1) := by ring

theorem pp_sep_count (N : Finset ℕ) (e : ℕ) (δ t u : ℝ) (hδ : 0 < δ) (hu : 0 ≤ u)
    (h : ∀ n ∈ N, δ ≤ (n : ℝ) ^ e ∧ t < (n : ℝ) ^ (e + 1) ∧ (n : ℝ) ^ (e + 1) ≤ t + u) :
    (N.card : ℝ) ≤ 1 + u / δ := by
  rcases N.eq_empty_or_nonempty with hN | hN
  · subst hN
    have : 0 ≤ u / δ := div_nonneg hu hδ.le
    simp; linarith
  · set a := N.min' hN with ha
    set b := N.max' hN with hb
    have haN : a ∈ N := Finset.min'_mem N hN
    have hbN : b ∈ N := Finset.max'_mem N hN
    have hab : a ≤ b := Finset.min'_le_max' N hN
    have hsub : N ⊆ Finset.Icc a b := fun n hn =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le N n hn, Finset.le_max' N n hn⟩
    have hcard : N.card ≤ b + 1 - a := by
      have := Finset.card_le_card hsub
      simpa using this
    have hcard' : (N.card : ℝ) ≤ (b : ℝ) - a + 1 := by
      have : (N.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have h1 := h a haN
    have h2 := h b hbN
    have hp := pp_pow_sub e (Nat.cast_nonneg a) hab'
    have hmul : ((b : ℝ) - a) * δ ≤ u := by
      have : ((b : ℝ) - a) * δ ≤ ((b : ℝ) - a) * (a : ℝ) ^ e :=
        mul_le_mul_of_nonneg_left h1.1 (by linarith)
      linarith [h1.2.1, h2.2.2]
    have : (b : ℝ) - a ≤ u / δ := by rw [le_div_iff₀ hδ]; exact hmul
    linarith

theorem pp_count_pow (Y t u : ℝ) (hY : 1 ≤ Y) (ht : Y / 4 ≤ t) (hu : 0 ≤ u)
    (j k : ℕ) (hj : 2 ≤ j) (hjk : j ≤ k) :
    (((squareWindow Y).filter (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
        ∃ n : ℕ, m = n ^ k)).card : ℝ) ≤ 1 + u / (Y ^ (1 - 1 / (2 * (j : ℝ))) / 4) := by
  have hYpos : 0 < Y := by linarith
  have hk0 : 0 < k := by omega
  obtain ⟨e, he⟩ : ∃ e : ℕ, 2 * k = e + 1 := ⟨2 * k - 1, by omega⟩
  set N := (Finset.range (⌊Real.sqrt Y⌋₊ + 1)).filter (fun n : ℕ =>
    ((n : ℝ) ^ k < Real.sqrt Y) ∧ t < (n : ℝ) ^ (e + 1) ∧ (n : ℝ) ^ (e + 1) ≤ t + u) with hN
  have hpow : ∀ n : ℕ, ((n ^ k : ℕ) : ℝ) ^ 2 = (n : ℝ) ^ (e + 1) := by
    intro n
    rw [← he, Nat.cast_pow, ← pow_mul, mul_comm]
  have hsub : ((squareWindow Y).filter (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
        ∃ n : ℕ, m = n ^ k)) ⊆ N.image (fun n => n ^ k) := by
    intro m hm
    rw [Finset.mem_filter, squareWindow, Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨⟨_, _, hhi⟩, ⟨htl, htr⟩, n, rfl⟩ := hm
    rw [Finset.mem_image]
    refine ⟨n, ?_, rfl⟩
    have hnk : n ≤ n ^ k := Nat.le_self_pow hk0.ne' n
    have hnk' : (n : ℝ) ^ k < Real.sqrt Y := by exact_mod_cast hhi
    have hnle : (n : ℝ) ≤ Real.sqrt Y := by
      have : (n : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by exact_mod_cast hnk
      push_cast at this
      linarith
    rw [hN, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.le_floor hnle), hnk', ?_, ?_⟩
    · rw [← hpow]; exact htl
    · rw [← hpow]; exact htr
  have hcardle : (((squareWindow Y).filter (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
        ∃ n : ℕ, m = n ^ k)).card : ℝ) ≤ (N.card : ℝ) := by
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    exact_mod_cast this
  refine hcardle.trans ?_
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
  set c : ℝ := Y ^ (1 / (2 * (j : ℝ))) with hc
  have hcpos : 0 < c := Real.rpow_pos_of_pos hYpos _
  have hδ : Y ^ (1 - 1 / (2 * (j : ℝ))) / 4 = Y / c / 4 := by
    rw [Real.rpow_sub hYpos, Real.rpow_one]
  rw [hδ]
  apply pp_sep_count N e _ t u (by positivity) hu
  intro n hn
  rw [hN, Finset.mem_filter] at hn
  obtain ⟨_, hnk', htl, htr⟩ := hn
  refine ⟨?_, htl, htr⟩
  have htpos : 0 < t := by linarith
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    simp at htl
    linarith
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnj : (n : ℝ) ^ j < Real.sqrt Y :=
    lt_of_le_of_lt (pow_le_pow_right₀ hn1' hjk) hnk'
  have hnc : (n : ℝ) < c := by
    refine lt_of_pow_lt_pow_left₀ j hcpos.le ?_
    have : c ^ j = Real.sqrt Y := by
      rw [hc, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le, Real.sqrt_eq_rpow]
      congr 1
      field_simp
    rw [this]; exact hnj
  have hnepos : 0 ≤ (n : ℝ) ^ e := by positivity
  rw [div_div, div_le_iff₀ (by positivity)]
  have h1 : (n : ℝ) ^ (e + 1) = (n : ℝ) ^ e * n := pow_succ _ _
  nlinarith [mul_le_mul_of_nonneg_left hnc.le hnepos]

/-- LEAF: P0088 page 15, at most u / Y^(3/4) plus a multiple of log Y prime powers p^k with k at
least two lie in a window t < m^2 at most t + u of the square window, for t between Y / 4 and Y. The
squares of primes are spaced at least Y^(1/4) apart near the square root of Y, and each higher
exponent contributes a negligible count. Class MEDIUM. -/
theorem leaf_pp_count :
    ∃ C Y0 : ℝ, 0 < C ∧ ∀ Y : ℝ, Y0 ≤ Y → ∀ t : ℝ, Y / 4 ≤ t → t ≤ Y → ∀ u : ℝ, 0 ≤ u →
      (((squareWindow Y).filter (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
          ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k)).card : ℝ) ≤
        C * (u / Y ^ (3 / 4 : ℝ) + Real.log Y) := by
  refine ⟨52, 5, by norm_num, fun Y hY t ht _ u hu => ?_⟩
  have hY1 : 1 ≤ Y := by linarith
  have hYpos : 0 < Y := by linarith
  have hlog1 : 1 ≤ Real.log Y := by
    rw [Real.le_log_iff_exp_le hYpos]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  set K := ⌊Real.log Y⌋₊ with hK
  let T : ℕ → Finset ℕ := fun k => (squareWindow Y).filter
    (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧ ∃ n : ℕ, m = n ^ k)
  have hsubset : (squareWindow Y).filter (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
      ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k) ⊆ T 2 ∪ (Finset.Icc 3 K).biUnion T := by
    intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hmS, hwin, p, k, hp, hk2, hmk⟩ := hm
    rw [Finset.mem_union]
    by_cases hk : k = 2
    · left
      subst hk
      exact Finset.mem_filter.mpr ⟨hmS, hwin, p, hmk⟩
    · right
      rw [Finset.mem_biUnion]
      refine ⟨k, ?_, Finset.mem_filter.mpr ⟨hmS, hwin, p, hmk⟩⟩
      rw [Finset.mem_Icc]
      refine ⟨by omega, ?_⟩
      apply Nat.le_floor
      have hmS' := hmS
      rw [squareWindow, Finset.mem_filter] at hmS'
      have hlt : (m : ℝ) < Real.sqrt Y := hmS'.2.2
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have h2k : (2 : ℝ) ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hp2 k
      have hmr : (m : ℝ) = (p : ℝ) ^ k := by rw [hmk]; push_cast; rfl
      have h3 : (2 : ℝ) ^ k < Real.sqrt Y := by rw [hmr] at hlt; linarith
      have h4 := Real.log_le_log (by positivity) h3.le
      rw [Real.log_pow, Real.log_sqrt hYpos.le] at h4
      have := Real.log_two_gt_d9
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
  have hcard := (Finset.card_le_card hsubset).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hcardR : (((squareWindow Y).filter (fun m : ℕ => (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧
      ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k)).card : ℝ) ≤
      ((T 2).card : ℝ) + ∑ k ∈ Finset.Icc 3 K, ((T k).card : ℝ) := by
    exact_mod_cast hcard
  have hT2 := pp_count_pow Y t u hY1 ht hu 2 2 le_rfl le_rfl
  rw [show (1 : ℝ) - 1 / (2 * ((2 : ℕ) : ℝ)) = 3 / 4 by norm_num] at hT2
  have hTk : ∀ k ∈ Finset.Icc 3 K, ((T k).card : ℝ) ≤ 1 + u / (Y ^ (5 / 6 : ℝ) / 4) := by
    intro k hk
    have := pp_count_pow Y t u hY1 ht hu 3 k (by norm_num) (Finset.mem_Icc.mp hk).1
    rw [show (1 : ℝ) - 1 / (2 * ((3 : ℕ) : ℝ)) = 5 / 6 by norm_num] at this
    exact this
  have hsum : ∑ k ∈ Finset.Icc 3 K, ((T k).card : ℝ) ≤
      (K : ℝ) * (1 + u / (Y ^ (5 / 6 : ℝ) / 4)) := by
    refine (Finset.sum_le_sum hTk).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
    have hnn : 0 ≤ 1 + u / (Y ^ (5 / 6 : ℝ) / 4) := by
      have : 0 ≤ u / (Y ^ (5 / 6 : ℝ) / 4) :=
        div_nonneg hu (div_nonneg (Real.rpow_nonneg hYpos.le _) (by norm_num))
      linarith
    apply mul_le_mul_of_nonneg_right _ hnn
    have : K + 1 - 3 ≤ K := by omega
    exact_mod_cast this
  have hKle : (K : ℝ) ≤ Real.log Y := Nat.floor_le (by linarith)
  -- arithmetic
  set w := Y ^ (3 / 4 : ℝ) with hw
  set z := Y ^ (1 / 12 : ℝ) with hz
  have hwpos : 0 < w := Real.rpow_pos_of_pos hYpos _
  have hzpos : 0 < z := Real.rpow_pos_of_pos hYpos _
  have hY56 : Y ^ (5 / 6 : ℝ) = w * z := by
    rw [hw, hz, ← Real.rpow_add hYpos]; norm_num
  have hlogz : Real.log Y ≤ 12 * z := by
    have := Real.log_le_rpow_div hYpos.le (by norm_num : (0 : ℝ) < 1 / 12)
    rw [div_div_eq_mul_div, div_one] at this
    linarith
  rw [hY56] at hsum
  set a := u / w with ha
  have ha0 : 0 ≤ a := div_nonneg hu hwpos.le
  have e1 : u / (w * z / 4) = 4 * a / z := by rw [ha]; field_simp
  have e2 : u / (w / 4) = 4 * a := by rw [ha]; field_simp
  rw [e2] at hT2
  rw [e1] at hsum
  have hnn : 0 ≤ 4 * a / z := by positivity
  have h5 : (K : ℝ) * (1 + 4 * a / z) ≤ Real.log Y + 48 * a := by
    have h6 : (K : ℝ) * (1 + 4 * a / z) ≤ Real.log Y * (1 + 4 * a / z) :=
      mul_le_mul_of_nonneg_right hKle (by linarith)
    have h7 : Real.log Y * (4 * a / z) ≤ 48 * a := by
      rw [mul_div_assoc', div_le_iff₀ hzpos]
      nlinarith
    nlinarith
  nlinarith

/-- LEAF: P0088 page 15, the power saving. With W at least Y^(5/8) and u at most 3 W, the integral
bound Y times the squared count C (u / Y^(3/4) + log Y) is at most W^2 times log X ^ B to the minus 4
for large X, since Y is a power of X. Class MEDIUM. -/
theorem leaf_pp_numerics (B ε C : ℝ) (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) (hC : 0 < C) :
    ∃ X0 : ℝ, ∀ X : ℝ, X0 ≤ X → ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
      ∀ u : ℝ, 0 ≤ u → u ≤ 3 * W →
        windowY X ε * (C * (u / windowY X ε ^ (3 / 4 : ℝ) + Real.log (windowY X ε))) ^ 2 ≤
          W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  have hb : (0 : ℝ) < 7 / 48 := by norm_num
  have hc : (0 : ℝ) < 1 / (16 * C ^ 2) := by positivity
  have h1 : ∀ᶠ L : ℝ in atTop, ‖L ^ (4 * B + 2)‖ ≤ 1 / (16 * C ^ 2) * ‖Real.exp (7 / 48 * L)‖ :=
    (isLittleO_rpow_exp_pos_mul_atTop (4 * B + 2) hb).bound hc
  have h2 : ∀ᶠ X : ℝ in atTop, ‖(Real.log X) ^ (4 * B + 2)‖ ≤
      1 / (16 * C ^ 2) * ‖Real.exp (7 / 48 * Real.log X)‖ := Real.tendsto_log_atTop.eventually h1
  have h3 : ∀ᶠ X : ℝ in atTop, 1 ≤ Real.log X := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h4 : ∀ᶠ X : ℝ in atTop, 1 ≤ X := eventually_ge_atTop 1
  obtain ⟨X0, hX0⟩ := eventually_atTop.mp (h2.and (h3.and h4))
  refine ⟨X0, fun X hX W hW u hu0 hu => ?_⟩
  obtain ⟨hh2, hL1, hX1⟩ := hX0 X hX
  set L := Real.log X with hL
  set e : ℝ := 7 / 12 + ε / 2 with he
  have he1 : 7 / 12 ≤ e := by rw [he]; linarith
  have he2 : e ≤ 1 := by rw [he]; linarith
  set Y := windowY X ε with hY
  have hYX : Y = X ^ e := rfl
  have hXpos : 0 < X := by linarith
  have hY1 : 1 ≤ Y := by rw [hYX]; exact Real.one_le_rpow hX1 (by linarith)
  have hYpos : 0 < Y := by linarith
  have hlogY : Real.log Y = e * L := by rw [hYX, Real.log_rpow hXpos]
  have hlogY0 : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hlogYL : Real.log Y ≤ L := by rw [hlogY]; nlinarith
  set P := Y ^ (5 / 8 : ℝ) with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hYpos _
  have hP34 : P ≤ Y ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hWpos : 0 < W := lt_of_lt_of_le hPpos hW
  have hQ : 0 < Y ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hYpos _
  set Q := Y ^ (1 / 4 : ℝ) with hQdef
  have hPQ : P ^ 2 = Y * Q := by
    rw [hP, hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
    rw [show Y * Y ^ (1 / 4 : ℝ) = Y ^ ((1 : ℝ) + 1 / 4) by rw [Real.rpow_add hYpos, Real.rpow_one]]
    norm_num
  -- bound the sum
  have hs1 : u / Y ^ (3 / 4 : ℝ) ≤ 3 * W / P :=
    calc u / Y ^ (3 / 4 : ℝ) ≤ u / P := div_le_div_of_nonneg_left hu0 hPpos hP34
      _ ≤ 3 * W / P := div_le_div_of_nonneg_right hu hPpos.le
  have hs2 : Real.log Y ≤ W * Real.log Y / P := by
    rw [le_div_iff₀ hPpos]
    nlinarith
  have hs : u / Y ^ (3 / 4 : ℝ) + Real.log Y ≤ W * (4 * L) / P := by
    calc u / Y ^ (3 / 4 : ℝ) + Real.log Y ≤ 3 * W / P + W * Real.log Y / P := add_le_add hs1 hs2
      _ = W * (3 + Real.log Y) / P := by ring
      _ ≤ W * (4 * L) / P :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hWpos.le) hPpos.le
  have hs0 : 0 ≤ u / Y ^ (3 / 4 : ℝ) + Real.log Y := by
    have : 0 ≤ u / Y ^ (3 / 4 : ℝ) := div_nonneg hu0 (Real.rpow_nonneg hYpos.le _)
    linarith
  have hCs : C * (u / Y ^ (3 / 4 : ℝ) + Real.log Y) ≤ C * (W * (4 * L) / P) :=
    mul_le_mul_of_nonneg_left hs hC.le
  have hstep1 : Y * (C * (u / Y ^ (3 / 4 : ℝ) + Real.log Y)) ^ 2 ≤
      Y * (C * (W * (4 * L) / P)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCs 2) hYpos.le
  have hstep2 : Y * (C * (W * (4 * L) / P)) ^ 2 = 16 * C ^ 2 * W ^ 2 * L ^ 2 / Q := by
    have : Y * (C * (W * (4 * L) / P)) ^ 2 = 16 * C ^ 2 * W ^ 2 * L ^ 2 * Y / P ^ 2 := by
      field_simp
      norm_num
    rw [this, hPQ]
    field_simp
  -- the growth input
  have hQexp : Real.exp (7 / 48 * L) ≤ Q := by
    have : Q = Real.exp (L * (e / 4)) := by
      rw [hQdef, hYX, ← Real.rpow_mul hXpos.le, Real.rpow_def_of_pos hXpos]
      rw [← hL]; ring_nf
    rw [this]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hLpos : 0 < L := by linarith
  have hM : (Real.log X ^ B) ^ (4 : ℕ) * L ^ 2 = L ^ (4 * B + 2) := by
    rw [← hL, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le,
      ← Real.rpow_natCast L 2, ← Real.rpow_add hLpos]
    push_cast
    ring_nf
  have hh3 : L ^ (4 * B + 2) ≤ 1 / (16 * C ^ 2) * Real.exp (7 / 48 * L) := by
    have a1 : ‖L ^ (4 * B + 2)‖ = L ^ (4 * B + 2) :=
      Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _)
    rw [a1, Real.norm_of_nonneg (Real.exp_pos _).le] at hh2
    exact hh2
  have hMpos : 0 < (Real.log X ^ B) ^ (4 : ℕ) := by
    have : 0 < Real.log X ^ B := Real.rpow_pos_of_pos hLpos _
    positivity
  have hkey : 16 * C ^ 2 * L ^ 2 * (Real.log X ^ B) ^ (4 : ℕ) ≤ Q := by
    have h5 : 16 * C ^ 2 * L ^ (4 * B + 2) ≤ Real.exp (7 / 48 * L) := by
      have := mul_le_mul_of_nonneg_left hh3 (by positivity : (0 : ℝ) ≤ 16 * C ^ 2)
      calc 16 * C ^ 2 * L ^ (4 * B + 2) ≤ 16 * C ^ 2 * (1 / (16 * C ^ 2) * Real.exp (7 / 48 * L)) := this
        _ = Real.exp (7 / 48 * L) := by field_simp
    rw [← hM] at h5
    calc 16 * C ^ 2 * L ^ 2 * (Real.log X ^ B) ^ (4 : ℕ)
        = 16 * C ^ 2 * ((Real.log X ^ B) ^ (4 : ℕ) * L ^ 2) := by ring
      _ ≤ Real.exp (7 / 48 * L) := h5
      _ ≤ Q := hQexp
  have hzpow : (Real.log X ^ B) ^ (-4 : ℤ) = 1 / (Real.log X ^ B) ^ (4 : ℕ) := by
    rw [zpow_neg]; simp
  rw [hzpow]
  refine hstep1.trans ?_
  rw [hstep2, div_le_iff₀ hQ]
  have : W ^ 2 * (1 / (Real.log X ^ B) ^ (4 : ℕ)) * Q =
      W ^ 2 * Q / (Real.log X ^ B) ^ (4 : ℕ) := by ring
  rw [this, le_div_iff₀ hMpos]
  have hW2 : 0 ≤ W ^ 2 := sq_nonneg W
  have hfin := mul_le_mul_of_nonneg_left hkey hW2
  linarith

/-- P0088 page 15, the exact statement of `leaf_weight_removal_prime_powers`, from the three
leaves above by the bound of the window sum by the count and monotonicity of the integral.
-/
theorem prime_powers_of_parts (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∃ C X0 : ℝ, 0 < C ∧ ∀ X : ℝ, X0 ≤ X →
      ∀ W : ℝ, windowY X ε ^ (5 / 8 : ℝ) ≤ W →
        W ≤ windowY X ε * (Real.log X ^ B) ^ (-4 : ℤ) →
      ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B →
      ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
      ∀ u : ℝ, windowY X ε ^ (3 / 5 : ℝ) ≤ u → u ≤ 3 * W →
        additiveSquareEnergy (windowY X ε) u
          (fun m => if m.Prime then 0 else
            -(χ m * ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ))) ≤
          C * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by
  obtain ⟨C1, Y0, hC1, hcount⟩ := leaf_pp_count
  obtain ⟨X1, hnum⟩ := leaf_pp_numerics B ε C1 hB hε hε' hC1
  have hepos : (0 : ℝ) < 7 / 12 + ε / 2 := by linarith
  refine ⟨1, max X1 (max 1 ((max Y0 1) ^ (1 / (7 / 12 + ε / 2 : ℝ)))), one_pos, ?_⟩
  intro X hX W hW hWle q hq hqX χ hχ u hu1 hu2
  have hX1 : X1 ≤ X := (le_max_left _ _).trans hX
  have hX2 : 1 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX3 : (max Y0 1) ^ (1 / (7 / 12 + ε / 2 : ℝ)) ≤ X :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  set Y := windowY X ε with hY
  have hYge : max Y0 1 ≤ Y := by
    have h1 : ((max Y0 1) ^ (1 / (7 / 12 + ε / 2 : ℝ))) ^ (7 / 12 + ε / 2 : ℝ) ≤
        X ^ (7 / 12 + ε / 2 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hX3 hepos.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hepos.ne', Real.rpow_one] at h1
    exact h1
  have hY0 : Y0 ≤ Y := (le_max_left _ _).trans hYge
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans hYge
  have hu0 : 0 ≤ u := (Real.rpow_nonneg (by linarith) _).trans hu1
  set K : ℝ := C1 * (u / Y ^ (3 / 4 : ℝ) + Real.log Y) with hK
  have hpt : ∀ t ∈ Set.Icc (Y / 4) Y,
      ‖∑ m ∈ (squareWindow Y).filter
        (fun m : ℕ => t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u),
        (fun m : ℕ => if m.Prime then (0 : ℂ) else
          -(χ m * ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ))) m‖ ^ 2 ≤ K ^ 2 := by
    intro t ht
    have hcnt := hcount Y hY0 t ht.1 ht.2 u hu0
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sum_le _ _).trans ?_
    rw [← Finset.sum_filter_of_ne (p := fun m : ℕ => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k)]
    · rw [Finset.filter_filter]
      refine le_trans ?_ hcnt
      have := Finset.sum_le_sum (s := (squareWindow Y).filter (fun m : ℕ =>
          (t < (m : ℝ) ^ 2 ∧ (m : ℝ) ^ 2 ≤ t + u) ∧ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ m = p ^ k))
        (f := fun m : ℕ => ‖(if m.Prime then (0 : ℂ) else
          -(χ m * ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ)))‖)
        (g := fun _ => (1 : ℝ)) (fun m _ => (leaf_pp_coeff_support χ m).1)
      simpa using this
    · intro m _ hne
      exact (leaf_pp_coeff_support χ m).2 (norm_ne_zero_iff.mp hne)
  have hint := intervalIntegral.integral_mono_on (by linarith : Y / 4 ≤ Y)
    (wr_integrable Y u (fun m : ℕ => if m.Prime then (0 : ℂ) else
          -(χ m * ((ArithmeticFunction.vonMangoldt m / Real.log (m : ℝ) : ℝ) : ℂ))))
    (intervalIntegrable_const (c := K ^ 2)) hpt
  have hnumY := hnum X hX1 W hW u hu0 hu2
  unfold additiveSquareEnergy
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
  calc _ ≤ (Y - Y / 4) * K ^ 2 := hint
    _ ≤ Y * K ^ 2 := by nlinarith
    _ ≤ W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := hnumY
    _ = 1 * W ^ 2 * (Real.log X ^ B) ^ (-4 : ℤ) := by ring

/-- The twin check against the S5 LEAF. -/
example : type_of% @prime_powers_of_parts = type_of% @leaf_weight_removal_prime_powers := rfl

end LeanLab.KumchevLiu2007.BlockSplit628.S6PrimePowers

#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6PrimePowers.leaf_pp_coeff_support
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6PrimePowers.leaf_pp_count
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6PrimePowers.leaf_pp_numerics
#print axioms LeanLab.KumchevLiu2007.BlockSplit628.S6PrimePowers.prime_powers_of_parts
