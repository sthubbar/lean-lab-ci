/-
Split of `lemma10` from `LeanLab.ExceptionalSet.State1539`.

The sealed statement bounds the exponential sum of every function in the derivative class
by `B N ^ (1 - c / k ^ 2)`. The argument has three estimates, each strictly smaller than
that statement.

* If the witnessing derivative set contains an order at least 2, the sum is estimated only
  for large `N`.
* If every witnessing order is 1, the sum is estimated only for large `N`. The size
  condition then forces `δ k ≤ 1`.
* If `N` is below the larger of those two thresholds, the sum has `N` terms of norm 1,
  and that length is absorbed by the saved power.

The assembly takes the larger constant, the smaller saving and the larger threshold.
A smaller saving only enlarges the comparison power. AI wrote the Lean code.
Binary Goldbach is open.
-/
import LeanLab.ExceptionalSet.State1539
import LeanLab.ExceptionalSet.S1CaseSupply672

namespace LeanLab.ExceptionalSet.U1539

/-- LEAF. Length of the sum over the integers strictly above `N` and at most `2N`.
There are `N` such integers and each summand has norm 1, so the sum has norm at most `N`.
One inequality, with no derivative hypothesis and no power saving. -/
theorem leaf_F7064_trivial_bound (N : ℕ) (f : ℝ → ℝ) :
    ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤ (N : ℝ) := by
  calc
    ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖
        ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖eC (f n)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.Ioc N (2 * N), (1 : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro n hn
        exact norm_eC (f n)
    _ = ((Finset.Ioc N (2 * N)).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (N : ℝ) := by
        have hcard : (Finset.Ioc N (2 * N)).card = N := by
          rw [Nat.card_Ioc]
          omega
        rw [hcard]

/-- LEAF. The count at `N = 1` is one integer, the single point `2`. One identity. -/
theorem leaf_F7064_count_one : (Finset.Ioc 1 (2 * 1)).card = 1 := by
  decide

/-- LEAF. The count at `N = 4` is four integers. One identity. -/
theorem leaf_F7064_count_four : (Finset.Ioc 4 (2 * 4)).card = 4 := by
  decide

/-- LEAF. A smaller saving gives a larger comparison power.
For `N ≥ 1`, `k ≥ 1` and `0 ≤ c ≤ c'`, the power `N ^ (1 - c' / k ^ 2)` is at most
`N ^ (1 - c / k ^ 2)`. One inequality. -/
theorem leaf_F7064_exponent_mono (N k : ℕ) (c c' : ℝ) (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hc : 0 ≤ c) (hc' : c ≤ c') :
    (N : ℝ) ^ (1 - c' / (k : ℝ) ^ 2) ≤ (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  apply Real.rpow_le_rpow_of_exponent_le hNr
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hdiv : c / (k : ℝ) ^ 2 ≤ c' / (k : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right hc' hk2.le
  have _ : 0 ≤ c / (k : ℝ) ^ 2 := div_nonneg hc hk2.le
  linarith

/-- LEAF. Large length half of the orders at least 2.
The parameters are the same as the target. The bound is asked only for `N` at least some
positive threshold, and only when some derivative of order at least 2 and at most `k - 1`
obeys the two sided bound. One estimate. It says nothing about the order 1 set and nothing
about `N` below the threshold. -/
theorem leaf_F7064_high_order_large (θ Θ Θ₀ δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hΘ0 : 0 < Θ) (hΘθ : Θ < θ) (hθΘ₀ : θ < Θ₀) (hΘ₀1 : Θ₀ < 1) :
    ∃ B c N₀ : ℝ, 0 < B ∧ 0 < c ∧ c ≤ 1 ∧ 0 < N₀ ∧
      ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ (f : ℝ → ℝ) (k : ℕ),
        KClass N θ Θ Θ₀ δ f k →
        (∃ s : ℕ, 2 ≤ s ∧ s ≤ k - 1 ∧
          ∀ x ∈ Set.Icc (N : ℝ) (2 * N),
            (N : ℝ) ^ (-(θ * s)) ≤ |iteratedDeriv s f x / s.factorial| ∧
            |iteratedDeriv s f x / s.factorial| ≤ (N : ℝ) ^ (-(Θ * s))) →
        ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤
          B * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) := by
  sorry

/-- LEAF. Large length half of the order 1 set.
The parameters are the same as the target. The bound is asked only for `N` at least some
positive threshold, and only when `δ k ≤ 1` and the first derivative obeys the two sided
bound. One estimate. It says nothing about a derivative of order at least 2 and nothing
about `N` below the threshold. -/
theorem leaf_F7064_order_one_large (θ Θ Θ₀ δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hΘ0 : 0 < Θ) (hΘθ : Θ < θ) (hθΘ₀ : θ < Θ₀) (hΘ₀1 : Θ₀ < 1) :
    ∃ B c N₀ : ℝ, 0 < B ∧ 0 < c ∧ c ≤ 1 ∧ 0 < N₀ ∧
      ∀ N : ℕ, N₀ ≤ (N : ℝ) → ∀ (f : ℝ → ℝ) (k : ℕ),
        KClass N θ Θ Θ₀ δ f k →
        δ * k ≤ 1 →
        (∀ x ∈ Set.Icc (N : ℝ) (2 * N),
          (N : ℝ) ^ (-(θ * (1 : ℕ))) ≤ |iteratedDeriv 1 f x / (1 : ℕ).factorial| ∧
          |iteratedDeriv 1 f x / (1 : ℕ).factorial| ≤
            (N : ℝ) ^ (-(Θ * (1 : ℕ)))) →
        ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤
          B * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) := by
  obtain ⟨B, c, hB, hc, hbound⟩ :=
    KaracubaSplit.S1CaseSupply672.firstDerivativeCase672 θ Θ Θ₀ δ hδ0 hδ1 hΘ0 hΘθ hθΘ₀ hΘ₀1
  refine ⟨B, min c 1, 1, hB, lt_min hc one_pos, min_le_right _ _, one_pos, ?_⟩
  intro N hN f k hK hδk hf'
  have hN1 : 1 ≤ N := by exact_mod_cast hN
  obtain ⟨hk3, ⟨U, hU, hsub, hcont⟩, hkder, -⟩ := hK
  have hbase : ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤
      B * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) :=
    hbound N hN1 f k hk3 ⟨U, hU, hsub, hcont⟩ hkder hδk hf'
  refine hbase.trans ?_
  have hNr : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hkpos : (0 : ℝ) < (k : ℝ) := by
    have : (0 : ℕ) < k := by omega
    exact_mod_cast this
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hB.le
  refine Real.rpow_le_rpow_of_exponent_le hNr ?_
  have hdiv : min c 1 / (k : ℝ) ^ 2 ≤ c / (k : ℝ) ^ 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) hk2.le
  linarith

/-- LEAF. Short length absorption.
Below the threshold the length bound is at most the threshold, and a nonnegative exponent
makes `N` to that power at least 1, so any constant at least the threshold absorbs the sum.
One inequality, with no derivative hypothesis. -/
theorem leaf_F7064_small_length (N : ℕ) (f : ℝ → ℝ) (k : ℕ) (B c N₀ : ℝ)
    (hN : 1 ≤ N) (hk : 1 ≤ k) (hB : 0 < B) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hN₀ : (N : ℝ) < N₀) (hN₀B : N₀ ≤ B) :
    ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤
      B * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have _ : 0 ≤ c / (k : ℝ) ^ 2 := div_nonneg hc hk2.le
  have hdiv : c / (k : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one hk2]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    nlinarith
  have hexp : 0 ≤ 1 - c / (k : ℝ) ^ 2 := by linarith
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) :=
    Real.one_le_rpow (by exact_mod_cast hN) hexp
  have hpow : 0 ≤ (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  calc
    ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤ (N : ℝ) := leaf_F7064_trivial_bound N f
    _ ≤ N₀ := le_of_lt hN₀
    _ ≤ B := hN₀B
    _ = B * 1 := by ring
    _ ≤ B * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hone hB.le

/-- The witnessing set of the class either contains an order at least 2, or it is exactly
`{1}` and the first derivative bounds hold with `δ k ≤ 1`. -/
theorem kclass_order_dichotomy {N : ℕ} {θ Θ Θ₀ δ : ℝ} {f : ℝ → ℝ} {k : ℕ}
    (hδ0 : 0 < δ) (hK : KClass N θ Θ Θ₀ δ f k) :
    (∃ s : ℕ, 2 ≤ s ∧ s ≤ k - 1 ∧
      ∀ x ∈ Set.Icc (N : ℝ) (2 * N),
        (N : ℝ) ^ (-(θ * s)) ≤ |iteratedDeriv s f x / s.factorial| ∧
        |iteratedDeriv s f x / s.factorial| ≤ (N : ℝ) ^ (-(Θ * s))) ∨
    (δ * k ≤ 1 ∧
      ∀ x ∈ Set.Icc (N : ℝ) (2 * N),
        (N : ℝ) ^ (-(θ * (1 : ℕ))) ≤ |iteratedDeriv 1 f x / (1 : ℕ).factorial| ∧
        |iteratedDeriv 1 f x / (1 : ℕ).factorial| ≤
          (N : ℝ) ^ (-(Θ * (1 : ℕ)))) := by
  obtain ⟨hk3, _, _, S, hSsub, hScard, hSb⟩ := hK
  by_cases hge : ∃ s ∈ S, 2 ≤ s
  · left
    obtain ⟨s, hsS, hs2⟩ := hge
    have hmem := Finset.mem_Icc.1 (hSsub hsS)
    refine ⟨s, hs2, hmem.2, ?_⟩
    intro x hx
    exact hSb s hsS x hx
  · right
    have hS1 : ∀ s ∈ S, s = 1 := by
      intro s hs
      have hmem := Finset.mem_Icc.1 (hSsub hs)
      have hnot : ¬ 2 ≤ s := by
        intro h2
        exact hge ⟨s, hs, h2⟩
      omega
    have hcard : S.card ≤ 1 := by
      apply Finset.card_le_one.2
      intro a ha b hb
      rw [hS1 a ha, hS1 b hb]
    have hδk : δ * k ≤ 1 := by
      have hcardr : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
      linarith
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : (0 : ℕ) < k)
    have hpos : (0 : ℝ) < δ * k := mul_pos hδ0 hk0
    have hcardpos : 0 < S.card := by
      have : (0 : ℝ) < S.card := lt_of_lt_of_le hpos hScard
      exact_mod_cast this
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hcardpos
    have hs1 : s = 1 := hS1 s hs
    refine ⟨hδk, ?_⟩
    intro x hx
    rw [← hs1]
    exact hSb s hs x hx

/-- Enlarge the constant and shrink the saving. Both moves only increase the right hand side. -/
theorem weaken_saving (N : ℕ) (f : ℝ → ℝ) (k : ℕ) (B B' c c' : ℝ)
    (hN : 1 ≤ N) (hk : 1 ≤ k) (hB : 0 ≤ B) (hB' : B ≤ B') (hc : 0 ≤ c) (hc' : c ≤ c')
    (hsum : ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤
      B * (N : ℝ) ^ (1 - c' / (k : ℝ) ^ 2)) :
    ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖ ≤
      B' * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) := by
  have hmono := leaf_F7064_exponent_mono N k c c' hN hk hc hc'
  have hpow : 0 ≤ (N : ℝ) ^ (1 - c' / (k : ℝ) ^ 2) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  calc
    ‖∑ n ∈ Finset.Ioc N (2 * N), eC (f n)‖
        ≤ B * (N : ℝ) ^ (1 - c' / (k : ℝ) ^ 2) := hsum
    _ ≤ B' * (N : ℝ) ^ (1 - c' / (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hB' hpow
    _ ≤ B' * (N : ℝ) ^ (1 - c / (k : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hmono (by linarith)

/-- The parameter bounds of both large length leaves hold at one quarter, one half and
three quarters. -/
theorem leaf_F7064_params_hold :
    0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 ∧ 0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < (1 / 2 : ℝ) ∧
      (1 / 2 : ℝ) < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) < 1 := by
  norm_num

/-- The order 1 side is inhabited: the identity is in the class at `N = 1`, `k = 3`,
with `δ k = 3/4 ≤ 1` and first derivative equal to 1. -/
theorem leaf_F7064_order_one_witness :
    KClass 1 (1 / 2) (1 / 4) (3 / 4) (1 / 4) id 3 ∧
      ((1 / 4 : ℝ) * 3 ≤ 1) ∧
      ∀ x ∈ Set.Icc (1 : ℝ) (2 * 1),
        ((1 : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) * (1 : ℕ))) ≤
          |iteratedDeriv 1 (id : ℝ → ℝ) x / (1 : ℕ).factorial| ∧
        |iteratedDeriv 1 (id : ℝ → ℝ) x / (1 : ℕ).factorial| ≤
          ((1 : ℕ) : ℝ) ^ (-((1 / 4 : ℝ) * (1 : ℕ))) := by
  refine ⟨vacuity_KClass, by norm_num, ?_⟩
  intro x hx
  have h1 : iteratedDeriv 1 (id : ℝ → ℝ) = fun _ => 1 := by
    rw [iteratedDeriv_one]
    funext y
    simp
  simp [h1]

/-- Assembly. The two large length estimates and the short length estimate give the
sealed bound. The witnessing set selects the large length estimate. -/
theorem lemma10_F7064 : Lemma10 := by
  intro θ Θ Θ₀ δ hδ0 hδ1 hΘ0 hΘθ hθΘ₀ hΘ₀1
  obtain ⟨B₁, c₁, N₁, hB₁, hc₁, hc₁le, hN₁, hhigh⟩ :=
    leaf_F7064_high_order_large θ Θ Θ₀ δ hδ0 hδ1 hΘ0 hΘθ hθΘ₀ hΘ₀1
  obtain ⟨B₂, c₂, N₂, hB₂, hc₂, hc₂le, hN₂, hone⟩ :=
    leaf_F7064_order_one_large θ Θ Θ₀ δ hδ0 hδ1 hΘ0 hΘθ hθΘ₀ hΘ₀1
  set c : ℝ := min c₁ c₂
  set N₀ : ℝ := max N₁ N₂
  set B : ℝ := max B₁ B₂ + N₀
  have hc : 0 < c := lt_min hc₁ hc₂
  have hcTop : c ≤ 1 := le_trans (min_le_left _ _) hc₁le
  have hB : 0 < B := by
    have hmax : 0 ≤ max B₁ B₂ := le_max_of_le_left hB₁.le
    have hN0 : 0 < N₀ := lt_max_of_lt_left hN₁
    linarith
  refine ⟨B, c, hB, hc, ?_⟩
  intro N hN f k hK
  have hk : 1 ≤ k := by
    have := hK.1
    omega
  by_cases hlarge : N₀ ≤ (N : ℝ)
  · have hB1 : B₁ ≤ B := by
      have : B₁ ≤ max B₁ B₂ := le_max_left _ _
      have : 0 ≤ N₀ := le_of_lt (lt_max_of_lt_left hN₁)
      linarith
    have hB2 : B₂ ≤ B := by
      have : B₂ ≤ max B₁ B₂ := le_max_right _ _
      have : 0 ≤ N₀ := le_of_lt (lt_max_of_lt_left hN₁)
      linarith
    rcases kclass_order_dichotomy hδ0 hK with hextra | hextra
    · have hN1 : N₁ ≤ (N : ℝ) := le_trans (le_max_left _ _) hlarge
      have hsum := hhigh N hN1 f k hK hextra
      exact weaken_saving N f k B₁ B c c₁ hN hk hB₁.le hB1 (le_of_lt hc)
        (min_le_left _ _) hsum
    · have hN2 : N₂ ≤ (N : ℝ) := le_trans (le_max_right _ _) hlarge
      have hsum := hone N hN2 f k hK hextra.1 hextra.2
      exact weaken_saving N f k B₂ B c c₂ hN hk hB₂.le hB2 (le_of_lt hc)
        (min_le_right _ _) hsum
  · have hlt : (N : ℝ) < N₀ := lt_of_not_ge hlarge
    have hN₀B : N₀ ≤ B := by
      have : 0 ≤ max B₁ B₂ := le_max_of_le_left hB₁.le
      linarith
    exact leaf_F7064_small_length N f k B c N₀ hN hk hB (le_of_lt hc) hcTop hlt hN₀B

end LeanLab.ExceptionalSet.U1539
