/-
Teräväinen, arXiv:1611.08585v2, Lemma 8.2, pages 31 to 32.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.BohrFourier
import LeanLab.Akeno2026.DecompJ267

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016

/-- The estimate of Lemma 8.2. Quantifying over a residue choice for every
triple of outer indices expresses the sum of the maxima over reduced residues. -/
def Lemma82TypeII : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (N M Δ₁ Δ₂ R : ℝ) (v q : ℕ) (a : ℤ) (ξ : ℝ),
      1 ≤ R → (0 < v ∧ (v : ℝ) ≤ N ^ ((1 : ℝ) / 10)) →
      (1 ≤ q ∧ (q : ℝ) ≤ N) → IsCoprime a (q : ℤ) →
      |ξ - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * v) ^ 2 →
      N ^ ((1 : ℝ) / 2) ≤ M → M ≤ N ^ ((3 : ℝ) / 4) →
      1 ≤ Δ₁ → 1 ≤ Δ₂ → Δ₁ * Δ₂ ≤ N ^ ((1 : ℝ) / 2) →
      Δ₁ * Δ₂ ^ 2 ≤ M / v →
      ∀ (α β : ℕ → ℂ),
        (∀ m, ‖α m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * Real.log m) →
        (∀ m, ‖β m‖ ≤ ((Nat.divisors m).card : ℝ) ^ 2 * Real.log m) →
        ∀ (c' : ℤ), c' ≠ 0 → ∀ t : ℝ, N ≤ t → t ≤ 2 * N →
        ∀ c : ℤ → ℕ → ℕ → ℤ,
          (∀ r d₁ d₂, IsCoprime (c r d₁ d₂) ((d₁ : ℤ) * v)) →
          let qv := (q : ℝ) / (Nat.gcd q (v ^ 2) : ℝ)
          let F₁ := (Δ₁ * M * v / N + Δ₁ * Δ₂ ^ 2 * v / M) ^ ((1 : ℝ) / 2) +
            (1 / Δ₁ + 1 / qv + qv * (v : ℝ) ^ 2 / (R * N)) ^ ((1 : ℝ) / 8)
          let F₂ := Δ₁ * Δ₂ * (1 / qv ^ ((1 : ℝ) / 2) + v / M ^ ((1 : ℝ) / 2) +
            (v : ℝ) ^ 2 * M / N + qv ^ ((1 : ℝ) / 2) * v / (R * N) ^ ((1 : ℝ) / 2)) ^
            ((1 : ℝ) / 2)
          ∑ r ∈ (Icc (-⌊R⌋) ⌊R⌋).erase 0,
            ∑ d₁ ∈ Ico ⌈Δ₁⌉₊ ⌈2 * Δ₁⌉₊,
              ∑ d₂ ∈ (Ico ⌈Δ₂⌉₊ ⌈2 * Δ₂⌉₊).filter
                  (fun d₂ : ℕ => IsCoprime (d₂ : ℤ) (c' * d₁ * v)),
                ‖∑ m ∈ Ico ⌈M⌉₊ ⌈2 * M⌉₊,
                  ∑ n ∈ (Icc 1 ⌊t⌋₊).filter (fun n : ℕ =>
                      N ≤ (m : ℝ) * n ∧ (m : ℝ) * n ≤ t ∧
                      (m : ℤ) * n ≡ c r d₁ d₂ [ZMOD (d₁ : ℤ) * v] ∧
                      (m : ℤ) * n ≡ c' [ZMOD (d₂ : ℤ)]),
                    α m * β n * eC (ξ * (r : ℝ) * m * n)‖ ≤
            C * (R * N / v) * min F₁ F₂ * Real.log N ^ 1000

/-- Expand the truncated divisor sum in display 8.8 before replacing the
integer multiple count by its real upper bound. -/
theorem typeII_truncated_divisor_second_moment (L : ℕ) (S : Finset ℕ) (T : ℕ → ℝ) :
    (∑ ℓ ∈ Ioc 0 L, (∑ j ∈ S.filter (fun j => j ∣ ℓ), T j) ^ 2) =
      ∑ j ∈ S, ∑ k ∈ S, ((L / j.lcm k : ℕ) : ℝ) * (T j * T k) := by
  let W (ℓ j : ℕ) := if j ∣ ℓ then T j else 0
  have hsum (ℓ : ℕ) : (∑ j ∈ S.filter (fun j => j ∣ ℓ), T j) =
      ∑ j ∈ S, W ℓ j := sum_filter _ _
  simp_rw [hsum, pow_two, sum_mul_sum]
  rw [sum_comm (s := Ioc 0 L)]
  apply sum_congr rfl
  intro j hj
  rw [sum_comm (s := Ioc 0 L)]
  apply sum_congr rfl
  intro k hk
  calc
    _ = ∑ ℓ ∈ Ioc 0 L, if j.lcm k ∣ ℓ then T j * T k else 0 := by
      apply sum_congr rfl
      intro ℓ hℓ
      by_cases hjℓ : j ∣ ℓ <;> by_cases hkℓ : k ∣ ℓ <;>
        simp [W, Nat.lcm_dvd_iff, hjℓ, hkℓ]
    _ = _ := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, Nat.Ioc_filter_dvd_card_eq_div]

/-- Replacing the count of common multiples by the interval length
divided by the least common multiple gives the first bound in display 8.8. -/
theorem typeII_truncated_divisor_second_moment_le (L : ℕ) (S : Finset ℕ) (T : ℕ → ℝ)
    (hT : ∀ j ∈ S, 0 ≤ T j) :
    (∑ ℓ ∈ Ioc 0 L, (∑ j ∈ S.filter (fun j => j ∣ ℓ), T j) ^ 2) ≤
      (L : ℝ) * ∑ j ∈ S, ∑ k ∈ S, T j * T k / (j.lcm k : ℕ) := by
  rw [typeII_truncated_divisor_second_moment, mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [mul_sum]
  refine sum_le_sum fun k hk => ?_
  rw [show (L : ℝ) * (T j * T k / (j.lcm k : ℕ)) =
    ((L : ℝ) / (j.lcm k : ℕ)) * (T j * T k) by ring]
  exact mul_le_mul_of_nonneg_right Nat.cast_div_le (mul_nonneg (hT j hj) (hT k hk))

set_option maxHeartbeats 600000 in
/-- A normalized form of display 8.7. Uniform fourth moments bound each
shifted correlation, and the second divisor moment controls the regrouping. -/
theorem typeII_grouped_divisor_correlation_moment (L H J : ℕ) (hH : 0 < H) :
    let T (h : ℕ) := (∑ n ∈ (Icc 1 H).filter (fun n => n + h ≤ H),
      (n.divisors.card : ℝ) ^ 2 * ((n + h).divisors.card : ℝ) ^ 2) / (H : ℝ)
    (∑ ℓ ∈ Icc 1 L, (∑ j ∈ (Icc 1 J).filter (fun j => j ∣ ℓ), T j) ^ 2) ≤
      (L : ℝ) * ((1 + Real.log H) ^ 32 * (1 + Real.log L) ^ 4) := by
  intro T
  let τ (n : ℕ) : ℝ := n.divisors.card
  have hMoment (N r : ℕ) :
      (∑ n ∈ Icc 1 N, τ n ^ r) ≤ (N : ℝ) * (1 + Real.log N) ^ (2 ^ r : ℕ) := by
    calc
      _ ≤ ∑ n ∈ Icc 1 N, (N : ℝ) * (τ n ^ r / n) := by
        refine sum_le_sum fun n hn => ?_
        obtain ⟨hn₀, hnN⟩ := mem_Icc.mp hn
        have hnpos : (0 : ℝ) < n := by exact_mod_cast hn₀
        calc
          τ n ^ r = (n : ℝ) * (τ n ^ r / n) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hnN) (by positivity)
      _ = (N : ℝ) * LeanLab.Akeno2026.DecompJ267.divisorHarmonic221 r N := by
        rw [← mul_sum]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (LeanLab.Akeno2026.DecompJ267.divisorHarmonic_log_bound221 r N) (by positivity)
  have hTnonneg (h : ℕ) : 0 ≤ T h := by
    dsimp only [T]
    exact div_nonneg (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Nat.cast_nonneg _)
  have hT (h : ℕ) : T h ≤ (1 + Real.log H) ^ 16 := by
    let S := (Icc 1 H).filter (fun n => n + h ≤ H)
    let f : ℕ ↪ ℕ := ⟨fun n => n + h, fun _ _ he => Nat.add_right_cancel he⟩
    have hleft : (∑ n ∈ S, τ n ^ 4) ≤ ∑ n ∈ Icc 1 H, τ n ^ 4 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    have hsub : S.map f ⊆ Icc 1 H := by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
      obtain ⟨hm₁, hmh⟩ := mem_filter.mp hm
      have hmpos := (mem_Icc.mp hm₁).1
      change m + h ∈ Icc 1 H
      exact mem_Icc.mpr ⟨by omega, hmh⟩
    have hright : (∑ n ∈ S, τ (n + h) ^ 4) ≤ ∑ n ∈ Icc 1 H, τ n ^ 4 := by
      calc
        _ = ∑ n ∈ S.map f, τ n ^ 4 := (sum_map S f _).symm
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    change (∑ n ∈ S, τ n ^ 2 * τ (n + h) ^ 2) / (H : ℝ) ≤ _
    apply (div_le_iff₀ (by exact_mod_cast hH)).mpr
    calc
      _ ≤ ∑ n ∈ S, (τ n ^ 4 + τ (n + h) ^ 4) / 2 := by
        refine sum_le_sum fun n _ => ?_
        nlinarith only [sq_nonneg (τ n ^ 2 - τ (n + h) ^ 2)]
      _ = ((∑ n ∈ S, τ n ^ 4) + ∑ n ∈ S, τ (n + h) ^ 4) / 2 := by
        rw [← sum_add_distrib, sum_div]
      _ ≤ (1 + Real.log H) ^ 16 * (H : ℝ) := by
        have h := hMoment H 4
        norm_num at h
        linarith only [hleft, hright, h]
  have hpoint (ℓ : ℕ) (hℓ : ℓ ∈ Icc 1 L) :
      (∑ j ∈ (Icc 1 J).filter (fun j => j ∣ ℓ), T j) ≤
        τ ℓ * (1 + Real.log H) ^ 16 := by
    have hℓ₀ : ℓ ≠ 0 := by have := (mem_Icc.mp hℓ).1; omega
    have hsub : (Icc 1 J).filter (fun j => j ∣ ℓ) ⊆ ℓ.divisors :=
      fun j hj => Nat.mem_divisors.mpr ⟨(mem_filter.mp hj).2, hℓ₀⟩
    calc
      _ ≤ ∑ _j ∈ (Icc 1 J).filter (fun j => j ∣ ℓ), (1 + Real.log H) ^ 16 :=
        sum_le_sum fun j _ => hT j
      _ ≤ ∑ _j ∈ ℓ.divisors, (1 + Real.log H) ^ 16 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ ∑ ℓ ∈ Icc 1 L, (τ ℓ * (1 + Real.log H) ^ 16) ^ 2 := by
      refine sum_le_sum fun ℓ hℓ => ?_
      exact pow_le_pow_left₀ (sum_nonneg (fun j _ => hTnonneg j)) (hpoint ℓ hℓ) 2
    _ = (1 + Real.log H) ^ 32 * (∑ ℓ ∈ Icc 1 L, τ ℓ ^ 2) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ ≤ _ := by
      have h := hMoment L 2
      norm_num at h
      simpa only [mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (1 + Real.log H) ^ 32)

#print axioms Lemma82TypeII
#print axioms typeII_truncated_divisor_second_moment
#print axioms typeII_truncated_divisor_second_moment_le
#print axioms typeII_grouped_divisor_correlation_moment

end LeanLab.Teravainen2016
