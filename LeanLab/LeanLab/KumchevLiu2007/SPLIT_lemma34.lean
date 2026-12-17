/-
Split of `lemma34` into a finite combinatorial identity, three analytic range
estimates and one mean-square recombination. The assembly does not invoke the
original theorem.
-/
import LeanLab.KumchevLiu2007.SPLIT_leaf_interior_left_half

namespace LeanLab.KumchevLiu2007.Eq33RouteD.LeftHalf1122

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF Expand the rough weight by Möbius inversion and partition its divisors
into the small, middle and large size ranges. The positive window variable removes
the zero index, and the two strict cutoffs make the three ranges disjoint. -/
theorem lemma34_moebius_three_parts
    (x y z M B t α : ℝ) (am : ℕ → ℂ) (ht : 0 < t) :
    ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
            ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
              am m * roughWeight z k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) =
      (∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ (d : ℝ) ≤ Real.log x ^ B),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                  am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) + (∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ Real.log x ^ B < (d : ℝ) ∧ (d : ℝ) ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B)),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                  am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) + (∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ Real.log x ^ B < (d : ℝ) ∧ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B) < (d : ℝ)),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                  am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) := by
  sorry

/-- LEAF Estimate the small-divisor part and record its finite-step square-integrability. After convolution of the bounded coefficients, the short quadratic mean-square estimate applies with a logarithmic saving. -/
theorem lemma34_small_d (c : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ ∀ x y : ℝ, x0 ≤ x → x ^ (1 / 2 : ℝ) ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y * Real.log x ^ (-B) →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ ((Nat.divisors m).card : ℝ) ^ c) →
        ∀ M z : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ (-2 * B) →
        2 ≤ z → z ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) →
        (let F : ℝ → ℂ := fun t => ∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ (d : ℝ) ≤ Real.log x ^ B),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                  am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ));
        IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume x (2 * x) ∧
          (∫ t in x..(2 * x), ‖F t‖ ^ 2) ≤
          C * y ^ 2 * Real.log x ^ (-A)) := by
  sorry

/-- LEAF Estimate the middle-divisor part and record its finite-step square-integrability. The bilinear short-window estimate applies to the two divisor-bounded coefficient sequences with a logarithmic saving. -/
theorem lemma34_middle_d (c : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ ∀ x y : ℝ, x0 ≤ x → x ^ (1 / 2 : ℝ) ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y * Real.log x ^ (-B) →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ ((Nat.divisors m).card : ℝ) ^ c) →
        ∀ M z : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ (-2 * B) →
        2 ≤ z → z ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) →
        (let F : ℝ → ℂ := fun t => ∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ Real.log x ^ B < (d : ℝ) ∧ (d : ℝ) ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B)),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                  am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ));
        IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume x (2 * x) ∧
          (∫ t in x..(2 * x), ‖F t‖ ^ 2) ≤
          C * y ^ 2 * Real.log x ^ (-A)) := by
  sorry

/-- LEAF Estimate the large-divisor part and record its finite-step square-integrability. A prefix factorization and separation of the attached summation conditions reduce this range to the bilinear estimate, with logarithmic losses absorbed by the saving. -/
theorem lemma34_large_d (c : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ ∀ x y : ℝ, x0 ≤ x → x ^ (1 / 2 : ℝ) ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y * Real.log x ^ (-B) →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ am : ℕ → ℂ, (∀ m : ℕ, ‖am m‖ ≤ ((Nat.divisors m).card : ℝ) ^ c) →
        ∀ M z : ℝ, 1 ≤ M → M ≤ x ^ (1 / 4 : ℝ) * Real.log x ^ (-2 * B) →
        2 ≤ z → z ≤ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-2 * B) →
        (let F : ℝ → ℂ := fun t => ∑ d ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun d : ℕ => (∀ p : ℕ, p.Prime → p ∣ d → (p : ℝ) < z) ∧ Real.log x ^ B < (d : ℝ) ∧ y * x ^ (-1 / 2 : ℝ) * Real.log x ^ (-B) < (d : ℝ)),
            ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
              ∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
                ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => d ∣ k ∧ t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
                  am m * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ));
        IntervalIntegrable (fun t => ‖F t‖ ^ 2) volume x (2 * x) ∧
          (∫ t in x..(2 * x), ‖F t‖ ^ 2) ≤
          C * y ^ 2 * Real.log x ^ (-A)) := by
  sorry

/-- LEAF Recombine three pointwise pieces in mean square. Cauchy's inequality
bounds the square of a three-term sum by three times the sum of the squares. The
finite-step side conditions rule out zero-valued nonintegrable integrals, and
integration then gives the factor nine. -/
theorem lemma34_three_part_mean_square
    (x K : ℝ) (f g h l : ℝ → ℂ) (hx : 0 ≤ x) (hK : 0 ≤ K)
    (hparts : ∀ t : ℝ, x ≤ t → t ≤ 2 * x → f t = g t + h t + l t)
    (hgi : IntervalIntegrable (fun t => ‖g t‖ ^ 2) volume x (2 * x))
    (hhi : IntervalIntegrable (fun t => ‖h t‖ ^ 2) volume x (2 * x))
    (hli : IntervalIntegrable (fun t => ‖l t‖ ^ 2) volume x (2 * x))
    (hg : (∫ t in x..(2 * x), ‖g t‖ ^ 2) ≤ K)
    (hh : (∫ t in x..(2 * x), ‖h t‖ ^ 2) ≤ K)
    (hl : (∫ t in x..(2 * x), ‖l t‖ ^ 2) ≤ K) :
    (∫ t in x..(2 * x), ‖f t‖ ^ 2) ≤ 9 * K := by
  sorry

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
      _ ≤ 1 + |xs| + |xm| + |xl| := by
        nlinarith [abs_nonneg xs, abs_nonneg xm, abs_nonneg xl]
      _ ≤ x := hx
  have hxm : xm ≤ x := by
    calc
      xm ≤ |xm| := le_abs_self xm
      _ ≤ 1 + |xs| + |xm| + |xl| := by
        nlinarith [abs_nonneg xs, abs_nonneg xm, abs_nonneg xl]
      _ ≤ x := hx
  have hxl : xl ≤ x := by
    calc
      xl ≤ |xl| := le_abs_self xl
      _ ≤ 1 + |xs| + |xm| + |xl| := by
        nlinarith [abs_nonneg xs, abs_nonneg xm, abs_nonneg xl]
      _ ≤ x := hx
  have hx1 : (1 : ℝ) ≤ x := by
    calc
      (1 : ℝ) ≤ 1 + |xs| + |xm| + |xl| := by
        nlinarith [abs_nonneg xs, abs_nonneg xm, abs_nonneg xl]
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
  have hsmallK : (∫ t in x..(2 * x), ‖fs t‖ ^ 2) ≤
      (Cs + Cm + Cl) * y ^ 2 * Real.log x ^ (-A) := by
    refine hsmall.2.trans ?_
    apply mul_le_mul_of_nonneg_right _ hpow
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
    linarith
  have hmiddleK : (∫ t in x..(2 * x), ‖fm t‖ ^ 2) ≤
      (Cs + Cm + Cl) * y ^ 2 * Real.log x ^ (-A) := by
    refine hmiddle.2.trans ?_
    apply mul_le_mul_of_nonneg_right _ hpow
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg y)
    linarith
  have hlargeK : (∫ t in x..(2 * x), ‖fl t‖ ^ 2) ≤
      (Cs + Cm + Cl) * y ^ 2 * Real.log x ^ (-A) := by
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

end LeanLab.KumchevLiu2007.Eq33RouteD.LeftHalf1122
