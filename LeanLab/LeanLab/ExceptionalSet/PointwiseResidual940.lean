import LeanLab.ExceptionalSet.UpJ200.Decomp559bBase

/-!
P0082 Lemma 7, pages 362 to 364. Residual frequency estimates for the
universal conductor tests. The window and divisor envelope are the copies
in UpJ200. Their defining formulas agree with the original tests.

AI wrote this Lean code. Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Supply465
open Real Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)

/-- P0082 page 359 displays 14 and 15. The divisor envelope bounds the
single summand at its conductor when that conductor is within the cutoff. -/
theorem divisorError_conductor_term_le940 (r : ℕ) (P : ℝ) (m : ℤ)
    (hr : 0 < r) (hrP : (r : ℝ) ≤ P) :
    (r : ℝ) / P * ((r : ℝ) / ((r.totient : ℝ) * ((r / Int.gcd m r).totient : ℝ))) ≤
      divisorError r P m := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hP : 0 < P := hrR.trans_le hrP
  let weight (q : ℕ) : ℝ :=
    (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ))
  have hmem : r ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q) :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨hr, (Nat.le_floor_iff hP.le).mpr hrP⟩, dvd_refl r⟩
  have hsum : weight r ≤ ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q), weight q :=
    single_le_sum (fun q _ => by dsimp [weight]; positivity) hmem
  unfold divisorError
  exact (mul_le_mul_of_nonneg_left hsum (div_nonneg hrR.le hP.le)).trans
    (le_add_of_nonneg_right
      (mul_nonneg hrR.le (tsum_nonneg (fun q => by split_ifs <;> positivity))))

/-- P0082 page 359 displays 14 and 15, and page 364 display 22.
At cutoff r equal to 29 times d and even frequency 2 times d, the gcd
is below r divided by 24 while the divisor envelope is at least 1/28. -/
theorem divisorError_small_gcd_example940 (d : ℕ) (hd : 0 < d) :
    let r := 29 * d
    let m : ℤ := 2 * (d : ℤ)
    Even m ∧ (Int.gcd m r : ℝ) < (r : ℝ) / 24 ∧
      (1 / 28 : ℝ) ≤ divisorError r (r : ℝ) m := by
  dsimp only
  have hgcd : Int.gcd (2 * (d : ℤ)) ((29 * d : ℕ) : ℤ) = d := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_mul, Int.natAbs_natCast,
      Int.natAbs_natCast, Nat.gcd_mul_right]
    norm_num
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨⟨d, by ring⟩, ?_, ?_⟩
  · rw [hgcd, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hdR]
  · let r : ℕ := 29 * d
    have hr : 0 < r := Nat.mul_pos (by decide) hd
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    have hq : r / d = 29 := Nat.mul_div_cancel 29 hd
    have hφ : Nat.totient 29 = 28 := by rw [Nat.totient_prime (by decide)]
    have hφpos : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.mpr hr
    have hφle : (Nat.totient r : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
    have hterm := divisorError_conductor_term_le940 r (r : ℝ) (2 * (d : ℤ)) hr le_rfl
    have hgcd' : Int.gcd (2 * (d : ℤ)) (r : ℤ) = d := hgcd
    rw [hgcd', hq, hφ, Nat.cast_ofNat, div_self hrR.ne', one_mul] at hterm
    apply le_trans _ hterm
    apply (le_div_iff₀ (mul_pos hφpos (by norm_num : (0 : ℝ) < 28))).mpr
    linarith only [hφle]

/-- LEAF: P0082 pages 362 to 364, Lemma 7 and display 20. An envelope at most
half the corrected lower bound can be absorbed at that frequency. -/
theorem leaf_absorb_selected_divisor_error940 {target value error : ℝ}
    (hsource : 2 * target ≤ value + error) (herror : error ≤ target) :
    target ≤ value := by
  linarith only [hsource, herror]

/-- LEAF: P0082 pages 362 to 364, Lemma 7 and display 20. At a frequency where
the corrected bound holds and the bare bound fails, the envelope exceeds
half the corrected lower bound. -/
theorem leaf_large_selected_divisor_error940 {target value error : ℝ}
    (hsource : 2 * target ≤ value + error) (hfail : value < target) :
    target < error := by
  by_contra! hsmall
  exact (not_le_of_gt hfail) (leaf_absorb_selected_divisor_error940 hsource hsmall)

/-- LEAF: P0082 page 364, display 22 and the inequality following it.
The complement of the admissible range has both a large conductor and a
large gcd. -/
theorem leaf_excluded_selected_frequency940 {cap conductor gcd : ℝ}
    (hexcluded : ¬ (conductor ≤ cap ∨ gcd < conductor / 24)) :
    cap < conductor ∧ conductor / 24 ≤ gcd :=
  ⟨lt_of_not_ge (not_or.mp hexcluded).1, le_of_not_gt (not_or.mp hexcluded).2⟩

/-- P0082 pages 362 to 364, Lemma 7 and displays 20 and 22.
CONDITIONAL ON the three estimates in hcases. Their common witness is the
conductor used in the corrected estimate. The two extra inequalities cover
admissible indices with a large envelope and indices excluded by the paper's
conductor and gcd test. The two conclusions are the sealed conductor
statements expressed with the definitionally equal UpJ200 data. -/
theorem pointwise_conductor_cases_of_residual_estimates940 (γ : ℝ)
    (_hγ : 1 < γ) (_hγ' : γ < 3 / 2)
    (hcases :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          let X := F γ N
          let P := X ^ (6 * δ)
          let E := calE γ κ N
          ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ P ∧
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ X →
              let m := nu γ n + j
              let target := (c / 2) * X * E ^ (-(1 / 10 : ℝ))
              let value := (R1 P X m).re
              let error := A * X * divisorError r P m
              let eligible := (r : ℝ) ≤ E ^ (1 / 7 : ℝ) ∨ (Int.gcd m r : ℝ) < (r : ℝ) / 24
              (eligible → 2 * target ≤ value + error) ∧
              (eligible → target < error → target ≤ value) ∧
              (E ^ (1 / 7 : ℝ) < (r : ℝ) →
                (r : ℝ) / 24 ≤ (Int.gcd m r : ℝ) → target ≤ value)) :
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
            ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
              ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
                (r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) →
                ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
                  Even (nu γ n + j) →
                  ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
                  c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤
                    (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                      A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j)) ∧
    (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
          ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
            ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
              ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
                calE γ κ N ^ (1 / 7 : ℝ) < (r : ℝ) →
                ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
                  Even (nu γ n + j) →
                  ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
                  (Int.gcd (nu γ n + j) r : ℝ) < (r : ℝ) / 24 →
                  c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤
                    (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                      A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j)) := by
  have hbare :
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
          ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              c * F γ N * calE γ κ N ^ (-(1 / 10 : ℝ)) ≤
                (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re := by
    obtain ⟨δ₀, hδ₀, h⟩ := hcases
    refine ⟨δ₀, hδ₀, ?_⟩
    intro δ hδ hδlt
    obtain ⟨κ₀, hκ₀, h⟩ := h δ hδ hδlt
    refine ⟨κ₀, hκ₀, ?_⟩
    intro κ hκ hκle
    obtain ⟨c, A, hc, _, N₀, h⟩ := h κ hκ hκle
    refine ⟨c / 2, by positivity, N₀, ?_⟩
    intro N hN j hj n hn hEven hXmax
    obtain ⟨r, _, _, hNcases⟩ := h N hN
    obtain ⟨hcorrected, hlarge, hexcluded⟩ := hNcases j hj n hn hEven hXmax
    by_cases heligible : (r : ℝ) ≤ calE γ κ N ^ (1 / 7 : ℝ) ∨
        (Int.gcd (nu γ n + j) r : ℝ) < (r : ℝ) / 24
    · by_contra! hfail
      exact (not_le_of_gt hfail)
        (hlarge heligible (leaf_large_selected_divisor_error940 (hcorrected heligible) hfail))
    · obtain ⟨hcap, hgcd⟩ := leaf_excluded_selected_frequency940 heligible
      exact hexcluded hcap hgcd
  constructor
  all_goals
    obtain ⟨δ₀, hδ₀, h⟩ := hbare
    refine ⟨δ₀, hδ₀, ?_⟩
    intro δ hδ hδlt
    obtain ⟨κ₀, hκ₀, h⟩ := h δ hδ hδlt
    refine ⟨κ₀, hκ₀, ?_⟩
    intro κ hκ hκle
    obtain ⟨c, hc, N₀, h⟩ := h κ hκ hκle
    refine ⟨c, 1, hc, zero_lt_one, N₀, ?_⟩
    intro N hN r _ _ _ j hj n hn hEven hXmax
  case' right => intro _
  all_goals
    have hX : 0 ≤ F γ N := (Real.exp_pos _).le
    have hP : 0 ≤ F γ N ^ (6 * δ) := Real.rpow_nonneg hX _
    have hD : 0 ≤ divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
      unfold divisorError
      exact add_nonneg
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hP) (sum_nonneg (fun q _ => by positivity)))
        (mul_nonneg (Nat.cast_nonneg _) (tsum_nonneg (fun q => by split_ifs <;> positivity)))
    rw [one_mul]
    exact (h N hN j hj n hn hEven hXmax).trans (le_add_of_nonneg_right (mul_nonneg hX hD))

end LeanLab.ExceptionalSet.Supply465
