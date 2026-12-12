import LeanLab.ExceptionalSet.UpJ200.Decomp559b
import LeanLab.ExceptionalSet.SPLIT_leaf_absent_major_formula

namespace LeanLab.ExceptionalSet.DecompF8326

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)

/-- LEAF. The even-frequency half fixes the floor value to be even and uses only the
frequency equal to that floor value. It gives a positive lower constant, a positive error
coefficient and a length threshold for the major arc estimate at conductor one. -/
theorem LEAF_absent_even_estimate (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          SelectedRealZero a (F γ N ^ (6 * δ)) 1 →
          ∀ n ∈ window γ N, Even (nu γ n) →
            ((nu γ n : ℤ) : ℝ) ≤ F γ N →
              c * F γ N ≤
                (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re +
                  A * F γ N * divisorError 1 (F γ N ^ (6 * δ)) (nu γ n) := by
  obtain ⟨δ₀, hδ₀, hδ⟩ :=
    LeanLab.ExceptionalSet.UpJ200.AbsentSelected732.absent_selected_of_gallagher γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδsmall
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδ hδsmall
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκsmall
  obtain ⟨c, A, hc, hA, N₀, hN⟩ := hκ κ hκ hκsmall
  refine ⟨c, A, hc, hA, N₀, ?_⟩
  intro N hN hs n hn heven hm
  have hF : 1 ≤ F γ N :=
    Real.one_le_exp (Real.rpow_nonneg (Real.log_natCast_nonneg N) γ)
  have hP : 1 ≤ F γ N ^ (6 * δ) := Real.one_le_rpow hF (by positivity)
  have hh := hN N hN 1 (by norm_num) (by simpa using hP) hs 0 (Or.inl rfl) n hn
    (by simpa using heven) (by simpa using hm) rfl
  simpa using hh

/-- LEAF. The odd-frequency half fixes the floor value to be odd and uses only the
frequency one above that floor value. It gives a positive lower constant, a positive error
coefficient and a length threshold for the major arc estimate at conductor one. -/
theorem LEAF_absent_odd_estimate (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          SelectedRealZero a (F γ N ^ (6 * δ)) 1 →
          ∀ n ∈ window γ N, ¬ Even (nu γ n) →
            ((nu γ n + 1 : ℤ) : ℝ) ≤ F γ N →
              c * F γ N ≤
                (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + 1)).re +
                  A * F γ N * divisorError 1 (F γ N ^ (6 * δ)) (nu γ n + 1) := by
  obtain ⟨δ₀, hδ₀, hδ⟩ :=
    LeanLab.ExceptionalSet.UpJ200.AbsentSelected732.absent_selected_of_gallagher γ h1 h2 a ha
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ hδsmall
  obtain ⟨κ₀, hκ₀, hκ⟩ := hδ δ hδ hδsmall
  refine ⟨κ₀, hκ₀, ?_⟩
  intro κ hκ hκsmall
  obtain ⟨c, A, hc, hA, N₀, hN⟩ := hκ κ hκ hκsmall
  refine ⟨c, A, hc, hA, N₀, ?_⟩
  intro N hN hs n hn hodd hm
  have hF : 1 ≤ F γ N :=
    Real.one_le_exp (Real.rpow_nonneg (Real.log_natCast_nonneg N) γ)
  have hP : 1 ≤ F γ N ^ (6 * δ) := Real.one_le_rpow hF (by positivity)
  have heven : Even (nu γ n + 1) := by
    obtain ⟨k, hk⟩ := Int.not_even_iff_odd.mp hodd
    exact ⟨k + 1, by omega⟩
  have hh := hN N hN 1 (by norm_num) (by simpa using hP) hs 1 (Or.inr rfl) n hn
    heven (by simpa using hm) rfl
  simpa using hh

/-- LEAF. The divisor error is nonnegative for every conductor, truncation value and
frequency. Thus increasing the error coefficient can only increase the right hand side. -/
theorem LEAF_divisor_error_nonneg (r : ℕ) (P : ℝ) (m : ℤ) :
    0 ≤ divisorError r P m := by
  have hsum : 0 ≤ ∑ q ∈ (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q),
      (q : ℝ) / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) :=
    Finset.sum_nonneg (fun q _ => by positivity)
  have htsum : 0 ≤ ∑' q : ℕ, if P < (q : ℝ) ∧ r ∣ q then
      1 / ((q.totient : ℝ) * ((q / Int.gcd m q).totient : ℝ)) else 0 :=
    tsum_nonneg (fun q => by split_ifs <;> positivity)
  unfold divisorError
  rcases lt_or_ge 0 P with hP | hP
  · exact add_nonneg (mul_nonneg (div_nonneg (by positivity) hP.le) hsum)
      (mul_nonneg (by positivity) htsum)
  · have hzero : ⌊P⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hempty : (Icc 1 ⌊P⌋₊).filter (fun q => r ∣ q) = ∅ := by
      rw [hzero]
      have hI : (Icc 1 (0 : ℕ)) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro q hq
        simp only [Finset.mem_Icc] at hq
        omega
      rw [hI, Finset.filter_empty]
    rw [hempty, Finset.sum_empty, mul_zero, zero_add]
    exact mul_nonneg (by positivity) htsum

/-- Assembly of the absent-character estimate from the even and odd frequency halves. -/
theorem leaf_absent_selected_F8326 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              Even (nu γ n + j) → ((nu γ n + j : ℤ) : ℝ) ≤ F γ N →
              r = 1 →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
  obtain ⟨δe, hδe, he⟩ := LEAF_absent_even_estimate γ h1 h2 a ha
  obtain ⟨δo, hδo, ho⟩ := LEAF_absent_odd_estimate γ h1 h2 a ha
  refine ⟨min δe δo, lt_min hδe hδo, ?_⟩
  intro δ hδ hδsmall
  obtain ⟨hδe', hδo'⟩ := lt_min_iff.mp hδsmall
  obtain ⟨κe, hκe, he⟩ := he δ hδ hδe'
  obtain ⟨κo, hκo, ho⟩ := ho δ hδ hδo'
  refine ⟨min κe κo, lt_min hκe hκo, ?_⟩
  intro κ hκ hκsmall
  obtain ⟨hκe', hκo'⟩ := le_min_iff.mp hκsmall
  obtain ⟨ce, Ae, hce, hAe, Ne, he⟩ := he κ hκ hκe'
  obtain ⟨co, Ao, hco, hAo, No, ho⟩ := ho κ hκ hκo'
  refine ⟨min ce co, max Ae Ao, lt_min hce hco, lt_of_lt_of_le hAe (le_max_left _ _),
    max Ne No, ?_⟩
  intro N hN
  obtain ⟨hNe, hNo⟩ := max_le_iff.mp hN
  intro r hr hrP hs j hj n hn heven hm hr1
  subst hr1
  have hX : 0 ≤ F γ N := (Real.exp_pos _).le
  have hD : ∀ m : ℤ, 0 ≤ divisorError 1 (F γ N ^ (6 * δ)) m :=
    fun m => LEAF_divisor_error_nonneg 1 _ m
  have transfer : ∀ (ci Ai c A d Y X : ℝ), 0 ≤ X → 0 ≤ d → c ≤ ci → Ai ≤ A →
      ci * X ≤ Y + Ai * X * d → c * X ≤ Y + A * X * d := by
    intro ci Ai c A d Y X hX' hd hci hAi h
    have h1 : c * X ≤ ci * X := mul_le_mul_of_nonneg_right hci hX'
    have h2 : Ai * X * d ≤ A * X * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAi hX') hd
    linarith only [h1, h2, h]
  by_cases hν : Even (nu γ n)
  · have hj0 : j = 0 := by
      rcases hj with h | h
      · exact h
      · exfalso
        subst h
        obtain ⟨k, hk⟩ := heven
        obtain ⟨l, hl⟩ := hν
        omega
    subst hj0
    simpa using transfer ce Ae (min ce co) (max Ae Ao)
      (divisorError 1 (F γ N ^ (6 * δ)) (nu γ n)) _ _
      hX (hD (nu γ n)) (min_le_left _ _) (le_max_left _ _)
      (by simpa using he N hNe hs n hn hν (by simpa using hm))
  · have hj1 : j = 1 := by
      rcases hj with h | h
      · exfalso
        subst h
        exact hν (by simpa using heven)
      · exact h
    subst hj1
    simpa using transfer co Ao (min ce co) (max Ae Ao)
      (divisorError 1 (F γ N ^ (6 * δ)) (nu γ n + 1)) _ _
      hX (hD (nu γ n + 1)) (min_le_right _ _) (le_max_right _ _)
      (by simpa using ho N hNo hs n hn hν (by simpa using hm))

end LeanLab.ExceptionalSet.DecompF8326
