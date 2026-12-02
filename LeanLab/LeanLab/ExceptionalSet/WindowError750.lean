import LeanLab.ExceptionalSet.UpJ200.Decomp527a
import LeanLab.ExceptionalSet.Lemma9Proved1129
import LeanLab.ExceptionalSet.DecompF1256

/-!
Brüdern and Perelli 1998, pages 359 to 362, Lemma 5.
Source https://doi.org/10.5802/aif.1621
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.WindowError750

open Finset
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open Decomp527a (divisorError error_mean)

/-- P0082 page 360 Lemma 5 on the floor window. The two adjacent
frequencies obey the stated first moment bound for the sum of the
positive divisor envelopes in displays 14 and 15. -/
theorem lemma5_window_envelope_task750 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            let P := F γ N ^ (6 * δ)
            ∑ n ∈ window γ N, (divisorError r P (nu γ n) + divisorError r P (nu γ n + 1)) ≤
              C * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨δ₀, hδ₀, hmean⟩ := error_mean
    LeanLab.ExceptionalSet.U1539.KaracubaSplit.lemma4_proved γ h1 h2
  refine ⟨δ₀, hδ₀, fun δ hδ hδsmall => ?_⟩
  obtain ⟨κ₀, hκ₀, hmean⟩ := hmean δ hδ hδsmall
  refine ⟨κ₀, hκ₀, fun κ hκ hκsmall => ?_⟩
  obtain ⟨C, hC, N₀, hmean⟩ := hmean κ hκ hκsmall
  refine ⟨2 * C, by positivity, N₀, fun N hN r hr hrP => ?_⟩
  dsimp only
  rw [sum_add_distrib]
  have hzero := hmean N hN r hr hrP 0 (Or.inl rfl)
  have hone := hmean N hN r hr hrP 1 (Or.inr rfl)
  simp only [add_zero] at hzero
  linarith only [hzero, hone]

/-- P0082 page 363 case ii b and page 360 Lemma 5. Count floor indices
whose even frequency is in the prime product case and has a major arc
coefficient below half the pointwise lower scale. -/
theorem caseIIb_exceptional_count_task750 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          let X := F γ N
          let P := X ^ (6 * δ)
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ S : Finset ℕ, S ⊆ window γ N →
              (∀ n ∈ S, ∃ j : ℤ, (j = 0 ∨ j = 1) ∧
                Even (nu γ n + j) ∧ ((nu γ n + j : ℤ) : ℝ) ≤ X ∧
                1 < Int.gcd (nu γ n + j) r ∧
                (∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ nu γ n + j) ∧
                (R1 P X (nu γ n + j)).re < c * X) →
              (S.card : ℝ) ≤ C * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨δ₁, hδ₁, hcase⟩ :=
    Decomp559b.leaf_prime_product_selected_F1256 γ h1 h2 a ha
  obtain ⟨δ₂, hδ₂, hmean⟩ := lemma5_window_envelope_task750 γ h1 h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ hδsmall => ?_⟩
  obtain ⟨hδc, hδm⟩ := lt_min_iff.mp hδsmall
  obtain ⟨κ₁, hκ₁, hcase⟩ := hcase δ hδ hδc
  obtain ⟨κ₂, hκ₂, hmean⟩ := hmean δ hδ hδm
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun κ hκ hκsmall => ?_⟩
  obtain ⟨hκc, hκm⟩ := le_min_iff.mp hκsmall
  obtain ⟨c, A, hc, hA, Nc, hcase⟩ := hcase κ hκ hκc
  obtain ⟨B, hB, Nm, hmean⟩ := hmean κ hκ hκm
  refine ⟨c / 2, 2 * A * B / c, by positivity, by positivity, max Nc Nm, ?_⟩
  intro N hN X P r hr hrP hsel S hS hbad
  obtain ⟨hNc, hNm⟩ := max_le_iff.mp hN
  have hX : 0 < X := Real.exp_pos _
  have hP : 0 ≤ P := Real.rpow_nonneg hX.le _
  have hA' : 0 < A * X := mul_pos hA hX
  have hD (m : ℤ) : 0 ≤ divisorError r P m := Decomp527a.divisorError_nonneg r P m hP
  let D (n : ℕ) := divisorError r P (nu γ n) + divisorError r P (nu γ n + 1)
  have hthreshold (n : ℕ) (hn : n ∈ S) : c / (2 * A) ≤ D n := by
    obtain ⟨j, hj, hev, hm, hg, hp, hbad⟩ := hbad n hn
    have hmain := hcase N hNc r hr hrP hsel j hj n (hS hn) hev hm hg hp
    change c * X ≤ (R1 P X (nu γ n + j)).re + A * X * divisorError r P (nu γ n + j) at hmain
    have hb : c * X / 2 ≤ A * X * divisorError r P (nu γ n + j) := by
      linarith
    have hb' : c / (2 * A) ≤ divisorError r P (nu γ n + j) := by
      apply le_of_mul_le_mul_right _ hA'
      calc
        _ = c * X / 2 := by field_simp
        _ ≤ _ := by simpa only [mul_comm] using hb
    rcases hj with rfl | rfl
    · simp only [add_zero] at hb'
      exact hb'.trans (le_add_of_nonneg_right (hD _))
    · exact hb'.trans (le_add_of_nonneg_left (hD _))
  have hsum : (S.card : ℝ) * (c / (2 * A)) ≤ B * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by
    calc
      _ = ∑ _n ∈ S, c / (2 * A) := by simp
      _ ≤ ∑ n ∈ S, D n := sum_le_sum hthreshold
      _ ≤ ∑ n ∈ window γ N, D n :=
        sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => add_nonneg (hD _) (hD _))
      _ ≤ _ := hmean N hNm r hr hrP
  calc
    (S.card : ℝ) ≤ (B * N * calE γ κ N ^ (-(1 / 2 : ℝ))) / (c / (2 * A)) :=
      (le_div_iff₀ (by positivity)).mpr hsum
    _ = (2 * A * B / c) * N * calE γ κ N ^ (-(1 / 2 : ℝ)) := by field_simp

end LeanLab.ExceptionalSet.UpJ200.WindowError750
