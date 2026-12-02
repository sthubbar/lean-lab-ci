import LeanLab.ExceptionalSet.Decomp467b
import LeanLab.ExceptionalSet.Lemma9Proved1129
import LeanLab.ExceptionalSet.ProgressionDisplay16732

/-!
P0082 pages 360 to 364. The proved discrepancy theorem supplies the explicit
Lemma 4 input of the existing progression and divisor estimates.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Task767

open Finset
open BrudernPerelli1998 (F)
open U1539 (nu calE)
open U1539.KaracubaSplit (lemma4_proved)

/-- P0082 page 360 display 16 with Lemma 4 supplied by its proved companion. -/
theorem floor_progression_discrepancy :
    type_of% (floor_progression_discrepancy732 lemma4_proved) :=
  floor_progression_discrepancy732 lemma4_proved

/-- P0082 page 360 display 16. The full half interval count in a divisibility
class has the uniform upper envelope needed for both adjacent shifts. -/
theorem divisibility_count_upper (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∀ N : ℕ, 2 ≤ N → ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ F γ N ^ (1 / 2 : ℝ) →
        ∀ j : ℤ, (((Ioc (N / 2) N).filter (fun n => (d : ℤ) ∣ nu γ n + j)).card : ℝ) ≤
          C * ((N : ℝ) / d + N / calE γ κ N) := by
  obtain ⟨κ₀, B, hκ₀, hB, hcount⟩ := floor_progression_discrepancy γ h1 h2
  refine ⟨κ₀, B + 1, hκ₀, by positivity, fun κ _ hκ N hN d hd hdX j => ?_⟩
  have h := hcount N hN d hd hdX (-j)
  simp only [sub_neg_eq_add] at h
  have hE : calE γ κ N ≤ calE γ κ₀ N := by
    unfold calE
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right hκ
      (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) _)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  calc
    _ ≤ (N : ℝ) / (2 * d) + B * N / calE γ κ₀ N := by
      linarith [(abs_le.mp h).2]
    _ ≤ (N : ℝ) / d + B * N / calE γ κ N := by
      apply add_le_add
      · apply div_le_div_of_nonneg_left (Nat.cast_nonneg N) hd0
        linarith
      · exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hE
    _ ≤ _ := by
      have hx : 0 ≤ (N : ℝ) / d := by positivity
      have hy : 0 ≤ (N : ℝ) / calE γ κ N := div_nonneg (Nat.cast_nonneg N) (Real.exp_pos _).le
      rw [mul_div_assoc]
      nlinarith [mul_nonneg hB hx]

/-- P0082 page 364 display 22 on the full half interval. The residue
count also handles either adjacent integer and any integer shift. -/
theorem large_gcd_count_full (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (1 / 2 : ℝ) → ∀ j : ℤ,
        (((Ioc (N / 2) N).filter (fun n =>
          (r : ℝ) / 24 ≤ (Int.gcd (nu γ n + j) r : ℝ))).card : ℝ) ≤
            24 * (C * N * r.divisors.card + C * N / calE γ κ N *
              ∑ d ∈ r.divisors, (d : ℝ)) / r := by
  obtain ⟨κ, C, hκ, hC, hp⟩ := divisibility_count_upper γ h1 h2
  refine ⟨κ, C, hκ, hC, fun N hN r hr hrX j => ?_⟩
  have hr0 : 0 < r := by omega
  apply Supply465.large_gcd_of_progressions (Ioc (N / 2) N) (fun n => nu γ n + j)
    r hr0 C (calE γ κ N) N (Real.exp_pos _)
  intro d hd
  have hdr : d ≤ r := Nat.le_of_dvd hr0 (Nat.mem_divisors.mp hd).1
  exact hp κ hκ le_rfl N hN d (Nat.pos_of_mem_divisors hd)
    ((by exact_mod_cast hdr : (d : ℝ) ≤ r).trans hrX) j

/-- P0082 pages 360 to 362 Lemma 5. The exact floor-window divisor envelope
bound used by the lab, with its discrepancy input discharged. -/
theorem divisor_error_mean : type_of% @Supply465.leaf_error_mean :=
  Decomp467b.error_mean lemma4_proved

/-- P0082 page 364 display 22 and the following sentence.
The exact large-conductor gcd count with its discrepancy input discharged. -/
theorem large_gcd_count : type_of% @Supply465.leaf_large_gcd :=
  Supply465.large_gcd_from_lemma4 lemma4_proved

#print axioms divisibility_count_upper
#print axioms large_gcd_count_full

end LeanLab.ExceptionalSet.Task767
