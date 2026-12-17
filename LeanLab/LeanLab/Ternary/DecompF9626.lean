/-
SPLIT of smoothed_fourier_reference for FREE-nv-9 task9626.
The proof separates large and small denominators in a reduced Dirichlet
approximation. The large denominator case combines weighted cancellation with
the exponential sum main term. The small denominator case combines the coprime
major arc expansion with reduction to the full wheel class.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Feed1122Decomp379c
import LeanLab.Ternary.Feed1122Decomp420d

namespace LeanLab.Ternary.MMS.Task379
open Finset MeasureTheory
open scoped Interval

/-- LEAF: The large denominator minor arc step. The smoothed Harman weight has
as little cancellation as desired in a fixed wheel class, uniformly in the
reduced approximation, once the denominator is at least the fifth power of the
logarithm and satisfies the two arc size bounds. This is one weighted estimate. -/
theorem minor_arc_weighted_F9626 (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → Real.log x ^ (5 * A) ≤ q →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η * x ^ θ / ((wheel x).totient * Real.log x) := by
  simpa only [Task379.edgeCutoff, Task420.edgeCutoff] using
    Task420.minor_arc_weighted θ hθ hθ1 ε hε hε1 A hA

/-- LEAF: The large denominator main term step. The reference mean times the
smoothed exponential sum is as small as desired under the same large denominator
hypotheses. This is one unweighted exponential sum estimate with a scalar factor. -/
theorem minor_arc_main_F9626 (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → Real.log x ^ (5 * A) ≤ q →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        ‖((referenceMean x / Real.log x * (wheel x / (wheel x).totient) : ℝ) : ℂ) *
          ∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η * x ^ θ / ((wheel x).totient * Real.log x) := by
  simpa only [Task379.edgeCutoff, Task420.edgeCutoff] using
    Task420.minor_arc_main θ hθ hθ1 ε hε hε1 A hA

/-- LEAF: The small denominator major arc step. The smoothed weighted sum minus
the coprime residue main term, with the lcm modulus factor, is as small as desired
when the reduced denominator is below the fifth power of the logarithm and the
two arc size bounds hold. This is one major arc approximation estimate. -/
theorem major_arc_prop51_F9626 (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ a : ℤ, ∀ q : ℕ, 0 < q →
        Int.gcd a q = 1 → (q : ℝ) < Real.log x ^ (5 * A) →
        (q : ℝ) ≤ x ^ (2 * θ - 1) / Real.log x ^ (5 * A) →
        |(q : ℝ) * γ - a| < 1 / (x ^ (2 * θ - 1) / Real.log x ^ (5 * A)) →
        ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ) -
          ((referenceMean x / Real.log x *
              ((Nat.lcm (wheel x) q : ℝ) / (Nat.lcm (wheel x) q).totient) : ℝ) : ℂ) *
          ∑ n ∈ ((ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x])).filter (fun n => Nat.Coprime n q),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η * x ^ θ / ((wheel x).totient * Real.log x) := by
  simpa only [Task379.edgeCutoff, Task420.edgeCutoff] using
    Task420.major_arc_prop51 θ hθ hθ1 ε hε hε1 A hA

private theorem major_arc_reduction_clean_F9626 (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ q : ℕ, 0 < q →
        (q : ℝ) < Real.log x ^ (5 * A) →
        ‖((Task379.referenceMean x / Real.log x *
              ((Nat.lcm (wheel x) q : ℝ) / (Nat.lcm (wheel x) q).totient) : ℝ) : ℂ) *
          ∑ n ∈ ((ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x])).filter (fun n => Nat.Coprime n q),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ) -
          ((Task379.referenceMean x / Real.log x * (wheel x / (wheel x).totient) : ℝ) : ℂ) *
          ∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η * x ^ θ / ((wheel x).totient * Real.log x) := by
  intro η hη
  obtain ⟨M, hM, XM, hXM⟩ := Task420.Task704.referenceMean_bounded_by_sieve704
  have hM1 : 0 < M + 1 := by linarith
  have hη1 : 0 < η / (4 * (M + 1)) := by positivity
  have hη2 : 0 < η / (2 * (M + 1)) := by positivity
  obtain ⟨X₁, hX₁⟩ := Task420.Task5496.lcm_ratio_close A hA _ hη1
  obtain ⟨X₂, hX₂⟩ := Task420.Task5496.noncoprime_count θ hθ hθ1 A hA _ hη2
  obtain ⟨X₃, hX₃⟩ := Task420.Task5496.progression_count θ (by linarith)
  refine ⟨max (max X₁ X₂) (max X₃ (max XM 2)), fun x hx c hc γ q hq0 hqs => ?_⟩
  have hx₁ : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₂ : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₃ : X₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxM : XM ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hx
  have hx2 : (2 : ℝ) ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hx
  have hφ : (0 : ℝ) < (wheel x).totient := by
    exact_mod_cast Nat.totient_pos.mpr (Task420.wheel_pos x)
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hW : (0 : ℝ) < wheel x := by exact_mod_cast Task420.wheel_pos x
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos (by linarith) _
  have h1 := hX₁ x hx₁ q hq0 hqs
  have h2 := hX₂ x hx₂ c hc q hq0 hqs
  have h3 := hX₃ x hx₃ c
  have hm := hXM x hxM
  set S := (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]) with hS
  set T := S.filter (fun n => Nat.Coprime n q) with hT
  set D := S.filter (fun n => ¬ Nat.Coprime n q) with hD
  set f : ℕ → ℂ := fun n => ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ) with hf
  have hfn : ∀ n, ‖f n‖ ≤ 1 := by
    intro n
    simp only [hf]
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (edgeCutoff_nonneg _ _ _ _)]
    exact edgeCutoff_le_one _ _ _ _
  have hsumle : ∀ U : Finset ℕ, ‖∑ n ∈ U, f n‖ ≤ U.card := by
    intro U
    apply (norm_sum_le _ _).trans
    calc ∑ n ∈ U, ‖f n‖ ≤ ∑ n ∈ U, (1 : ℝ) := sum_le_sum (fun n _ => hfn n)
      _ = U.card := by simp
  have hsplit : ∑ n ∈ S, f n = ∑ n ∈ T, f n + ∑ n ∈ D, f n :=
    (sum_filter_add_sum_filter_not S (fun n => Nat.Coprime n q) f).symm
  set m := Task379.referenceMean x / Real.log x with hmdef
  set a := (Nat.lcm (wheel x) q : ℝ) / (Nat.lcm (wheel x) q).totient with hadef
  set b := (wheel x : ℝ) / (wheel x).totient with hbdef
  have hb0 : 0 < b := div_pos hW hφ
  have hexpr : ((m * a : ℝ) : ℂ) * ∑ n ∈ T, f n - ((m * b : ℝ) : ℂ) * ∑ n ∈ S, f n =
      (m : ℂ) * (((a - b : ℝ) : ℂ) * ∑ n ∈ T, f n - (b : ℂ) * ∑ n ∈ D, f n) := by
    rw [hsplit]; push_cast; ring
  have hTS : (T.card : ℝ) ≤ S.card := by exact_mod_cast card_filter_le S _
  have hmabs : |m| ≤ M / Real.log x := by
    rw [hmdef, abs_div, abs_of_pos hL]
    exact div_le_div_of_nonneg_right hm hL.le
  have hinner : ‖((a - b : ℝ) : ℂ) * ∑ n ∈ T, f n - (b : ℂ) * ∑ n ∈ D, f n‖ ≤
      η / (4 * (M + 1)) * b * T.card + b * D.card := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hb0]
    apply add_le_add
    · exact mul_le_mul h1 (hsumle T) (norm_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_left (hsumle D) hb0.le
  have hWS : (wheel x : ℝ) * T.card ≤ 2 * x ^ θ :=
    (mul_le_mul_of_nonneg_left hTS hW.le).trans h3
  have hbT : b * T.card ≤ 2 * x ^ θ / (wheel x).totient := by
    rw [hbdef, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hWS hφ.le
  have hbD : b * D.card ≤ η / (2 * (M + 1)) * x ^ θ / (wheel x).totient := by
    rw [hbdef, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h2 hφ.le
  rw [hexpr, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hin0 : 0 ≤ η / (4 * (M + 1)) * b * T.card + b * D.card := by positivity
  have hbound : η / (4 * (M + 1)) * b * T.card + b * D.card ≤
      (η / (M + 1)) * x ^ θ / (wheel x).totient := by
    have e1 : η / (4 * (M + 1)) * b * T.card ≤
        η / (4 * (M + 1)) * (2 * x ^ θ / (wheel x).totient) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hbT hη1.le
    have e2 : η / (4 * (M + 1)) * (2 * x ^ θ / (wheel x).totient) +
        η / (2 * (M + 1)) * x ^ θ / (wheel x).totient =
        (η / (M + 1)) * x ^ θ / (wheel x).totient := by
      field_simp; ring
    linarith
  calc |m| * ‖((a - b : ℝ) : ℂ) * ∑ n ∈ T, f n - (b : ℂ) * ∑ n ∈ D, f n‖
      ≤ (M / Real.log x) * ((η / (M + 1)) * x ^ θ / (wheel x).totient) :=
        mul_le_mul hmabs ((hinner).trans hbound) (norm_nonneg _) (by positivity)
    _ = (M / (M + 1)) * (η * x ^ θ / ((wheel x).totient * Real.log x)) := by
        field_simp
    _ ≤ 1 * (η * x ^ θ / ((wheel x).totient * Real.log x)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [div_le_one hM1]; linarith
    _ = _ := one_mul _

/-- LEAF: The small denominator reduction step. The coprime residue main term
with the lcm modulus factor differs from the full wheel class main term with the
wheel modulus factor by as little as desired. This is one norm estimate for the
difference of two explicit main terms. -/
theorem major_arc_reduction_F9626 (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (A : ℝ) (hA : 1 ≤ A) :
    ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ∀ q : ℕ, 0 < q →
        (q : ℝ) < Real.log x ^ (5 * A) →
        ‖((referenceMean x / Real.log x *
              ((Nat.lcm (wheel x) q : ℝ) / (Nat.lcm (wheel x) q).totient) : ℝ) : ℂ) *
          ∑ n ∈ ((ints (x - x ^ θ / 3) (x + x ^ θ)).filter
              (fun n => n ≡ c [MOD wheel x])).filter (fun n => Nat.Coprime n q),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ) -
          ((referenceMean x / Real.log x * (wheel x / (wheel x).totient) : ℝ) : ℂ) *
          ∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]),
            ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤
          η * x ^ θ / ((wheel x).totient * Real.log x) := by
  exact major_arc_reduction_clean_F9626 θ hθ hθ1 ε hε hε1 A hA

/-- Assembly of the smoothed Fourier estimate from the four arc leaves.
The statement is the exact target statement. No sorry occurs in this proof. -/
theorem smoothed_fourier_reference_F9626 (θ : ℝ) (hθ : 11 / 20 < θ) (hθ1 : θ < 1) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : ∀ η : ℝ, 0 < η → ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ c : ℕ, Nat.Coprime c (wheel x) → ∀ γ : ℝ, ‖∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]), ((Task361.harmanMajorant x n * edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ) - ((referenceMean x / Real.log x * (wheel x / (wheel x).totient) : ℝ) : ℂ) * ∑ n ∈ (ints (x - x ^ θ / 3) (x + x ^ θ)).filter (fun n => n ≡ c [MOD wheel x]), ((edgeCutoff ε θ x n : ℝ) : ℂ) * e (n * γ)‖ ≤ η * x ^ θ / ((wheel x).totient * Real.log x) := by
  intro η hη
  have hη2 : 0 < η / 2 := by linarith
  obtain ⟨X₁, h₁⟩ := minor_arc_weighted_F9626 θ hθ hθ1 ε hε hε1 1 le_rfl (η / 2) hη2
  obtain ⟨X₂, h₂⟩ := minor_arc_main_F9626 θ hθ hθ1 ε hε hε1 1 le_rfl (η / 2) hη2
  obtain ⟨X₃, h₃⟩ := major_arc_prop51_F9626 θ hθ hθ1 ε hε hε1 1 le_rfl (η / 2) hη2
  obtain ⟨X₄, h₄⟩ := major_arc_reduction_F9626 θ hθ hθ1 ε hε hε1 1 le_rfl (η / 2) hη2
  obtain ⟨X₅, h₅⟩ := Task420.dirichlet_Q_ge_two θ hθ
  refine ⟨max (max X₁ X₂) (max X₃ (max X₄ X₅)), fun x hx c hc γ => ?_⟩
  have hx₁ : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₂ : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₃ : X₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx₄ : X₄ ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hx
  have hx₅ : X₅ ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hx
  set Q := x ^ (2 * θ - 1) / Real.log x ^ (5 * (1 : ℝ)) with hQ
  have hQ2 : 2 ≤ Q := h₅ x hx₅
  have hN : 0 < ⌊Q⌋₊ := Nat.floor_pos.mpr (by linarith)
  obtain ⟨a, q, hq0, hqN, hgcd, happ⟩ := Task420.dirichlet_reduced γ hN
  have hqQ : (q : ℝ) ≤ Q := le_trans (by exact_mod_cast hqN) (Nat.floor_le (by linarith))
  have happ' : |(q : ℝ) * γ - a| < 1 / Q := by
    refine lt_of_le_of_lt happ ?_
    apply one_div_lt_one_div_of_lt (by linarith)
    exact Nat.lt_floor_add_one Q
  have hsum : η / 2 * x ^ θ / ((wheel x).totient * Real.log x) +
      η / 2 * x ^ θ / ((wheel x).totient * Real.log x) =
      η * x ^ θ / ((wheel x).totient * Real.log x) := by ring
  rcases le_or_gt (Real.log x ^ (5 * (1 : ℝ))) (q : ℝ) with hbig | hsmall
  · have a1 := h₁ x hx₁ c hc γ a q hq0 hgcd hbig hqQ happ'
    have a2 := h₂ x hx₂ c hc γ a q hq0 hgcd hbig hqQ happ'
    rw [← hsum]
    exact (norm_sub_le _ _).trans (add_le_add a1 a2)
  · have a3 := h₃ x hx₃ c hc γ a q hq0 hgcd hsmall hqQ happ'
    have a4 := h₄ x hx₄ c hc γ q hq0 hsmall
    rw [← hsum]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a3 a4)

end LeanLab.Ternary.MMS.Task379
