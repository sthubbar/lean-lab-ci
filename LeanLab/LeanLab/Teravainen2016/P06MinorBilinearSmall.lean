/-
Teräväinen, arXiv:1611.08585v2, displays 8.3 to 8.5 and Case 2 in Section 10.4.
The second modulus is one and the frequency index is one.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.P06MinorCharacters
import LeanLab.Teravainen2016.P06MinorTypeII

open Finset
open LeanLab.PNTPort.LargeSieve (e)

namespace LeanLab.Teravainen2016.P06

/-- For the small primary sieve factor, remove the product residue down to
the base modulus by a character and apply the linear rational kernel. -/
theorem typeII_small_primary_bilinear_sq_le {A B c : ℤ} (hAB : A ≤ B)
    {D v : ℕ} (hD : 0 < D) (hv : 0 < v) (hDv : v ∣ D) (hc : IsCoprime c (D : ℤ))
    (N : Finset ℤ) (l u : ℤ → ℤ) (a b : ℤ → ℂ) (R : ℕ)
    (hspan : ∀ n₁ ∈ N, ∀ n₂ ∈ N, |n₁ - n₂| ≤ (R : ℤ) * v)
    {α : ℝ} {p : ℤ} {q : ℕ} (hq : 1 ≤ q) (hp : IsCoprime p (q : ℤ))
    (hα : |(v : ℝ) ^ 2 * α - (p : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    let L := 1 + ((B : ℝ) - A) / v
    let Y := L * R
    ‖∑ m ∈ Ioc A B, a m *
      ∑ n ∈ N.filter (fun n => l n < m ∧ m ≤ u n ∧ m * n ≡ c [ZMOD (D : ℤ)]),
        b n * e ((m : ℝ) * ((n : ℝ) * α))‖ ^ 2 ≤
      (∑ m ∈ Ioc A B, ‖a m‖ ^ 2) * ((∑ n ∈ N, ‖b n‖ ^ 2) *
        (L + 24 * (Y / q + R + q) * (1 + Real.log q + Real.log R))) := by
  intro L Y
  let : NeZero D := ⟨hD.ne'⟩
  have hdv : (v : ℤ) ∣ (D : ℤ) := by exact_mod_cast hDv
  have hcv := hc.of_isCoprime_of_dvd_right hdv
  have hunit : IsUnit (c : ZMod D) := by
    apply isCoprime_zero_right.mp
    simpa using hc.map (Int.castRingHom (ZMod D))
  let P (m n : ℤ) := l n < m ∧ m ≤ u n ∧ m * n ≡ c [ZMOD (v : ℤ)]
  let F (m n : ℤ) := if P m n then a m * (b n * e ((m : ℝ) * ((n : ℝ) * α))) else 0
  obtain ⟨χ, hχ⟩ := typeII_exists_character_ge_product_residue (Ioc A B) N
    (fun m : ℤ => (m : ZMod D)) (fun n : ℤ => (n : ZMod D)) hunit F
  let a' (m : ℤ) := χ (m : ZMod D) * a m
  let b' (n : ℤ) := χ (n : ZMod D) * b n
  have hprod (m n : ℤ) : ((m : ZMod D) * (n : ZMod D) = (c : ZMod D)) ↔
      m * n ≡ c [ZMOD (D : ℤ)] := by
    rw [← Int.cast_mul, ZMod.intCast_eq_intCast_iff]
  have hl :
      (∑ m ∈ Ioc A B, a m *
        ∑ n ∈ N.filter (fun n => l n < m ∧ m ≤ u n ∧ m * n ≡ c [ZMOD (D : ℤ)]),
          b n * e ((m : ℝ) * ((n : ℝ) * α))) =
        ∑ m ∈ Ioc A B, ∑ n ∈ N, if m * n ≡ c [ZMOD (D : ℤ)] then F m n else 0 := by
    simp only [sum_filter, mul_sum, F]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    by_cases h : m * n ≡ c [ZMOD (D : ℤ)]
    · simp [P, h, h.of_dvd hdv, mul_ite]
    · simp [h]
  have hr :
      (∑ m ∈ Ioc A B, ∑ n ∈ N, χ (m : ZMod D) * χ (n : ZMod D) * F m n) =
        ∑ m ∈ Ioc A B, a' m * ∑ n ∈ N.filter (P m), b' n * e ((m : ℝ) * ((n : ℝ) * α)) := by
    simp only [sum_filter, mul_sum, F, a', b']
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    split_ifs
    · ring
    · simp
  simp_rw [hprod] at hχ
  rw [← hl, hr] at hχ
  have hbox := typeII_single_modulus_rational_sq_le hAB v R hv hcv N l u hspan a' b' hq hp hα
  have htwist (x : ℤ) (f : ℤ → ℂ) : ‖χ (x : ZMod D) * f x‖ ≤ ‖f x‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)
  have hmass₁ : (∑ m ∈ Ioc A B, ‖a' m‖ ^ 2) ≤ ∑ m ∈ Ioc A B, ‖a m‖ ^ 2 :=
    sum_le_sum fun m _ => pow_le_pow_left₀ (norm_nonneg _) (htwist m a) 2
  have hmass₂ : (∑ n ∈ N, ‖b' n‖ ^ 2) ≤ ∑ n ∈ N, ‖b n‖ ^ 2 :=
    sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (htwist n b) 2
  have hL : 0 ≤ L := by
    have hab : (A : ℝ) ≤ B := by exact_mod_cast hAB
    dsimp [L]
    positivity
  have hlogq := Real.log_natCast_nonneg q
  have hlogR := Real.log_natCast_nonneg R
  refine (pow_le_pow_left₀ (norm_nonneg _) hχ 2).trans (hbox.trans ?_)
  apply mul_le_mul hmass₁ (mul_le_mul_of_nonneg_right hmass₂ ?_) <;> positivity

end LeanLab.Teravainen2016.P06
