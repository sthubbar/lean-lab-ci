import LeanLab.HelfgottMajor.S2G4BoxFalseOf
import LeanLab.HelfgottMajor.NegativeBottomOrderZeroBracket735
import LeanLab.HelfgottMajor.SPLIT_negative_bottom_order_lower_window

/-!
A single zero contradicts the lower window budget at modulus 19.
The endpoint signs are supplied by the external interval check.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.HelfgottMajor

/-- The quarter budget formed from display 16.21 on page 431 is exceeded at modulus 19
whenever there is a zero in the lower window and the cutoff is at least three halves.
Conditional on a zero in the window. -/
theorem negative_bottom_order_lower_window_bound_fails_at_nineteen
    (χ : DirichletCharacter ℂ 19) {z : ℂ} {T : ℝ} (hT : 3 / 2 ≤ T)
    (hzero : DirichletCharacter.LFunction χ z = 0)
    (hre₀ : 0 < z.re) (hre₁ : z.re < 1)
    (him₀ : -(3 / 2) < z.im) (him₁ : z.im < -(5 / 4)) :
    (0.15 * Real.log (19 : ℝ) + 3.389) / 4 <
      (∑' ρ : {ρ : ℂ // DirichletCharacter.LFunction χ ρ = 0 ∧
        0 < ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T},
        Set.indicator {ρ | -(3 / 2) < ρ.val.im ∧ ρ.val.im < -(5 / 4)}
          (fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ.val : ℝ)) ρ) := by
  let z₀ : ZeroCount1623.ZeroIdx χ T :=
    ⟨z, hzero, hre₀, hre₁, (abs_le.mpr ⟨by linarith, by linarith⟩).trans hT⟩
  let W : Set (ZeroCount1623.ZeroIdx χ T) := {ρ | -(3 / 2) < ρ.val.im ∧ ρ.val.im < -(5 / 4)}
  let f : ZeroCount1623.ZeroIdx χ T → ℝ :=
    W.indicator fun ρ => (ZeroCount1623.mult χ ρ.val : ℝ)
  have hzW : z₀ ∈ W := ⟨him₀, him₁⟩
  have hterm : (1 : ℝ) ≤ f z₀ := by
    dsimp only [f]
    rw [Set.indicator_of_mem hzW]
    have hne : z ≠ 1 := by
      intro h
      rw [h] at hre₁
      norm_num at hre₁
    exact_mod_cast DecompJ1153.one_le_analyticOrderNatAt_LFunction 19 χ z hne hzero
  have hsum := (ZeroCount1623.summable_zeroIdx χ T f).le_tsum z₀
    (fun ρ _ => Set.indicator_nonneg (fun _ _ => Nat.cast_nonneg _) ρ)
  have hlog : Real.log 19 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), show (3 : ℝ) = (3 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    calc
      (19 : ℝ) < (2.7 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ Real.exp 1 ^ (3 : ℕ) := by
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have hbudget : (0.15 * Real.log (19 : ℝ) + 3.389) / 4 < 1 := by linarith
  exact hbudget.trans_le (hterm.trans hsum)

/-- The two signs in the external certificate imply that the bounds copied into the lower window
split are false. The signs are the only numerical L function inputs. -/
theorem negative_bottom_order_lower_window_refutes_at_nineteen
    (χ : DirichletCharacter ℂ 19) (hprim : χ.IsPrimitive) (hodd : χ.Odd) :
    let s (t : ℝ) : ℂ := 1 / 2 + t * Complex.I
    let W (t : ℝ) : ℂ := (19 : ℂ) ^ ((s t - 1 / 2) / 2) * χ.completedLFunction (s t)
    (W (-1.461)).re < 0 → 0 < (W (-1.459)).re →
      ¬ (type_of% @Decomp431a.negative_bottom_order_lower_window_at_max) ∧
      ¬ (type_of% @Decomp431a.negative_bottom_order_lower_window_split) ∧
      ¬ (type_of% @Decomp431a.negative_bottom_order_lower_window) := by
  dsimp only
  intro hleft hright
  obtain ⟨t, ht, hzero⟩ := critical_line_zero_of_completed_re_signs χ hprim hodd
    (a := -1.461) (b := -1.459) (by norm_num) hleft hright
  let z : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hre : z.re = 1 / 2 := by norm_num [z, Complex.mul_re]
  have him : z.im = t := by norm_num [z, Complex.mul_im]
  have hbad := negative_bottom_order_lower_window_bound_fails_at_nineteen χ
    (T := 3 / 2) le_rfl hzero (by rw [hre]; norm_num) (by rw [hre]; norm_num)
    (by rw [him]; linarith [ht.1]) (by rw [him]; linarith [ht.2])
  exact ⟨fun h => (not_le_of_gt hbad) (by simpa using h 19 χ),
    fun h => (not_le_of_gt hbad) (by simpa using h 19 χ (3 / 2)),
    fun h => (not_le_of_gt hbad) (by simpa using h 19 χ (3 / 2))⟩

/-- Conrey character 19.14 is the unique character sending the generator two to the
specified eighteenth root of unity. It is primitive and odd as in Part I page 81. -/
theorem conrey_nineteen_fourteen_exists_unique :
    ∃! χ : DirichletCharacter ℂ 19,
      χ.IsPrimitive ∧ χ.Odd ∧ χ 2 = Complex.exp (2 * Real.pi * Complex.I * (7 / 18)) := by
  let _ : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  let g : (ZMod 19)ˣ := Units.mk0 2 (by decide)
  have hgval : (g : ZMod 19) = 2 := rfl
  have hgord : orderOf g = 18 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by norm_num)
    · apply Units.ext
      change (2 : ZMod 19) ^ 18 = 1
      decide
    · intro p hp hpd
      have hcases : p = 2 ∨ p = 3 := by
        change p ∣ 2 * 3 ^ 2 at hpd
        rcases hp.dvd_mul.mp hpd with h | h
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h)
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.dvd_of_dvd_pow h))
      rcases hcases with rfl | rfl
      · intro h
        have hn : (2 : ZMod 19) ^ 9 ≠ 1 := by decide
        exact hn (congrArg Units.val h)
      · intro h
        have hn : (2 : ZMod 19) ^ 6 ≠ 1 := by decide
        exact hn (congrArg Units.val h)
  have hcard : Fintype.card (ZMod 19)ˣ = 18 := by rw [ZMod.card_units]
  have hg : ∀ x, x ∈ Subgroup.zpowers g := by
    have heq : Subgroup.zpowers g = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_zpowers, hgord, Nat.card_eq_fintype_card, hcard]
    simp [heq]
  let r : ℂ := Complex.exp (2 * Real.pi * Complex.I * (7 / 18))
  have hroot : IsPrimitiveRoot r 18 := by
    exact Complex.isPrimitiveRoot_exp_of_coprime 7 18 (by decide) (by decide)
  let ζ : ℂˣ := Units.mk0 r (Complex.exp_ne_zero _)
  have hζ : ζ ∈ rootsOfUnity (Fintype.card (ZMod 19)ˣ) ℂ := by
    rw [hcard, mem_rootsOfUnity]
    exact Units.ext hroot.pow_eq_one
  let χ : DirichletCharacter ℂ 19 := MulChar.ofRootOfUnity hζ hg
  have hvalue : χ 2 = r := by
    have h := MulChar.ofRootOfUnity_spec hζ hg
    rw [hgval] at h
    exact h
  have hg9 : (2 : ZMod 19) ^ 9 = -1 := by decide
  have hodd : χ.Odd := by
    change χ (-1) = -1
    rw [← hg9, map_pow, hvalue]
    calc
      r ^ 9 = Complex.exp ((7 : ℕ) * (Real.pi * Complex.I)) := by
        rw [show r = Complex.exp (2 * Real.pi * Complex.I * (7 / 18)) from rfl,
          ← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      _ = (-1 : ℂ) ^ 7 := by rw [Complex.exp_nat_mul, Complex.exp_pi_mul_I]
      _ = -1 := by norm_num
  have hne : χ ≠ 1 := by
    intro he
    have h := hodd
    change χ (-1) = -1 at h
    rw [he, MulChar.one_apply isUnit_neg_one] at h
    norm_num at h
  have hprim : χ.IsPrimitive := by
    change χ.conductor = 19
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 19)).mp χ.conductor_dvd_level with h | h
    · exact False.elim (hne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h))
    · exact h
  refine ⟨χ, ⟨hprim, hodd, hvalue⟩, ?_⟩
  intro ψ hψ
  apply (MulChar.eq_iff hg ψ χ).mpr
  rw [hgval, hψ.2.2, hvalue]


end LeanLab.HelfgottMajor
