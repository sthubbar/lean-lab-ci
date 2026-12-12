/-
Kumchev and Liu 2007, P0088. Proof of the Gauss sum bound leaf of SPLIT_low_theta_D25_split.lean,
and a proved twin of the character expansion bound that uses it. No existing file is edited.

The result gauss_sum_bound_proved has exactly the statement of the leaf
Task768m.leaf_D25_gauss_sum_bound. The proof is elementary and avoids primitive characters.
Write G of b for the sum over the units n of conj chi of n times e of b n over q.
First, for a unit u, G of u equals chi of u times G of 1, by the substitution n to u n, so the norms agree.
Second, Parseval for the additive characters of ZMod q: the sum over all b of the squared norm of G of b
equals q times phi of q, by expanding the double sum and using the orthogonality of the additive
characters, AddChar.sum_mulShift of Mathlib for the primitive character ZMod.stdAddChar.
Third, restricting the sum to the unit b, phi of q times the squared norm of G of 1 is at most q phi of q,
so the norm of G of 1 is at most sqrt q.

The result twin_D25_character_expansion_proved has exactly the statement of
Task768m.twin_D25_character_expansion, with the same proof, where the coefficient bound is
reproved from gauss_sum_bound_proved in place of the leaf.

AI wrote the Lean code. Goldbach is open; this file proves a classical Gauss sum bound only.
-/
import LeanLab.KumchevLiu2007.SPLIT_low_theta_D25_split

namespace LeanLab.KumchevLiu2007.Task768o

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Task556d BlockSplit628
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

theorem gauss_shift (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u : (ZMod q)ˣ) :
    ∑ n : (ZMod q)ˣ, starRingEnd ℂ (χ (n : ZMod q)) * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q)) =
      χ (u : ZMod q) * ∑ n : (ZMod q)ˣ, starRingEnd ℂ (χ (n : ZMod q)) *
        ZMod.stdAddChar ((1 : ZMod q) * (n : ZMod q)) := by
  rw [Finset.mul_sum]
  have h1 : ∀ n : (ZMod q)ˣ, starRingEnd ℂ (χ (n : ZMod q)) *
      ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q)) =
      χ (u : ZMod q) * (starRingEnd ℂ (χ ((u * n : (ZMod q)ˣ) : ZMod q)) *
        ZMod.stdAddChar ((1 : ZMod q) * ((u * n : (ZMod q)ˣ) : ZMod q))) := by
    intro n
    have hu : χ (u : ZMod q) * starRingEnd ℂ (χ (u : ZMod q)) = 1 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow]
      have := DirichletCharacter.unit_norm_eq_one χ u
      simp [Complex.normSq_eq_norm_sq, this]
    push_cast
    rw [map_mul χ, one_mul, map_mul (starRingEnd ℂ)]
    calc _ = (χ (u : ZMod q) * starRingEnd ℂ (χ (u : ZMod q))) *
          (starRingEnd ℂ (χ (n : ZMod q)) * ZMod.stdAddChar ((u : ZMod q) * (n : ZMod q))) := by
          rw [hu, one_mul]
      _ = _ := by ring
  simp_rw [h1]
  exact Equiv.sum_comp (Equiv.mulLeft u)
    (fun m : (ZMod q)ˣ => χ (u : ZMod q) * (starRingEnd ℂ (χ (m : ZMod q)) *
        ZMod.stdAddChar ((1 : ZMod q) * (m : ZMod q))))

theorem gauss_parseval (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ b : ZMod q, ‖∑ n : (ZMod q)ˣ, starRingEnd ℂ (χ (n : ZMod q)) *
        ZMod.stdAddChar (b * (n : ZMod q))‖ ^ 2 = (q : ℝ) * (Nat.totient q : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ b : ZMod q, ((‖∑ n : (ZMod q)ˣ, starRingEnd ℂ (χ (n : ZMod q)) *
        ZMod.stdAddChar (b * (n : ZMod q))‖ : ℝ) : ℂ) ^ 2 =
      ∑ n : (ZMod q)ˣ, ∑ m : (ZMod q)ˣ, (starRingEnd ℂ (χ (n : ZMod q)) * χ (m : ZMod q)) *
        ZMod.stdAddChar (((n : ZMod q) - (m : ZMod q)) * b) := by
    intro b
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => ?_))
    have hc : ∀ x : ZMod q, starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
      intro x
      rw [AddChar.map_neg_eq_conj]
    rw [map_mul (starRingEnd ℂ), Complex.conj_conj, hc]
    have : ZMod.stdAddChar (((n : ZMod q) - (m : ZMod q)) * b) =
        ZMod.stdAddChar (b * (n : ZMod q)) * ZMod.stdAddChar (-(b * (m : ZMod q))) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    rw [this]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ n : (ZMod q)ˣ, ∑ b : ZMod q, ∑ m : (ZMod q)ˣ,
      (starRingEnd ℂ (χ (n : ZMod q)) * χ (m : ZMod q)) *
        ZMod.stdAddChar (((n : ZMod q) - (m : ZMod q)) * b) =
      (q : ℂ) * (starRingEnd ℂ (χ (n : ZMod q)) * χ (n : ZMod q)) := by
    intro n
    rw [Finset.sum_comm]
    have h3 : ∀ m : (ZMod q)ˣ, ∑ b : ZMod q, (starRingEnd ℂ (χ (n : ZMod q)) * χ (m : ZMod q)) *
        ZMod.stdAddChar (((n : ZMod q) - (m : ZMod q)) * b) =
        if m = n then (q : ℂ) * (starRingEnd ℂ (χ (n : ZMod q)) * χ (n : ZMod q)) else 0 := by
      intro m
      rw [← Finset.mul_sum]
      simp_rw [mul_comm ((n : ZMod q) - (m : ZMod q)) _]
      rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q)]
      by_cases hmn : m = n
      · subst hmn; simp [mul_comm]
      · have : ((n : ZMod q) - (m : ZMod q)) ≠ 0 := by
          intro h
          exact hmn (Units.ext (sub_eq_zero.1 h).symm)
        simp [this, hmn]
    simp_rw [h3]
    simp
  simp_rw [h2]
  have h4 : ∀ n : (ZMod q)ˣ, starRingEnd ℂ (χ (n : ZMod q)) * χ (n : ZMod q) = 1 := by
    intro n
    rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow]
    have := DirichletCharacter.unit_norm_eq_one χ n
    simp [Complex.normSq_eq_norm_sq, this]
  simp_rw [h4]
  simp [ZMod.card_units_eq_totient, mul_comm]

theorem gauss_sum_bound_proved (q a : ℕ) [NeZero q] (ha : Nat.Coprime a q)
    (χ : DirichletCharacter ℂ q) :
    ‖∑ n : (ZMod q)ˣ, starRingEnd ℂ (χ (n : ZMod q)) *
        ZMod.stdAddChar ((a : ZMod q) * (n : ZMod q))‖ ≤ Real.sqrt q := by
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  set G : ZMod q → ℂ := fun b => ∑ n : (ZMod q)ˣ, starRingEnd ℂ (χ (n : ZMod q)) *
        ZMod.stdAddChar (b * (n : ZMod q)) with hG
  have hunit : ∀ u : (ZMod q)ˣ, ‖G (u : ZMod q)‖ = ‖G 1‖ := by
    intro u
    have := gauss_shift q χ u
    simp only [hG]
    rw [this, norm_mul, DirichletCharacter.unit_norm_eq_one, one_mul]
  have hP := gauss_parseval q χ
  have hle : ∑ u : (ZMod q)ˣ, ‖G (u : ZMod q)‖ ^ 2 ≤ ∑ b : ZMod q, ‖G b‖ ^ 2 := by
    rw [← Finset.sum_image (f := fun b : ZMod q => ‖G b‖ ^ 2)
      (g := fun n : (ZMod q)ˣ => (n : ZMod q)) (fun a _ b _ h => Units.ext h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => sq_nonneg _)
  simp_rw [hunit] at hle
  rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul] at hle
  have hP' : ∑ b : ZMod q, ‖G b‖ ^ 2 = (q : ℝ) * (Nat.totient q : ℝ) := hP
  rw [hP'] at hle
  have h1 : ‖G 1‖ ^ 2 ≤ q := by
    by_contra hcon
    push Not at hcon
    have := mul_lt_mul_of_pos_left hcon hφ
    nlinarith
  have hau : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have h2 : ‖G (a : ZMod q)‖ = ‖G 1‖ := by
    obtain ⟨u, hu⟩ := hau
    rw [← hu]
    exact hunit u
  show ‖G (a : ZMod q)‖ ≤ Real.sqrt q
  rw [h2]
  exact Real.le_sqrt_of_sq_le h1

theorem coef_norm_le_proved (q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) (χ : DirichletCharacter ℂ q) :
    ‖Task768m.coef q a χ‖ ≤ Real.sqrt q / (Nat.totient q : ℝ) := by
  have hφ : (0 : ℝ) < (Nat.totient q : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  unfold Task768m.coef
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (gauss_sum_bound_proved q a ha χ) hφ.le

theorem twin_D25_character_expansion_proved :
    ∀ (X Y : ℝ) (q a : ℕ) [NeZero q], Nat.Coprime a q → ∀ β : ℝ,
      ‖primeSum X Y ((a : ℝ) / q + β) -
          ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * T1 X Y β‖ ≤
        Real.sqrt q / (Nat.totient q : ℝ) *
          (∑ χ : DirichletCharacter ℂ q,
            ‖∑ m ∈ primeWindow X Y,
              ((if m.Prime then χ m else 0) -
                (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) *
              fourier (m : ℤ) (β : AddCircle (1 : ℝ))‖) + q := by
  intro X Y q a _ ha β
  set W := primeWindow X Y with hW
  set f : ℕ → ℂ := fun m => fourier (m : ℤ) (β : AddCircle (1 : ℝ)) with hf
  set B : DirichletCharacter ℂ q → ℂ := fun χ => ∑ m ∈ W,
    ((if m.Prime then χ m else 0) -
      (if χ = 1 then ((1 / Real.log (m : ℝ) : ℝ) : ℂ) else 0)) * f m with hB
  set P1 := W.filter (fun m => m.Prime ∧ Nat.Coprime m q) with hP1
  set P2 := W.filter (fun m => m.Prime ∧ ¬ Nat.Coprime m q) with hP2
  -- split the prime sum
  have hsplit : primeSum X Y ((a : ℝ) / q + β) =
      ∑ m ∈ P1, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m +
      ∑ m ∈ P2, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m := by
    unfold primeSum
    simp_rw [Task768m.fourier_split q a β]
    rw [← Finset.sum_filter_add_sum_filter_not ((primeWindow X Y).filter Nat.Prime)
      (fun m => Nat.Coprime m q)]
    simp only [hP1, hP2, Finset.filter_filter, hW]
    rfl
  -- the coprime part
  have hS1 : ∑ m ∈ P1, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m =
      ∑ χ : DirichletCharacter ℂ q, Task768m.coef q a χ *
        ∑ m ∈ W, (if m.Prime then χ m else 0) * f m := by
    have hrw : ∀ χ : DirichletCharacter ℂ q, ∑ m ∈ W, (if m.Prime then χ m else 0) * f m =
        ∑ m ∈ P1, χ (m : ZMod q) * f m := fun χ => Task768m.prime_char_sum_eq q X Y β χ
    simp_rw [hrw, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m hm => ?_)
    have hc : Nat.Coprime m q := (Finset.mem_filter.1 hm).2.2
    have := Task768m.expansion q a (ZMod.unitOfCoprime m hc)
    rw [ZMod.coe_unitOfCoprime] at this
    rw [this, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    ring
  -- the non coprime part
  have hS2 : ‖∑ m ∈ P2, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m‖ ≤ (q : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ m ∈ P2, ‖ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m‖ ≤
        ∑ m ∈ P2, (1 : ℝ) := Finset.sum_le_sum (fun m _ => Task768m.norm_term_le q a β m)
    refine h1.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsub : P2 ⊆ Finset.Icc 1 q := by
      intro m hm
      have hm' := Finset.mem_filter.1 hm
      obtain ⟨hp, hc⟩ := hm'.2
      have hdvd : m ∣ q := by
        by_contra hnd
        exact hc ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd)
      exact Finset.mem_Icc.2 ⟨hp.one_le, Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd⟩
    have := Finset.card_le_card hsub
    simp only [Nat.card_Icc, add_tsub_cancel_right] at this
    exact_mod_cast this
  -- B in terms of the character sum
  have hBeq : ∀ χ : DirichletCharacter ℂ q, B χ =
      ∑ m ∈ W, (if m.Prime then χ m else 0) * f m - (if χ = 1 then T1 X Y β else 0) := by
    intro χ
    simp only [hB, sub_mul, Finset.sum_sub_distrib]
    rw [sub_right_inj]
    exact Task768m.corr_sum_eq q X Y β χ
  have hmain : ∑ m ∈ P1, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m -
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * T1 X Y β =
      ∑ χ : DirichletCharacter ℂ q, Task768m.coef q a χ * B χ := by
    rw [hS1]
    simp_rw [hBeq, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp_rw [mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ q)
      (fun χ => Task768m.coef q a χ * T1 X Y β)]
    simp [Task768m.coef_one q a ha, div_mul_eq_mul_div]
  have hcoef : ‖∑ χ : DirichletCharacter ℂ q, Task768m.coef q a χ * B χ‖ ≤
      Real.sqrt q / (Nat.totient q : ℝ) * ∑ χ : DirichletCharacter ℂ q, ‖B χ‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun χ _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (coef_norm_le_proved q a ha χ) (norm_nonneg _)
  have heq : primeSum X Y ((a : ℝ) / q + β) -
      ((ArithmeticFunction.moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * T1 X Y β =
      ∑ χ : DirichletCharacter ℂ q, Task768m.coef q a χ * B χ +
        ∑ m ∈ P2, ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * f m := by
    rw [hsplit, ← hmain]; ring
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add hcoef hS2)

#print axioms gauss_sum_bound_proved
#print axioms twin_D25_character_expansion_proved

end LeanLab.KumchevLiu2007.Task768o
