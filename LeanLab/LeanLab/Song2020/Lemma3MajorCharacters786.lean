/-
AI wrote the Lean code. CODEX task786.
Source: https://arxiv.org/pdf/2012.06322v1, page 3, Lemma 3.
Binary Goldbach is open.
-/
import LeanLab.Song2020.State1562
import LeanLab.Zhan1991.SPLIT_major_1122
import LeanLab.PNTPort.Vinogradov.MajorArc

namespace LeanLab.Song2020.Lemma3MajorCharacters786

open LeanLab.Song2020.State1562 LeanLab.Zhan1991

noncomputable section

/-- Song page 3, Lemma 3 and Zhan page 271. The principal character
coefficient for a reduced rational center is its Möbius value. -/
theorem principal_major_coefficient786 (q : ℕ) [NeZero q] (a : ℤ)
    (ha : Int.gcd a q = 1) :
    ∑ r : (ZMod q)ˣ, eC ((a : ℝ) * (r : ZMod q).val / q) *
      (1 : DirichletCharacter ℂ q) ((r : ZMod q)⁻¹) =
      (ArithmeticFunction.moebius q : ℂ) := by
  classical
  have hone (r : (ZMod q)ˣ) : (1 : DirichletCharacter ℂ q) ((r : ZMod q)⁻¹) = 1 := by
    rw [ZMod.inv_coe_unit]
    exact MulChar.one_apply r⁻¹.isUnit
  simp only [hone, mul_one]
  have hs :
      (∑ r : (ZMod q)ˣ, eC ((a : ℝ) * (r : ZMod q).val / q)) =
      ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q), eC ((a : ℝ) * r / q) := by
    apply Finset.sum_bij (fun (r : (ZMod q)ˣ) _ => (r : ZMod q).val)
    · intro r _
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact r.isUnit
    · intro r _ s _ h
      exact Units.ext (ZMod.val_injective q h)
    · intro b hb
      obtain ⟨hb, hcop⟩ := Finset.mem_filter.mp hb
      refine ⟨ZMod.unitOfCoprime b hcop, Finset.mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb)]
    · intros
      rfl
  rw [hs]
  have he (x : ℝ) : eC x = LeanLab.PNTPort.LargeSieve.e x := by
    unfold eC LeanLab.PNTPort.LargeSieve.e
    congr 1
    push_cast
    ring
  simp_rw [he]
  exact LeanLab.PNTPort.Vinogradov.ramanujan_coprime (NeZero.pos q)
    (Int.isCoprime_iff_gcd_eq_one.mpr ha)

/-- Song page 3, Lemma 3 and Zhan page 271. A bound for each twisted prime
sum gives the rational major arc approximation with the totient loss
and the explicit cost of the primes dividing the modulus. -/
theorem major_value_of_character_errors786 (q : ℕ) [NeZero q] (a : ℤ)
    (ha : Int.gcd a q = 1) (n : ℕ) (y β E : ℝ) (_hE0 : 0 ≤ E)
    (hE : ∀ χ : DirichletCharacter ℂ q,
      ‖(∑ p ∈ (windowPrimes n y).filter (fun p => Nat.Coprime p q),
        χ (p : ZMod q) * eC (β * p)) -
        (if χ = 1 then vSum n y β else 0)‖ ≤ E) :
    ‖gS n y ((a : ℝ) / q + β) -
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * vSum n y β‖ ≤
        q.primeFactors.card + (q.totient : ℝ) * E := by
  classical
  let Q := DirichletCharacter ℂ q
  let V := vSum n y β
  let P := ∑ p ∈ (windowPrimes n y).filter (fun p => Nat.Coprime p q),
    eC (((a : ℝ) / q + β) * p)
  let C (χ : Q) := ∑ r : (ZMod q)ˣ, eC ((a : ℝ) * (r : ZMod q).val / q) *
    χ ((r : ZMod q)⁻¹)
  let T (χ : Q) := ∑ p ∈ (windowPrimes n y).filter (fun p => Nat.Coprime p q),
    χ (p : ZMod q) * eC (β * p)
  let μq : ℂ := (ArithmeticFunction.moebius q : ℂ)
  have hφ : (0 : ℝ) < q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  have hφC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hC (χ : Q) : ‖C χ‖ ≤ (q.totient : ℝ) := by
    calc
      _ ≤ ∑ r : (ZMod q)ˣ, ‖eC ((a : ℝ) * (r : ZMod q).val / q) * χ ((r : ZMod q)⁻¹)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _r : (ZMod q)ˣ, (1 : ℝ) := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [norm_mul, show ‖eC ((a : ℝ) * (r : ZMod q).val / q)‖ = 1 by
          simp [eC, Complex.norm_exp, Complex.mul_re, Complex.mul_im], one_mul]
        exact DirichletCharacter.norm_le_one χ _
      _ = _ := by simp [ZMod.card_units_eq_totient]
  have hmain : (∑ χ : Q, C χ * if χ = 1 then V else 0) = μq * V := by
    rw [Finset.sum_eq_single (1 : Q)]
    · rw [ite_eq_left rfl]
      congr 1
      exact principal_major_coefficient786 q a ha
    · intro χ _ hχ
      simp [hχ]
    · simp
  have hshift : (q.totient : ℂ) * (P - μq / (q.totient : ℂ) * V) =
      ∑ χ : Q, C χ * (T χ - if χ = 1 then V else 0) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hmain]
    rw [show (q.totient : ℂ) * (μq / (q.totient : ℂ) * V) = μq * V by
      field_simp]
    exact congrArg (fun x : ℂ => x - μq * V) (major_arc_character_expansion648 q n y β a)
  have hcard : Fintype.card Q = q.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  have hnorm : ‖P - μq / (q.totient : ℂ) * V‖ ≤ (q.totient : ℝ) * E := by
    apply le_of_mul_le_mul_left ?_ hφ
    calc
      (q.totient : ℝ) * ‖P - μq / (q.totient : ℂ) * V‖ =
          ‖∑ χ : Q, C χ * (T χ - if χ = 1 then V else 0)‖ := by
        rw [← hshift, norm_mul, Complex.norm_natCast]
      _ ≤ ∑ χ : Q, ‖C χ * (T χ - if χ = 1 then V else 0)‖ := norm_sum_le _ _
      _ ≤ ∑ _χ : Q, (q.totient : ℝ) * E := by
        refine Finset.sum_le_sum fun χ _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hC χ) (hE χ) (norm_nonneg _) hφ.le
      _ = _ := by simp [hcard]
  exact (norm_sub_le_norm_sub_add_norm_sub _ P _).trans
    (add_le_add (noncoprime_window_bound648 q n y ((a : ℝ) / q + β)) hnorm)

end

end LeanLab.Song2020.Lemma3MajorCharacters786
