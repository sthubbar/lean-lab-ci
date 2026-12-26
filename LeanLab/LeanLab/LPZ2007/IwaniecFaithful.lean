import LeanLab.LPZ2007.Statements

/-!
COORD1 stream S3, faithful Iwaniec input of P0045, built from `research/fx/P20/Faithful.lean`
on branch claude/p20.

Source: H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23 (1974) 97-104,
page 97, the display before Theorem 1 and Theorem 2, read on the page image by job P20.

  Let q ≥ 3, d = ∏_{p | q} p, l = log q(|t| + 3),
  ϑ⁻¹ = 4·10⁴ (log d + (l log 2l)^{3/4}).
  Theorem 2. There exists at most one character χ ≠ χ₀ mod q and a number ρ such that
  Re ρ > 1 - ϑ, L(ρ, χ) = 0. If there does exist such a character then it is real and
  its zero ρ is real and simple.

The sealed `Statements.IwaniecZeroFree` with `Statements.iwaniec` follows the P0045 misquote
`log(r(|t| + 2))` and `log(2r')`; for moduli divisible by 4 its region is larger than
Theorem 2 gives, so it is STRONGER THAN PUBLISHED, see `research/fx/P20/AUDIT.md`. It is kept
unchanged. This file states Theorem 2 as printed, `IwaniecFaithful`, cites it by
`iwaniec_faithful`, and proves without sorry that it implies `CorrectedRegion`, the region
the route consumes: verbatim the hypothesis `hreg` of `eq25_major_of_integrated_modes` in
`SPLIT_Eq25_major_to_R3.lean`, the conclusion of `eq25_corrected_region_of_sealed`, and up to
`4 * 10 ^ 4 = 40000` the body of `IwB3Fix1122.IwaniecZeroFree3`.

Unlike the P20 draft, `oddRad` and `Lfun` here are the lab definitions of `Statements.lean`,
not text copies.

AI wrote this Lean code. Goldbach is open.
-/

noncomputable section

namespace LeanLab.LPZ2007

namespace IwaniecFaithful

/-- Iwaniec's `d = ∏_{p | q} p`, page 97. -/
def rad (q : ℕ) : ℕ := ∏ p ∈ q.primeFactors, p

/-- Iwaniec's `ϑ⁻¹ = 4·10⁴ (log d + (l log 2l)^{3/4})`, `l = log q(|t| + 3)`, page 97. -/
def thetaInv (q : ℕ) (t : ℝ) : ℝ :=
  let l := Real.log ((q : ℝ) * (|t| + 3))
  4 * 10 ^ 4 * (Real.log (rad q) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))

/-- A real valued character. -/
def IsRealChar {q : ℕ} (χ : DirichletCharacter ℂ q) : Prop := ∀ a, (χ a).im = 0

/-- The region the route consumes: verbatim the hypothesis `hreg` of
`eq25_major_of_integrated_modes` and the conclusion of `eq25_corrected_region_of_sealed`. -/
def CorrectedRegion : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∀ χ : DirichletCharacter ℂ r, χ.IsPrimitive →
    (∃ a, (χ a).im ≠ 0) → ∀ s : ℂ,
      let l := Real.log ((r : ℝ) * (|s.im| + 3))
      1 - 1 / (40000 * (Real.log (2 * (oddRad r : ℝ)) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ))) <
        s.re → Lfun χ s ≠ 0

end IwaniecFaithful

open IwaniecFaithful in
/-- Iwaniec 1974, Theorem 2, page 97, as printed: for `q ≥ 3`, every zero `ρ` of `L(s, χ)`
with `χ ≠ χ₀` mod `q` and `Re ρ > 1 - ϑ`, `t = Im ρ`, belongs to a real character, is real and
simple, and the character is the only one mod `q` with such a zero. Characters need not be
primitive. CITED. -/
def IwaniecFaithful : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ), χ ≠ 1 →
    1 - 1 / thetaInv q ρ.im < ρ.re → Lfun χ ρ = 0 →
      IsRealChar χ ∧ ρ.im = 0 ∧ analyticOrderNatAt (Lfun χ) ρ = 1 ∧
      ∀ (χ' : DirichletCharacter ℂ q) (ρ' : ℂ), χ' ≠ 1 →
        1 - 1 / thetaInv q ρ'.im < ρ'.re → Lfun χ' ρ' = 0 → χ' = χ

/-- LEAF: CITED. CITED PUBLISHED RESULT, not proved here: H. Iwaniec, On zeros of Dirichlet's L series,
Invent. Math. 23 (1974) 97-104, Theorem 2 on page 97, stated as printed in `IwaniecFaithful`.
This `sorry` is the stand-in for that published theorem and replaces, for the route, the
stronger sealed input `iwaniec : IwaniecZeroFree`. -/
theorem iwaniec_faithful : IwaniecFaithful := by sorry

namespace IwaniecFaithful

/-- `d ≤ 2 r'`: the radical is at most twice the odd radical. -/
theorem rad_le_two_oddRad (q : ℕ) : rad q ≤ 2 * oddRad q := by
  unfold rad oddRad
  rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (2 < ·), mul_comm]
  refine Nat.mul_le_mul_right _ ?_
  have hsub : q.primeFactors.filter (fun p => ¬ 2 < p) ⊆ {2} := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    have := hp.1.1.two_le
    simp only [Finset.mem_singleton]
    omega
  calc ∏ p ∈ q.primeFactors.filter (fun p => ¬ 2 < p), p ≤ ∏ p ∈ ({2} : Finset ℕ), p :=
        Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => by
          simp only [Finset.mem_singleton] at hp; omega)
    _ = 2 := by simp

/-- Characters mod 1 and mod 2 are real valued. -/
theorem isRealChar_of_le_two {q : ℕ} (hq1 : 1 ≤ q) (hq : q ≤ 2) (χ : DirichletCharacter ℂ q) :
    IsRealChar χ := by
  intro a
  interval_cases q
  · have : a = 1 := Subsingleton.elim _ _
    simp [this]
  · have h0 : ¬ IsUnit (0 : ZMod 2) := by decide
    fin_cases a
    · show (χ 0).im = 0
      rw [MulChar.map_nonunit χ h0]
      simp
    · show (χ 1).im = 0
      simp

/-- The trivial character is real valued. -/
theorem isRealChar_one (q : ℕ) : IsRealChar (1 : DirichletCharacter ℂ q) := by
  intro a
  by_cases h : IsUnit a
  · simp [MulChar.one_apply h]
  · simp [MulChar.map_nonunit _ h]

/-- ROUTE BRIDGE, proved: the faithful Iwaniec Theorem 2 implies the corrected region that
`eq25_major_of_integrated_modes` consumes. -/
theorem correctedRegion_of_faithful (h : IwaniecFaithful) : CorrectedRegion := by
  intro r hr χ _ hnr s l hs hzero
  obtain ⟨a, ha⟩ := hnr
  have hr3 : 3 ≤ r := by
    by_contra hlt
    exact ha (isRealChar_of_le_two hr (by omega) χ a)
  have hχ1 : χ ≠ 1 := by
    rintro rfl
    exact ha (isRealChar_one r a)
  have hrR : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  have hl : (2 : ℝ) ≤ l := by
    have h9 : (9 : ℝ) ≤ (r : ℝ) * (|s.im| + 3) := by nlinarith [abs_nonneg s.im]
    have := Real.log_le_log (by norm_num) h9
    have h92 : (2 : ℝ) < Real.log 9 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos 1, show Real.exp 2 = Real.exp 1 * Real.exp 1 by
        rw [← Real.exp_add]; norm_num]
    show (2 : ℝ) ≤ Real.log ((r : ℝ) * (|s.im| + 3))
    linarith
  have hll : 0 < l * Real.log (2 * l) :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  have hpow : 0 < (l * Real.log (2 * l)) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hll _
  have hrad1 : (1 : ℝ) ≤ rad r := by
    exact_mod_cast Finset.one_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have hradle : (rad r : ℝ) ≤ 2 * oddRad r := by exact_mod_cast rad_le_two_oddRad r
  have hlogrℝ : 0 ≤ Real.log (rad r) := Real.log_nonneg hrad1
  have hlogle : Real.log (rad r) ≤ Real.log (2 * oddRad r) :=
    Real.log_le_log (by linarith) hradle
  have hθpos : 0 < thetaInv r s.im := by
    unfold thetaInv; dsimp only; positivity
  have hθle : thetaInv r s.im ≤
      40000 * (Real.log (2 * (oddRad r : ℝ)) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)) := by
    unfold thetaInv; dsimp only; norm_num; linarith
  have hinv : 1 / (40000 * (Real.log (2 * (oddRad r : ℝ)) + (l * Real.log (2 * l)) ^ (3 / 4 : ℝ)))
      ≤ 1 / thetaInv r s.im := one_div_le_one_div_of_le hθpos hθle
  have hs' : 1 - 1 / thetaInv r s.im < s.re := by linarith
  exact ha ((h r hr3 χ s hχ1 hs' hzero).1 a)

/-- The route input as consumed, from the cited faithful theorem. CONDITIONAL ON
`iwaniec_faithful` only, the cited Iwaniec 1974 Theorem 2. -/
theorem correctedRegion : CorrectedRegion := correctedRegion_of_faithful iwaniec_faithful

end IwaniecFaithful

end LeanLab.LPZ2007
