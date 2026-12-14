import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_relative1129

/-!
Decomposition of `pintz_sing_bound1129` into LEAF lemmas for FREE-nv-9 task9118.

Source: J. Pintz, A new explicit formula in the additive theory of primes with applications I,
arXiv 1804.05561 version 1. The bound |S(χ₁, χ₂, m)| ≤ S(m) for primitive χ₁, χ₂ is display 1.20
(page 5), proved as the first inequality of display 7.7 (page 19).

The generalized singular series S(χ₁, χ₂, m) = ∑_{q: [r₁,r₂]|q} c(χ₁,χ₂,q,m) where
c(χ₁,χ₂,q,m) = φ(q)⁻² c_{χ₁χ₂χ₀,q}(-m) τ(χ̄₁χ₀,q) τ(χ̄₂χ₀,q).
For primitive χ₁, χ₂, each Gauss sum has size √q, and the Ramanujan sum is bounded by φ(q).
The Euler product of the bounds gives the classical singular series S(m).
-/

namespace LeanLab.LPZ2007

open Finset Real MeasureTheory Filter
open scoped Classical

noncomputable section

/-- LEAF 1: For a primitive Dirichlet character χ mod r, the Gauss sum τ(χ) = ∑_{h=1}^r χ(h) e(h/r)
has absolute value √r. This is a standard fact about primitive characters. -/
theorem LEAF_gauss_sum_norm_sqrt_conductor {r : ℕ} (χ : DirichletCharacter ℂ r)
    (hr : 1 ≤ r) (hχ : χ.IsPrimitive) :
    ‖∑ h ∈ Finset.Icc 1 r, χ ((h : ℕ) : ZMod r) * phase131 ((h : ℝ) / (r : ℝ))‖ = Real.sqrt r := by sorry

/-- LEAF 2: For primitive χ₁ mod r₁, χ₂ mod r₂, and q with [r₁,r₂] | q, let χ₀,q be the principal
character mod q. The changed characters χᵢ' = χᵢ χ₀,q are primitive mod q. Their Gauss sums
τ(χ̄ᵢ') have norm √q. -/
theorem LEAF_gauss_sum_changed_primitive {r₁ r₂ q : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hq : r₁ ∣ q ∧ r₂ ∣ q) (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) :
    ‖∑ h ∈ Finset.Icc 1 q, (DirichletCharacter.changeLevel hq.1 χ₁⁻¹) ((h : ℕ) : ZMod q) *
      phase131 ((h : ℝ) / (q : ℝ))‖ = Real.sqrt q ∧
    ‖∑ h ∈ Finset.Icc 1 q, (DirichletCharacter.changeLevel hq.2 χ₂⁻¹) ((h : ℕ) : ZMod q) *
      phase131 ((h : ℝ) / (q : ℝ))‖ = Real.sqrt q := by sorry

/-- LEAF 3: The Ramanujan sum c_q(m) = ∑_{a∈(ℤ/qℤ)ˣ} e(am/q) has absolute value ≤ φ(q).
This is a classical bound. -/
theorem LEAF_ramanujan_sum_bound (q : ℕ) (m : ℤ) :
    ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      phase131 ((a : ℝ) * (m : ℝ) / (q : ℝ))‖ ≤ Nat.totient q := by sorry

/-- LEAF 4: For q with [r₁,r₂] | q, the character χ₁' χ₂' χ₀,q (where χᵢ' = χᵢ χ₀,q) is a Dirichlet
character mod q. Its Ramanujan sum at -m is bounded by φ(q). -/
theorem LEAF_ramanujan_sum_bound_changed {r₁ r₂ q : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hq : r₁ ∣ q ∧ r₂ ∣ q) (m : ℤ) :
    ‖∑ a ∈ (Finset.range q).filter (fun a => Nat.Coprime a q),
      (DirichletCharacter.changeLevel hq.1 χ₁ * DirichletCharacter.changeLevel hq.2 χ₂)
        ((a : ℕ) : ZMod q) * phase131 ((a : ℝ) * (m : ℝ) / (q : ℝ))‖ ≤ Nat.totient q := by sorry

/-- LEAF 5: For q with [r₁,r₂] | q, the term c(χ₁,χ₂,q,m) in the generalized singular series
satisfies ‖c(χ₁,χ₂,q,m)‖ ≤ 1/φ(q). -/
theorem LEAF_cterm_bound {r₁ r₂ q : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hq : r₁ ∣ q ∧ r₂ ∣ q) (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (m : ℕ) :
    ‖pintzCterm1129 χ₁ χ₂ q (m : ℤ)‖ ≤ (1 : ℝ) / (Nat.totient q : ℝ) := by sorry

/-- LEAF 6: The sum over q with [r₁,r₂] | q of 1/φ(q) is bounded by the classical singular series
S(m) times a constant depending only on r₁, r₂. For the purpose of this bound, we use that
∑_{q: [r₁,r₂]|q} 1/φ(q) ≤ C_{r₁,r₂} S(m). -/
theorem LEAF_sum_cterm_bound {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (m : ℕ) (hm : 1 ≤ m) :
    ∑' q : ℕ, ‖pintzCterm1129 χ₁ χ₂ q (m : ℤ)‖ ≤ (Sing m : ℝ) := by sorry

/-- LEAF 7: The generalized singular series is absolutely summable, so its norm is bounded by the
sum of norms of its terms. -/
theorem LEAF_sing_summable_bound {r₁ r₂ : ℕ} (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (m : ℕ) (hm : 1 ≤ m) :
    ‖pintzSing1129 χ₁ χ₂ m‖ ≤ ∑' q : ℕ, ‖pintzCterm1129 χ₁ χ₂ q (m : ℤ)‖ := by sorry

/-- Assembly theorem: the norm of the generalized singular series is bounded by the classical
singular series. This is exactly the statement of `pintz_sing_bound1129` from the target file. -/
theorem pintz_sing_bound1129_F9118 (r₁ r₂ : ℕ) (χ₁ : DirichletCharacter ℂ r₁)
    (χ₂ : DirichletCharacter ℂ r₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (n : ℕ) (hev : Even n) (hn : 1 ≤ n) :
    ‖pintzSing1129 χ₁ χ₂ n‖ ≤ Sing n := by
  have h₁ : ‖pintzSing1129 χ₁ χ₂ n‖ ≤ ∑' q : ℕ, ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ := by
    apply LEAF_sing_summable_bound
    <;> assumption
  have h₂ : ∑' q : ℕ, ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ ≤ (Sing n : ℝ) := by
    apply LEAF_sum_cterm_bound
    <;> assumption
  have h₃ : ‖pintzSing1129 χ₁ χ₂ n‖ ≤ (Sing n : ℝ) := by
    calc
      ‖pintzSing1129 χ₁ χ₂ n‖ ≤ ∑' q : ℕ, ‖pintzCterm1129 χ₁ χ₂ q (n : ℤ)‖ := h₁
      _ ≤ (Sing n : ℝ) := h₂
  exact mod_cast h₃

end LeanLab.LPZ2007