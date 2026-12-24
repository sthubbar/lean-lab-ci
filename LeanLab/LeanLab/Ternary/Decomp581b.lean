/-
MMS https://arxiv.org/abs/1610.02017v2 pages 11 and 12.
Uniform cofactor estimates and ordered prime quadrature are separate inputs.
AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Ternary.Decomp571a
import LeanLab.PNTSieve.MertensLower

namespace LeanLab.Ternary.MMS.Task581
open Finset MeasureTheory

/-- The ordered prime triples in MMS page 11 equation 5.1.
The fixed bound contains every prime below the fourth root of x. -/
noncomputable def primeTriples (x : ℝ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact ((range (⌊x ^ (1 / 4 : ℝ)⌋₊ + 1)).product
    ((range (⌊x ^ (1 / 4 : ℝ)⌋₊ + 1)).product
      (range (⌊x ^ (1 / 4 : ℝ)⌋₊ + 1)))).filter fun p =>
    p.1.Prime ∧ p.2.1.Prime ∧ p.2.2.Prime ∧
      x ^ (1 / 10 : ℝ) < p.1 ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 ∧
        (p.2.2 : ℝ) < x ^ (1 / 4 : ℝ)

/-- The modulus attached to one ordered prime triple.
MMS page 11 equation 5.1, n equals p one p two p three m. -/
def tripleProduct (p : ℕ × ℕ × ℕ) : ℕ := p.1 * p.2.1 * p.2.2

/-- The actual normalized weighted cofactor sum for a fixed prime triple.
MMS page 11 equation 5.1, before summing over the three primes. -/
noncomputable def cofactorMean (x : ℝ) (p : ℕ × ℕ × ℕ) : ℝ :=
  Real.log x * (∑ n ∈ ints x (x + Task379.referenceLength x),
    if tripleProduct p ∣ n then
      Task379.referenceWeight x n * Task361.roughIndicator (n / tripleProduct p) p.1
    else 0) /
      (∫ t in x..(x + Task379.referenceLength x), Task379.referenceWeight x t)

/-- The Buchstab density for one ordered triple, frozen at the left endpoint.
MMS page 11 bottom display before replacing the prime sums by integrals.
The Jacobian gives log x divided by the modulus and log p one. -/
noncomputable def cofactorModel (x : ℝ) (p : ℕ × ℕ × ℕ) : ℝ :=
  Real.log x / ((tripleProduct p : ℝ) * Real.log p.1) *
    Task571.buchstabModel (Real.log (x / tripleProduct p) / Real.log p.1)

/-- The reciprocal modulus mass controls accumulation of uniform local errors.
Derived error budget for MMS page 11 bottom Buchstab display. -/
noncomputable def tripleMass (x : ℝ) : ℝ :=
  ∑ p ∈ primeTriples x, 1 / (tripleProduct p : ℝ)

/-- The reciprocal modulus mass is nonnegative.
Derived sign check for MMS page 11 bottom display. -/
theorem tripleMass_nonneg (x : ℝ) : 0 ≤ tripleMass x := by
  exact sum_nonneg fun p hp => by positivity

/-- An admissible prime triple has positive modulus.
MMS page 11 equation 5.1. -/
theorem tripleProduct_pos {x : ℝ} {p : ℕ × ℕ × ℕ} (hp : p ∈ primeTriples x) :
    0 < tripleProduct p := by
  classical
  have h := (mem_filter.mp hp).2
  exact Nat.mul_pos (Nat.mul_pos h.1.pos h.2.1.pos) h.2.2.1.pos

/-- The logarithm of a natural floor loses at most log two above two.
Derived endpoint rounding for the prime sum passage on MMS page 11. -/
theorem log_floor_lower {r : ℝ} (hr : 2 ≤ r) :
    Real.log r - Real.log 2 ≤ Real.log (⌊r⌋₊ : ℝ) := by
  have hf := Nat.lt_floor_add_one r
  have hhalf : r / 2 ≤ (⌊r⌋₊ : ℝ) := by linarith
  have hpos : 0 < r / 2 := by linarith
  have hl := Real.log_le_log hpos hhalf
  rwa [Real.log_div (by linarith : r ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)] at hl

/-- The prime reciprocal mass between the tenth and fourth roots is bounded.
Derived prime sum error budget for MMS page 11 bottom display.
The proved lab Mertens block estimate supplies the arithmetic input. -/
theorem prime_window_mass_le {x : ℝ} (hx : Real.exp 100 ≤ x) :
    (∑ p ∈ (Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime,
      (1 : ℝ) / p) ≤ 4 := by
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hx1 : 1 ≤ x := by
    have he := Real.add_one_le_exp (100 : ℝ)
    linarith
  have hlx : 100 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 100) hx
  have hrlog : Real.log (x ^ (1 / 10 : ℝ)) = Real.log x / 10 := by
    rw [Real.log_rpow hx0]; ring
  have hslog : Real.log (x ^ (1 / 4 : ℝ)) = Real.log x / 4 := by
    rw [Real.log_rpow hx0]; ring
  have hr : 3 ≤ x ^ (1 / 10 : ℝ) := by
    rw [Real.rpow_def_of_pos hx0]
    have he := Real.add_one_le_exp (Real.log x * (1 / 10 : ℝ))
    linarith
  have hy : 2 ≤ ⌊x ^ (1 / 10 : ℝ)⌋₊ := Nat.le_floor (by linarith)
  have hys : ⌊x ^ (1 / 10 : ℝ)⌋₊ ≤ ⌊x ^ (1 / 4 : ℝ)⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hly := log_floor_lower (r := x ^ (1 / 10 : ℝ)) (by linarith)
  rw [hrlog] at hly
  have hl2 : Real.log 2 ≤ (1 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hw0 : (0 : ℝ) < ⌊x ^ (1 / 4 : ℝ)⌋₊ := by exact_mod_cast (show 0 < ⌊x ^ (1 / 4 : ℝ)⌋₊ by omega)
  have hlw : Real.log (⌊x ^ (1 / 4 : ℝ)⌋₊ : ℝ) ≤ Real.log x / 4 := by
    rw [← hslog]
    exact Real.log_le_log hw0 (Nat.floor_le (Real.rpow_nonneg hx0.le _))
  have hly0 : 0 < Real.log (⌊x ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by linarith
  have hM := LeanLab.PNTSieve.Mertens.sum_inv_primes_block
    ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x ^ (1 / 4 : ℝ)⌋₊ hy hys
  apply hM.trans
  apply (div_le_iff₀ hly0).mpr
  linarith

/-- The ordered reciprocal modulus mass is at most the cube of the prime mass.
Derived positive sum comparison for MMS page 11 bottom display. -/
theorem tripleMass_le_cube (x : ℝ) :
    tripleMass x ≤
      (∑ p ∈ (Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime,
        (1 : ℝ) / p) ^ 3 := by
  classical
  let S := (Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime
  have hsub : primeTriples x ⊆ S.product (S.product S) := by
    intro p hp
    have h := (mem_filter.mp hp).2
    have hmem (q : ℕ) (hq : q.Prime) (hl : x ^ (1 / 10 : ℝ) < q)
        (hu : (q : ℝ) < x ^ (1 / 4 : ℝ)) : q ∈ S := by
      apply mem_filter.mpr
      refine ⟨mem_Ioc.mpr ⟨?_, Nat.le_floor hu.le⟩, hq⟩
      exact (Nat.floor_lt' hq.ne_zero).mpr hl
    have hab : (p.1 : ℝ) < p.2.1 := by exact_mod_cast h.2.2.2.2.1
    have hbc : (p.2.1 : ℝ) < p.2.2 := by exact_mod_cast h.2.2.2.2.2.1
    have ha := hmem p.1 h.1 h.2.2.2.1 ((hab.trans hbc).trans h.2.2.2.2.2.2)
    have hb := hmem p.2.1 h.2.1 (h.2.2.2.1.trans hab) (hbc.trans h.2.2.2.2.2.2)
    have hc := hmem p.2.2 h.2.2.1 (h.2.2.2.1.trans (hab.trans hbc)) h.2.2.2.2.2.2
    exact mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩
  calc
    tripleMass x ≤ ∑ p ∈ S.product (S.product S), 1 / (tripleProduct p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p hp hp' => by positivity)
    _ = (∑ p ∈ S, (1 : ℝ) / p) ^ 3 := by
      change (∑ p ∈ S ×ˢ (S ×ˢ S), 1 / (tripleProduct p : ℝ)) = _
      simp only [Finset.sum_product, tripleProduct, Nat.cast_mul, one_div, mul_inv_rev]
      simp only [← mul_sum, ← sum_mul]
      ring

/-- Logarithmic prime coordinates lie in the ordered integration region.
MMS page 11 bottom Buchstab display, with beta i equal to log p i over log x. -/
theorem primeTriple_log_coordinates {x : ℝ} (hx : 1 < x) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ primeTriples x) :
    1 / 10 ≤ Real.log p.1 / Real.log x ∧
      Real.log p.1 / Real.log x ≤ Real.log p.2.1 / Real.log x ∧
      Real.log p.2.1 / Real.log x ≤ Real.log p.2.2 / Real.log x ∧
      Real.log p.2.2 / Real.log x ≤ 1 / 4 := by
  classical
  have h := (mem_filter.mp hp).2
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  have h₁ : (0 : ℝ) < p.1 := by exact_mod_cast h.1.pos
  have h₂ : (0 : ℝ) < p.2.1 := by exact_mod_cast h.2.1.pos
  have h₃ : (0 : ℝ) < p.2.2 := by exact_mod_cast h.2.2.1.pos
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hx0 (1 / 10 : ℝ)) h.2.2.2.1.le
  have hab : Real.log (p.1 : ℝ) ≤ Real.log (p.2.1 : ℝ) :=
    Real.log_le_log h₁ (by exact_mod_cast h.2.2.2.2.1.le)
  have hbc : Real.log (p.2.1 : ℝ) ≤ Real.log (p.2.2 : ℝ) :=
    Real.log_le_log h₂ (by exact_mod_cast h.2.2.2.2.2.1.le)
  have hhi := Real.log_le_log h₃ h.2.2.2.2.2.2.le
  rw [Real.log_rpow hx0] at hlo hhi
  exact ⟨(le_div_iff₀ hlx).mpr (by linarith), div_le_div_of_nonneg_right hab hlx.le,
    div_le_div_of_nonneg_right hbc hlx.le, (div_le_iff₀ hlx).mpr (by linarith)⟩

/-- The frozen cofactor model is exactly the logarithmic coordinate kernel.
MMS page 11 bottom display before the prime density Jacobians are inserted. -/
theorem cofactorModel_log_coordinates {x : ℝ} (hx : 1 < x) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ primeTriples x) :
    cofactorModel x p =
      Task571.buchstabModel
        ((1 - Real.log p.1 / Real.log x - Real.log p.2.1 / Real.log x -
          Real.log p.2.2 / Real.log x) / (Real.log p.1 / Real.log x)) /
        ((tripleProduct p : ℝ) * (Real.log p.1 / Real.log x)) := by
  classical
  have h := (mem_filter.mp hp).2
  have hx0 : 0 < x := by linarith
  have hlx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have h₁ : (0 : ℝ) < p.1 := by exact_mod_cast h.1.pos
  have h₂ : (0 : ℝ) < p.2.1 := by exact_mod_cast h.2.1.pos
  have h₃ : (0 : ℝ) < p.2.2 := by exact_mod_cast h.2.2.1.pos
  have hlog : Real.log (p.1 : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast h.1.one_lt)).ne'
  have hprod : (tripleProduct p : ℝ) ≠ 0 := by exact_mod_cast (tripleProduct_pos hp).ne'
  have hpLog : Real.log (tripleProduct p : ℝ) =
      Real.log p.1 + Real.log p.2.1 + Real.log p.2.2 := by
    simp only [tripleProduct, Nat.cast_mul]
    rw [Real.log_mul (mul_ne_zero h₁.ne' h₂.ne') h₃.ne', Real.log_mul h₁.ne' h₂.ne']
  have harg : Real.log (x / tripleProduct p) / Real.log p.1 =
      (1 - Real.log p.1 / Real.log x - Real.log p.2.1 / Real.log x -
        Real.log p.2.2 / Real.log x) / (Real.log p.1 / Real.log x) := by
    rw [Real.log_div hx0.ne' hprod, hpLog]
    field_simp
    <;> ring
  unfold cofactorModel
  rw [harg]
  field_simp
  <;> ring

/-- Every cofactor Buchstab argument lies in the finite model's valid range.
Derived domain check for MMS page 11 bottom display. -/
theorem cofactor_argument_bounds {x : ℝ} (hx : 1 < x) {p : ℕ × ℕ × ℕ}
    (hp : p ∈ primeTriples x) :
    1 ≤ (1 - Real.log p.1 / Real.log x - Real.log p.2.1 / Real.log x -
      Real.log p.2.2 / Real.log x) / (Real.log p.1 / Real.log x) ∧
    (1 - Real.log p.1 / Real.log x - Real.log p.2.1 / Real.log x -
      Real.log p.2.2 / Real.log x) / (Real.log p.1 / Real.log x) ≤ 7 := by
  obtain ⟨ha, hab, hbc, hc⟩ := primeTriple_log_coordinates hx hp
  exact Task571.profile_argument_bounds ha (hab.trans (hbc.trans hc)) hab (hbc.trans hc) hbc hc

/-- LEAF. Short interval rough cofactor asymptotics hold uniformly over the triples.
MMS page 11 bottom Buchstab display from equation 5.1, continued on page 12.
Apply the Buchstab identity and the prime number theorem in the rescaled
reference interval with the fixed smooth weight. This estimates one cofactor
sum with reciprocal modulus error. It does not sum over the primes and
does not evaluate the ordered triple integral. -/
theorem cofactorMean_uniform :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      ∀ p ∈ primeTriples x,
        |cofactorMean x p - cofactorModel x p| ≤ δ / (tripleProduct p : ℝ) := by
  sorry

/-- The ordered prime reciprocal modulus mass stays bounded.
MMS page 11 bottom display, reciprocal modulus bound for the prime sum
to integral passage, used only to control uniform cofactor errors.
This states no rough number asymptotic and no Buchstab integral evaluation. -/
theorem tripleMass_bounded :
    ∃ C : ℝ, 0 < C ∧ ∃ X : ℝ, ∀ x : ℝ, X ≤ x → tripleMass x ≤ C := by
  refine ⟨64, by norm_num, Real.exp 100, fun x hx => ?_⟩
  apply (tripleMass_le_cube x).trans
  have h := prime_window_mass_le hx
  have hc := pow_le_pow_left₀
    (show 0 ≤ ∑ p ∈ (Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime,
      (1 : ℝ) / p from sum_nonneg fun p hp => by positivity) h 3
  norm_num at hc ⊢
  exact hc

/-- The logarithm weighted prime mass of an integer block has bounded error.
Derived first coordinate prime quadrature step for MMS page 11 bottom display.
The existing lab Mertens upper and lower estimates are reused. -/
private theorem prime_log_block_error_jx42 (y w : ℕ) (hy : 1 ≤ y) (hyw : y ≤ w) :
    |(∑ p ∈ (Ioc y w).filter Nat.Prime, Real.log p / p) -
      (Real.log w - Real.log y)| ≤ 14 := by
  classical
  have hsplit : LeanLab.PNTSieve.Mertens.C w = LeanLab.PNTSieve.Mertens.C y +
      ∑ n ∈ Ioc y w, LeanLab.PNTSieve.Mertens.c n := by
    unfold LeanLab.PNTSieve.Mertens.C
    rw [← sum_union]
    · congr 1
      ext n
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    · apply disjoint_left.mpr
      intro n h₁ h₂
      have h₁' := mem_Icc.mp h₁
      have h₂' := mem_Ioc.mp h₂
      omega
  have hblock : (∑ n ∈ Ioc y w, LeanLab.PNTSieve.Mertens.c n) =
      ∑ p ∈ (Ioc y w).filter Nat.Prime, Real.log p / p := by
    rw [sum_filter]
    rfl
  rw [hblock] at hsplit
  have hylo := LeanLab.PNTSieve.Mertens.C_ge y
  have hyhi := LeanLab.PNTSieve.Mertens.C_le y hy
  have hwlo := LeanLab.PNTSieve.Mertens.C_ge w
  have hwhi := LeanLab.PNTSieve.Mertens.C_le w (hy.trans hyw)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Prime logarithm mass on a fixed exponent window has an explicit error.
Derived first coordinate prime sum to integral passage for MMS page 11.
The main term is the length b minus a in logarithmic coordinates.
This is an estimate for the measure used in quadrature, with no Buchstab kernel. -/
private theorem prime_log_power_window_error_jx42 {x a b : ℝ} (hx : 1 < x) (ha : 0 < a)
    (hab : a ≤ b) (hsize : 2 ≤ x ^ a) :
    |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
      Real.log p / p) / Real.log x - (b - a)| ≤
        (14 + 2 * Real.log 2) / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hpow : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx.le hab
  have hy : 1 ≤ ⌊x ^ a⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hyw := Nat.floor_mono hpow
  have herr := prime_log_block_error_jx42 ⌊x ^ a⌋₊ ⌊x ^ b⌋₊ hy hyw
  have hloA := log_floor_lower hsize
  have hloB := log_floor_lower (hsize.trans hpow)
  have hfloorA : (0 : ℝ) < ⌊x ^ a⌋₊ := by exact_mod_cast (show 0 < ⌊x ^ a⌋₊ by omega)
  have hfloorB : (0 : ℝ) < ⌊x ^ b⌋₊ := by exact_mod_cast (show 0 < ⌊x ^ b⌋₊ by omega)
  have hhiA := Real.log_le_log hfloorA (Nat.floor_le (Real.rpow_nonneg hx0.le a))
  have hhiB := Real.log_le_log hfloorB (Nat.floor_le (Real.rpow_nonneg hx0.le b))
  rw [Real.log_rpow hx0] at hloA hloB hhiA hhiB
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hb : |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
      Real.log p / p) - (b - a) * Real.log x| ≤ 14 + 2 * Real.log 2 := by
    rcases abs_le.mp herr with ⟨h₁, h₂⟩
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have he : (∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
      Real.log p / p) / Real.log x - (b - a) =
      ((∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log p / p) - (b - a) * Real.log x) / Real.log x := by
    field_simp
  rw [he, abs_div, abs_of_pos hlx]
  exact div_le_div_of_nonneg_right hb hlx.le

/-- The logarithm weighted prime mass converges to exponent interval length.
Derived primitive quadrature limit for MMS page 11 bottom display.
This supplies interval tests for one prime coordinate, without any rough
cofactor or ordered triple kernel. No cited asymptotic hypothesis is used. -/
private theorem prime_log_power_window_limit_jx42 (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log p / p) / Real.log x - (b - a)| ≤ δ := by
  intro δ hδ
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop ha).eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop ((14 + 2 * Real.log 2) / δ)]
    with x hx hp hl
  have hx1 : 1 < x := by linarith
  apply (prime_log_power_window_error_jx42 hx1 ha hab hp).trans
  apply (div_le_iff₀ (Real.log_pos hx1)).mpr
  have h := (div_le_iff₀ hδ).mp hl
  linarith


private theorem prime_log_window_tendsto_jx42 (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    Filter.Tendsto (fun x : ℝ =>
      (∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log p / p) / Real.log x) Filter.atTop (nhds (b - a)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨X, hX⟩ := prime_log_power_window_limit_jx42 a b ha hab (ε / 2) (by linarith)
  refine ⟨X, fun x hx => ?_⟩
  rw [Real.dist_eq]
  exact (hX x hx).trans_lt (by linarith)

private theorem cofactorModel_eq_kernel_mass_jx42 {x : ℝ} (hx : 1 < x)
    {p : ℕ × ℕ × ℕ} (hp : p ∈ primeTriples x) :
    cofactorModel x p =
      Task571.extendedKernel Task571.buchstabModel
        (Real.log p.1 / Real.log x) (Real.log p.2.1 / Real.log x)
        (Real.log p.2.2 / Real.log x) *
      ((Real.log p.1 / p.1) / Real.log x) *
      ((Real.log p.2.1 / p.2.1) / Real.log x) *
      ((Real.log p.2.2 / p.2.2) / Real.log x) := by
  obtain ⟨ha, hab, hbc, hc⟩ := primeTriple_log_coordinates hx hp
  rw [Task571.extendedKernel_eq ha (hab.trans (hbc.trans hc)) hab (hbc.trans hc) hbc hc,
    cofactorModel_log_coordinates hx hp]
  have ht := (mem_filter.mp hp).2
  have hlx : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have hl₁ : Real.log (p.1 : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast ht.1.one_lt)).ne'
  have hl₂ : Real.log (p.2.1 : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast ht.2.1.one_lt)).ne'
  have hl₃ : Real.log (p.2.2 : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast ht.2.2.1.one_lt)).ne'
  have hp₁ : (p.1 : ℝ) ≠ 0 := by exact_mod_cast ht.1.ne_zero
  have hp₂ : (p.2.1 : ℝ) ≠ 0 := by exact_mod_cast ht.2.1.ne_zero
  have hp₃ : (p.2.2 : ℝ) ≠ 0 := by exact_mod_cast ht.2.2.1.ne_zero
  simp only [tripleProduct, Nat.cast_mul]
  field_simp

private theorem profileIntegral_eq_extended_jx42 :
    Task571.profileIntegral Task571.buchstabModel =
      ∫ a in (1 / 10 : ℝ)..(1 / 4 : ℝ), ∫ b in a..(1 / 4 : ℝ),
        ∫ c in b..(1 / 4 : ℝ), Task571.extendedKernel Task571.buchstabModel a b c := by
  unfold Task571.profileIntegral
  apply intervalIntegral.integral_congr
  intro a ha
  rw [Set.uIcc_of_le (by norm_num : (1 / 10 : ℝ) ≤ 1 / 4)] at ha
  apply intervalIntegral.integral_congr
  intro b hb
  rw [Set.uIcc_of_le ha.2] at hb
  apply intervalIntegral.integral_congr
  intro c hc
  rw [Set.uIcc_of_le hb.2] at hc
  exact (Task571.extendedKernel_eq ha.1 ha.2 hb.1 hb.2 hc.1 hc.2).symm





private theorem s145q_node_pos_jx42 (N i : ℕ) : 0 < ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) := by
  positivity

private theorem s145q_node_mono_jx42 (N i : ℕ) : ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) ≤ ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) := by
  push_cast
  have : (i : ℝ) * (3 / 20) / N ≤ ((i : ℝ) + 1) * (3 / 20) / N :=
    div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg N)
  linarith

/-- For fixed N the discrete sum with prime cell masses tends to the discrete sum with
cell lengths. From the proved one dimensional window limit prime_log_window_tendsto_jx42. -/
private theorem s145q_cellSum_tendsto_jx42 (K : (ℝ × ℝ) × ℝ → ℝ) (N : ℕ) :
    Filter.Tendsto (fun x => (∑ q ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)), (K) ((((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.1) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.2.1) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.2.2) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)))) Filter.atTop
      (nhds ((∑ q ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)), (K) ((((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.1) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.2.1) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.2.2)))) := by
  apply tendsto_finsetSum
  intro q _
  have hm : ∀ i : ℕ, Filter.Tendsto (fun x => ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((i) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x))) Filter.atTop
      (nhds (((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))) := fun i =>
    prime_log_window_tendsto_jx42 _ _ (s145q_node_pos_jx42 N i) (s145q_node_mono_jx42 N i)
  exact ((tendsto_const_nhds.mul (hm q.1)).mul (hm q.2.1)).mul (hm q.2.2)


/-- Membership in a floor window is the real half open condition. -/
private theorem s145x_mem_window_jx42 {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (n : ℕ) :
    n ∈ Ioc ⌊y⌋₊ ⌊z⌋₊ ↔ y < n ∧ (n : ℝ) ≤ z := by
  rw [mem_Ioc, Nat.floor_lt hy, Nat.le_floor_iff hz]

private theorem s145x_node_step_jx42 (N i : ℕ) :
    ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) = (3 / 20) / N := by
  push_cast; ring

/-- For fixed N, eventually every cell mass is at most twice the cell length. -/
private theorem s145x_cellMass_eventually_le_jx42 (N : ℕ) (hN : 0 < N) :
    ∀ᶠ x in Filter.atTop, ∀ i ∈ range N, ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((i) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) ≤ 2 * ((3 / 20) / N) := by
  rw [Filter.eventually_all_finset]
  intro i _
  have h := prime_log_window_tendsto_jx42 _ _ (s145q_node_pos_jx42 N i) (s145q_node_mono_jx42 N i)
  rw [s145x_node_step_jx42] at h
  have hpos : (0 : ℝ) < (3 / 20) / N := by positivity
  exact (h.eventually_lt_const (by linarith)).mono fun x hx => hx.le

/-- Cell masses are nonnegative once x exceeds one. -/
private theorem s145x_cellMass_nonneg_jx42 {x : ℝ} (hx : 1 < x) (N i : ℕ) : 0 ≤ ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((i) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) := by
  apply div_nonneg _ (Real.log_pos hx).le
  apply sum_nonneg
  intro p _
  exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)


private theorem s145x_cube_compact_jx42 : IsCompact ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc

/-- Uniform continuity modulus of the kernel on the cube. -/
private theorem s145x_kernel_modulus_jx42 (K : (ℝ × ℝ) × ℝ → ℝ) (hK : Continuous K) :
    ∀ ε > 0, ∃ η > 0, ∀ a ∈ ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1), ∀ b ∈ ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1), dist a b ≤ η →
      |K a - K b| ≤ ε := by
  intro ε hε
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuousOn_iff_le.mp
    (s145x_cube_compact_jx42.uniformContinuousOn_of_continuous hK.continuousOn) ε hε
  exact ⟨η, hη, fun a ha b hb hab => by simpa [Real.dist_eq] using h a ha b hb hab⟩

/-- A uniform bound of the kernel on the cube. -/
private theorem s145x_kernel_bound_jx42 (K : (ℝ × ℝ) × ℝ → ℝ) (hK : Continuous K) :
    ∃ M, ∀ a ∈ ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1), |K a| ≤ M := by
  obtain ⟨M, hM⟩ := s145x_cube_compact_jx42.exists_bound_of_continuousOn hK.continuousOn
  exact ⟨M, fun a ha => by simpa [Real.norm_eq_abs] using hM a ha⟩

/-- Regrouping the ordered cell sum as one sum over triples of atoms. -/
private theorem s145x_regroup_jx42 {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) (w : α → ℝ)
    (G : ℕ × ℕ × ℕ → ℝ) (N : ℕ) :
    (∑ q ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)), G q * (∑ a ∈ S.filter (fun a => f a = q.1), w a) *
        (∑ a ∈ S.filter (fun a => f a = q.2.1), w a) *
        (∑ a ∈ S.filter (fun a => f a = q.2.2), w a)) =
      ∑ t ∈ (S ×ˢ (S ×ˢ S)).filter
          (fun t => (f t.1, f t.2.1, f t.2.2) ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2))),
        G (f t.1, f t.2.1, f t.2.2) * w t.1 * w t.2.1 * w t.2.2 := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := (S ×ˢ (S ×ˢ S)).filter
          (fun t => (f t.1, f t.2.1, f t.2.2) ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2))))
      (t := ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2))) (g := fun t => (f t.1, f t.2.1, f t.2.2))
      (fun t ht => (mem_filter.mp ht).2)]
  apply sum_congr rfl
  intro q hq
  rw [filter_filter]
  have hset : ((S ×ˢ (S ×ˢ S)).filter fun t =>
      (f t.1, f t.2.1, f t.2.2) ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)) ∧ (f t.1, f t.2.1, f t.2.2) = q) =
      S.filter (fun a => f a = q.1) ×ˢ (S.filter (fun a => f a = q.2.1) ×ˢ
        S.filter (fun a => f a = q.2.2)) := by
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨ha, hb, hc⟩, -, he⟩
      subst he
      exact ⟨⟨ha, rfl⟩, ⟨hb, rfl⟩, ⟨hc, rfl⟩⟩
    · rintro ⟨⟨ha, h1⟩, ⟨hb, h2⟩, ⟨hc, h3⟩⟩
      obtain ⟨q1, q2, q3⟩ := q
      simp only at h1 h2 h3
      subst h1 h2 h3
      refine ⟨⟨ha, hb, hc⟩, ?_, rfl⟩
      simpa only [mem_filter, mem_product] using hq
  rw [hset, show ∀ g a b c : ℝ, g * a * b * c = g * (a * (b * c)) from fun _ _ _ _ => by ring,
    sum_mul_sum, sum_mul_sum, mul_sum, sum_product]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_product, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun c hc => ?_
  rw [(mem_filter.mp ha).2, (mem_filter.mp hb).2, (mem_filter.mp hc).2]
  ring

private theorem s145x_rpow_lt_iff_jx42 {x : ℝ} (hx : 1 < x) (a : ℝ) {p : ℕ} (hp : 0 < p) :
    x ^ a < p ↔ a < Real.log p / Real.log x := by
  rw [lt_div_iff₀ (Real.log_pos hx), ← Real.log_rpow (by linarith),
    Real.log_lt_log_iff (Real.rpow_pos_of_pos (by linarith) _) (by exact_mod_cast hp)]

private theorem s145x_le_rpow_iff_jx42 {x : ℝ} (hx : 1 < x) (b : ℝ) {p : ℕ} (hp : 0 < p) :
    (p : ℝ) ≤ x ^ b ↔ Real.log p / Real.log x ≤ b := by
  rw [div_le_iff₀ (Real.log_pos hx), ← Real.log_rpow (by linarith),
    Real.log_le_log_iff (by exact_mod_cast hp) (Real.rpow_pos_of_pos (by linarith) _)]


private theorem s145x_idx_iff_jx42 {N : ℕ} (hN0 : 0 < N) {t : ℝ} (ht : 1 / 10 < t) (i : ℕ) :
    (((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) < t ∧ t ≤ ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) ↔ (⌈((t) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1) = i := by
  have hN : (0 : ℝ) < N := by exact_mod_cast hN0
  have h1 : ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) < t ↔ (i : ℝ) < (t - 1 / 10) * N / (3 / 20) := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 3 / 20), ← div_lt_iff₀ hN]
    constructor <;> intro h <;> linarith
  have h2 : t ≤ ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) ↔ (t - 1 / 10) * N / (3 / 20) ≤ ((i + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3 / 20), ← le_div_iff₀ hN]
    constructor <;> intro h <;> linarith
  have hu : 0 < (t - 1 / 10) * N / (3 / 20) := by
    apply div_pos (mul_pos (by linarith) hN) (by norm_num)
  have hc : 1 ≤ ⌈(t - 1 / 10) * N / (3 / 20)⌉₊ := Nat.one_le_iff_ne_zero.mpr
    (by rw [Ne, Nat.ceil_eq_zero, not_le]; exact hu)
  rw [h1, h2]
  have : ⌈(t - 1 / 10) * N / (3 / 20)⌉₊ - 1 = i ↔ ⌈(t - 1 / 10) * N / (3 / 20)⌉₊ = i + 1 := by
    omega
  rw [this, Nat.ceil_eq_iff (by omega)]
  simp




private theorem s145x_node_zero_jx42 (N : ℕ) : ((1 / 10 : ℝ) + (((0) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) = 1 / 10 := by simp

private theorem s145x_node_top_jx42 {N : ℕ} (hN : 0 < N) : ((1 / 10 : ℝ) + (((N) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) = 1 / 4 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp; norm_num

private theorem s145x_node_ge_jx42 (N i : ℕ) : 1 / 10 ≤ ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) := by
  have : 0 ≤ (i : ℝ) * (3 / 20) / N := by positivity
  linarith

private theorem s145x_node_le_jx42 {N i : ℕ} (hi : i ≤ N) : ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) ≤ 1 / 4 := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp; norm_num
  rw [← s145x_node_top_jx42 h]
  have hiN : (i : ℝ) ≤ N := by exact_mod_cast hi
  have : (i : ℝ) * (3 / 20) / N ≤ (N : ℝ) * (3 / 20) / N :=
    div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg N)
  linarith

private theorem s145x_mem_P_jx42 {x : ℝ} (hx : 1 < x) {p : ℕ} :
    p ∈ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime) ↔ p.Prime ∧ 1 / 10 < ((Real.log (((p) : ℕ) : ℝ) / Real.log (x))) ∧ ((Real.log (((p) : ℕ) : ℝ) / Real.log (x))) ≤ 1 / 4 := by
  rw [mem_filter, s145x_mem_window_jx42 (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    exact ⟨hp, (s145x_rpow_lt_iff_jx42 hx _ hp.pos).mp h1, (s145x_le_rpow_iff_jx42 hx _ hp.pos).mp h2⟩
  · rintro ⟨hp, h1, h2⟩
    exact ⟨⟨(s145x_rpow_lt_iff_jx42 hx _ hp.pos).mpr h1, (s145x_le_rpow_iff_jx42 hx _ hp.pos).mpr h2⟩, hp⟩

private theorem s145x_window_eq_jx42 {x : ℝ} (hx : 1 < x) {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i < N) :
    (Ioc ⌊x ^ ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊x ^ ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime =
      (((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime)).filter (fun p => (⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1) = i) := by
  ext p
  rw [mem_filter, mem_filter, s145x_mem_P_jx42 hx, s145x_mem_window_jx42 (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)]
  have hlo := s145x_node_ge_jx42 N i
  have hhi := s145x_node_le_jx42 (N := N) (i := i + 1) hi
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    have a := (s145x_rpow_lt_iff_jx42 hx _ hp.pos).mp h1
    have b := (s145x_le_rpow_iff_jx42 hx _ hp.pos).mp h2
    exact ⟨⟨hp, by linarith, by linarith⟩,
      (s145x_idx_iff_jx42 hN (by linarith) i).mp ⟨a, b⟩⟩
  · rintro ⟨⟨hp, h1, h2⟩, he⟩
    have := (s145x_idx_iff_jx42 hN h1 i).mpr he
    exact ⟨⟨(s145x_rpow_lt_iff_jx42 hx _ hp.pos).mpr this.1,
      (s145x_le_rpow_iff_jx42 hx _ hp.pos).mpr this.2⟩, hp⟩

private theorem s145x_cellMass_eq_jx42 {x : ℝ} (hx : 1 < x) {N : ℕ} (hN : 0 < N) {i : ℕ} (hi : i < N) :
    ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((i) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) =
      ∑ p ∈ (((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime)).filter (fun p => (⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1) = i), ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x)) := by
  rw [s145x_window_eq_jx42 hx hN hi, sum_div]

private theorem s145x_cellSum_eq_jx42 (K : (ℝ × ℝ) × ℝ → ℝ) {x : ℝ} (hx : 1 < x) {N : ℕ} (hN : 0 < N) :
    (∑ q ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)), (K) ((((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.1) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.2.1) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.2.2) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x))) =
      ∑ t ∈ (((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime) ×ˢ (((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime) ×ˢ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime))).filter
          (fun t => ((⌈(((((Real.log (((t.1) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1), (⌈(((((Real.log (((t.2.1) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1),
            (⌈(((((Real.log (((t.2.2) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1)) ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2))),
        K ((((1 / 10 : ℝ) + (((((⌈(((((Real.log (((t.1) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1))) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)),
            ((1 / 10 : ℝ) + (((((⌈(((((Real.log (((t.2.1) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1))) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))),
            ((1 / 10 : ℝ) + (((((⌈(((((Real.log (((t.2.2) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1))) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) *
          ((Real.log (((t.1) : ℕ) : ℝ) / (((t.1) : ℕ) : ℝ)) / Real.log (x)) * ((Real.log (((t.2.1) : ℕ) : ℝ) / (((t.2.1) : ℕ) : ℝ)) / Real.log (x)) * ((Real.log (((t.2.2) : ℕ) : ℝ) / (((t.2.2) : ℕ) : ℝ)) / Real.log (x)) := by
  rw [← s145x_regroup_jx42 (((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime)) (fun p => (⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1)) ((fun p : ℕ => ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x))))
    (fun q => K ((((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))) N]
  apply sum_congr rfl
  intro q hq
  have h := (mem_filter.mp hq)
  simp only [mem_product, mem_range] at h
  rw [s145x_cellMass_eq_jx42 hx hN h.1.1, s145x_cellMass_eq_jx42 hx hN h.1.2.1,
    s145x_cellMass_eq_jx42 hx hN h.1.2.2]

private theorem s145x_w_nonneg_jx42 {x : ℝ} (hx : 1 < x) (p : ℕ) : 0 ≤ ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x)) := by
  exact div_nonneg (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
    (Real.log_pos hx).le

private theorem s145x_w_le_jx42 {x : ℝ} (hx : 1 < x) {p : ℕ} (hp : p ∈ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime)) :
    ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x)) ≤ 1 / x ^ (1 / 10 : ℝ) := by
  have h := (s145x_mem_P_jx42 hx).mp hp
  have hlow : x ^ (1 / 10 : ℝ) < p := by
    rw [mem_filter, s145x_mem_window_jx42 (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_nonneg (by linarith) _)] at hp
    exact hp.1.1
  have hx0 : 0 < x ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hp0 : (0 : ℝ) < p := hx0.trans hlow
  have ht0 : 0 ≤ ((Real.log (((p) : ℕ) : ℝ) / Real.log (x))) := by
    exact div_nonneg (Real.log_natCast_nonneg p) (Real.log_pos hx).le
  have e : ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x)) = ((Real.log (((p) : ℕ) : ℝ) / Real.log (x))) / p := by
    rw [div_div, div_div, mul_comm]
  rw [e]
  calc ((Real.log (((p) : ℕ) : ℝ) / Real.log (x))) / p ≤ 1 / p := div_le_div_of_nonneg_right (by linarith [h.2.2]) hp0.le
    _ ≤ 1 / x ^ (1 / 10 : ℝ) := one_div_le_one_div_of_le hx0 hlow.le

private theorem s145x_node_ge_quarter_jx42 {N i : ℕ} (hN : 0 < N) (hi : N ≤ i) : 1 / 4 ≤ ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) := by
  rw [← s145x_node_top_jx42 hN]
  have hiN : (N : ℝ) ≤ i := by exact_mod_cast hi
  have : (N : ℝ) * (3 / 20) / N ≤ (i : ℝ) * (3 / 20) / N :=
    div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg N)
  linarith

private theorem s145x_idx_spec_jx42 {x : ℝ} (hx : 1 < x) {N : ℕ} (hN : 0 < N) {p : ℕ} (hp : p ∈ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime)) :
    (⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1) < N ∧
      ((1 / 10 : ℝ) + (((((⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1))) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) < ((Real.log (((p) : ℕ) : ℝ) / Real.log (x))) ∧
      ((Real.log (((p) : ℕ) : ℝ) / Real.log (x))) ≤ ((1 / 10 : ℝ) + (((((⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1) + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) := by
  have h := (s145x_mem_P_jx42 hx).mp hp
  have hb := (s145x_idx_iff_jx42 hN h.2.1 ((⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1))).mpr rfl
  refine ⟨?_, hb⟩
  by_contra hc
  have := s145x_node_ge_quarter_jx42 hN (not_lt.mp hc)
  linarith [h.2.2, hb.1]

private theorem s145x_idx_mono_jx42 {x : ℝ} (hx : 1 < x) (N : ℕ) {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    (⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1) ≤ (⌈(((((Real.log (((q) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1) := by
  have ht : ((Real.log (((p) : ℕ) : ℝ) / Real.log (x))) ≤ ((Real.log (((q) : ℕ) : ℝ) / Real.log (x))) := by
    apply div_le_div_of_nonneg_right _ (Real.log_pos hx).le
    exact Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpq)
  apply Nat.sub_le_sub_right
  apply Nat.ceil_mono
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact mul_le_mul_of_nonneg_right (by linarith) this

private theorem s145x_diag12_jx42 {α : Type*} (S : Finset α) (f : α → ℕ) (w : α → ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) (m : ℝ) (hm : ∀ a ∈ S, ∑ b ∈ S.filter (fun b => f b = f a), w b ≤ m) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (if f a = f b then w a * w b * w c else 0) ≤
      (∑ a ∈ S, w a) * m * (∑ c ∈ S, w c) := by
  classical
  have e : ∀ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (if f a = f b then w a * w b * w c else 0) =
      w a * (∑ c ∈ S, w c) * ∑ b ∈ S.filter (fun b => f b = f a), w b := by
    intro a _
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro b _
    by_cases h : f a = f b
    · simp only [h, if_true]
      rw [mul_sum, sum_mul]
      apply sum_congr rfl; intro c _; ring
    · simp [h, Ne.symm h]
  rw [sum_congr rfl e, sum_mul, sum_mul]
  apply sum_le_sum
  intro a ha
  have hM : 0 ≤ ∑ c ∈ S, w c := sum_nonneg hw
  have := mul_le_mul_of_nonneg_left (hm a ha) (mul_nonneg (hw a ha) hM)
  linarith [this]

private theorem s145x_diag23_jx42 {α : Type*} (S : Finset α) (f : α → ℕ) (w : α → ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) (m : ℝ) (hm : ∀ a ∈ S, ∑ b ∈ S.filter (fun b => f b = f a), w b ≤ m) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (if f b = f c then w a * w b * w c else 0) ≤
      (∑ a ∈ S, w a) * ((∑ a ∈ S, w a) * m) := by
  classical
  rw [sum_mul]
  apply sum_le_sum
  intro a ha
  have e : ∀ b ∈ S, ∑ c ∈ S, (if f b = f c then w a * w b * w c else 0) =
      w a * w b * ∑ c ∈ S.filter (fun c => f c = f b), w c := by
    intro b _
    rw [sum_filter, mul_sum]
    apply sum_congr rfl
    intro c _
    by_cases h : f b = f c
    · simp [h]
    · simp [h, Ne.symm h]
  rw [sum_congr rfl e, sum_mul, mul_sum]
  apply sum_le_sum
  intro b hb
  have := mul_le_mul_of_nonneg_left (hm b hb) (mul_nonneg (hw a ha) (hw b hb))
  linarith [this]

private theorem s145x_top_mass_jx42 {α : Type*} [DecidableEq α] (S : Finset α) (w : α → ℝ)
    (hw : ∀ a ∈ S, 0 ≤ w a) (n : α) (B : ℝ) (hB : n ∈ S → w n ≤ B) (hB0 : 0 ≤ B) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (if c = n then w a * w b * w c else 0) ≤
      (∑ a ∈ S, w a) * (∑ a ∈ S, w a) * B := by
  rw [sum_mul, sum_mul]
  apply sum_le_sum
  intro a ha
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro b hb
  rw [sum_ite_eq']
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hB h) (mul_nonneg (hw a ha) (hw b hb))
  · exact mul_nonneg (mul_nonneg (hw a ha) (hw b hb)) hB0

private theorem s145x_mem_P'_jx42 {x : ℝ} (hx : 1 < x) {p : ℕ} :
    p ∈ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime) ↔ (x ^ (1 / 10 : ℝ) < p ∧ (p : ℝ) ≤ x ^ (1 / 4 : ℝ)) ∧ p.Prime := by
  rw [mem_filter, s145x_mem_window_jx42 (Real.rpow_nonneg (by linarith) _)
    (Real.rpow_nonneg (by linarith) _)]

private theorem s145x_cube_sum_jx42 {α : Type*} (S : Finset α) (w : α → ℝ) :
    ∑ t ∈ S ×ˢ (S ×ˢ S), w t.1 * w t.2.1 * w t.2.2 =
      (∑ a ∈ S, w a) * ((∑ a ∈ S, w a) * (∑ a ∈ S, w a)) := by
  rw [sum_product, sum_mul]; refine sum_congr rfl fun a _ => ?_
  rw [sum_product, sum_mul_sum, mul_sum]; refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun c _ => ?_; ring

private theorem s145x_primeTriples_sub_jx42 {x : ℝ} (hx : 1 < x) {p : ℕ × ℕ × ℕ} (hp : p ∈ primeTriples x) :
    p ∈ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime) ×ˢ (((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime) ×ˢ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime)) ∧ p.1 < p.2.1 ∧ p.2.1 < p.2.2 := by
  unfold primeTriples at hp
  simp only [mem_filter] at hp
  obtain ⟨-, h1, h2, h3, a1, o1, o2, b3⟩ := hp
  have o1' : (p.1 : ℝ) < p.2.1 := by exact_mod_cast o1
  have o2' : (p.2.1 : ℝ) < p.2.2 := by exact_mod_cast o2
  refine ⟨?_, o1, o2⟩
  simp only [mem_product, s145x_mem_P'_jx42 hx]
  refine ⟨⟨⟨a1, by linarith⟩, h1⟩, ⟨⟨by linarith, by linarith⟩, h2⟩, ⟨⟨by linarith, by linarith⟩, h3⟩⟩

private theorem s145x_dist_node_jx42 {x : ℝ} (hx : 1 < x) {N : ℕ} (hN : 0 < N) {p : ℕ} (hp : p ∈ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime)) :
    dist (((Real.log (((p) : ℕ) : ℝ) / Real.log (x)))) (((1 / 10 : ℝ) + (((((⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1))) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) ≤ (3 / 20) / N := by
  have h := s145x_idx_spec_jx42 hx hN hp
  have e := s145x_node_step_jx42 N ((⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1))
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [h.2.1, h.2.2]

private theorem s145x_t_mem_jx42 {x : ℝ} (hx : 1 < x) {p : ℕ} (hp : p ∈ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime)) :
    ((Real.log (((p) : ℕ) : ℝ) / Real.log (x))) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := (s145x_mem_P_jx42 hx).mp hp
  constructor <;> linarith [h.2.1, h.2.2]

private theorem s145x_node_mem_jx42 {x : ℝ} (hx : 1 < x) {N : ℕ} (hN : 0 < N) {p : ℕ} (hp : p ∈ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime)) :
    ((1 / 10 : ℝ) + (((((⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1))) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have h := s145x_idx_spec_jx42 hx hN hp
  have a := s145x_node_ge_jx42 N ((⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1))
  have b := s145x_node_le_jx42 (N := N) h.1.le
  constructor <;> linarith

private theorem s145q_prime_side_s145_jx42 (K : (ℝ × ℝ) × ℝ → ℝ) (hK : Continuous K) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ p ∈ primeTriples x,
          K ((Real.log p.1 / Real.log x, Real.log p.2.1 / Real.log x),
            Real.log p.2.2 / Real.log x) *
          ((Real.log p.1 / p.1) / Real.log x) *
          ((Real.log p.2.1 / p.2.1) / Real.log x) *
          ((Real.log p.2.2 / p.2.2) / Real.log x)) -
        (∑ q ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)), (K) ((((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.1) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.2.1) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.2.2) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)))| ≤ ε := by
  classical
  intro ε hε
  obtain ⟨B0, hB0⟩ := s145x_kernel_bound_jx42 K hK
  set B := max B0 0 with hBdef
  have hB : ∀ a ∈ ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1), |K a| ≤ B := fun a ha => (hB0 a ha).trans (le_max_left _ _)
  have hB0' : 0 ≤ B := le_max_right _ _
  obtain ⟨η, hη, hmod⟩ := s145x_kernel_modulus_jx42 K hK (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / η + 2 * B / ε)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNr : 1 / η + 2 * B / ε < N := hN₀.trans_le (by exact_mod_cast hN)
  have h1η : 0 < 1 / η := by positivity
  have h2B : 0 ≤ 2 * B / ε := by positivity
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := by linarith
    exact_mod_cast this
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hstep : (3 / 20) / (N : ℝ) ≤ η := by
    rw [div_le_iff₀ hNR]
    have : 1 < η * N := by
      have := (div_lt_iff₀' hη).mp (show 1 / η < N by linarith)
      linarith
    linarith
  have hBN : B * (2 * (2 * ((3 / 20) / (N : ℝ)))) ≤ ε / 3 := by
    have : B * (3 / 5) / N ≤ ε / 3 := by
      rw [div_le_iff₀ hNR]
      have h := (div_lt_iff₀ hε).mp (show 2 * B / ε < N by linarith)
      nlinarith
    calc B * (2 * (2 * ((3 / 20) / (N : ℝ)))) = B * (3 / 5) / N := by ring
      _ ≤ ε / 3 := this
  -- eventual conditions
  have hMt : Filter.Tendsto (fun x : ℝ => ∑ p ∈ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime), ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x))) Filter.atTop (nhds (1 / 4 - 1 / 10)) := by
    have h := prime_log_window_tendsto_jx42 (1 / 10) (1 / 4) (by norm_num) (by norm_num)
    refine h.congr fun x => ?_
    rw [sum_div]
  have hev : ∀ᶠ x in Filter.atTop, 2 ≤ x ∧ (∑ p ∈ ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime), ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x))) ≤ 1 ∧
      (∀ i ∈ range N, ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((i) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) ≤ 2 * ((3 / 20) / N)) ∧
      3 * B / ε + 1 ≤ x ^ (1 / 10 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, (hMt.eventually_lt_const (by norm_num :
        (1 / 4 - 1 / 10 : ℝ) < 1)), s145x_cellMass_eventually_le_jx42 N hNpos,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (3 * B / ε + 1)]
      with x a b c d
    exact ⟨a, b.le, c, d⟩
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hev
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨hx2, hM, hcell, hxb⟩ := hX x hx
  have hx1 : 1 < x := by linarith
  set P := ((Ioc ⌊(x) ^ (1 / 10 : ℝ)⌋₊ ⌊(x) ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime) with hP
  set M := ∑ p ∈ P, ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x)) with hMdef
  have hw : ∀ p ∈ P, 0 ≤ ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x)) := fun p _ => s145x_w_nonneg_jx42 hx1 p
  have hM0 : 0 ≤ M := sum_nonneg hw
  set f : ℕ → ℕ := fun p => (⌈(((((Real.log (((p) : ℕ) : ℝ) / Real.log (x))))) - 1 / 10) * (((N) : ℕ) : ℝ) / (3 / 20 : ℝ)⌉₊ - 1) with hf
  set m : ℝ := 2 * ((3 / 20) / N) with hm
  have hm0 : 0 ≤ m := by positivity
  have hfiber : ∀ a ∈ P, ∑ b ∈ P.filter (fun b => f b = f a), ((Real.log (((b) : ℕ) : ℝ) / (((b) : ℕ) : ℝ)) / Real.log (x)) ≤ m := by
    intro a ha
    have hi := (s145x_idx_spec_jx42 hx1 hNpos ha).1
    rw [← s145x_cellMass_eq_jx42 hx1 hNpos hi]
    exact hcell _ (mem_range.mpr hi)
  change |(∑ p ∈ primeTriples x, K ((((Real.log (((p.1) : ℕ) : ℝ) / Real.log (x))), ((Real.log (((p.2.1) : ℕ) : ℝ) / Real.log (x)))), ((Real.log (((p.2.2) : ℕ) : ℝ) / Real.log (x)))) *
      ((Real.log (((p.1) : ℕ) : ℝ) / (((p.1) : ℕ) : ℝ)) / Real.log (x)) * ((Real.log (((p.2.1) : ℕ) : ℝ) / (((p.2.1) : ℕ) : ℝ)) / Real.log (x)) * ((Real.log (((p.2.2) : ℕ) : ℝ) / (((p.2.2) : ℕ) : ℝ)) / Real.log (x))) - _| ≤ ε
  rw [s145x_cellSum_eq_jx42 K hx1 hNpos]
  set PT := primeTriples x with hPT
  set T := (P ×ˢ (P ×ˢ P)).filter (fun t => (f t.1, f t.2.1, f t.2.2) ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)))
    with hT
  set F : ℕ × ℕ × ℕ → ℝ := fun p => K ((((Real.log (((p.1) : ℕ) : ℝ) / Real.log (x))), ((Real.log (((p.2.1) : ℕ) : ℝ) / Real.log (x)))), ((Real.log (((p.2.2) : ℕ) : ℝ) / Real.log (x)))) *
      ((Real.log (((p.1) : ℕ) : ℝ) / (((p.1) : ℕ) : ℝ)) / Real.log (x)) * ((Real.log (((p.2.1) : ℕ) : ℝ) / (((p.2.1) : ℕ) : ℝ)) / Real.log (x)) * ((Real.log (((p.2.2) : ℕ) : ℝ) / (((p.2.2) : ℕ) : ℝ)) / Real.log (x)) with hF
  set G : ℕ × ℕ × ℕ → ℝ := fun t => K ((((1 / 10 : ℝ) + ((((f t.1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + ((((f t.2.1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))),
      ((1 / 10 : ℝ) + ((((f t.2.2)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) * ((Real.log (((t.1) : ℕ) : ℝ) / (((t.1) : ℕ) : ℝ)) / Real.log (x)) * ((Real.log (((t.2.1) : ℕ) : ℝ) / (((t.2.1) : ℕ) : ℝ)) / Real.log (x)) * ((Real.log (((t.2.2) : ℕ) : ℝ) / (((t.2.2) : ℕ) : ℝ)) / Real.log (x)) with hG
  set W : ℕ × ℕ × ℕ → ℝ := fun t => ((Real.log (((t.1) : ℕ) : ℝ) / (((t.1) : ℕ) : ℝ)) / Real.log (x)) * ((Real.log (((t.2.1) : ℕ) : ℝ) / (((t.2.1) : ℕ) : ℝ)) / Real.log (x)) * ((Real.log (((t.2.2) : ℕ) : ℝ) / (((t.2.2) : ℕ) : ℝ)) / Real.log (x)) with hW
  have hW0 : ∀ t, 0 ≤ W t := fun t => mul_nonneg (mul_nonneg (s145x_w_nonneg_jx42 hx1 _)
    (s145x_w_nonneg_jx42 hx1 _)) (s145x_w_nonneg_jx42 hx1 _)
  have hcube : ∑ t ∈ P ×ˢ (P ×ˢ P), W t = M * (M * M) := s145x_cube_sum_jx42 P ((fun p : ℕ => ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x))))
  have hTsub : T ⊆ P ×ˢ (P ×ˢ P) := filter_subset _ _
  have hPTsub : ∀ t ∈ PT, t ∈ P ×ˢ (P ×ˢ P) := fun t ht => (s145x_primeTriples_sub_jx42 hx1 ht).1
  -- cube memberships
  have htc : ∀ t ∈ P ×ˢ (P ×ˢ P),
      ((((Real.log (((t.1) : ℕ) : ℝ) / Real.log (x))), ((Real.log (((t.2.1) : ℕ) : ℝ) / Real.log (x)))), ((Real.log (((t.2.2) : ℕ) : ℝ) / Real.log (x)))) ∈ ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro t ht
    simp only [mem_product] at ht
    exact ⟨⟨s145x_t_mem_jx42 hx1 ht.1, s145x_t_mem_jx42 hx1 ht.2.1⟩, s145x_t_mem_jx42 hx1 ht.2.2⟩
  have hnc : ∀ t ∈ P ×ˢ (P ×ˢ P),
      ((((1 / 10 : ℝ) + ((((f t.1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + ((((f t.2.1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + ((((f t.2.2)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) ∈ ((Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro t ht
    simp only [mem_product] at ht
    exact ⟨⟨s145x_node_mem_jx42 hx1 hNpos ht.1, s145x_node_mem_jx42 hx1 hNpos ht.2.1⟩,
      s145x_node_mem_jx42 hx1 hNpos ht.2.2⟩
  have hFb : ∀ t ∈ P ×ˢ (P ×ˢ P), |F t| ≤ B * W t := by
    intro t ht
    simp only [hF, hW, mul_assoc, abs_mul]
    rw [abs_of_nonneg (s145x_w_nonneg_jx42 hx1 _), abs_of_nonneg (s145x_w_nonneg_jx42 hx1 _),
      abs_of_nonneg (s145x_w_nonneg_jx42 hx1 _)]
    exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using hB _ (htc t ht))
      (mul_nonneg (s145x_w_nonneg_jx42 hx1 _) (mul_nonneg (s145x_w_nonneg_jx42 hx1 _)
        (s145x_w_nonneg_jx42 hx1 _)))
  have hGb : ∀ t ∈ P ×ˢ (P ×ˢ P), |G t| ≤ B * W t := by
    intro t ht
    simp only [hG, hW, mul_assoc, abs_mul]
    rw [abs_of_nonneg (s145x_w_nonneg_jx42 hx1 _), abs_of_nonneg (s145x_w_nonneg_jx42 hx1 _),
      abs_of_nonneg (s145x_w_nonneg_jx42 hx1 _)]
    exact mul_le_mul_of_nonneg_right (hB _ (hnc t ht))
      (mul_nonneg (s145x_w_nonneg_jx42 hx1 _) (mul_nonneg (s145x_w_nonneg_jx42 hx1 _)
        (s145x_w_nonneg_jx42 hx1 _)))
  have hFG : ∀ t ∈ P ×ˢ (P ×ˢ P), |F t - G t| ≤ ε / 3 * W t := by
    intro t ht
    have e : F t - G t = (K ((((Real.log (((t.1) : ℕ) : ℝ) / Real.log (x))), ((Real.log (((t.2.1) : ℕ) : ℝ) / Real.log (x)))), ((Real.log (((t.2.2) : ℕ) : ℝ) / Real.log (x)))) -
        K ((((1 / 10 : ℝ) + ((((f t.1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + ((((f t.2.1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + ((((f t.2.2)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))) * W t := by
      simp only [hF, hG, hW]; ring
    rw [e, abs_mul, abs_of_nonneg (hW0 t)]
    apply mul_le_mul_of_nonneg_right _ (hW0 t)
    apply hmod _ (htc t ht) _ (hnc t ht)
    simp only [mem_product] at ht
    simp only [Prod.dist_eq]
    refine max_le (max_le ?_ ?_) ?_
    · exact (s145x_dist_node_jx42 hx1 hNpos ht.1).trans hstep
    · exact (s145x_dist_node_jx42 hx1 hNpos ht.2.1).trans hstep
    · exact (s145x_dist_node_jx42 hx1 hNpos ht.2.2).trans hstep
  have hdec : (∑ t ∈ PT, F t) - (∑ t ∈ T, G t) =
      (∑ t ∈ PT.filter (· ∈ T), (F t - G t)) + (∑ t ∈ PT.filter (· ∉ T), F t) -
        (∑ t ∈ T.filter (· ∉ PT), G t) := by
    have hI : T.filter (· ∈ PT) = PT.filter (· ∈ T) := by
      ext t; simp only [mem_filter]; tauto
    rw [← sum_filter_add_sum_filter_not PT (· ∈ T) F,
      ← sum_filter_add_sum_filter_not T (· ∈ PT) G, hI, sum_sub_distrib]
    ring
  -- bound one
  have hb1 : |∑ t ∈ PT.filter (· ∈ T), (F t - G t)| ≤ ε / 3 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsub : PT.filter (· ∈ T) ⊆ P ×ˢ (P ×ˢ P) := fun t ht => hTsub (mem_filter.mp ht).2
    calc ∑ t ∈ PT.filter (· ∈ T), |F t - G t| ≤ ∑ t ∈ PT.filter (· ∈ T), ε / 3 * W t :=
          sum_le_sum fun t ht => hFG t (hsub ht)
      _ ≤ ∑ t ∈ P ×ˢ (P ×ˢ P), ε / 3 * W t :=
          sum_le_sum_of_subset_of_nonneg hsub fun t _ _ => mul_nonneg (by positivity) (hW0 t)
      _ = ε / 3 * (M * (M * M)) := by rw [← mul_sum, hcube]
      _ ≤ ε / 3 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : M * M ≤ 1 := by

            calc M * M ≤ M * 1 := mul_le_mul_of_nonneg_left hM hM0

              _ = M := mul_one M

              _ ≤ 1 := hM
          nlinarith
      _ = ε / 3 := by ring
  -- bound two, collisions
  have hb2 : |∑ t ∈ PT.filter (· ∉ T), F t| ≤ ε / 3 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsub : PT.filter (· ∉ T) ⊆ P ×ˢ (P ×ˢ P) := fun t ht => hPTsub t (mem_filter.mp ht).1
    have hpt : ∀ t ∈ PT.filter (· ∉ T), W t ≤
        (if f t.1 = f t.2.1 then W t else 0) + (if f t.2.1 = f t.2.2 then W t else 0) := by
      intro t ht
      obtain ⟨htPT, htT⟩ := mem_filter.mp ht
      obtain ⟨hmem, o1, o2⟩ := s145x_primeTriples_sub_jx42 hx1 htPT
      have hm' := hmem
      simp only [mem_product] at hm'
      have l1 := s145x_idx_mono_jx42 hx1 N (Nat.Prime.pos ((s145x_mem_P_jx42 hx1).mp hm'.1).1) o1.le
      have l2 := s145x_idx_mono_jx42 hx1 N (Nat.Prime.pos ((s145x_mem_P_jx42 hx1).mp hm'.2.1).1) o2.le
      have i3 := (s145x_idx_spec_jx42 hx1 hNpos hm'.2.2).1
      have hor : f t.1 = f t.2.1 ∨ f t.2.1 = f t.2.2 := by
        by_contra hc
        push_neg at hc
        apply htT
        rw [hT, mem_filter]
        refine ⟨hmem, ?_⟩
        rw [mem_filter]
        simp only [mem_product, mem_range]
        simp only [hf] at hc ⊢
        refine ⟨⟨by omega, by omega, i3⟩, by omega, by omega⟩
      rcases hor with h | h
      · rw [if_pos h]; split_ifs <;> linarith [hW0 t]
      · rw [if_pos h]; split_ifs <;> linarith [hW0 t]
    have hD : ∑ t ∈ P ×ˢ (P ×ˢ P), ((if f t.1 = f t.2.1 then W t else 0) +
        (if f t.2.1 = f t.2.2 then W t else 0)) ≤ M * m * M + M * (M * m) := by
      rw [sum_add_distrib]
      apply add_le_add
      · have := s145x_diag12_jx42 P f ((fun p : ℕ => ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x)))) hw m hfiber
        simp only [sum_product]
        simpa [hW] using this
      · have := s145x_diag23_jx42 P f ((fun p : ℕ => ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x)))) hw m hfiber
        simp only [sum_product]
        simpa [hW] using this
    calc ∑ t ∈ PT.filter (· ∉ T), |F t| ≤ ∑ t ∈ PT.filter (· ∉ T), B * W t :=
          sum_le_sum fun t ht => hFb t (hsub ht)
      _ = B * ∑ t ∈ PT.filter (· ∉ T), W t := by rw [mul_sum]
      _ ≤ B * ∑ t ∈ P ×ˢ (P ×ˢ P), ((if f t.1 = f t.2.1 then W t else 0) +
            (if f t.2.1 = f t.2.2 then W t else 0)) := by
          apply mul_le_mul_of_nonneg_left _ hB0'
          refine (sum_le_sum hpt).trans ?_
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro t _ _
          apply add_nonneg <;> split_ifs <;> simp [hW0 t]
      _ ≤ B * (M * m * M + M * (M * m)) := mul_le_mul_of_nonneg_left hD hB0'
      _ ≤ B * (2 * m) := by
          apply mul_le_mul_of_nonneg_left _ hB0'
          have : M * M ≤ 1 := by

            calc M * M ≤ M * 1 := mul_le_mul_of_nonneg_left hM hM0

              _ = M := mul_one M

              _ ≤ 1 := hM
          nlinarith
      _ ≤ ε / 3 := by simpa [hm] using hBN
  -- bound three, top boundary
  have hb3 : |∑ t ∈ T.filter (· ∉ PT), G t| ≤ ε / 3 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hsub : T.filter (· ∉ PT) ⊆ P ×ˢ (P ×ˢ P) := fun t ht => hTsub (mem_filter.mp ht).1
    set n0 := ⌊x ^ (1 / 4 : ℝ)⌋₊ with hn0
    have hpt : ∀ t ∈ T.filter (· ∉ PT), W t ≤ if t.2.2 = n0 then W t else 0 := by
      intro t ht
      obtain ⟨htT, htPT⟩ := mem_filter.mp ht
      obtain ⟨hmem, hord⟩ := mem_filter.mp htT
      have hm' := hmem
      simp only [mem_product] at hm'
      have q1 := (s145x_mem_P'_jx42 hx1).mp hm'.1
      have q2 := (s145x_mem_P'_jx42 hx1).mp hm'.2.1
      have q3 := (s145x_mem_P'_jx42 hx1).mp hm'.2.2
      rw [mem_filter] at hord
      have o1 : t.1 < t.2.1 := by
        by_contra hc
        have := s145x_idx_mono_jx42 hx1 N q2.2.pos (not_lt.mp hc)
        simp only [hf] at hord
        omega
      have o2 : t.2.1 < t.2.2 := by
        by_contra hc
        have := s145x_idx_mono_jx42 hx1 N q3.2.pos (not_lt.mp hc)
        simp only [hf] at hord
        omega
      have heq : t.2.2 = n0 := by
        by_contra hne
        apply htPT
        have hlt : (t.2.2 : ℝ) < x ^ (1 / 4 : ℝ) := by
          rcases lt_or_eq_of_le q3.1.2 with h | h
          · exact h
          · exact absurd (by rw [hn0, ← h, Nat.floor_natCast]) hne
        have o1' : (t.1 : ℝ) < t.2.1 := by exact_mod_cast o1
        have o2' : (t.2.1 : ℝ) < t.2.2 := by exact_mod_cast o2
        have r : ∀ k : ℕ, (k : ℝ) ≤ x ^ (1 / 4 : ℝ) → k < n0 + 1 := fun k hk =>
          Nat.lt_succ_of_le (Nat.le_floor hk)
        rw [hPT]
        unfold primeTriples
        refine mem_filter.mpr ⟨?_, q1.2, q2.2, q3.2, q1.1.1, o1, o2, hlt⟩
        exact Finset.mem_product.mpr ⟨mem_range.mpr (r _ q1.1.2),
          Finset.mem_product.mpr ⟨mem_range.mpr (r _ q2.1.2), mem_range.mpr (r _ q3.1.2)⟩⟩
      rw [if_pos heq]
    have hD : ∑ t ∈ P ×ˢ (P ×ˢ P), (if t.2.2 = n0 then W t else 0) ≤
        M * M * (1 / x ^ (1 / 10 : ℝ)) := by
      have := s145x_top_mass_jx42 P ((fun p : ℕ => ((Real.log (((p) : ℕ) : ℝ) / (((p) : ℕ) : ℝ)) / Real.log (x)))) hw n0 (1 / x ^ (1 / 10 : ℝ))
        (fun h => s145x_w_le_jx42 hx1 h) (by positivity)
      simp only [sum_product]
      simpa [hW] using this
    have hxpos : 0 < x ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    calc ∑ t ∈ T.filter (· ∉ PT), |G t| ≤ ∑ t ∈ T.filter (· ∉ PT), B * W t :=
          sum_le_sum fun t ht => hGb t (hsub ht)
      _ = B * ∑ t ∈ T.filter (· ∉ PT), W t := by rw [mul_sum]
      _ ≤ B * ∑ t ∈ P ×ˢ (P ×ˢ P), (if t.2.2 = n0 then W t else 0) := by
          apply mul_le_mul_of_nonneg_left _ hB0'
          refine (sum_le_sum hpt).trans ?_
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro t _ _
          split_ifs <;> simp [hW0 t]
      _ ≤ B * (M * M * (1 / x ^ (1 / 10 : ℝ))) := mul_le_mul_of_nonneg_left hD hB0'
      _ ≤ B * (1 / x ^ (1 / 10 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ hB0'
          have : M * M ≤ 1 := by

            calc M * M ≤ M * 1 := mul_le_mul_of_nonneg_left hM hM0

              _ = M := mul_one M

              _ ≤ 1 := hM
          have h0 : 0 ≤ 1 / x ^ (1 / 10 : ℝ) := by positivity
          nlinarith
      _ ≤ ε / 3 := by
          have key : B ≤ ε / 3 * x ^ (1 / 10 : ℝ) := by
            have h := (div_le_iff₀ hε).mp (show 3 * B / ε ≤ x ^ (1 / 10 : ℝ) - 1 by linarith)
            linarith
          calc B * (1 / x ^ (1 / 10 : ℝ)) = B / x ^ (1 / 10 : ℝ) := by ring
            _ ≤ ε / 3 := (div_le_iff₀ hxpos).mpr key
  rw [hdec]
  rw [abs_le] at hb1 hb2 hb3 ⊢
  constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2, hb3.1, hb3.2]


/-- Proved by S145, previously stated separately: MMS page 11 bottom display and page 12, the prime side of the ordered
Riemann sum. Class MEDIUM. For a continuous kernel the ordered prime triple sum is
within ε of the discrete ordered cell sum with prime cell masses, once N is large
and then x is large. Proof plan: uniform continuity of K on the compact cube for
the cells with three distinct indices; the cells with two equal indices carry
prime mass at most three N times the square of the largest cell mass, which is
small by the window limit prime_log_window_tendsto_jx42; the boundary prime at
x to the one tenth is excluded by strict inequality and the top boundary
p less than x to the one quarter differs from the floor window by at most one prime. -/
private theorem s145q_prime_side_jx42 (K : (ℝ × ℝ) × ℝ → ℝ) (hK : Continuous K) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ p ∈ primeTriples x,
          K ((Real.log p.1 / Real.log x, Real.log p.2.1 / Real.log x),
            Real.log p.2.2 / Real.log x) *
          ((Real.log p.1 / p.1) / Real.log x) *
          ((Real.log p.2.1 / p.2.1) / Real.log x) *
          ((Real.log p.2.2 / p.2.2) / Real.log x)) -
        (∑ q ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)), (K) ((((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.1) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.2.1) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)) * ((∑ p ∈ (Ioc ⌊(x) ^ ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊ ⌊(x) ^ ((1 / 10 : ℝ) + ((((q.2.2) + 1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))⌋₊).filter Nat.Prime, Real.log p / p) / Real.log (x)))| ≤ ε := by
  exact s145q_prime_side_s145_jx42 K hK


private theorem s145y_node_ge_jx42 (N i : ℕ) : 1 / 10 ≤ ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) := by
  have : 0 ≤ (i : ℝ) * (3 / 20) / N := by positivity
  linarith

private theorem s145y_node_le_jx42 (N i : ℕ) (hN : 0 < N) (hi : i ≤ N) : ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) ≤ 1 / 4 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
  have : (i : ℝ) * (3 / 20) / N ≤ 3 / 20 := by
    rw [div_le_iff₀ hN']; nlinarith
  linarith

private theorem s145y_node_succ_jx42 (N i : ℕ) : ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) = (3 / 20 : ℝ) / N := by
  push_cast; ring

private theorem s145y_node_top_jx42 (N : ℕ) (hN : 0 < N) : ((1 / 10 : ℝ) + (((N) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) = 1 / 4 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  field_simp; ring

private theorem s145y_r1_jx42 (f : ℝ → ℝ) (hf : Continuous f) (η δ : ℝ) (hη : 0 ≤ η)
    (hδ : ∀ s ∈ Set.Icc (1 / 10 : ℝ) (1 / 4), ∀ t ∈ Set.Icc (1 / 10 : ℝ) (1 / 4),
      |s - t| ≤ δ → |f s - f t| ≤ η)
    (N : ℕ) (hN : 0 < N) (hh : (3 / 20 : ℝ) / N ≤ δ) (m : ℕ) (hm : m ≤ N) :
    |(∫ t in ((1 / 10 : ℝ) + (((m) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))..(1 / 4 : ℝ), f t) -
      ∑ k ∈ Ico m N, (3 / 20 : ℝ) / N * f (((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))| ≤ η * (3 / 20) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← s145y_node_top_jx42 N hN, ← intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun i : ℕ => ((1 / 10 : ℝ) + ((i) : ℝ) * (3 / 20) / ((N) : ℝ))) hm
    (fun k _ => hf.intervalIntegrable _ _), ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ k ∈ Ico m N, |(∫ x in ((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))..((1 / 10 : ℝ) + ((((k + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), f x) -
        (3 / 20 : ℝ) / N * f (((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ico m N, η * ((3 / 20 : ℝ) / N) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkN : k < N := (Finset.mem_Ico.mp hk).2
        have hs := s145y_node_succ_jx42 N k
        have hmono := s145q_node_mono_jx42 N k
        have hlo := s145y_node_ge_jx42 N k
        have hhi := s145y_node_le_jx42 N (k + 1) hN hkN
        have heq : (∫ x in ((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))..((1 / 10 : ℝ) + ((((k + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), f x) -
            (3 / 20 : ℝ) / N * f (((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) =
            ∫ x in ((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))..((1 / 10 : ℝ) + ((((k + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), (f x - f (((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))) := by
          rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul, hs]
        rw [heq, ← Real.norm_eq_abs]
        have := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := ((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) (b := ((1 / 10 : ℝ) + ((((k + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) (C := η)
          (f := fun x => f x - f (((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))) (by
            intro x hx
            rw [Set.uIoc_of_le hmono] at hx
            rw [Real.norm_eq_abs]
            apply hδ x ⟨by linarith [hx.1], by linarith [hx.2]⟩ _ ⟨hlo, by linarith⟩
            rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
        rw [abs_of_nonneg (by linarith), hs] at this
        exact this
    _ = ((N : ℝ) - m) * (η * ((3 / 20 : ℝ) / N)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hm]
    _ ≤ η * (3 / 20) := by
        have hm' : (0 : ℝ) ≤ m := by positivity
        have : ((N : ℝ) - m) * ((3 / 20 : ℝ) / N) ≤ 3 / 20 := by
          rw [mul_div_assoc', div_le_iff₀ hN']; nlinarith
        nlinarith

private theorem s145y_r1f_jx42 (f : ℝ → ℝ) (hf : Continuous f) (η δ M : ℝ) (hη : 0 ≤ η)
    (hM : ∀ t ∈ Set.Icc (1 / 10 : ℝ) (1 / 4), |f t| ≤ M)
    (hδ : ∀ s ∈ Set.Icc (1 / 10 : ℝ) (1 / 4), ∀ t ∈ Set.Icc (1 / 10 : ℝ) (1 / 4),
      |s - t| ≤ δ → |f s - f t| ≤ η)
    (N : ℕ) (hN : 0 < N) (hh : (3 / 20 : ℝ) / N ≤ δ) (m : ℕ) (hm : m < N) :
    |(∫ t in ((1 / 10 : ℝ) + (((m) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))..(1 / 4 : ℝ), f t) -
      ∑ k ∈ range N, (if m < k then (3 / 20 : ℝ) / N * f (((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) else 0)|
      ≤ η * (3 / 20) + (3 / 20 : ℝ) / N * M := by
  have h1 := s145y_r1_jx42 f hf η δ hη hδ N hN hh m hm.le
  rw [Finset.sum_eq_sum_Ico_succ_bot hm] at h1
  have h2 : ∑ k ∈ range N, (if m < k then (3 / 20 : ℝ) / N * f (((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) else 0)
      = ∑ k ∈ Ico (m + 1) N, (3 / 20 : ℝ) / N * f (((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  have h3 : |(3 / 20 : ℝ) / N * f (((1 / 10 : ℝ) + (((m) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))| ≤ (3 / 20 : ℝ) / N * M := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hM _ ⟨s145y_node_ge_jx42 N m, s145y_node_le_jx42 N m hN hm.le⟩)
      (by positivity)
  rw [h2]
  rcases abs_le.mp h1 with ⟨a1, a2⟩
  rcases abs_le.mp h3 with ⟨b1, b2⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem s145y_sumbound_jx42 (N : ℕ) (c : ℝ) (g : ℕ → ℝ) (hg : ∀ j < N, |g j| ≤ c) :
    |∑ j ∈ range N, g j| ≤ N * c := by
  calc _ ≤ ∑ j ∈ range N, |g j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range N, c := Finset.sum_le_sum fun j hj => hg j (Finset.mem_range.mp hj)
    _ = N * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem s145q_integral_side_s145_jx42 (K : (ℝ × ℝ) × ℝ → ℝ) (hK : Continuous K) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(∫ a in (1 / 10 : ℝ)..(1 / 4 : ℝ),
          ∫ b in a..(1 / 4 : ℝ), ∫ c in b..(1 / 4 : ℝ), K ((a, b), c)) -
        (∑ q ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)), (K) ((((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.1) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.2.1) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.2.2))| ≤ ε := by
  intro ε hε
  set C := Set.Icc (1 / 10 : ℝ) (1 / 4) with hCdef
  have hC : IsCompact C := isCompact_Icc
  set G : ℝ × ℝ → ℝ := fun p => ∫ c in p.2..(1 / 4 : ℝ), K ((p.1, p.2), c) with hGdef
  have hG : Continuous G := by
    have h1 : Continuous fun p : ℝ × ℝ => ∫ c in (1 / 4 : ℝ)..p.2, K ((p.1, p.2), c) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (p : ℝ × ℝ) c => K ((p.1, p.2), c)) (by fun_prop) continuous_snd
    have : G = fun p => -∫ c in (1 / 4 : ℝ)..p.2, K ((p.1, p.2), c) := by
      funext p; exact intervalIntegral.integral_symm _ _
    rw [this]; exact h1.neg
  set F : ℝ → ℝ := fun a => ∫ b in a..(1 / 4 : ℝ), G (a, b) with hFdef
  have hF : Continuous F := by
    have h1 : Continuous fun a : ℝ => ∫ b in (1 / 4 : ℝ)..a, G (a, b) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun (a : ℝ) b => G (a, b)) (by fun_prop) continuous_id
    have : F = fun a => -∫ b in (1 / 4 : ℝ)..a, G (a, b) := by
      funext a; exact intervalIntegral.integral_symm _ _
    rw [this]; exact h1.neg
  have hI : (∫ a in (1 / 10 : ℝ)..(1 / 4 : ℝ),
      ∫ b in a..(1 / 4 : ℝ), ∫ c in b..(1 / 4 : ℝ), K ((a, b), c)) =
      ∫ a in (1 / 10 : ℝ)..(1 / 4 : ℝ), F a := rfl
  rw [hI]
  have hKu : UniformContinuousOn K ((C ×ˢ C) ×ˢ C) :=
    ((hC.prod hC).prod hC).uniformContinuousOn_of_continuous hK.continuousOn
  have hGu : UniformContinuousOn G (C ×ˢ C) :=
    (hC.prod hC).uniformContinuousOn_of_continuous hG.continuousOn
  have hFu : UniformContinuousOn F C := hC.uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨MK, hMK⟩ := ((hC.prod hC).prod hC).exists_bound_of_continuousOn hK.continuousOn
  obtain ⟨MG, hMG⟩ := (hC.prod hC).exists_bound_of_continuousOn hG.continuousOn
  obtain ⟨MF, hMF⟩ := hC.exists_bound_of_continuousOn hF.continuousOn
  set e := ε / 2 with he
  have hepos : 0 < e := by positivity
  obtain ⟨δ1, hδ1, h1⟩ := Metric.uniformContinuousOn_iff_le.mp hKu e hepos
  obtain ⟨δ2, hδ2, h2⟩ := Metric.uniformContinuousOn_iff_le.mp hGu e hepos
  obtain ⟨δ3, hδ3, h3⟩ := Metric.uniformContinuousOn_iff_le.mp hFu e hepos
  set Mx := |MK| + |MG| + |MF| + 1 with hMx
  have hMxpos : 0 < Mx := by positivity
  set ρ := min (min δ1 (min δ2 δ3)) (e / (2 * Mx)) with hρ
  have hρpos : 0 < ρ := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ρ)
  refine ⟨N₀, fun N hN => ?_⟩
  have hNR : (1 / ρ : ℝ) < N := lt_of_lt_of_le hN₀ (by exact_mod_cast hN)
  have hNpos' : (0 : ℝ) < N := lt_trans (by positivity) hNR
  have hNpos : 0 < N := by exact_mod_cast hNpos'
  set h := (3 / 20 : ℝ) / N with hhdef
  have hhpos : 0 < h := by positivity
  have hhρ : h ≤ ρ := by
    have : 1 / (N : ℝ) < ρ := (one_div_lt hNpos' hρpos).mpr hNR
    have : h ≤ 1 / (N : ℝ) := by
      rw [hhdef]; exact div_le_div_of_nonneg_right (by norm_num) hNpos'.le
    linarith
  have hh1 : h ≤ δ1 := hhρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hh2 : h ≤ δ2 := hhρ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hh3 : h ≤ δ3 := hhρ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hhM : h * Mx ≤ e / 2 := by
    have : h ≤ e / (2 * Mx) := hhρ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hNh : (N : ℝ) * h = 3 / 20 := by rw [hhdef]; field_simp
  have hMKx : |MK| ≤ Mx := by have := abs_nonneg MG; have := abs_nonneg MF; linarith
  have hMGx : |MG| ≤ Mx := by have := abs_nonneg MK; have := abs_nonneg MF; linarith
  have hMFx : |MF| ≤ Mx := by have := abs_nonneg MG; have := abs_nonneg MK; linarith
  have hnode : ∀ i < N, ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) ∈ C := fun i hi =>
    ⟨s145y_node_ge_jx42 N i, s145y_node_le_jx42 N i hNpos hi.le⟩
  -- level A
  have hA : ∀ i < N, ∀ j < N, |G (((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((j) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) -
      ∑ k ∈ range N, (if j < k then h * K ((((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((j) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))
        else 0)| ≤ e := by
    intro i hi j hj
    have := s145y_r1f_jx42 (fun c => K ((((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((j) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), c)) (by fun_prop) e δ1 Mx
      hepos.le (fun t ht => (Real.norm_eq_abs _ ▸ hMK _ ⟨⟨hnode i hi, hnode j hj⟩, ht⟩).trans
        ((le_abs_self _).trans hMKx))
      (fun s hs t ht hst => by
        have := h1 ((((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((j) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), s) ⟨⟨hnode i hi, hnode j hj⟩, hs⟩
          ((((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((j) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), t) ⟨⟨hnode i hi, hnode j hj⟩, ht⟩
          (by simp [Prod.dist_eq, Real.dist_eq]; exact hst)
        rwa [Real.dist_eq] at this) N hNpos hh1 j hj
    have hh' : (3 / 20 : ℝ) / N * Mx ≤ e / 2 := hhM
    calc _ ≤ e * (3 / 20) + (3 / 20 : ℝ) / N * Mx := this
      _ ≤ e := by linarith
  -- level B
  have hB : ∀ i < N, |F (((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) -
      ∑ j ∈ range N, (if i < j then h * G (((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((j) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) else 0)| ≤ e := by
    intro i hi
    have := s145y_r1f_jx42 (fun b => G (((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), b)) (by fun_prop) e δ2 Mx
      hepos.le (fun t ht => (Real.norm_eq_abs _ ▸ hMG _ ⟨hnode i hi, ht⟩).trans
        ((le_abs_self _).trans hMGx))
      (fun s hs t ht hst => by
        have := h2 (((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), s) ⟨hnode i hi, hs⟩ (((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), t) ⟨hnode i hi, ht⟩
          (by simp [Prod.dist_eq, Real.dist_eq]; exact hst)
        rwa [Real.dist_eq] at this) N hNpos hh2 i hi
    have hh' : (3 / 20 : ℝ) / N * Mx ≤ e / 2 := hhM
    calc _ ≤ e * (3 / 20) + (3 / 20 : ℝ) / N * Mx := this
      _ ≤ e := by linarith
  -- level C
  have hCl : |(∫ a in (1 / 10 : ℝ)..(1 / 4 : ℝ), F a) -
      ∑ i ∈ range N, h * F (((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))| ≤ e := by
    have := s145y_r1_jx42 F hF e δ3 hepos.le
      (fun s hs t ht hst => by
        have := h3 _ hs _ ht (by rwa [Real.dist_eq])
        rwa [Real.dist_eq] at this) N hNpos hh3 0 (Nat.zero_le _)
    have h0 : ((1 / 10 : ℝ) + (((0) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) = 1 / 10 := by simp
    rw [h0, ← Finset.range_eq_Ico] at this
    linarith
  -- rewrite the cell sum
  have hS : (∑ q ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)), (K) ((((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.1) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.2.1) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.2.2)) =
      ∑ i ∈ range N, h * ∑ j ∈ range N, (if i < j then h *
        ∑ k ∈ range N, (if j < k then h * K ((((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((j) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))
          else 0) else 0) := by
    simp only [s145y_node_succ_jx42]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, true_and, if_true, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hjk : j < k
      · simp only [hjk, if_true]; ring
      · simp [hjk]
    · simp [hij]
  rw [hS]
  -- assemble
  have hBi : ∀ i < N, |F (((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) - ∑ j ∈ range N, (if i < j then h *
        ∑ k ∈ range N, (if j < k then h * K ((((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((j) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))
          else 0) else 0)| ≤ e + (3 / 20) * e := by
    intro i hi
    have hd : |∑ j ∈ range N, ((if i < j then h * G (((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((j) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) else 0) -
        (if i < j then h * ∑ k ∈ range N, (if j < k then h *
          K ((((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((j) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) else 0) else 0))| ≤ N * (h * e) := by
      apply s145y_sumbound_jx42
      intro j hj
      by_cases hij : i < j
      · simp only [hij, if_true]
        rw [← mul_sub, abs_mul, abs_of_pos hhpos]
        exact mul_le_mul_of_nonneg_left (hA i hi j hj) hhpos.le
      · simp only [hij, if_false, sub_zero, abs_zero]; positivity
    rw [Finset.sum_sub_distrib] at hd
    have hNe : (N : ℝ) * (h * e) = 3 / 20 * e := by rw [← mul_assoc, hNh]
    rw [hNe] at hd
    have := hB i hi
    rcases abs_le.mp hd with ⟨a1, a2⟩
    rcases abs_le.mp this with ⟨b1, b2⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hfin : |∑ i ∈ range N, (h * F (((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) - h * ∑ j ∈ range N, (if i < j then h *
        ∑ k ∈ range N, (if j < k then h * K ((((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((j) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((k) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)))
          else 0) else 0))| ≤ N * (h * (e + 3 / 20 * e)) := by
    apply s145y_sumbound_jx42
    intro i hi
    rw [← mul_sub, abs_mul, abs_of_pos hhpos]
    exact mul_le_mul_of_nonneg_left (hBi i hi) hhpos.le
  rw [Finset.sum_sub_distrib, ← mul_assoc, hNh] at hfin
  rcases abs_le.mp hfin with ⟨a1, a2⟩
  rcases abs_le.mp hCl with ⟨b1, b2⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩


/-- Proved by S145, previously stated separately: MMS page 11 bottom display and page 12, the integral side of the ordered
Riemann sum. Class MEDIUM. For a continuous kernel the ordered integral over
one tenth at most a at most b at most c at most one quarter is within ε of the
discrete ordered cell sum with cell lengths, for all large N. Proof plan: uniform
continuity of K on the cube for the strictly ordered cells, and the cells with two
equal indices have total volume at most three N times the cell length cubed. -/
private theorem s145q_integral_side_jx42 (K : (ℝ × ℝ) × ℝ → ℝ) (hK : Continuous K) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |(∫ a in (1 / 10 : ℝ)..(1 / 4 : ℝ),
          ∫ b in a..(1 / 4 : ℝ), ∫ c in b..(1 / 4 : ℝ), K ((a, b), c)) -
        (∑ q ∈ ((((range (N)) ×ˢ ((range (N)) ×ˢ (range (N)))).filter fun q => q.1 < q.2.1 ∧ q.2.1 < q.2.2)), (K) ((((1 / 10 : ℝ) + (((q.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)), ((1 / 10 : ℝ) + (((q.2.1) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))), ((1 / 10 : ℝ) + (((q.2.2) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.1) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.2.1) * ((fun i => ((1 / 10 : ℝ) + ((((i + 1)) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ)) - ((1 / 10 : ℝ) + (((i) : ℕ) : ℝ) * (3 / 20) / (((N) : ℕ) : ℝ))) q.2.2))| ≤ ε := by
  exact s145q_integral_side_s145_jx42 K hK

private theorem ordered_prime_quadrature_of_s145_leaves_jx42 (K : (ℝ × ℝ) × ℝ → ℝ) (hK : Continuous K) :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ p ∈ primeTriples x,
          K ((Real.log p.1 / Real.log x, Real.log p.2.1 / Real.log x),
            Real.log p.2.2 / Real.log x) *
          ((Real.log p.1 / p.1) / Real.log x) *
          ((Real.log p.2.1 / p.2.1) / Real.log x) *
          ((Real.log p.2.2 / p.2.2) / Real.log x)) -
        ∫ a in (1 / 10 : ℝ)..(1 / 4 : ℝ),
          ∫ b in a..(1 / 4 : ℝ), ∫ c in b..(1 / 4 : ℝ), K ((a, b), c)| ≤ δ := by
  intro δ hδ
  obtain ⟨N₁, h₁⟩ := s145q_prime_side_jx42 K hK (δ / 3) (by linarith)
  obtain ⟨N₂, h₂⟩ := s145q_integral_side_jx42 K hK (δ / 3) (by linarith)
  set N := max N₁ N₂
  obtain ⟨X₁, hX₁⟩ := h₁ N (le_max_left _ _)
  have hI := h₂ N (le_max_right _ _)
  have hT := s145q_cellSum_tendsto_jx42 K N
  obtain ⟨X₂, hX₂⟩ := Metric.tendsto_atTop.mp hT (δ / 3) (by linarith)
  refine ⟨max X₁ X₂, fun x hx => ?_⟩
  have hA := hX₁ x ((le_max_left _ _).trans hx)
  have hB := hX₂ x ((le_max_right _ _).trans hx)
  rw [Real.dist_eq] at hB
  set S := ∑ p ∈ primeTriples x,
          K ((Real.log p.1 / Real.log x, Real.log p.2.1 / Real.log x),
            Real.log p.2.2 / Real.log x) *
          ((Real.log p.1 / p.1) / Real.log x) *
          ((Real.log p.2.1 / p.2.1) / Real.log x) *
          ((Real.log p.2.2 / p.2.2) / Real.log x)
  rcases abs_le.mp hA with ⟨a1, a2⟩
  rcases abs_le.mp hB.le with ⟨b1, b2⟩
  rcases abs_le.mp hI with ⟨c1, c2⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩
/-- LEAF. The three ordered prime sums of the frozen Buchstab density
converge to the displayed integral.
MMS page 11 bottom display, continued on page 12. Partial summation applies
the prime number theorem successively in each prime coordinate. The
logarithmic coordinates range from one tenth to one quarter in order.
This is only the prime sum to integral passage. The rough cofactor estimate
and its uniform error are excluded. -/
theorem cofactorModel_sum_limit :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ p ∈ primeTriples x, cofactorModel x p) -
        Task571.profileIntegral Task571.buchstabModel| ≤ δ := by
  intro δ hδ
  have hK : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      Task571.extendedKernel Task571.buchstabModel q.1.1 q.1.2 q.2) :=
    Task571.extendedKernel_continuous (Task571.buchstabStage_continuous_clamp 8)
  obtain ⟨X, hX⟩ := ordered_prime_quadrature_of_s145_leaves_jx42 _ hK δ hδ
  refine ⟨max X 2, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith [le_max_right X 2]
  have h := hX x ((le_max_left X 2).trans hx)
  rw [profileIntegral_eq_extended_jx42]
  rw [sum_congr rfl (fun p hp => cofactorModel_eq_kernel_mass_jx42 hx1 hp)]
  exact h

/-- Uniform cofactor errors sum with the reciprocal modulus mass.
Derived finite error estimate for MMS page 11 bottom display.
CONDITIONAL ON the explicitly supplied local cofactor estimates. -/
theorem cofactor_sum_error {x δ : ℝ}
    (h : ∀ p ∈ primeTriples x,
      |cofactorMean x p - cofactorModel x p| ≤ δ / (tripleProduct p : ℝ)) :
    |(∑ p ∈ primeTriples x, cofactorMean x p) -
      ∑ p ∈ primeTriples x, cofactorModel x p| ≤ δ * tripleMass x := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ primeTriples x, |cofactorMean x p - cofactorModel x p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ primeTriples x, δ / (tripleProduct p : ℝ) := sum_le_sum h
    _ = δ * tripleMass x := by simp [tripleMass, div_eq_mul_inv, mul_sum]

/-- The summed cofactor mean has the integral limit from two analytic inputs.
The reciprocal modulus mass bound is proved independently.
MMS page 11 bottom display and page 12.
CONDITIONAL ON cofactorMean_uniform and cofactorModel_sum_limit. -/
theorem cofactor_sum_limit :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ p ∈ primeTriples x, cofactorMean x p) -
        Task571.profileIntegral Task571.buchstabModel| ≤ δ := by
  intro δ hδ
  obtain ⟨C, hC, Xm, hm⟩ := tripleMass_bounded
  obtain ⟨Xu, hu⟩ := cofactorMean_uniform (δ / (2 * C)) (by positivity)
  obtain ⟨Xi, hi⟩ := cofactorModel_sum_limit (δ / 2) (by linarith)
  refine ⟨max Xm (max Xu Xi), fun x hx => ?_⟩
  have hm' := hm x ((le_max_left _ _).trans hx)
  have hu' := hu x ((le_max_left Xu Xi).trans ((le_max_right _ _).trans hx))
  have hi' := hi x ((le_max_right Xu Xi).trans ((le_max_right _ _).trans hx))
  have he := cofactor_sum_error hu'
  have hb : δ / (2 * C) * tripleMass x ≤ δ / 2 := by
    calc
      _ ≤ δ / (2 * C) * C := mul_le_mul_of_nonneg_left hm' (by positivity)
      _ = δ / 2 := by field_simp
  have ha := abs_add_le
    ((∑ p ∈ primeTriples x, cofactorMean x p) - ∑ p ∈ primeTriples x, cofactorModel x p)
    ((∑ p ∈ primeTriples x, cofactorModel x p) - Task571.profileIntegral Task571.buchstabModel)
  rw [sub_add_sub_cancel] at ha
  exact ha.trans (by linarith)

/-- The logarithm weighted prime mass of an integer block has bounded error.
Derived first coordinate prime quadrature step for MMS page 11 bottom display.
The existing lab Mertens upper and lower estimates are reused. -/
theorem prime_log_block_error (y w : ℕ) (hy : 1 ≤ y) (hyw : y ≤ w) :
    |(∑ p ∈ (Ioc y w).filter Nat.Prime, Real.log p / p) -
      (Real.log w - Real.log y)| ≤ 14 := by
  classical
  have hsplit : LeanLab.PNTSieve.Mertens.C w = LeanLab.PNTSieve.Mertens.C y +
      ∑ n ∈ Ioc y w, LeanLab.PNTSieve.Mertens.c n := by
    unfold LeanLab.PNTSieve.Mertens.C
    rw [← sum_union]
    · congr 1
      ext n
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    · apply disjoint_left.mpr
      intro n h₁ h₂
      have h₁' := mem_Icc.mp h₁
      have h₂' := mem_Ioc.mp h₂
      omega
  have hblock : (∑ n ∈ Ioc y w, LeanLab.PNTSieve.Mertens.c n) =
      ∑ p ∈ (Ioc y w).filter Nat.Prime, Real.log p / p := by
    rw [sum_filter]
    rfl
  rw [hblock] at hsplit
  have hylo := LeanLab.PNTSieve.Mertens.C_ge y
  have hyhi := LeanLab.PNTSieve.Mertens.C_le y hy
  have hwlo := LeanLab.PNTSieve.Mertens.C_ge w
  have hwhi := LeanLab.PNTSieve.Mertens.C_le w (hy.trans hyw)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Prime logarithm mass on a fixed exponent window has an explicit error.
Derived first coordinate prime sum to integral passage for MMS page 11.
The main term is the length b minus a in logarithmic coordinates.
This is an estimate for the measure used in quadrature, with no Buchstab kernel. -/
theorem prime_log_power_window_error {x a b : ℝ} (hx : 1 < x) (ha : 0 < a)
    (hab : a ≤ b) (hsize : 2 ≤ x ^ a) :
    |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
      Real.log p / p) / Real.log x - (b - a)| ≤
        (14 + 2 * Real.log 2) / Real.log x := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx
  have hpow : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx.le hab
  have hy : 1 ≤ ⌊x ^ a⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hyw := Nat.floor_mono hpow
  have herr := prime_log_block_error ⌊x ^ a⌋₊ ⌊x ^ b⌋₊ hy hyw
  have hloA := log_floor_lower hsize
  have hloB := log_floor_lower (hsize.trans hpow)
  have hfloorA : (0 : ℝ) < ⌊x ^ a⌋₊ := by exact_mod_cast (show 0 < ⌊x ^ a⌋₊ by omega)
  have hfloorB : (0 : ℝ) < ⌊x ^ b⌋₊ := by exact_mod_cast (show 0 < ⌊x ^ b⌋₊ by omega)
  have hhiA := Real.log_le_log hfloorA (Nat.floor_le (Real.rpow_nonneg hx0.le a))
  have hhiB := Real.log_le_log hfloorB (Nat.floor_le (Real.rpow_nonneg hx0.le b))
  rw [Real.log_rpow hx0] at hloA hloB hhiA hhiB
  have hlog2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have hb : |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
      Real.log p / p) - (b - a) * Real.log x| ≤ 14 + 2 * Real.log 2 := by
    rcases abs_le.mp herr with ⟨h₁, h₂⟩
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have he : (∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
      Real.log p / p) / Real.log x - (b - a) =
      ((∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log p / p) - (b - a) * Real.log x) / Real.log x := by
    field_simp
  rw [he, abs_div, abs_of_pos hlx]
  exact div_le_div_of_nonneg_right hb hlx.le

/-- The logarithm weighted prime mass converges to exponent interval length.
Derived primitive quadrature limit for MMS page 11 bottom display.
This supplies interval tests for one prime coordinate, without any rough
cofactor or ordered triple kernel. No cited asymptotic hypothesis is used. -/
theorem prime_log_power_window_limit (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      |(∑ p ∈ (Ioc ⌊x ^ a⌋₊ ⌊x ^ b⌋₊).filter Nat.Prime,
        Real.log p / p) / Real.log x - (b - a)| ≤ δ := by
  intro δ hδ
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop ha).eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually_ge_atTop ((14 + 2 * Real.log 2) / δ)]
    with x hx hp hl
  have hx1 : 1 < x := by linarith
  apply (prime_log_power_window_error hx1 ha hab hp).trans
  apply (div_le_iff₀ (Real.log_pos hx1)).mpr
  have h := (div_le_iff₀ hδ).mp hl
  linarith

/-- One equal prime diagonal has small reciprocal modulus mass.
Derived boundary control for the ordered prime quadrature on MMS page 11.
The full prime window is used, so this also bounds every ordered subset. -/
theorem prime_diagonal_mass_le {x : ℝ} (hx : Real.exp 100 ≤ x) :
    (∑ p ∈ (Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime,
      ∑ q ∈ (Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime,
        1 / ((p : ℝ) ^ 2 * q)) ≤ 16 / x ^ (1 / 10 : ℝ) := by
  classical
  let S := (Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime
  have hx0 : 0 < x := (Real.exp_pos 100).trans_le hx
  have hz : 0 < x ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hS : ∀ p ∈ S, x ^ (1 / 10 : ℝ) ≤ (p : ℝ) := by
    intro p hp
    have h := mem_filter.mp hp
    exact ((Nat.floor_lt' h.2.ne_zero).mp (mem_Ioc.mp h.1).1).le
  have hmass : (∑ p ∈ S, (1 : ℝ) / p) ≤ 4 := prime_window_mass_le hx
  have hmass0 : 0 ≤ ∑ p ∈ S, (1 : ℝ) / p := sum_nonneg fun p hp => by positivity
  have hsquare : (∑ p ∈ S, (1 : ℝ) / p) ^ 2 ≤ 16 := by nlinarith
  calc
    _ ≤ ∑ p ∈ S, ∑ q ∈ S,
        (1 / x ^ (1 / 10 : ℝ)) * ((1 / (p : ℝ)) * (1 / (q : ℝ))) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      have hp0 : (0 : ℝ) < p := hz.trans_le (hS p hp)
      have hq0 : (0 : ℝ) < q := hz.trans_le (hS q hq)
      have hi : 1 / (p : ℝ) ≤ 1 / x ^ (1 / 10 : ℝ) :=
        one_div_le_one_div_of_le hz (hS p hp)
      have hm := mul_le_mul_of_nonneg_right hi
        (show 0 ≤ (1 / (p : ℝ)) * (1 / (q : ℝ)) by positivity)
      convert hm using 1 <;> field_simp <;> ring
    _ = (∑ p ∈ S, (1 : ℝ) / p) ^ 2 / x ^ (1 / 10 : ℝ) := by
      simp only [← mul_sum, ← sum_mul]
      ring
    _ ≤ 16 / x ^ (1 / 10 : ℝ) := div_le_div_of_nonneg_right hsquare hz.le

/-- Each equal prime diagonal has vanishing reciprocal modulus mass.
Derived boundary step for MMS page 11 ordered prime sum to integral passage.
This contains no rough number input and no Buchstab kernel approximation. -/
theorem prime_diagonal_mass_limit :
    ∀ δ : ℝ, 0 < δ → ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      (∑ p ∈ (Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime,
        ∑ q ∈ (Ioc ⌊x ^ (1 / 10 : ℝ)⌋₊ ⌊x ^ (1 / 4 : ℝ)⌋₊).filter Nat.Prime,
          1 / ((p : ℝ) ^ 2 * q)) ≤ δ := by
  intro δ hδ
  apply Filter.eventually_atTop.mp
  filter_upwards [Filter.eventually_ge_atTop (Real.exp 100),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).eventually_ge_atTop (16 / δ)]
    with x hx hp
  apply (prime_diagonal_mass_le hx).trans
  apply (div_le_iff₀ (Real.rpow_pos_of_pos ((Real.exp_pos 100).trans_le hx) _)).mpr
  have h := (div_le_iff₀ hδ).mp hp
  linarith

/-- The rescaled reference interval exceeds a fixed short interval power.
Derived interval admissibility for the uniform cofactor step on MMS page 11.
Every ordered triple modulus is at most the three quarter power of x.
This comparison proves no prime distribution estimate. -/
theorem reference_rescaled_length_ge_three_quarters {x d : ℝ}
    (hx : Real.exp 256 ≤ x) (hd : 0 < d) (hdu : d ≤ x ^ (3 / 4 : ℝ)) :
    (x / d) ^ (3 / 4 : ℝ) ≤ Task379.referenceLength x / d := by
  have hx0 : 0 < x := (Real.exp_pos 256).trans_le hx
  have hL : 256 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 256) hx
  have hdlog : Real.log d ≤ (3 / 4 : ℝ) * Real.log x := by
    have h := Real.log_le_log hd hdu
    rwa [Real.log_rpow hx0] at h
  have hm : 0 < x / d := div_pos hx0 hd
  have hmlog : Real.log x / 4 ≤ Real.log (x / d) := by
    rw [Real.log_div hx0.ne' hd.ne']
    linarith
  have hroot : Real.sqrt (Real.log x) ≤ Real.log x / 16 := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith, ?_⟩
    nlinarith [mul_nonneg (by linarith : 0 ≤ Real.log x)
      (by linarith : 0 ≤ Real.log x - 256)]
  calc
    _ = Real.exp (Real.log (x / d) * (3 / 4 : ℝ)) := Real.rpow_def_of_pos hm _
    _ ≤ Real.exp (Real.log (x / d) - Real.sqrt (Real.log x)) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = Task379.referenceLength x / d := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hm]
      unfold Task379.referenceLength
      ring

end LeanLab.Ternary.MMS.Task581
