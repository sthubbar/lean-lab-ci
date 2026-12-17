import LeanLab.LanguascoPintzZaccagnini2007.JutilaDetectorCore855
import LeanLab.LanguascoPintzZaccagnini2007.JutilaMellin855
import LeanLab.LanguascoPintzZaccagnini2007.JutilaMellinWeights855
import LeanLab.LanguascoPintzZaccagnini2007.JutilaParameters850
import LeanLab.PNTPort.DirichletZF.Growth
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
Split of `leaf_jutila_detect1129`, display 3.2 of Jutila 1977, Math. Scand. 41, which is Lemma-6 of
page 50 at the page 52 parameters, along the printed proof of pages 50 and 51.

Printed route.
* Page 50, first line of the proof: `a_1 = 1` and `a_n = 0` for `2 ≤ n ≤ z₁`. PROVED here as
  `jutA_small1129`.
* Page 50, display 2.11, Mellin's transformation applied to display 2.2 of Lemma-1, with the bound
  `∑' r⁻¹ M(it, χ, ψ_r) ≪ R z₂` from display 2.1 and condition 2.8: the full series over `n ≥ 1`
  is `≪_ε 1`. This is `leaf_jutila_mellin211_1129`.
* Page 51, first line: "if the series in 2.11 are cut at x, the rest is `≪_ε 1`". This is
  `leaf_jutila_tail211_1129`, PROVED here by an elementary route, name kept.
* Page 51, "Hence 2.10 follows by" Lemma-5: the term `n = 1` is `e^(-1/X) ∑' r⁻¹`, and Lemma-5
  bounds the sum from below. Only a lower bound with some constant is needed for display 3.2; it is
  `leaf_jutila_lemma5_lower1129`, PROVED here by an elementary route, name kept.
* The bounded terms are absorbed because `(φ(q)/q) log D` tends to infinity, the silent content of
  "provided that qT exceeds a certain bound". This is `leaf_jutila_totient_log1129`, PROVED here
  by an elementary route, name kept.
The wiring `leaf_jutila_detect1129_split` has the byte identical statement of the split leaf.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- Jutila 1977 page 50, display 2.11, the general term of the series on the left, in the page 54
form of display 2.9: `a(n) χ(n) e^(-n/X) n^(-ρ) C(n, χ)`. The polynomial `g(ρ, χ)` of display 2.9
is the sum of these terms over `z₁ < n ≤ x`. -/
def jutF1129 (ε D : ℝ) (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (n : ℕ) : ℂ :=
  ((jutA1129 (jutZ1_1129 ε D) (jutZ2_1129 ε D) n * Real.exp (-(n / jutX1129 ε D)) : ℝ) : ℂ) *
    ((jutC1129 (jutR1129 ε D) z.1 n : ℝ) : ℂ) * z.2.1 (n : ZMod z.1) * (n : ℂ) ^ (-z.2.2)

/-- Display 2.9 as a sum of the terms of display 2.11. -/
theorem jutG_eq_sumF1129 (ε D : ℝ) (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) :
    jutG1129 ε D z = ∑ n ∈ Finset.Ioc ⌊jutZ1_1129 ε D⌋₊ ⌊jutx1129 ε D⌋₊, jutF1129 ε D z n :=
  rfl

/-- Displays 2.5 and 2.6 of page 49: `λ_d = μ(d)` for every `d ≤ z₁`, the endpoint `d = z₁`
included because the factor of 2.6 is `1` there. -/
theorem jutLam_small1129 (z₁ z₂ : ℝ) (h0 : 0 < z₁) (h12 : z₁ < z₂) (d : ℕ) (hd : (d : ℝ) ≤ z₁) :
    jutLam1129 z₁ z₂ d = (ArithmeticFunction.moebius d : ℝ) := by
  unfold jutLam1129
  split_ifs with h1 h2
  · rfl
  · have e : (d : ℝ) = z₁ := le_antisymm hd (not_lt.mp h1)
    have hpos : 0 < Real.log (z₂ / z₁) := Real.log_pos ((one_lt_div h0).mpr h12)
    rw [e, div_self hpos.ne', mul_one]
  · exact absurd (hd.trans h12.le) h2

/-- Jutila 1977 page 50, first line of the proof of Lemma-6: `a_1 = 1` and `a_n = 0` for
`2 ≤ n ≤ z₁`. PROVED. -/
theorem jutA_small1129 (z₁ z₂ : ℝ) (h0 : 0 < z₁) (h12 : z₁ < z₂) (n : ℕ) (hn : (n : ℝ) ≤ z₁) :
    jutA1129 z₁ z₂ n = if n = 1 then 1 else 0 := by
  unfold jutA1129
  have h1 : ∑ d ∈ n.divisors, jutLam1129 z₁ z₂ d =
      ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    apply jutLam_small1129 z₁ z₂ h0 h12
    have : d ≤ n := Nat.divisor_le hd
    have : (d : ℝ) ≤ n := by exact_mod_cast this
    linarith
  have h2 : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  rw [h1]
  have h3 := congrArg (Int.cast : ℤ → ℝ) h2
  push_cast at h3
  exact h3

/-- Elementary: `∑_{m ≤ N} 1/m² ≤ 2`, by telescoping. Used for the squarefree decomposition in the
lower bound form of Lemma-5. PROVED. -/
theorem jut_sq_sum1129 (N : ℕ) : ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have h : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 (N + 1), ((m : ℝ) ^ 2)⁻¹ ≤ 2 - ((N : ℝ) + 1)⁻¹ := by
    intro N
    induction N with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have key : (((k + 1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ - (((k + 1 : ℕ) : ℝ) + 1)⁻¹ := by
        push_cast
        rw [inv_sub_inv (by positivity) (by positivity), inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases N with _ | N
  · simp
  · have h1 := h N
    have h2 : (0 : ℝ) ≤ ((N : ℝ) + 1)⁻¹ := by positivity
    linarith

/-- Elementary sieve step for the lower bound form of Lemma-5 of Jutila 1977 page 49: for a finite
set `P` of primes, `∏_{p ∈ P} (1 - 1/p) ∑_{n ≤ N} 1/n ≤ ∑_{n ≤ N, no p ∈ P divides n} 1/n`. By
induction on `P`: the multiples of `p` contribute at most `1/p` times the whole sum. PROVED. -/
theorem jut_sieve1129 (N : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1 - (p : ℝ)⁻¹)) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p ∈ P, ¬ p ∣ n), (n : ℝ)⁻¹ := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hp ih =>
    have ih' := ih (fun r hr => hP r (Finset.mem_insert_of_mem hr))
    have hpp : p.Prime := hP p (Finset.mem_insert_self p P)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hp1 : (0 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by
      have : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hpp.one_lt.le)
      linarith
    obtain ⟨A, hA⟩ : ∃ A : Finset ℕ,
        A = (Finset.Icc 1 N).filter (fun n => ∀ r ∈ P, ¬ r ∣ n) := ⟨_, rfl⟩
    rw [← hA] at ih'
    have hB : (Finset.Icc 1 N).filter (fun n => ∀ r ∈ insert p P, ¬ r ∣ n) =
        A.filter (fun n => ¬ p ∣ n) := by
      rw [hA]
      ext n
      simp only [Finset.mem_filter, Finset.forall_mem_insert]
      tauto
    rw [hB, Finset.prod_insert hp]
    have hsplit := Finset.sum_filter_add_sum_filter_not A (fun n => p ∣ n) (fun n => (n : ℝ)⁻¹)
    have hmem : ∀ n ∈ A, 1 ≤ n ∧ n ≤ N ∧ ∀ r ∈ P, ¬ r ∣ n := by
      intro n hn
      rw [hA, Finset.mem_filter, Finset.mem_Icc] at hn
      exact ⟨hn.1.1, hn.1.2, hn.2⟩
    have key : ∑ n ∈ A.filter (fun n => p ∣ n), (n : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ * ∑ n ∈ A, (n : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      have h1 : ∑ n ∈ A.filter (fun n => p ∣ n), (n : ℝ)⁻¹ =
          ∑ n ∈ A.filter (fun n => p ∣ n), (p : ℝ)⁻¹ * (((n / p : ℕ) : ℝ))⁻¹ := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hdv : p ∣ n := (Finset.mem_filter.mp hn).2
        have e : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdv).symm
        rw [e, mul_inv]
      rw [h1]
      have hinj : Set.InjOn (fun n : ℕ => n / p)
          (A.filter (fun n => p ∣ n) : Set ℕ) := by
        intro a ha b hb hab
        have ha' : p ∣ a := (Finset.mem_filter.mp ha).2
        have hb' : p ∣ b := (Finset.mem_filter.mp hb).2
        simp only at hab
        rw [← Nat.mul_div_cancel' ha', ← Nat.mul_div_cancel' hb', hab]
      rw [← Finset.sum_image (f := fun k : ℕ => (p : ℝ)⁻¹ * (k : ℝ)⁻¹) hinj]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hnA, hdv⟩ := Finset.mem_filter.mp hn
        obtain ⟨h1n, hnN, hfree⟩ := hmem n hnA
        rw [hA, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, (Nat.div_le_self n p).trans hnN⟩, ?_⟩
        · exact Nat.div_pos (Nat.le_of_dvd (by omega) hdv) hpp.pos
        · intro r hr hrd
          exact hfree r hr (hrd.trans (Nat.div_dvd_of_dvd hdv))
      · intro k _ _
        positivity
    have hih : (1 - (p : ℝ)⁻¹) * ((∏ r ∈ P, (1 - (r : ℝ)⁻¹)) * ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹) ≤
        (1 - (p : ℝ)⁻¹) * ∑ n ∈ A, (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_left ih' hp1
    nlinarith

/-- Elementary: writing `n = m² r` with `r` squarefree,
`∑_{n ≤ N, (n, q) = 1} 1/n ≤ (∑_{r ≤ N, (r, q) = 1, r squarefree} 1/r) (∑_{m ≤ N} 1/m²)`.
Used for the lower bound form of Lemma-5. PROVED. -/
theorem jut_sqfree_decomp1129 (N q : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q), (n : ℝ)⁻¹ ≤
      (∑ r ∈ (Finset.Icc 1 N).filter (fun r => Nat.Coprime r q ∧ Squarefree r), (r : ℝ)⁻¹) *
        ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) ^ 2)⁻¹ := by
  classical
  choose b a hab hsq using (exists_sq_mul_squarefree : ∀ n : ℕ, ∃ e d : ℕ, e ^ 2 * d = n ∧ Squarefree d)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hfacts : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q),
      (a n, b n) ∈ ((Finset.Icc 1 N).filter (fun r => Nat.Coprime r q ∧ Squarefree r)) ×ˢ
        Finset.Icc 1 N := by
    intro n hn
    obtain ⟨hn1, hcop⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn1
    have e := hab n
    have ha0 : a n ≠ 0 := by rintro h; rw [h] at e; omega
    have hb0 : b n ≠ 0 := by rintro h; rw [h] at e; simp at e; omega
    have hadv : a n ∣ n := Dvd.intro_left _ e
    have hbdv : b n ∣ n := by
      have h := Dvd.dvd.mul_right (dvd_pow_self (b n) two_ne_zero) (a n)
      rwa [e] at h
    have han : a n ≤ n := Nat.le_of_dvd (by omega) hadv
    have hbn : b n ≤ n := Nat.le_of_dvd (by omega) hbdv
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, Nat.Coprime.coprime_dvd_left hadv hcop, hsq n⟩, by omega, by omega⟩
  have hinj : Set.InjOn (fun n : ℕ => (a n, b n))
      ((Finset.Icc 1 N).filter (fun n => Nat.Coprime n q) : Set ℕ) := by
    intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    rw [← hab x, ← hab y, hxy.1, hxy.2]
  have h1 : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q), (n : ℝ)⁻¹ =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n q),
        ((a n : ℝ))⁻¹ * (((b n : ℝ)) ^ 2)⁻¹ := by
    refine Finset.sum_congr rfl fun n _ => ?_
    have e : (n : ℝ) = (b n : ℝ) ^ 2 * (a n : ℝ) := by exact_mod_cast (hab n).symm
    rw [e, mul_inv, mul_comm]
  rw [h1, ← Finset.sum_image (f := fun x : ℕ × ℕ => ((x.1 : ℝ))⁻¹ * (((x.2 : ℝ)) ^ 2)⁻¹) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    exact hfacts n hn
  · intro x _ _
    positivity

/-- `φ(q)/q = ∏_{p ∣ q} (1 - 1/p)` over the reals, from Mathlib. PROVED. -/
theorem jut_totient_prod1129 (q : ℕ) (hq : 1 ≤ q) :
    (Nat.totient q : ℝ) / q = ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := Nat.totient_eq_mul_prod_factors q
  have h' := congrArg (Rat.cast : ℚ → ℝ) h
  push_cast at h'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [h', mul_div_assoc, mul_comm, div_mul_cancel₀ _ hq0]

/-- The lower bound form of Lemma-5 of Jutila 1977 page 49 for the sum over squarefree `r ≤ R`
coprime to `q`: it is at least `(1/2) (φ(q)/q) log R`. PROVED from the three steps above and
`log R ≤ ∑_{n ≤ R} 1/n`. -/
theorem jut_coprime_harmonic1129 (R : ℝ) (q : ℕ) (hR : 1 ≤ R) (hq : 1 ≤ q) :
    1 / 2 * ((Nat.totient q : ℝ) / q) * Real.log R ≤
      ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r q ∧ Squarefree r), (r : ℝ)⁻¹ := by
  have hlog := log_le_harmonic_floor R (by linarith)
  rw [harmonic_eq_sum_Icc] at hlog
  push_cast at hlog
  have hφ0 : 0 ≤ (Nat.totient q : ℝ) / q := by positivity
  have h1 := jut_sieve1129 ⌊R⌋₊ q.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [← jut_totient_prod1129 q hq] at h1
  have h2 : ∑ n ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun n => ∀ p ∈ q.primeFactors, ¬ p ∣ n), (n : ℝ)⁻¹ ≤
      ∑ n ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun n => Nat.Coprime n q), (n : ℝ)⁻¹ := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rw [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, Nat.coprime_of_dvd fun k hk hkn hkq => ?_⟩
      exact hn.2 k (Nat.mem_primeFactors.mpr ⟨hk, hkq, by omega⟩) hkn
    · intro n _ _
      positivity
  have h3 := jut_sqfree_decomp1129 ⌊R⌋₊ q
  have h4 := jut_sq_sum1129 ⌊R⌋₊
  have hS0 : 0 ≤ ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r q ∧ Squarefree r),
      (r : ℝ)⁻¹ := Finset.sum_nonneg fun r _ => by positivity
  have h5 := mul_le_mul_of_nonneg_left h4 hS0
  have h6 := mul_le_mul_of_nonneg_left hlog hφ0
  linarith

/-- Jutila 1977 page 49, Lemma-5, in the lower bound form that display 3.2 needs: for
`R ≥ 1` and `q ≥ 1`, `∑_{r ≤ R, (r, q) = 1} μ²(r) / r ≥ (1/2) (φ(q)/q) log R`. Lemma-5 prints the
asymptotic `6 π⁻² ∏_{p ∣ q} (1 + 1/p)⁻¹ log R (1 + o(1))`; since `∏ (1 + 1/p)⁻¹ ≥ φ(q)/q` and
`6 π⁻² > 1/2` this form is weaker for large `R`, and it holds for all `R ≥ 1`. PROVED by the
elementary route: write `n = r m²` with `r` squarefree, so `∑_{n ≤ R, (n, q) = 1} 1/n ≤ 2 ∑ μ²(r)/r`,
and `log R ≤ ∑_{n ≤ R} 1/n ≤ (q/φ(q)) ∑_{n ≤ R, (n, q) = 1} 1/n`. The sum is `C(1, χ)` of page 54
because `ψ_r(1) = 1`. The name is kept from the first draft, where it was an open step. -/
theorem leaf_jutila_lemma5_lower1129 :
    ∀ (R : ℝ) (q : ℕ), 1 ≤ R → 1 ≤ q →
      1 / 2 * ((Nat.totient q : ℝ) / q) * Real.log R ≤ jutC1129 R q 1 := by
  intro R q hR hq
  refine (jut_coprime_harmonic1129 R q hR hq).trans ?_
  have hψ : ∀ r : ℕ, jutPsi1129 r 1 = 1 := by
    intro r
    simp [jutPsi1129]
  unfold jutC1129
  have h1 : ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r q ∧ Squarefree r),
      (r : ℝ)⁻¹ = ∑ r ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun r => Nat.Coprime r q ∧ Squarefree r),
        (ArithmeticFunction.moebius r : ℝ) ^ 2 * jutPsi1129 r 1 / r := by
    refine Finset.sum_congr rfl fun r hr => ?_
    have hsq : Squarefree r := (Finset.mem_filter.mp hr).2.2
    have hμ : (ArithmeticFunction.moebius r : ℝ) ^ 2 = 1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsq
    rw [hμ, hψ, one_mul, one_div]
  rw [h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro r hr
    rw [Finset.mem_filter, Finset.mem_Icc] at hr
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hr.2.1⟩
  · intro r _ _
    rw [hψ]
    positivity

/-- Elementary: a set `P` of `t` integers, all at least `2`, has
`∏_{p ∈ P} (1 - 1/p) ≥ 1/(t + 1)` and `t! ≤ ∏_{p ∈ P} p`, by induction on the largest element,
which is at least `t + 1`. Used for the growth of `(φ(q)/q) log D`. PROVED. -/
theorem jut_prod_lower1129 (P : Finset ℕ) : (∀ p ∈ P, 2 ≤ p) →
    ((P.card : ℝ) + 1)⁻¹ ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) ∧ P.card.factorial ≤ ∏ p ∈ P, p := by
  refine Finset.induction_on_max P ?_ ?_
  · intro _
    simp
  · intro a s hlt ih h2
    have ih' := ih (fun p hp => h2 p (Finset.mem_insert_of_mem hp))
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have hcard : s.card + 2 ≤ a := by
      have hsub : s ⊆ Finset.Ico 2 a := fun x hx =>
        Finset.mem_Ico.mpr ⟨h2 x (Finset.mem_insert_of_mem hx), hlt x hx⟩
      have h3 := Finset.card_le_card hsub
      rw [Nat.card_Ico] at h3
      have h4 := h2 a (Finset.mem_insert_self a s)
      omega
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, Finset.prod_insert ha]
    constructor
    · have hc : (s.card : ℝ) + 2 ≤ a := by exact_mod_cast hcard
      have hs0 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
      have h1 : 1 - ((s.card : ℝ) + 2)⁻¹ ≤ 1 - (a : ℝ)⁻¹ :=
        sub_le_sub_left (inv_anti₀ (by positivity) hc) 1
      have h0 : 0 ≤ 1 - ((s.card : ℝ) + 2)⁻¹ := by
        rw [sub_nonneg]
        exact inv_le_one_of_one_le₀ (by linarith)
      calc (((s.card + 1 : ℕ) : ℝ) + 1)⁻¹
          = (1 - ((s.card : ℝ) + 2)⁻¹) * ((s.card : ℝ) + 1)⁻¹ := by
            push_cast
            field_simp
            ring
        _ ≤ (1 - (a : ℝ)⁻¹) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) :=
            mul_le_mul h1 ih'.1 (by positivity) (le_trans h0 h1)
    · rw [Nat.factorial_succ]
      exact Nat.mul_le_mul (by omega) ih'.2

/-- Jutila 1977 page 50, Lemma-6, the proviso "provided that qT exceeds a certain bound,
depending on ε", and page 51, "Hence 2.10 follows": the bounded terms of 2.11 are absorbed because
`(φ(q)/q) log D` tends to infinity uniformly in `q ≤ D`. PROVED by the elementary route
`q/φ(q) ≤ ω(q) + 1` and `ω(q)! ≤ q`; the true order is `φ(q)/q ≫ 1/log log q`. The name is kept
from the first draft, where it was an open step. -/
theorem leaf_jutila_totient_log1129 :
    ∀ M : ℝ, ∃ D₀ : ℝ, ∀ (q : ℕ) (D : ℝ), 1 ≤ q → (q : ℝ) ≤ D → D₀ ≤ D →
      M ≤ (Nat.totient q : ℝ) / q * Real.log D := by
  intro M
  rcases le_or_gt M 0 with hM | hM
  · refine ⟨1, fun q D hq hqD hD => ?_⟩
    have : 0 ≤ (Nat.totient q : ℝ) / q * Real.log D :=
      mul_nonneg (by positivity) (Real.log_nonneg hD)
    linarith
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = ⌈Real.exp (2 * M)⌉₊ := ⟨_, rfl⟩
  have hB : Real.exp (2 * M) ≤ B := by rw [hBdef]; exact Nat.le_ceil _
  have hB0 : (0 : ℝ) < B := lt_of_lt_of_le (Real.exp_pos _) hB
  have hlogB : 2 * M ≤ Real.log B := (Real.le_log_iff_exp_le hB0).mpr hB
  refine ⟨Real.exp (M * (2 * B + 2)), fun q D hq hqD hD => ?_⟩
  have hDpos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD
  have hL : M * (2 * B + 2) ≤ Real.log D := (Real.le_log_iff_exp_le hDpos).mpr hD
  have hL0 : 0 ≤ Real.log D := le_trans (by positivity) hL
  obtain ⟨ha, hb⟩ := jut_prod_lower1129 q.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  rw [jut_totient_prod1129 q hq]
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = q.primeFactors.card := ⟨_, rfl⟩
  rw [← ht] at ha hb
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have key : M * ((t : ℝ) + 1) ≤ Real.log D := by
    by_cases htB : t ≤ 2 * B
    · have : (t : ℝ) ≤ 2 * B := by exact_mod_cast htB
      nlinarith
    · have htB' : 2 * B + 1 ≤ t := by omega
      have hBt : B ≤ t := by omega
      have h1 := Nat.factorial_mul_pow_sub_le_factorial hBt
      have h2 : B ^ (t - B) ≤ B.factorial * B ^ (t - B) :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos B)
      have hq0 : 0 < q := by omega
      have h3 : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd hq0 (Nat.prod_primeFactors_dvd q)
      have h4 : B ^ (t - B) ≤ q := by omega
      have h5 : ((B : ℝ)) ^ (t - B) ≤ D := by
        have : ((B ^ (t - B) : ℕ) : ℝ) ≤ q := by exact_mod_cast h4
        push_cast at this
        linarith
      have h6 := Real.log_le_log (by positivity) h5
      rw [Real.log_pow, Nat.cast_sub hBt] at h6
      have h7 : (2 : ℝ) * B + 1 ≤ t := by exact_mod_cast htB'
      have h8 : ((t : ℝ) + 1) / 2 ≤ (t : ℝ) - B := by linarith
      have h9 : ((t : ℝ) + 1) / 2 * (2 * M) ≤ ((t : ℝ) - B) * Real.log B :=
        mul_le_mul h8 hlogB (by positivity) (by linarith)
      linarith
  have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  calc M = M * ((t : ℝ) + 1) * ((t : ℝ) + 1)⁻¹ := by field_simp
    _ ≤ Real.log D * ((t : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right key (by positivity)
    _ ≤ Real.log D * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := mul_le_mul_of_nonneg_left ha hL0
    _ = (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) * Real.log D := mul_comm _ _

/-- Displays 2.5 and 2.6 of page 49: `|λ_d| ≤ 1`, the condition `ξ_d = O(1)` of Lemma-1. PROVED. -/
theorem jutLam_abs_le1129 (z₁ z₂ : ℝ) (h0 : 0 < z₁) (h12 : z₁ < z₂) (d : ℕ) :
    |jutLam1129 z₁ z₂ d| ≤ 1 := by
  have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
  unfold jutLam1129
  split_ifs with h1 h2
  · exact hμ
  · have hd : z₁ ≤ d := not_lt.mp h1
    have hd0 : (0 : ℝ) < d := lt_of_lt_of_le h0 hd
    have hden : 0 < Real.log (z₂ / z₁) := Real.log_pos ((one_lt_div h0).mpr h12)
    have hnum0 : 0 ≤ Real.log (z₂ / d) := Real.log_nonneg ((one_le_div hd0).mpr h2)
    have hnum1 : Real.log (z₂ / d) ≤ Real.log (z₂ / z₁) :=
      Real.log_le_log (div_pos (by linarith) hd0) (div_le_div_of_nonneg_left (by linarith) h0 hd)
    have hr0 : 0 ≤ Real.log (z₂ / d) / Real.log (z₂ / z₁) := div_nonneg hnum0 hden.le
    have hr1 : Real.log (z₂ / d) / Real.log (z₂ / z₁) ≤ 1 := (div_le_one hden).mpr hnum1
    rw [abs_mul, abs_of_nonneg hr0]
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul hμ hr1 hr0 zero_le_one
      _ = 1 := one_mul 1
  · simp

/-- Page 50: `|a(n)| ≤ d(n) ≤ n`, the trivial bound for `a(n) = ∑_{d ∣ n} λ_d`. PROVED. -/
theorem jutA_abs_le1129 (z₁ z₂ : ℝ) (h0 : 0 < z₁) (h12 : z₁ < z₂) (n : ℕ) :
    |jutA1129 z₁ z₂ n| ≤ n := by
  unfold jutA1129
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun d _ => jutLam_abs_le1129 z₁ z₂ h0 h12 d).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.card_divisors_le_self n

/-- Page 54: the trivial bound `|C(m, χ)| ≤ R + 1`, each term `μ²(r) ψ_r(m) / r` being at most `1`
in absolute value because `|ψ_r(m)| ≤ φ((r, m)) ≤ r`. PROVED. -/
theorem jutC_abs_le1129 (R : ℝ) (hR : 0 ≤ R) (q n : ℕ) : |jutC1129 R q n| ≤ R + 1 := by
  unfold jutC1129
  have hμ : ∀ k : ℕ, |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := fun k => by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := k))
  have hterm : ∀ r : ℕ,
      |(ArithmeticFunction.moebius r : ℝ) ^ 2 * jutPsi1129 r n / r| ≤ 1 := by
    intro r
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · have hr : (0 : ℝ) < r := by exact_mod_cast h
      have hψ : |jutPsi1129 r n| ≤ r := by
        unfold jutPsi1129
        rw [abs_mul, abs_of_nonneg
          (Nat.cast_nonneg _ : (0 : ℝ) ≤ (Nat.totient (Nat.gcd r n) : ℝ))]
        have h1 : (Nat.totient (Nat.gcd r n) : ℝ) ≤ r := by
          exact_mod_cast (Nat.totient_le _).trans (Nat.gcd_le_left n h)
        calc _ ≤ 1 * (r : ℝ) := mul_le_mul (hμ _) h1 (Nat.cast_nonneg _) zero_le_one
          _ = r := one_mul _
      rw [abs_div, abs_mul, abs_pow, abs_of_pos hr, div_le_one hr]
      have h2 : |(ArithmeticFunction.moebius r : ℝ)| ^ 2 ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (hμ r)
      calc _ ≤ 1 * (r : ℝ) := mul_le_mul h2 hψ (abs_nonneg _) zero_le_one
        _ = r := one_mul _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun r _ => hterm r).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : ((Finset.range (⌊R⌋₊ + 1)).filter (fun r => Nat.Coprime r q)).card ≤ ⌊R⌋₊ + 1 :=
    (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  have hc' : (((Finset.range (⌊R⌋₊ + 1)).filter (fun r => Nat.Coprime r q)).card : ℝ) ≤
      (⌊R⌋₊ : ℝ) + 1 := by exact_mod_cast hc
  linarith [Nat.floor_le hR]

/-- The trivial bound for the general term of the series of display 2.11:
`|a(n) χ(n) e^(-n/X) n^(-ρ) C(n, χ)| ≤ (R + 1) n e^(-n/X)` for `n ≥ 1` and `Re ρ ≥ 0`. PROVED. -/
theorem jutF_norm_le1129 (ε D : ℝ) (hD : 1 < D) (hε : 0 < ε)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hre : 0 ≤ z.2.2.re) (n : ℕ) (hn : 1 ≤ n) :
    ‖jutF1129 ε D z n‖ ≤
      (jutR1129 ε D + 1) * ((n : ℝ) * Real.exp (-(n / jutX1129 ε D))) := by
  have hz1 : 0 < jutZ1_1129 ε D := Real.rpow_pos_of_pos (by linarith) _
  have hz12 : jutZ1_1129 ε D < jutZ2_1129 ε D :=
    Real.rpow_lt_rpow_of_exponent_lt hD (by linarith)
  have hR0 : 0 ≤ jutR1129 ε D := Real.rpow_nonneg (by linarith) _
  unfold jutF1129
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := jutA_abs_le1129 _ _ hz1 hz12 n
  have h2 := jutC_abs_le1129 (jutR1129 ε D) hR0 z.1 n
  have h3 : ‖z.2.1 (n : ZMod z.1)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
  have h4 : ‖(n : ℂ) ^ (-z.2.2)‖ ≤ 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn)
    rw [Complex.neg_re]
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have he := (Real.exp_pos (-(n / jutX1129 ε D))).le
  have hA := mul_le_mul_of_nonneg_right h1 he
  have hB := mul_le_mul hA h2 (abs_nonneg _) (mul_nonneg hn0 he)
  have hC := mul_le_mul hB h3 (norm_nonneg _)
    (mul_nonneg (mul_nonneg hn0 he) (by linarith))
  have hE := mul_le_mul hC h4 (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg hn0 he) (by linarith)) zero_le_one)
  calc _ ≤ _ := hE
    _ = _ := by ring

/-- The exponential factor makes the series of display 2.11 absolutely summable. -/
private theorem jutF_summable_task855 (ε D : ℝ) (hD : 1 < D) (hε : 0 < ε)
    (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (hre : 0 ≤ z.2.2.re) :
    Summable (fun n : ℕ => jutF1129 ε D z n) := by
  have hX : 0 < jutX1129 ε D := Real.rpow_pos_of_pos (by linarith) _
  have hmajor : Summable fun n : ℕ =>
      (jutR1129 ε D + 1) * ((n : ℝ) * Real.exp (-(n / jutX1129 ε D))) := by
    simpa [div_eq_mul_inv, mul_comm (-(jutX1129 ε D)⁻¹), mul_neg, pow_one] using
      (Real.summable_pow_mul_exp_neg_nat_mul 1 (inv_pos.mpr hX)).mul_left (jutR1129 ε D + 1)
  refine hmajor.of_norm_bounded fun n => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [jutF1129, jutA1129]
  · exact jutF_norm_le1129 ε D hD hε z hre n hn

set_option maxHeartbeats 1400000 in
/-- Jutila 1977 page 50, display 2.11 with the page 52 parameters at the hybrid scale.
The finite factor is bounded on the right half plane. The contour shifts across the removable
Gamma pole to the line where the L function has real part ε. -/
theorem leaf_jutila_mellin211_1129 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ K D₀ : ℝ, 0 ≤ K ∧ ∀ α T Q : ℝ, 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      D₀ ≤ Q ^ 2 * T → ∀ z ∈ jutilaRect481 α T Q, z.1 ≠ 1 →
        Summable (fun n : ℕ => jutF1129 ε (Q ^ 2 * T) z n) ∧
          ‖∑' n : ℕ, jutF1129 ε (Q ^ 2 * T) z n‖ ≤ K := by
  intro ε hε hsmall
  obtain ⟨C₁, hC₁, hConv⟩ := LeanLab.BHP1997.Decomp530a.convexity_from_edges
    (ε / 2) (by positivity)
  obtain ⟨C₂, hC₂, hMellin⟩ := jutila_smoothed_dirichlet_bound_task855 hε (by linarith)
  refine ⟨10 * C₁ * C₂, 2, by positivity, ?_⟩
  intro α T Q hα _ hT hDQ z hz hqne
  rcases z with ⟨q, χ, ρ⟩
  have hq : 1 ≤ q := hz.1
  have hqQ : (q : ℝ) ≤ Q := hz.2.1
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hQ : 1 ≤ Q := hqR.trans hqQ
  have hq0 : q ≠ 0 := by omega
  let _ : NeZero q := ⟨hq0⟩
  have hχ : χ ≠ 1 := by
    intro h
    have hprim := hz.2.2.1
    rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hprim
    exact hqne hprim.symm
  have hzero : χ.LFunction ρ = 0 := by
    simpa [Lfun481, hq0] using hz.2.2.2.1
  have hβ : 1 - ε ≤ ρ.re := hα.trans hz.2.2.2.2.1
  have hβ₁ : ρ.re ≤ 1 := hz.2.2.2.2.2.1
  have hτ : |ρ.im| ≤ T := hz.2.2.2.2.2.2
  let D := Q ^ 2 * T
  have hD : 1 < D := by dsimp [D]; linarith
  have hDpos : 0 < D := zero_lt_one.trans hD
  have hDqt : (q : ℝ) * T ≤ D :=
    mul_le_mul_of_nonneg_right (hqQ.trans (by nlinarith)) (by linarith)
  refine ⟨jutF_summable_task855 ε D hD hε ⟨q, χ, ρ⟩ (by linarith), ?_⟩
  let R := jutR1129 ε D
  let z₁ := jutZ1_1129 ε D
  let z₂ := jutZ2_1129 ε D
  let X := jutX1129 ε D
  let y := X⁻¹
  let a := ε - ρ.re
  have hR : 0 ≤ R := Real.rpow_nonneg hDpos.le _
  have hz₁ : 0 < z₁ := Real.rpow_pos_of_pos hDpos _
  have hz₁₂ : z₁ < z₂ := Real.rpow_lt_rpow_of_exponent_lt hD (by linarith)
  have hz₂ : 0 ≤ z₂ := (hz₁.trans hz₁₂).le
  have hX : 0 < X := Real.rpow_pos_of_pos hDpos _
  have hy : 0 < y := inv_pos.mpr hX
  have ha₁ : -1 + ε ≤ a := by dsimp [a]; linarith
  have ha₂ : a ≤ -ε := by dsimp [a]; linarith
  let f (n : ℕ) : ℂ := ((jutA1129 z₁ z₂ n * jutC1129 R q n : ℝ) : ℂ) * χ n
  obtain ⟨M, hM, hMnorm, hSeries⟩ :=
    jutila_detector_dirichlet_factor_task855 χ z₁ z₂ R hz₁₂.le hz₂ hR
      (jutLam_abs_le1129 _ _ hz₁ hz₁₂) (jut_sq_sum1129 _)
  let F (w : ℂ) := χ.LFunction (ρ + w) * M (ρ + w)
  have hF : Differentiable ℂ F :=
    ((DirichletCharacter.differentiable_LFunction hχ).comp (by fun_prop)).mul (hM.comp (by fun_prop))
  have hF₀ : F 0 = 0 := by simp [F, hzero]
  let A := 2 * R * z₂
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let B := ((q : ℝ) * (5 + |ρ.im|) / ε) * A
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hFbound (σ : ℝ) (hσ : σ ∈ Set.Icc a 2) (t : ℝ) :
      ‖F ((σ : ℂ) + t * Complex.I)‖ ≤ B * (1 + t ^ 2) := by
    let s := ρ + ((σ : ℂ) + t * Complex.I)
    have hsre : s.re = ρ.re + σ := by simp [s]
    have hsim : s.im = ρ.im + t := by simp [s]
    have hs : ε ≤ s.re := by rw [hsre]; linarith [hσ.1]
    have hu : s.re ≤ 3 := by rw [hsre]; linarith [hσ.2]
    have hst : |t| ≤ 2 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1)]
    have hsn : ‖s‖ ≤ (5 + |ρ.im|) * (1 + t ^ 2) := by
      have h := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (hε.le.trans hs), hsim] at h
      have ht := abs_add_le ρ.im t
      nlinarith [mul_nonneg (abs_nonneg ρ.im) (sq_nonneg t)]
    have hL : ‖χ.LFunction s‖ ≤ (q : ℝ) * ‖s‖ / ε :=
      (LeanLab.PNTPort.DirichletZF.norm_LFunction_le hχ (hε.trans_le hs)).trans
        (div_le_div_of_nonneg_left (by positivity) hε hs)
    change ‖χ.LFunction s * M s‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ ((q : ℝ) * ‖s‖ / ε) * A :=
        mul_le_mul hL (hMnorm s (hε.le.trans hs)) (norm_nonneg _) (by positivity)
      _ ≤ ((q : ℝ) * ((5 + |ρ.im|) * (1 + t ^ 2)) / ε) * A := by gcongr
      _ = _ := by dsimp [B]; ring
  let L := 5 * C₁ * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * A
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hFleft (t : ℝ) : ‖F ((a : ℂ) + t * Complex.I)‖ ≤ L * (1 + t ^ 2) := by
    have he :
        ρ + ((a : ℂ) + t * Complex.I) = (ε : ℂ) + (ρ.im + t : ℝ) * Complex.I := by
      apply Complex.ext <;> simp [a]
    have hLeft := jutila_convexity_left_task855 hε (by linarith) hC₁.le hqR hT hτ χ.LFunction
      (fun u hu => hConv q hq χ ε u hε.le (by linarith) hu) t
    dsimp only [F]
    rw [he, norm_mul]
    have hMleft : ‖M ((ε : ℂ) + (ρ.im + t : ℝ) * Complex.I)‖ ≤ A :=
      hMnorm _ (by simpa using hε.le)
    calc
      _ ≤ (5 * C₁ * ((q : ℝ) * T) ^ (1 / 2 : ℝ) * (1 + t ^ 2)) * A :=
        mul_le_mul hLeft hMleft (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [L]; ring
  have hMbound := hMellin ha₁ ha₂ hy hB hL F hF hF₀ hFbound hFleft
  have hRight : mellinInv 2 (fun w => F w * Complex.Gamma w) y =
      ∑' n : ℕ, jutF1129 ε D ⟨q, χ, ρ⟩ n := by
    calc
      _ = mellinInv 2 (fun w => LSeries f (ρ + w) * Complex.Gamma w) y := by
        unfold mellinInv
        congr 1
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        have hRe : 1 < (ρ + (2 + (t : ℂ) * Complex.I)).re := by simp; linarith
        simp only [Complex.ofReal_ofNat]
        rw [(hSeries _ hRe).LSeries_eq]
      _ = ∑' n : ℕ, LSeries.term f ρ n * (Real.exp (-((n : ℝ) * y)) : ℂ) :=
        jutila_mellin_right_task855 f ρ hy
          (hSeries _ (by norm_num [Complex.add_re]; linarith)).LSeriesSummable
      _ = _ := by
        apply tsum_congr
        intro n
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp [jutF1129, jutA1129]
        · rw [LSeries.term_of_ne_zero hn.ne', div_eq_mul_inv, ← Complex.cpow_neg]
          simp only [f, jutF1129, y, X, div_eq_mul_inv, Complex.ofReal_mul]
          ring
  rw [← hRight]
  refine hMbound.trans ?_
  have hPower : ((q : ℝ) * T) ^ (1 / 2 : ℝ) * (R * z₂) * y ^ (-a) ≤ 1 := by
    have hPowQ : ((q : ℝ) * T) ^ (1 / 2 : ℝ) ≤ D ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hDqt (by norm_num)
    calc
      _ ≤ D ^ (1 / 2 : ℝ) * (R * z₂) * y ^ (-a) := by gcongr
      _ = D ^ ((1 + 12 * ε) * (ε - ρ.re) + (1 / 2 + 8 * ε) + ε + 1 / 2) := by
        have hyPow : y ^ (-a) = D ^ ((1 + 12 * ε) * (ε - ρ.re)) := by
          dsimp only [y, X, jutX1129, a]
          rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_mul hDpos.le]
          ring_nf
        rw [hyPow]
        dsimp only [R, z₂, jutR1129, jutZ2_1129]
        simp only [Real.rpow_add hDpos]
        ring
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD.le
        ((jutila_shifted_mellin_exponent_task850 ε ρ.re hε hsmall hβ).trans (by linarith))
  calc
    _ = (10 * C₁ * C₂) * (((q : ℝ) * T) ^ (1 / 2 : ℝ) * (R * z₂) * y ^ (-a)) := by
      dsimp [L, A]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hPower

#print axioms jutF_summable_task855
#print axioms leaf_jutila_mellin211_1129

/-- Jutila 1977 page 51, first line: "if the series in 2.11 are cut at x, the rest is
`≪_ε 1`", with `x = X log² D`. The rest is the series over `n > x`. PROVED by the elementary route
`|a(n)| ≤ d(n) ≤ n`, `|C(n, χ)| ≤ R + 1`, `|n^(-ρ)| ≤ 1`, a geometric series, and
`e^(-n/(2X)) ≤ e^(-log² D / 2)` beyond `x`; the constant `16 e^8` works for all `D ≥ 3`. The name is
kept from the first draft, where it was an open step. -/
theorem leaf_jutila_tail211_1129 :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ K D₀ : ℝ, 0 ≤ K ∧ ∀ α T Q : ℝ, 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      D₀ ≤ Q ^ 2 * T → ∀ z ∈ jutilaRect481 α T Q, z.1 ≠ 1 →
        ‖∑' n : ℕ, jutF1129 ε (Q ^ 2 * T) z (n + (⌊jutx1129 ε (Q ^ 2 * T)⌋₊ + 1))‖ ≤ K := by
  intro ε hε hε1
  refine ⟨16 * Real.exp 8, 3, by positivity, ?_⟩
  intro α T Q hα hα1 hT hD0 z hz _
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Q ^ 2 * T := ⟨_, rfl⟩
  rw [← hD] at hD0 ⊢
  have hD1 : 1 < D := by linarith
  have hDpos : 0 < D := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log D := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hLdef]; exact Real.log_nonneg hD1.le
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = jutX1129 ε D := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = jutR1129 ε D := ⟨_, rfl⟩
  have hX : X = Real.exp (L * (1 + 12 * ε)) := by
    rw [hXdef, hLdef]; unfold jutX1129; exact Real.rpow_def_of_pos hDpos _
  have hR : R = Real.exp (L * ε) := by
    rw [hRdef, hLdef]; unfold jutR1129; exact Real.rpow_def_of_pos hDpos _
  have hXpos : 0 < X := by rw [hX]; exact Real.exp_pos _
  have hX1 : 1 ≤ X := by
    rw [hX]; exact Real.one_le_exp (mul_nonneg hL0 (by linarith))
  have hR1 : 1 ≤ R := by
    rw [hR]; exact Real.one_le_exp (mul_nonneg hL0 hε.le)
  have hre : 0 ≤ z.2.2.re := by
    have := hz.2.2.2.2.1
    linarith
  have hx : jutx1129 ε D = X * L ^ 2 := by rw [hXdef, hLdef]; rfl
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊jutx1129 ε D⌋₊ := ⟨_, rfl⟩
  rw [← hm]
  have hmx : X * L ^ 2 < (m : ℝ) + 1 := by
    rw [← hx, hm]; exact Nat.lt_floor_add_one _
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = Real.exp (-(1 / (2 * X))) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrdef]; exact (Real.exp_pos _).le
  have hv0 : 0 < 1 / (2 * X) := by positivity
  have hr1 : r < 1 := by
    have h := Real.exp_lt_exp.mpr (by linarith : -(1 / (2 * X)) < 0)
    rwa [Real.exp_zero, ← hrdef] at h
  have hrpow : ∀ k : ℕ, r ^ k = Real.exp (-((k : ℝ) / (2 * X))) := by
    intro k
    rw [hrdef, ← Real.exp_nat_mul]
    congr 1
    ring
  have hgeo := (hasSum_geometric_of_lt_one hr0 hr1).mul_left ((R + 1) * (2 * X) * r ^ (m + 1))
  have hterm : ∀ i : ℕ, ‖jutF1129 ε D z (i + (m + 1))‖ ≤
      (R + 1) * (2 * X) * r ^ (m + 1) * r ^ i := by
    intro i
    have h := jutF_norm_le1129 ε D hD1 hε z hre (i + (m + 1)) (by omega)
    rw [← hXdef, ← hRdef] at h
    refine h.trans ?_
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = i + (m + 1) := ⟨_, rfl⟩
    rw [← hN]
    have hpow : r ^ (m + 1) * r ^ i = Real.exp (-((N : ℝ) / (2 * X))) := by
      rw [← pow_add, ← hrpow, hN, add_comm]
    obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (N : ℝ) / (2 * X) := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := by rw [hu]; positivity
    have hNu : (N : ℝ) = 2 * X * u := by rw [hu]; field_simp
    have hexp : Real.exp (-((N : ℝ) / X)) = Real.exp (-u) * Real.exp (-u) := by
      rw [← Real.exp_add]
      congr 1
      rw [hu]
      field_simp
      ring
    have hue : u * Real.exp (-u) ≤ 1 := by
      have h1 := Real.add_one_le_exp u
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
      linarith
    have key : (N : ℝ) * Real.exp (-((N : ℝ) / X)) ≤ 2 * X * Real.exp (-u) := by
      rw [hexp, hNu]
      have h2 : 2 * X * (u * Real.exp (-u)) * Real.exp (-u) ≤ 2 * X * 1 * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hue (by positivity))
          (Real.exp_pos _).le
      calc _ = 2 * X * (u * Real.exp (-u)) * Real.exp (-u) := by ring
        _ ≤ 2 * X * 1 * Real.exp (-u) := h2
        _ = 2 * X * Real.exp (-u) := by ring
    rw [mul_assoc ((R + 1) * (2 * X)), hpow, ← hu, mul_assoc (R + 1)]
    exact mul_le_mul_of_nonneg_left key (by linarith)
  refine (tsum_of_norm_bounded hgeo hterm).trans ?_
  -- the numerical bound
  have h1r : (4 * X)⁻¹ ≤ 1 - r := by
    have h1 := Real.add_one_le_exp (1 / (2 * X))
    have h2 : r ≤ (1 / (2 * X) + 1)⁻¹ := by
      rw [hrdef, Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    have h3 : (1 / (2 * X) + 1)⁻¹ ≤ 1 - (4 * X)⁻¹ := by
      rw [inv_le_comm₀ (by positivity) (by
        have : (4 * X)⁻¹ ≤ 4⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        linarith)]
      have h4 : (1 - (4 * X)⁻¹)⁻¹ = 4 * X / (4 * X - 1) := by
        field_simp
      rw [h4, div_le_iff₀ (by linarith)]
      field_simp
      nlinarith
    linarith
  have hinv : (1 - r)⁻¹ ≤ 4 * X := by
    have := inv_anti₀ (by positivity) h1r
    rwa [inv_inv] at this
  have hrm : r ^ (m + 1) ≤ Real.exp (-(L ^ 2 / 2)) := by
    rw [hrpow, Real.exp_le_exp, neg_le_neg_iff, le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hA : (R + 1) * (2 * X) ≤ 2 * R * (2 * X) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hstep1 := mul_le_mul hA hrm (pow_nonneg hr0 _) (by positivity)
  have hstep2 := mul_le_mul hstep1 hinv (by
    rw [inv_nonneg]; linarith) (by positivity)
  refine hstep2.trans ?_
  have hLε : L * ε ≤ L / 100 := by nlinarith
  have hfin : R * X * X * Real.exp (-(L ^ 2 / 2)) ≤ Real.exp 8 := by
    rw [hR, hX, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith [sq_nonneg (L - 4)]
  calc 2 * R * (2 * X) * Real.exp (-(L ^ 2 / 2)) * (4 * X)
      = 16 * (R * X * X * Real.exp (-(L ^ 2 / 2))) := by ring
    _ ≤ 16 * Real.exp 8 := mul_le_mul_of_nonneg_left hfin (by norm_num)

/-- Jutila 1977 page 52, display 3.2, assembled along the printed proof of Lemma-6, pages 50 and
51, from the vanishing of `a_n` for `2 ≤ n ≤ z₁`, display 2.11, the cut at `x`, the lower bound
form of Lemma-5 and the growth of `(φ(q)/q) log D`. Statement byte identical to
`leaf_jutila_detect1129`. No open step in this proof. -/
theorem leaf_jutila_detect1129_split :
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 100 → ∃ c D₀ : ℝ, 0 < c ∧ ∀ α T Q : ℝ, 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      D₀ ≤ Q ^ 2 * T → ∀ z ∈ jutilaRect481 α T Q, z.1 ≠ 1 →
        c * ((Nat.totient z.1 : ℝ) / z.1) * Real.log (Q ^ 2 * T) ≤
          ‖jutG1129 ε (Q ^ 2 * T) z‖ := by
  intro ε hε hε1
  obtain ⟨K1, D1, hK1, hmel⟩ := leaf_jutila_mellin211_1129 ε hε hε1
  obtain ⟨K2, D2, hK2, htail⟩ := leaf_jutila_tail211_1129 ε hε hε1
  obtain ⟨D3, htot⟩ := leaf_jutila_totient_log1129 (8 * (K1 + K2) / ε)
  refine ⟨ε / 8, max (max D1 D2) (max D3 3), by positivity, ?_⟩
  intro α T Q hα hα1 hT hD0 z hz hz1
  have hq1 : 1 ≤ z.1 := hz.1
  have hqQ : (z.1 : ℝ) ≤ Q := hz.2.1
  have hq2 : (2 : ℝ) ≤ z.1 := by exact_mod_cast (by omega : 2 ≤ z.1)
  have hqD' : (z.1 : ℝ) ≤ Q ^ 2 * T := by
    have h1 : Q ≤ Q ^ 2 := by nlinarith
    have h2 : Q ^ 2 * 1 ≤ Q ^ 2 * T := mul_le_mul_of_nonneg_left hT (by positivity)
    linarith
  obtain ⟨hsum, hm⟩ := hmel α T Q hα hα1 hT
    (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD0) z hz hz1
  have ht := htail α T Q hα hα1 hT
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD0) z hz hz1
  have hP := htot z.1 (Q ^ 2 * T) hq1 hqD'
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD0)
  have hD3 : (3 : ℝ) ≤ Q ^ 2 * T :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD0
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Q ^ 2 * T := ⟨_, rfl⟩
  rw [← hD] at hsum hm ht hP hD3 ⊢
  have hDpos : 0 < D := by linarith
  have hD1 : 1 < D := by linarith
  have hL : 1 ≤ Real.log D := by
    rw [Real.le_log_iff_exp_le hDpos]
    have := Real.exp_one_lt_d9
    linarith
  -- the page 52 parameters
  have hz1 : 1 < jutZ1_1129 ε D := Real.one_lt_rpow hD1 (by linarith)
  have hz12 : jutZ1_1129 ε D < jutZ2_1129 ε D :=
    Real.rpow_lt_rpow_of_exponent_lt hD1 (by linarith)
  have hXD : D ≤ jutX1129 ε D := by
    have := Real.rpow_le_rpow_of_exponent_le hD1.le (by linarith : (1 : ℝ) ≤ 1 + 12 * ε)
    rwa [Real.rpow_one] at this
  have hXpos : 0 < jutX1129 ε D := by linarith
  have hzX : jutZ1_1129 ε D ≤ jutX1129 ε D :=
    Real.rpow_le_rpow_of_exponent_le hD1.le (by linarith)
  have hXx : jutX1129 ε D ≤ jutx1129 ε D := by
    unfold jutx1129
    have h1 : (1 : ℝ) ≤ Real.log D ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left h1 hXpos.le
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊jutZ1_1129 ε D⌋₊ := ⟨_, rfl⟩
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, m = ⌊jutx1129 ε D⌋₊ := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact Nat.le_floor (by exact_mod_cast hz1.le)
  have hkm : k ≤ m := by
    rw [hk, hm']
    exact Nat.floor_mono (by linarith)
  -- the terms `n ≤ z₁`
  have hF0 : ∀ n : ℕ, n ≠ 1 → n ≤ k → jutF1129 ε D z n = 0 := by
    intro n hn1 hnk
    have hnz : (n : ℝ) ≤ jutZ1_1129 ε D := by
      rw [hk] at hnk
      exact (Nat.le_floor_iff (by linarith)).mp hnk
    have ha := jutA_small1129 _ _ (by linarith) hz12 n hnz
    rw [ite_eq_right_of_eq_false _ _ (eq_false hn1)] at ha
    unfold jutF1129
    rw [ha]
    simp
  have hF1 : jutF1129 ε D z 1 =
      ((Real.exp (-(1 / jutX1129 ε D)) * jutC1129 (jutR1129 ε D) z.1 1 : ℝ) : ℂ) := by
    have ha := jutA_small1129 _ _ (by linarith) hz12 1 (by exact_mod_cast hz1.le)
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)] at ha
    unfold jutF1129
    rw [ha]
    simp
  -- the decomposition of the series of 2.11
  have hsplit := hsum.sum_add_tsum_nat_add (m + 1)
  have hrange : ∑ i ∈ Finset.range (m + 1), jutF1129 ε D z i =
      jutF1129 ε D z 1 + jutG1129 ε D z := by
    rw [jutG_eq_sumF1129, ← hk, ← hm']
    have hsub : {1} ∪ Finset.Ioc k m ⊆ Finset.range (m + 1) := by
      intro n hn
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc] at hn
      rw [Finset.mem_range]
      omega
    have hdisj : Disjoint ({1} : Finset ℕ) (Finset.Ioc k m) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Ioc]
      omega
    rw [← Finset.sum_subset hsub, Finset.sum_union hdisj, Finset.sum_singleton]
    intro n _ hn'
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ioc, not_or, not_and,
      not_le] at hn'
    by_cases hnk : n ≤ k
    · exact hF0 n hn'.1 hnk
    · -- then `n > m`, outside the range; the term is not zero in general, so use membership
      exfalso
      have := hn'.2 (by omega)
      rename_i hmem
      rw [Finset.mem_range] at hmem
      omega
  have hid : jutF1129 ε D z 1 = ∑' n : ℕ, jutF1129 ε D z n -
      ∑' n : ℕ, jutF1129 ε D z (n + (m + 1)) - jutG1129 ε D z := by
    linear_combination hsplit - hrange
  rw [← hm'] at ht
  have hnorm : ‖jutF1129 ε D z 1‖ ≤ K1 + K2 + ‖jutG1129 ε D z‖ := by
    rw [hid]
    calc _ ≤ ‖∑' n : ℕ, jutF1129 ε D z n - ∑' n : ℕ, jutF1129 ε D z (n + (m + 1))‖ +
          ‖jutG1129 ε D z‖ := norm_sub_le _ _
      _ ≤ ‖∑' n : ℕ, jutF1129 ε D z n‖ + ‖∑' n : ℕ, jutF1129 ε D z (n + (m + 1))‖ +
          ‖jutG1129 ε D z‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ K1 + K2 + ‖jutG1129 ε D z‖ := by gcongr
  -- the term `n = 1` and Lemma-5
  have hR1 : 1 ≤ jutR1129 ε D := Real.one_le_rpow hD1.le hε.le
  have hC := leaf_jutila_lemma5_lower1129 (jutR1129 ε D) z.1 hR1 hq1
  have hlogR : Real.log (jutR1129 ε D) = ε * Real.log D := Real.log_rpow hDpos ε
  rw [hlogR] at hC
  have hφ0 : 0 ≤ (Nat.totient z.1 : ℝ) / z.1 := by positivity
  have hC0 : 0 ≤ jutC1129 (jutR1129 ε D) z.1 1 := by
    have : 0 ≤ 1 / 2 * ((Nat.totient z.1 : ℝ) / z.1) * (ε * Real.log D) := by positivity
    linarith
  have hexp : 1 / 2 ≤ Real.exp (-(1 / jutX1129 ε D)) := by
    have h1 := Real.add_one_le_exp (-(1 / jutX1129 ε D))
    have h2 : 1 / jutX1129 ε D ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hF1n : ‖jutF1129 ε D z 1‖ =
      Real.exp (-(1 / jutX1129 ε D)) * jutC1129 (jutR1129 ε D) z.1 1 := by
    rw [hF1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hlow : 1 / 2 * (1 / 2 * ((Nat.totient z.1 : ℝ) / z.1) * (ε * Real.log D)) ≤
      ‖jutF1129 ε D z 1‖ := by
    rw [hF1n]
    exact mul_le_mul hexp hC (by positivity) (Real.exp_pos _).le
  have hP' : 8 * (K1 + K2) ≤ ε * ((Nat.totient z.1 : ℝ) / z.1 * Real.log D) := by
    rw [div_le_iff₀ hε] at hP
    linarith
  nlinarith
end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutG_eq_sumF1129
#print axioms LeanLab.LPZ2007.jutLam_small1129
#print axioms LeanLab.LPZ2007.jutA_small1129
#print axioms LeanLab.LPZ2007.leaf_jutila_lemma5_lower1129
#print axioms LeanLab.LPZ2007.leaf_jutila_totient_log1129
#print axioms LeanLab.LPZ2007.leaf_jutila_tail211_1129
#print axioms LeanLab.LPZ2007.leaf_jutila_detect1129_split
