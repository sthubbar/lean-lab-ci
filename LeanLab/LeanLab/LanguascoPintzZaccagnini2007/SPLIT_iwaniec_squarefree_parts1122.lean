import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_iwaniec_no_zero_open_strip481_steps

/-!
A split of the leaf `iwaniec_squarefree_series_bound1122` of
`SPLIT_iwaniec_squarefree_series1122`, the bound `Σ |μ(n)| n^(-σ) < 1 / (σ - 1)` of the line
before display (16) on page 103 of H. Iwaniec, On zeros of Dirichlet's L series,
Invent. Math. 23, 1974, 97 to 104, into the two analytic inputs of that line:
* no multiple of 4 is squarefree, so `Σ |μ(n)| n^(-σ) ≤ (1 - 4^(-σ)) ζ(σ)`;
* `ζ(σ) ≤ σ / (σ - 1)` for `σ > 1`.
The numerical step `σ (1 - 4^(-σ)) ≤ 1` on `1 < σ ≤ 6/5` is proved in the assembly, from
`4^6 ≤ 6^5`.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- `4 ∣ n` rules out squarefreeness, so `μ` vanishes there. -/
private theorem four_dvd_not_squarefree {n : ℕ} (h : 4 ∣ n) : ¬ Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  push Not
  exact ⟨2, Nat.prime_two, by simpa using h⟩

/-- `μ n = 0` on the multiples of `4`. -/
private theorem moebius_eq_zero_of_four_dvd {n : ℕ} (h : 4 ∣ n) :
    ArithmeticFunction.moebius n = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree (four_dvd_not_squarefree h)

private theorem moebius_zero : ArithmeticFunction.moebius 0 = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree (not_squarefree_zero (R := ℕ))

/-- The norm of a `LSeries.term` with Möbius coefficients, as a product. -/
private theorem lseries_term_norm_moebius (σ : ℝ) (n : ℕ) :
    ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (σ : ℂ) n‖
      = ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ * (n : ℝ) ^ (-σ) := by
  have hf0 : (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 0 = 0 := by
    simpa using moebius_zero
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    rw [LSeries.term_zero, norm_zero, moebius_zero]
    simp
  · rw [LSeries.term_def₀ hf0, norm_mul]
    congr 1
    have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
    rw [← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hpos]
    simp

/-- Termwise: the Möbius `LSeries` term is dominated by `n^{-σ}`, and vanishes on multiples of `4`. -/
private theorem moebius_term_le (σ : ℝ) (n : ℕ) :
    ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (σ : ℂ) n‖
      ≤ if 4 ∣ n then 0 else (n : ℝ) ^ (-σ) := by
  rw [lseries_term_norm_moebius σ n]
  have hg : (0 : ℝ) ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  by_cases h4 : 4 ∣ n
  · rw [if_pos h4, moebius_eq_zero_of_four_dvd h4]
    simp
  · rw [if_neg h4]
    have h1 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
      rw [show ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖
          = |((ArithmeticFunction.moebius n : ℤ) : ℝ)| from by simp]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    nlinarith

/-- Iwaniec 1974 page 103, the line before display (16), the squarefree saving. Proved.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 103: in
`Σ |μ(n)| n^(-σ)` every multiple of 4 has `μ(n) = 0`, so the sum is at most
`Σ_{4 ∤ n} n^(-σ) = (1 - 4^(-σ)) ζ(σ)`. In Lean the `n = 0` terms are `0` on both sides. -/
theorem iwaniec_squarefree_saving1122 (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
      (σ : ℂ) n‖ ≤ (1 - (4 : ℝ) ^ (-σ)) * ∑' n : ℕ, 1 / (n : ℝ) ^ σ := by
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hne : -σ ≠ 0 := by linarith
  set g : ℕ → ℝ := fun n => (n : ℝ) ^ (-σ) with hg_def
  have hgnonneg : ∀ n : ℕ, 0 ≤ g n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hgs : Summable g := Real.summable_nat_rpow.mpr (by linarith)
  have hrw : ∀ n : ℕ, 1 / (n : ℝ) ^ σ = g n := by
    intro n
    show 1 / (n : ℝ) ^ σ = (n : ℝ) ^ (-σ)
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [Nat.cast_zero, Real.zero_rpow hσ0.ne', Real.zero_rpow hne]
      exact div_zero 1
    · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
      rw [Real.rpow_neg hpos.le, one_div]
  simp only [hrw]
  set Z : ℝ := ∑' n : ℕ, g n with hZ_def
  set term : ℕ → ℝ :=
    fun n => ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (σ : ℂ) n‖
    with hterm_def
  set alt : ℕ → ℝ := fun n => if 4 ∣ n then 0 else g n with halt_def
  set ind : ℕ → ℝ := fun n => if 4 ∣ n then g n else 0 with hind_def
  have hterm_le : ∀ n : ℕ, term n ≤ alt n := by
    intro n
    show ‖LSeries.term (fun n : ℕ => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (σ : ℂ) n‖
      ≤ (if 4 ∣ n then 0 else (n : ℝ) ^ (-σ))
    exact moebius_term_le σ n
  have halt_le_g : ∀ n : ℕ, alt n ≤ g n := by
    intro n
    show (if 4 ∣ n then 0 else g n) ≤ g n
    by_cases h4 : 4 ∣ n
    · rw [if_pos h4]; exact hgnonneg n
    · rw [if_neg h4]
  have halt_nonneg : ∀ n : ℕ, 0 ≤ alt n := by
    intro n
    show (0 : ℝ) ≤ (if 4 ∣ n then 0 else g n)
    by_cases h4 : 4 ∣ n
    · rw [if_pos h4]
    · rw [if_neg h4]; exact hgnonneg n
  have halt : Summable alt :=
    Summable.of_norm_bounded hgs fun n => by
      show ‖alt n‖ ≤ g n
      rw [Real.norm_eq_abs, abs_of_nonneg (halt_nonneg n)]
      exact halt_le_g n
  have hterm : Summable term :=
    Summable.of_norm_bounded hgs fun n => by
      show ‖term n‖ ≤ g n
      rw [Real.norm_eq_abs, abs_of_nonneg (by show (0:ℝ) ≤ term n; exact norm_nonneg _)]
      exact le_trans (hterm_le n) (halt_le_g n)
  have hind : Summable ind := by
    apply Summable.of_norm_bounded hgs
    intro n
    show ‖if 4 ∣ n then g n else 0‖ ≤ g n
    by_cases h4 : 4 ∣ n
    · rw [if_pos h4, Real.norm_eq_abs, abs_of_nonneg (hgnonneg n)]
    · rw [if_neg h4, Real.norm_eq_abs, abs_zero]
      exact hgnonneg n
  have hind_eq : (∑' n : ℕ, ind n) = ∑' k : ℕ, g (4 * k) := by
    refine tsum_eq_tsum_of_ne_zero_bij (f := ind) (g := fun k : ℕ => g (4 * k))
      (i := fun x => 4 * (x : ℕ)) ?_ ?_ ?_
    · intro a b hab
      exact Subtype.ext (Nat.eq_of_mul_eq_mul_left (by norm_num) hab)
    · intro n hn
      have h4 : 4 ∣ n := by
        by_contra h
        apply hn
        show (if 4 ∣ n then g n else 0) = 0
        rw [if_neg h]
      have hgn : g n ≠ 0 := by
        intro h0
        apply hn
        show (if 4 ∣ n then g n else 0) = 0
        rw [if_pos h4, h0]
      refine ⟨⟨n / 4, ?_⟩, ?_⟩
      · show g (4 * (n / 4)) ≠ 0
        rw [Nat.mul_div_cancel' h4]
        exact hgn
      · show 4 * (n / 4) = n
        exact Nat.mul_div_cancel' h4
    · intro x
      show (if 4 ∣ 4 * (x : ℕ) then g (4 * (x : ℕ)) else 0) = g (4 * (x : ℕ))
      rw [if_pos ⟨(x : ℕ), rfl⟩]
  have hmul : (∑' k : ℕ, g (4 * k)) = (4 : ℝ) ^ (-σ) * Z := by
    rw [hZ_def]
    calc ∑' k : ℕ, g (4 * k) = ∑' k : ℕ, (4 : ℝ) ^ (-σ) * g k := by
          apply tsum_congr
          intro k
          simp only [hg_def]
          rw [Nat.cast_mul, Real.mul_rpow (by norm_num) (Nat.cast_nonneg k)]
          norm_num
      _ = (4 : ℝ) ^ (-σ) * ∑' k : ℕ, g k := tsum_mul_left
  have halt_eq : (∑' n : ℕ, alt n) = Z - ∑' n : ℕ, ind n := by
    rw [hZ_def]
    calc ∑' n : ℕ, alt n = ∑' n : ℕ, (g n - ind n) := by
          apply tsum_congr
          intro n
          show (if 4 ∣ n then 0 else g n) = g n - (if 4 ∣ n then g n else 0)
          by_cases h4 : 4 ∣ n <;> simp [h4]
      _ = (∑' n : ℕ, g n) - ∑' n : ℕ, ind n := Summable.tsum_sub hgs hind
  have hfin : (∑' n : ℕ, alt n) = (1 - (4 : ℝ) ^ (-σ)) * Z := by
    rw [halt_eq, hind_eq, hmul]
    ring
  calc ∑' n : ℕ, term n ≤ ∑' n : ℕ, alt n := Summable.tsum_le_tsum hterm_le hterm halt
    _ = (1 - (4 : ℝ) ^ (-σ)) * Z := hfin

/-- Iwaniec 1974 page 103, the bound for `ζ(σ)` used in the line before display (16). Proved.
H. Iwaniec, On zeros of Dirichlet's L series, Invent. Math. 23, 1974, page 103: for `σ > 1`,
`ζ(σ) = Σ n^(-σ) ≤ 1 + ∫₁^∞ x^(-σ) dx = σ / (σ - 1)`. In Lean the `n = 0` term is `0`.

Here the comparison with the integral is `AntitoneOn.tsum_comp_add_le_integral`: the tail
`Σ_{n ≥ 2} n^(-σ)` is bounded by `∫₁^∞ x^(-σ) dx = 1 / (σ - 1)`. -/
theorem iwaniec_zeta_real_upper1122 (σ : ℝ) (hσ : 1 < σ) :
    ∑' n : ℕ, 1 / (n : ℝ) ^ σ ≤ σ / (σ - 1) := by
  have hσ0 : (0 : ℝ) < σ := by linarith
  have hne : -σ ≠ 0 := by linarith
  have hrw : ∀ n : ℕ, 1 / (n : ℝ) ^ σ = (n : ℝ) ^ (-σ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      rw [Nat.cast_zero, Real.zero_rpow hσ0.ne', Real.zero_rpow hne]
      exact div_zero 1
    · have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
      rw [Real.rpow_neg hpos.le, one_div]
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ (-σ) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-σ)) (Set.Ici ((1 : ℕ) : ℝ)) := by
    intro x hx y hy hxy
    have hx1 : (1 : ℝ) ≤ x := by simpa using hx
    exact Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < x) hxy (by linarith)
  have hintegrable : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-σ))
      (Set.Ioi ((1 : ℕ) : ℝ)) MeasureTheory.volume :=
    integrableOn_Ioi_rpow_of_lt (a := -σ) (by linarith) (c := ((1 : ℕ) : ℝ)) (by norm_num)
  have hnonneg : ∀ t ∈ Set.Ioi ((1 : ℕ) : ℝ), 0 ≤ t ^ (-σ) := by
    intro t ht
    have ht1 : ((1 : ℕ) : ℝ) < t := ht
    exact Real.rpow_nonneg (le_of_lt (by linarith : (0 : ℝ) < t)) _
  have hT := AntitoneOn.tsum_comp_add_le_integral (f := fun t : ℝ => t ^ (-σ)) 1
    hanti hintegrable hnonneg
  have hint : ∫ x in Set.Ioi ((1 : ℕ) : ℝ), x ^ (-σ) = 1 / (σ - 1) := by
    rw [integral_Ioi_rpow_of_lt (a := -σ) (by linarith) (c := ((1 : ℕ) : ℝ)) (by norm_num)]
    norm_num only [Nat.cast_one, Real.one_rpow]
    rw [show -σ + (1 : ℝ) = -(σ - 1) by ring, neg_div_neg_eq]
  have hsum1 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-σ) :=
    (summable_nat_add_iff 1).mpr hsum
  have e1 := Summable.tsum_eq_zero_add hsum
  have e2 := Summable.tsum_eq_zero_add hsum1
  have h0 : ((0 : ℕ) : ℝ) ^ (-σ) = 0 := by
    rw [Nat.cast_zero, Real.zero_rpow hne]
  simp only [hrw]
  calc ∑' n : ℕ, (n : ℝ) ^ (-σ)
      = ((0 : ℕ) : ℝ) ^ (-σ) + ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-σ) := e1
    _ = 1 + ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-σ) := by
        rw [e2, h0]
        norm_num only [Nat.cast_one, Nat.cast_zero, Real.one_rpow, zero_add]
    _ ≤ 1 + 1 / (σ - 1) := by
        have hTT : ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-σ)
            ≤ ∫ x in Set.Ioi ((1 : ℕ) : ℝ), x ^ (-σ) := hT
        rw [hint] at hTT
        linarith
    _ = σ / (σ - 1) := by
        have h3 : σ - 1 ≠ 0 := by linarith
        field_simp
        ring

end

end LeanLab.LPZ2007
