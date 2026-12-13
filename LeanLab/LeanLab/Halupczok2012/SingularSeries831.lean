import LeanLab.Halupczok2012.Split398aMajor
import LeanLab.Halupczok2012.Split398aMinor
import LeanLab.PNTPort.BV.Helpers
import LeanLab.LanguascoPintzZaccagnini2007.Singular383
import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_elaz_sing_series1129

/-!
Halupczok journal page 335 display 1.4, the unprogressed binary singular series.
The existing Ramanujan series identity is transferred to the Euler product S used in this paper.
https://doi.org/10.5802/jtnb.839
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.Halupczok2012.SingularSeries831

open Finset MeasureTheory Split398aMajor LeanLab.PNTPort
open LeanLab.Halupczok2012.Decomp398a
open scoped Classical ArithmeticFunction.Moebius

/-- Halupczok journal page 335 display 1.4. The Ramanujan coefficient in the
binary singular series has the Kluyver divisor form. -/
theorem ramanujan_term_divisor (r q : ℕ) :
    ((μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramanujanSum q (-(r : ℤ)) =
      (μ q : ℂ) ^ 2 * ((q.totient : ℂ) ^ 2)⁻¹ *
        ∑ d ∈ (Nat.gcd q r).divisors, (d : ℂ) * (μ (q / d) : ℂ) := by
  by_cases hq : q = 0
  · simp [hq]
  have hq1 : 1 ≤ q := by omega
  have hc := LeanLab.LPZ2007.ramanujan_kluyver1129 hq1 (-(r : ℤ))
  have hphase (x : ℝ) : Decomp398a.phase x = LeanLab.LPZ2007.phase131 x := by
    unfold Decomp398a.phase LeanLab.PNTPort.LargeSieve.e LeanLab.LPZ2007.phase131
    push_cast
    ring_nf
  simp only [Split398aMajor.ramanujanSum, Split398aMajor.redRes, hphase]
  rw [hc, Int.natAbs_neg, Int.natAbs_natCast, div_eq_mul_inv]

/-- Halupczok journal page 335 display 1.4. For positive r, the Ramanujan series equals the
binary singular series in display 1.2. -/
theorem singular_series_ramanujan (r : ℕ) (hr : 1 ≤ r) :
    (∑' q : ℕ, (((ArithmeticFunction.moebius q : ℤ) : ℂ) ^ 2 / (Nat.totient q : ℂ) ^ 2) *
        Split398aMajor.ramanujanSum q (-(r : ℤ))) = (S r : ℂ) := by
  have hSing : LeanLab.LPZ2007.Sing r = S r := by
    by_cases he : Even r
    · rw [LeanLab.LPZ2007.singular_factorization383 he (by omega), S, ite_eq_left he]
      have htwin : LeanLab.ChenExplicit.twinC = twinC := by
        let e : {p : ℕ // p.Prime ∧ 2 < p} → Nat.Primes := fun p => ⟨p.1, p.2.1⟩
        have heinj : Function.Injective e := by
          intro p q hpq
          exact Subtype.ext (congrArg (fun x : Nat.Primes => (x : ℕ)) hpq)
        let g : Nat.Primes → ℝ := fun p => if (p : ℕ) = 2 then 1 else 1 - 1 / ((p : ℝ) - 1) ^ 2
        have hsupport : Function.mulSupport g ⊆ Set.range e := by
          intro p hp
          have hp2 : (p : ℕ) ≠ 2 := by intro h; exact hp (by simp [g, h])
          have hp3 : 2 < (p : ℕ) := by have := p.2.two_le; omega
          exact ⟨⟨p.1, p.2, hp3⟩, rfl⟩
        unfold twinC
        change LeanLab.ChenExplicit.twinC = ∏' p, g p
        rw [← heinj.tprod_eq hsupport]
        unfold LeanLab.ChenExplicit.twinC
        apply tprod_congr
        intro p
        simp [e, g, ne_of_gt p.2.2]
      rw [htwin]
      congr 1
      unfold LeanLab.LPZ2007.H
      have hset : r.primeFactors.filter (fun p => 2 < p) = r.primeFactors.filter (· ≠ 2) := by
        ext p
        simp only [mem_filter]
        constructor
        · exact fun h => ⟨h.1, ne_of_gt h.2⟩
        · intro h
          have := (Nat.prime_of_mem_primeFactors h.1).two_le
          exact ⟨h.1, by omega⟩
      rw [hset]
      apply prod_congr rfl
      intro p hp
      have hp3 : (3 : ℝ) ≤ p := by
        have := (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).two_le
        exact_mod_cast (show 3 ≤ p by have := (mem_filter.mp hp).2; omega)
      have hp2 : (p : ℝ) - 2 ≠ 0 := by linarith
      field_simp [hp2]
      ring
    · rw [LeanLab.LPZ2007.singular_odd_zero383 (Nat.not_even_iff_odd.mp he), S, ite_eq_right he]
  rw [← hSing, ← LeanLab.LPZ2007.sing_series_moebius1129 r hr]
  exact tsum_congr fun q => ramanujan_term_divisor r q

/-- Halupczok journal page 335 display 1.4. The Ramanujan series at every positive
argument converges absolutely. -/
theorem singular_series_ramanujan_summable (r : ℕ) (hr : 1 ≤ r) :
    Summable (fun q : ℕ => ‖((μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramanujanSum q (-(r : ℤ))‖) := by
  simpa only [ramanujan_term_divisor] using LeanLab.LPZ2007.pintz_pole_series_summable1129 r hr

/-- Perelli and Pintz 1993 page 45, the sum of the totient ratios used to bound the
truncation errors from the major arc polynomial integrals. -/
theorem sum_totient_ratios (N : ℕ) :
    (∑ q ∈ Icc 1 N, (q : ℝ) / q.totient) ≤ 4 * N := by
  have hratio (q : ℕ) (hq : q ∈ Icc 1 N) : (q : ℝ) / q.totient =
      ∑ d ∈ Icc 1 N, if d ∣ q then BV.sqfTot d else 0 := by
    have hq0 : q ≠ 0 := by have := (mem_Icc.mp hq).1; omega
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
    have hset : q.divisors = (Icc 1 N).filter (fun d => d ∣ q) := by
      ext d
      rw [Nat.mem_divisors, mem_filter, mem_Icc]
      exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 (Nat.pos_of_ne_zero hq0),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hq0) h.1).trans (mem_Icc.mp hq).2⟩, h.1⟩,
        fun h => ⟨h.2, hq0⟩⟩
    rw [div_eq_mul_one_div, BV.inv_totient_eq hq0, ← mul_assoc, one_div, mul_inv_cancel₀ hqR, one_mul,
      hset, sum_filter]
  rw [sum_congr rfl hratio, sum_comm]
  have hcard (d : ℕ) : ((Icc 1 N).filter (fun q => d ∣ q)).card = N / d := by
    rw [← Nat.card_multiples']
    congr 1
    ext q
    simp only [mem_filter, mem_Icc, mem_range]
    omega
  calc
    _ = ∑ d ∈ Icc 1 N, ((N / d : ℕ) : ℝ) * BV.sqfTot d := by
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ d ∈ Icc 1 N, (N : ℝ) * (BV.sqfTot d / d) := by
      apply sum_le_sum
      intro d _
      calc
        _ ≤ ((N : ℝ) / (d : ℝ)) * BV.sqfTot d :=
          mul_le_mul_of_nonneg_right Nat.cast_div_le (BV.sqfTot_nonneg d)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum, mul_comm 4]
      exact mul_le_mul_of_nonneg_left (BV.sum_inv_mul_totient_le N) (Nat.cast_nonneg _)

/-- LEAF: Perelli and Pintz 1993 page 45, the two displays after the estimate for the
model integrals. The full Ramanujan series and the totient ratio sum give the estimate
for Sigma 1 from the model integral bound. Class MEDIUM. -/
theorem a4_sigma1_of_series
    (hseries : ∀ m : ℕ, 1 ≤ m →
      (∑' q : ℕ, ((μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramanujanSum q (-(m : ℤ))) = (S m : ℂ))
    (hsummable : ∀ m : ℕ, 1 ≤ m →
      Summable (fun q : ℕ => ((μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2) * ramanujanSum q (-(m : ℤ))))
    (hratio : ∀ P : ℕ, (∑ q ∈ Icc 1 P, (q : ℝ) / q.totient) ≤ 4 * P)
    (h3 : A3Stmt) : A4Stmt := by
  intro ε A hε hA
  obtain ⟨C, N0, hC⟩ := h3 ε A hε hA
  refine ⟨4 * max C 1, max N0 (Real.exp 1), ?_⟩
  intro N Y k hN hlow hYN hk
  have hNe : Real.exp 1 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hNe
  have hL1 : 1 ≤ Real.log N := (Real.le_log_iff_exp_le (by linarith)).mpr hNe
  have hL : 0 < Real.log N := by linarith
  have hY1 : 1 ≤ Y := (Real.one_le_rpow hN1 (by linarith)).trans hlow
  have hY : 0 ≤ Y := by linarith
  let m := 2 * k
  have hm : 1 ≤ m := by
    have hkR := (Fourier398.window_mem _ _ _).mp hk |>.1
    have hkp : (0 : ℝ) < k := by linarith
    have hkn : 0 < k := by exact_mod_cast hkp
    dsimp [m]
    omega
  let Q : ℝ := Real.log N ^ bigB ε A
  have hQ : 0 < Q := Real.rpow_pos_of_pos hL _
  let P : Finset ℕ := majorQ N ε A
  let M := ppM m N Y
  let F : ℕ → ℂ := fun q => (μ q : ℂ) ^ 2 / (q.totient : ℂ) ^ 2
  let f : ℕ → ℂ := fun q => F q * ramanujanSum q (-(m : ℤ))
  let I : ℕ → ℂ := fun q =>
    ∫ η in xiArc N Y ε A q, firstT N Y η * secondT Y η * phase (-(m : ℝ) * η)
  have hM0 : 0 ≤ M := by unfold M ppM; positivity
  have hM : M ≤ 2 * Y := by
    calc
      _ ≤ ((kRange (N - Y) Y).card : ℝ) := by
        unfold M ppM
        exact_mod_cast card_le_card (s := (Ioo 0 m).filter (ppCond m N Y)) (t := kRange (N - Y) Y) (by
          intro n hn
          rw [Fourier398.window_mem]
          have hc := (mem_filter.mp hn).2
          exact ⟨hc.1, by linarith [hc.2.1]⟩)
      _ ≤ Y + 1 := card_kRange_le hY
      _ ≤ _ := by linarith
  have hqQ {q : ℕ} (hq : q ∈ P) : (q : ℝ) ≤ Q :=
    (Nat.le_floor_iff hQ.le).mp (mem_Icc.mp hq).2
  have ht : (∑ q ∈ P, f q) + ramanujanTail m Q = (S m : ℂ) := by
    have hs : Summable f := hsummable m hm
    rw [← hseries m hm]
    change (∑ q ∈ P, f q) + _ = ∑' q, f q
    rw [← hs.sum_add_tsum_compl (s := P), _root_.tsum_subtype]
    congr 1
    apply tsum_congr
    intro q
    by_cases hq : q = 0
    · simp [hq, hQ.not_gt, f, F, Set.indicator]
    · have hq1 : 1 ≤ q := by omega
      have he : q ∉ P ↔ Q < (q : ℝ) := by
        simp only [P, majorQ, mem_Icc, hq1, true_and, Q, Nat.le_floor_iff hQ.le, not_le]
      simp only [Set.indicator, Set.mem_compl_iff, Finset.mem_coe, he, f, F]
  have hmain : sigma1 N Y ε A m = ∑ q ∈ P, f q * I q := by
    unfold sigma1
    apply sum_congr rfl
    intro q hq
    simp only [f, F, I, ramanujanSum, mul_comm (-(m : ℝ)), Int.cast_neg, Int.cast_natCast]
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro a ha
    ring
  have hdiff : sigma1 N Y ε A m - ((S m * M : ℝ) : ℂ) =
      (∑ q ∈ P, f q * (I q - (M : ℂ))) - ramanujanTail m Q * (M : ℂ) := by
    rw [hmain, Complex.ofReal_mul, ← ht]
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, add_mul]
    ring
  have hph (t : ℝ) : ‖phase t‖ = 1 := Split398aMinor.norm_phase t
  have hcoef (q : ℕ) (hq : q ∈ P) : ‖f q‖ ≤ 1 / (q.totient : ℝ) := by
    have hφ : 0 < (q.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by have := (mem_Icc.mp hq).1; omega)
    have hμ : ‖(μ q : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := q)
    have hc : ‖ramanujanSum q (-(m : ℤ))‖ ≤ (q.totient : ℝ) := by
      unfold ramanujanSum
      calc
        _ ≤ ∑ a ∈ redRes q, ‖phase ((a : ℝ) * ((-(m : ℤ) : ℤ) : ℝ) / q)‖ := norm_sum_le _ _
        _ = _ := by rw [sum_congr rfl (fun a _ => hph _), sum_const, nsmul_eq_mul, mul_one, card_redRes]
    calc
      ‖f q‖ = ‖(μ q : ℂ)‖ ^ 2 / (q.totient : ℝ) ^ 2 * ‖ramanujanSum q (-(m : ℤ))‖ := by
        simp [f, F, norm_pow]
      _ ≤ 1 ^ 2 / (q.totient : ℝ) ^ 2 * (q.totient : ℝ) := by
        gcongr
      _ = _ := by field_simp
  have hW : Real.log N ^ (2 * bigB ε A) = Q ^ 2 := by
    rw [show (2 * bigB ε A) = bigB ε A + bigB ε A by ring, Real.rpow_add hL]
    ring
  have hsum : (∑ q ∈ P, ‖f q * (I q - (M : ℂ))‖) ≤
      4 * max C 1 * (Y / Q) := by
    calc
      _ ≤ ∑ q ∈ P, (max C 1 * Y / Q ^ 2) * ((q : ℝ) / q.totient) := by
        apply sum_le_sum
        intro q hq
        have he := hC N Y q m ((le_max_left _ _).trans hN) hlow hYN hq
        rw [hW] at he
        have hφ : 0 < (q.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (by have := (mem_Icc.mp hq).1; omega)
        have hqr : (q : ℝ) ≤ Q := hqQ hq
        rw [norm_mul]
        calc
          _ ≤ (1 / (q.totient : ℝ)) * (max C 1 * q * Y / Q ^ 2) := by
            apply mul_le_mul (hcoef q hq) _ (norm_nonneg _) (by positivity)
            refine he.trans ?_
            gcongr
            exact le_max_left _ _
          _ = _ := by ring
      _ = (max C 1 * Y / Q ^ 2) * ∑ q ∈ P, ((q : ℝ) / q.totient) := by rw [mul_sum]
      _ ≤ (max C 1 * Y / Q ^ 2) * (4 * Q) := by
        have h₁ := hratio ⌊Q⌋₊
        have h₂ := Nat.floor_le hQ.le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact h₁.trans (by linarith)
      _ = _ := by field_simp
  rw [hdiff]
  change ‖_‖ ≤ 4 * max C 1 * (Y * ‖ramanujanTail m Q‖ + Y * Real.log N ^ (-bigB ε A))
  rw [Real.rpow_neg hL.le]
  calc
    _ ≤ ‖∑ q ∈ P, f q * (I q - (M : ℂ))‖ + ‖ramanujanTail m Q * (M : ℂ)‖ := norm_sub_le _ _
    _ ≤ 4 * max C 1 * (Y / Q) + ‖ramanujanTail m Q‖ * (2 * Y) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM0]
      exact add_le_add ((norm_sum_le _ _).trans hsum) (mul_le_mul_of_nonneg_left hM (norm_nonneg _))
    _ ≤ _ := by
      have hC1 : 1 ≤ max C 1 := le_max_right _ _
      have htail : 0 ≤ Y * ‖ramanujanTail m Q‖ := mul_nonneg hY (norm_nonneg _)
      change _ ≤ 4 * max C 1 * (Y * ‖ramanujanTail m Q‖ + Y * Q⁻¹)
      rw [div_eq_mul_inv]
      nlinarith [mul_nonneg (sub_nonneg.mpr hC1) htail]

/-- LEAF. Perelli and Pintz 1993 page 45, the two displays after the model integral
estimate. Class MEDIUM. This is the exact A4 leaf from A3. -/
theorem a4_sigma1 (h3 : A3Stmt) : A4Stmt :=
  a4_sigma1_of_series singular_series_ramanujan
    (fun m hm => (singular_series_ramanujan_summable m hm).of_norm_bounded (fun _ => le_rfl))
    sum_totient_ratios h3

end LeanLab.Halupczok2012.SingularSeries831
