import LeanLab.KumchevLiu2007.Recut893_SPLIT_SPLIT_leaf_block_square_semiprime_
import LeanLab.KumchevLiu2007.SPLIT_leaf_factor_fourth_moment_principal
import LeanLab.KumchevLiu2007.P09FactorFourthOffdiagLeaves_t387

/-!
Split leaves for `leaf_P09_nonprincipal_factor_fourth_moment_t369` in
`P09NonprincipalOneWidthLeaves_t369.lean`.
Decomposes the fourth moment of the twisted prime factor polynomial on the
enlarged middle band into the diagonal and off-diagonal decomposition, the
diagonal pair-count bound, the elementary small-exponent range `B < 1 / 10`,
and the off-diagonal oscillatory core for `1 / 10 ≤ B`.
AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.KumchevLiu2007.BlockSplit628

open Filter MeasureTheory Set Task556a
open LeanLab.KumchevLiu2007.BlockSplit628.Recut893
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

noncomputable section

private theorem logPolynomial_mean_square_q4w8 (S : Finset ℕ) (c : ℕ → ℂ) (N : ℕ) (hN : 0 < N)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 2) ≤
      2 * (R + N) * (∑ n ∈ S, ‖c n‖ ^ 2) := by
  let A := ∑ n ∈ S, ‖c n‖ ^ 2
  let freq : ℕ → ℝ := fun n => 2 * Real.pi * Real.log n
  let d := 2 * Real.pi / (N : ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hsep (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ S) (hne : m ≠ n) :
      d ≤ |freq m - freq n| := by
    have hspacing := LeanLab.Linnik.HilbertCosecant.log_nat_spacing hN m
      (Finset.mem_Icc.mpr (hS m hm)) n (Finset.mem_Icc.mpr (hS n hn)) hne
    calc
      d = (2 * Real.pi) * (1 / (N : ℝ)) := by dsimp [d]; ring
      _ ≤ (2 * Real.pi) * |Real.log m - Real.log n| :=
        mul_le_mul_of_nonneg_left hspacing (by positivity)
      _ = |freq m - freq n| := by
        dsimp [freq]
        rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
  have hphase (n : ℕ) (t : ℝ) :
      Complex.exp (((freq n * t : ℝ) : ℂ) * Complex.I) = LeanLab.PNTPort.LargeSieve.e (Real.log n * t) := by
    simp only [freq, LeanLab.PNTPort.LargeSieve.e]
    congr 1
    push_cast
    ring
  have hcoef : 2 * Real.pi / d = (N : ℝ) := by
    dsimp [d]
    field_simp [Real.pi_ne_zero]
  have hpos := LeanLab.Linnik.HilbertCosecant.exponential_mean_square S freq hd hsep c R
  have hneg := LeanLab.Linnik.HilbertCosecant.exponential_mean_square S freq hd hsep c (-R)
  simp_rw [hphase, hcoef] at hpos hneg
  change |(∫ t in (0 : ℝ)..R, ‖logPolynomial S c t‖ ^ 2) - R * A| ≤
    (N : ℝ) * A at hpos
  change |(∫ t in (0 : ℝ)..(-R), ‖logPolynomial S c t‖ ^ 2) - (-R) * A| ≤
    (N : ℝ) * A at hneg
  rw [intervalIntegral.integral_symm (a := -R) (b := (0 : ℝ))] at hneg
  have hcont : Continuous (fun t : ℝ => ‖logPolynomial S c t‖ ^ 2) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
    ← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable (-R) 0)
      (hcont.intervalIntegrable 0 R)]
  have h1 := (abs_le.mp hpos).2
  have h2 := (abs_le.mp hneg).1
  change _ ≤ 2 * (R + (N : ℝ)) * A
  linarith

/-- The fourth moment of a logarithmic polynomial over primes at most N with
coefficients of norm at most one is at most four times R plus N squared times
the square of the number of primes. This is the mean value theorem applied to
the square of the polynomial. -/
private theorem prime_fourth_moment_mean_value_q4w8 (S : Finset ℕ) (c : ℕ → ℂ) (N : ℕ)
    (hN : 0 < N) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) (hc : ∀ p ∈ S, ‖c p‖ ≤ 1)
    (R : ℝ) (hR : 0 ≤ R) :
    (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 4) ≤
      4 * (R + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := by
  let Q : Finset (ℕ × ℕ) := S ×ˢ S
  let f : ℕ × ℕ → ℕ := fun x => x.1 * x.2
  let Mset : Finset ℕ := Q.image f
  let b : ℕ → ℂ := fun m => ∑ x ∈ Q.filter (fun x => f x = m), c x.1 * c x.2
  have hQ : ∀ x ∈ Q, x.1 ∈ S ∧ x.2 ∈ S := fun x hx => Finset.mem_product.mp hx
  have hmaps : ∀ x ∈ Q, f x ∈ Mset := fun x hx => Finset.mem_image_of_mem f hx
  have hpoly (t : ℝ) : logPolynomial S c t ^ 2 = logPolynomial Mset b t := by
    have h1 : logPolynomial S c t ^ 2 =
        ∑ x ∈ Q, c x.1 * c x.2 * LeanLab.PNTPort.LargeSieve.e (Real.log (f x) * t) := by
      unfold logPolynomial
      rw [sq, Finset.sum_mul_sum]
      dsimp only [Q]
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).1.ne_zero
      have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (hS r hr).1.ne_zero
      dsimp only [f]
      rw [Nat.cast_mul, Real.log_mul hp0 hr0, add_mul, LeanLab.PNTPort.LargeSieve.e_add]
      ring
    rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps]
    unfold logPolynomial
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [b]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  have hfib (m : ℕ) : (Q.filter (fun x => f x = m)).card ≤ 2 := by
    rcases (Q.filter (fun x => f x = m)).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · simp [h]
    · have hsub : Q.filter (fun y => f y = m) ⊆ {x, x.swap} := by
        intro y hy
        obtain ⟨hxQ, hxm⟩ := Finset.mem_filter.mp hx
        obtain ⟨hyQ, hym⟩ := Finset.mem_filter.mp hy
        have hxy : y.1 * y.2 = x.1 * x.2 := hym.trans hxm.symm
        rcases prime_mul_eq_prime_mul_x4f9 (hS _ (hQ y hyQ).1).1 (hS _ (hQ y hyQ).2).1
            (hS _ (hQ x hxQ).1).1 (hS _ (hQ x hxQ).2).1 hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1 h2))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext h1 h2)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hb (m : ℕ) : ‖b m‖ ^ 2 ≤ 2 * ((Q.filter (fun x => f x = m)).card : ℝ) := by
    set K := Q.filter (fun x => f x = m)
    have hK : (K.card : ℝ) ≤ 2 := by exact_mod_cast hfib m
    have hnorm : ‖b m‖ ≤ K.card := by
      calc ‖b m‖ ≤ ∑ x ∈ K, ‖c x.1 * c x.2‖ := norm_sum_le _ _
        _ ≤ ∑ _x ∈ K, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨h1, h2⟩ := hQ x (Finset.mem_filter.mp hx).1
          rw [norm_mul]
          calc ‖c x.1‖ * ‖c x.2‖ ≤ 1 * 1 :=
                mul_le_mul (hc _ h1) (hc _ h2) (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        _ = K.card := by simp
    calc ‖b m‖ ^ 2 ≤ (K.card : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ 2 * K.card := by nlinarith [Nat.cast_nonneg (α := ℝ) K.card]
  have hsum : ∑ m ∈ Mset, ‖b m‖ ^ 2 ≤ 2 * (S.card : ℝ) ^ 2 := by
    calc ∑ m ∈ Mset, ‖b m‖ ^ 2
        ≤ ∑ m ∈ Mset, 2 * ((Q.filter (fun x => f x = m)).card : ℝ) :=
          Finset.sum_le_sum fun m _ => hb m
      _ = 2 * (Q.card : ℝ) := by
          rw [← Finset.mul_sum, ← Nat.cast_sum, ← Finset.card_eq_sum_card_image]
      _ = 2 * (S.card : ℝ) ^ 2 := by
          dsimp only [Q]
          rw [Finset.card_product]
          push_cast
          ring
  have hM : ∀ m ∈ Mset, 1 ≤ m ∧ m ≤ N * N := by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨h1, h2⟩ := hQ x hx
    exact ⟨Nat.mul_pos (hS _ h1).1.pos (hS _ h2).1.pos, Nat.mul_le_mul (hS _ h1).2 (hS _ h2).2⟩
  have hI : (∫ t in Set.Icc (-R) R, ‖logPolynomial S c t‖ ^ 4) =
      ∫ t in Set.Icc (-R) R, ‖logPolynomial Mset b t‖ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [← hpoly, norm_pow, ← pow_mul]
  rw [hI]
  calc _ ≤ 2 * (R + ((N * N : ℕ) : ℝ)) * ∑ m ∈ Mset, ‖b m‖ ^ 2 :=
        logPolynomial_mean_square_q4w8 Mset b (N * N) (Nat.mul_pos hN hN) hM R hR
    _ ≤ 2 * (R + ((N * N : ℕ) : ℝ)) * (2 * (S.card : ℝ) ^ 2) := by gcongr
    _ = 4 * (R + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2 := by push_cast; ring


/-- Pointwise fourth-moment expansion with the actual squared coefficient
norm on each equal-product pair. -/
theorem p09_factor_fourth_weighted_expansion_t959
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℂ) (t : ℝ) :
    (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
      if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
        (c x.1 * c x.2) * star (c y.1 * c y.2) *
          LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
          star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re =
      ‖logPolynomial S c t‖ ^ 4 -
        ∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then ‖c x.1 * c x.2‖ ^ 2 else 0 := by
  let Q := S ×ˢ S
  let coeff (x : ℕ × ℕ) := c x.1 * c x.2
  let phase (x : ℕ × ℕ) :=
    LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t)
  let term (x : ℕ × ℕ) := coeff x * phase x
  let diagonal (x y : ℕ × ℕ) : ℝ :=
    if x.1 * x.2 = y.1 * y.2 then ‖coeff x‖ ^ 2 else 0
  let off (x y : ℕ × ℕ) :=
    if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
      coeff x * star (coeff y) * phase x * star (phase y)
  have hsq : logPolynomial S c t ^ 2 = ∑ x ∈ Q, term x := by
    dsimp [logPolynomial, Q, term, coeff, phase]
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun r hr => ?_
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).pos.ne'
    have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (hS r hr).pos.ne'
    rw [Nat.cast_mul, Real.log_mul hp0 hr0, add_mul, LeanLab.PNTPort.LargeSieve.e_add]
    ring
  have hnorm (z : ℂ) : ‖z‖ ^ 4 = (z ^ 2 * star (z ^ 2)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      norm_pow]
    ring
  have hphaseNorm (x : ℕ × ℕ) : ‖phase x‖ = 1 :=
    LeanLab.PNTPort.LargeSieve.norm_e _
  have hterm (x y : ℕ × ℕ) (hx : x ∈ Q) (hy : y ∈ Q) :
      (term x * star (term y)).re = diagonal x y + (off x y).re := by
    by_cases hxy : x.1 * x.2 = y.1 * y.2
    · obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hy
      have hcxy : coeff x = coeff y := by
        rcases prime_mul_eq_prime_mul_x4f9 (hS _ hx1) (hS _ hx2)
            (hS _ hy1) (hS _ hy2) hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [coeff, h1, h2]
        · simp only [coeff, h1, h2]
          exact mul_comm _ _
      have hphase : phase x = phase y := by simp only [phase, hxy]
      have htermEq : term x = term y := by simp only [term, hcxy, hphase]
      rw [← htermEq]
      simp only [diagonal, off, hxy, ite_true, Complex.zero_re, add_zero,
        Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      have hnormTerm : ‖term x‖ = ‖coeff x‖ := by
        change ‖coeff x * phase x‖ = ‖coeff x‖
        rw [norm_mul, hphaseNorm, mul_one]
      rw [hnormTerm]
    · simp only [diagonal, off, hxy, ite_false, zero_add]
      unfold term
      rw [star_mul]
      congr 1
      ring
  have hsum : ‖logPolynomial S c t‖ ^ 4 =
      (∑ x ∈ Q, ∑ y ∈ Q, diagonal x y) + (∑ x ∈ Q, ∑ y ∈ Q, off x y).re := by
    rw [hnorm, hsq, star_sum, Finset.sum_mul_sum]
    simp only [Complex.re_sum]
    rw [show (∑ x ∈ Q, ∑ y ∈ Q, (term x * star (term y)).re) =
      ∑ x ∈ Q, ∑ y ∈ Q, (diagonal x y + (off x y).re) from
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x y hx hy]
    simp only [Finset.sum_add_distrib]
  change (∑ x ∈ Q, ∑ y ∈ Q, off x y).re =
    ‖logPolynomial S c t‖ ^ 4 - ∑ x ∈ Q, ∑ y ∈ Q, diagonal x y
  linarith only [hsum]

/-- LEAF. Class EASY. Step 1 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Diagonal and off-diagonal decomposition for the fourth moment of a prime
logarithmic polynomial: for any finite set `S` of primes, any coefficient
function `c` bounded in norm by one on `S`, and any real band endpoints `a`
and `b`, the integral of the fourth power of `logPolynomial S c t` over
`a ≤ |t| ≤ b` is at most the band integral of the diagonal pair count plus
the band integral of the real part of the off-diagonal double exponential sum. -/
theorem leaf_P09_factor_fourth_decompose_t372
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (hc : ∀ p ∈ S, ‖c p‖ ≤ 1) (a b : ℝ) :
    (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b}, ‖logPolynomial S c t‖ ^ 4) ≤
      (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) +
      (∫ t in {t : ℝ | a ≤ |t| ∧ |t| ≤ b},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
            (c x.1 * c x.2) * star (c y.1 * c y.2) *
              LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
              star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) := by
  let Q := S ×ˢ S
  let coeff (x : ℕ × ℕ) := c x.1 * c x.2
  let phase (x : ℕ × ℕ) (t : ℝ) :=
    LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t)
  let off (x y : ℕ × ℕ) (t : ℝ) :=
    if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
      coeff x * star (coeff y) * phase x t * star (phase y t)
  let d : ℝ → ℝ := fun _ => ∑ x ∈ Q, ∑ y ∈ Q,
    if x.1 * x.2 = y.1 * y.2 then 1 else 0
  let o (t : ℝ) : ℝ := (∑ x ∈ Q, ∑ y ∈ Q, off x y t).re
  have hpoint (t : ℝ) : ‖logPolynomial S c t‖ ^ 4 ≤ d t + o t := by
    have hexp : o t = ‖logPolynomial S c t‖ ^ 4 -
        ∑ x ∈ Q, ∑ y ∈ Q,
          if x.1 * x.2 = y.1 * y.2 then ‖coeff x‖ ^ 2 else 0 :=
      p09_factor_fourth_weighted_expansion_t959 S hS c t
    have hdiag : (∑ x ∈ Q, ∑ y ∈ Q,
        if x.1 * x.2 = y.1 * y.2 then ‖coeff x‖ ^ 2 else 0) ≤ d t := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y _ => ?_
      obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
      have hxnorm : ‖coeff x‖ ≤ 1 := by
        change ‖c x.1 * c x.2‖ ≤ 1
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hc _ hx1) (hc _ hx2) (norm_nonneg _) zero_le_one
      split_ifs
      · simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (coeff x)) hxnorm 2
      · exact le_rfl
    linarith only [hexp, hdiag]
  let band : Set ℝ := {t | a ≤ |t| ∧ |t| ≤ b}
  have hmeas : MeasurableSet band := by dsimp [band]; measurability
  have hbox : band ⊆ Set.Icc (-b) b := fun _ ht => Set.mem_Icc.mpr (abs_le.mp ht.2)
  have hpolyCont : Continuous (logPolynomial S c) := by
    unfold logPolynomial
    refine continuous_finsetSum _ fun p _ => ?_
    unfold LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hoffCont (x y : ℕ × ℕ) : Continuous (off x y) := by
    by_cases hxy : x.1 * x.2 = y.1 * y.2
    · simpa only [off, hxy, ite_true] using
        (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
    · simp only [off, hxy, ite_false, coeff, phase, Complex.star_def]
      unfold LeanLab.PNTPort.LargeSieve.e
      fun_prop
  have hoCont : Continuous o := by
    exact Complex.continuous_re.comp
      (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ => hoffCont x y)
  have hpI : IntegrableOn (fun t => ‖logPolynomial S c t‖ ^ 4) band :=
    ((hpolyCont.norm.pow _).integrableOn_Icc (a := -b) (b := b)).mono_set hbox
  have hdI : IntegrableOn d band := continuous_const.integrableOn_Icc.mono_set hbox
  have hoI : IntegrableOn o band := hoCont.integrableOn_Icc.mono_set hbox
  change (∫ t in band, ‖logPolynomial S c t‖ ^ 4) ≤
    (∫ t in band, d t) + (∫ t in band, o t)
  calc
    _ ≤ ∫ t in band, d t + o t :=
      setIntegral_mono_on hpI (hdI.add hoI) hmeas (fun t _ => hpoint t)
    _ = _ := integral_add hdI hoI

/-- LEAF. Class EASY. Step 2 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Diagonal band bound for the prime factor fourth moment: for positive B and
epsilon, the integral over the enlarged frequency band `P ^ 64 / 2 ≤ |t| ≤ 2 * T'`
of the diagonal count of ordered prime pairs in `factorSupport (Real.sqrt Y) z0`
with equal product is at most half of `Y * P ^ (-12 : ℤ)` for all sufficiently
large X. Unique prime factorization bounds the diagonal count by `2 * S.card ^ 2`,
the band measure is at most `4 * T'`, and `Y ^ (7 / 8) * P ^ 8` is eventually
dominated by `Y * P ^ (-12) / 2`. -/
theorem leaf_P09_factor_fourth_diagonal_t372 (B ε : ℝ)
    (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
        (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
          if x.1 * x.2 = y.1 * y.2 then (1 : ℝ) else 0)) ≤
        Y * P ^ (-12 : ℤ) / 2 := by
  have hα : 0 < 7 / 12 + ε / 2 := by linarith
  have hpower : 0 < (7 / 12 + ε / 2) * (1 / 8) := by positivity
  have hgrowth := (isLittleO_log_rpow_rpow_atTop (128 * B) hpower).bound
    (by norm_num : (0 : ℝ) < 1)
  have hPevent : ∀ᶠ X : ℝ in atTop, 2 ≤ Real.log X ^ B :=
    ((tendsto_rpow_atTop hB).comp Real.tendsto_log_atTop).eventually_ge_atTop 2
  filter_upwards [leaf_principal_diagonal_integral (2 * B) ε (by linarith) hε,
    hgrowth, hPevent, eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with X hprincipal hsmall hPeventX hX hL
  dsimp only
  let Y := windowY X ε
  let P := Real.log X ^ B
  let Q := Real.log X ^ (2 * B)
  let T := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let S' := factorSupport (Real.sqrt Y) (Task506b.z0 X (2 * B) ε)
  let diag (F : Finset ℕ) : ℝ :=
    ∑ x ∈ F ×ˢ F, ∑ y ∈ F ×ˢ F, if x.1 * x.2 = y.1 * y.2 then 1 else 0
  let band (p : ℝ) : Set ℝ := {t : ℝ | p ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T}
  have hXpos : 0 < X := by linarith
  have hL0 : 0 ≤ Real.log X := by linarith
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hXpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow hX hα.le
  have hP2 : 2 ≤ P := hPeventX
  have hP1 : 1 ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  have hQ : Q = P ^ 2 := by
    dsimp [Q, P]
    rw [show 2 * B = B * (2 : ℕ) by ring, Real.rpow_mul_natCast hL0]
  have hQpos : 0 < Q := hQ.symm ▸ sq_pos_of_pos hPpos
  have hQt : highCutoff Y Q = T := by
    rw [hQ]
    unfold T highCutoff
    ring
  have hTpos : 0 < T := by
    rw [← hQt]
    unfold highCutoff
    positivity
  have hTpow : T = Y ^ (3 / 8 : ℝ) * Q ^ 2 := by
    rw [← hQt]
    unfold highCutoff
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hYpos.le,
      mul_right_comm (Y ^ (1 / 2 : ℝ)) (Q ^ 2) (Y ^ (-(1 / 8 : ℝ))),
      ← Real.rpow_add hYpos, show (1 / 2 : ℝ) + -(1 / 8) = 3 / 8 by norm_num]
  have hQ64 : Q ^ (64 : ℕ) ≤ Y ^ (1 / 8 : ℝ) := by
    have hcompare := hsmall
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hXpos.le _), one_mul] at hcompare
    have hlog : Q ^ (64 : ℕ) = Real.log X ^ (128 * B : ℝ) := by
      dsimp [Q]
      rw [← Real.rpow_mul_natCast hL0, show 2 * B * (64 : ℕ) = 128 * B by ring]
    have hy : Y ^ (1 / 8 : ℝ) = X ^ ((7 / 12 + ε / 2) * (1 / 8)) := by
      dsimp [Y, windowY]
      rw [Real.rpow_mul hXpos.le]
    rw [hlog, hy]
    exact hcompare
  have hQ1 : 1 ≤ Q := hQ.symm ▸ one_le_pow₀ hP1
  have hleft : Q ^ (64 : ℕ) / 2 ≤ T := calc
    _ ≤ Q ^ (64 : ℕ) := by linarith [pow_nonneg hQpos.le 64]
    _ ≤ Y ^ (1 / 8 : ℝ) := hQ64
    _ ≤ Y ^ (3 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
    _ ≤ T := by
      rw [hTpow]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hQ1)
  have hzpos : 0 < Task506b.z0 X (2 * B) ε := by
    change 0 < Y ^ (1 / 4 : ℝ) * Q ^ (-2 : ℤ)
    positivity
  have hz : Task506b.z0 X (2 * B) ε ≤ Task506b.z0 X B ε := by
    change Y ^ (1 / 4 : ℝ) * Q ^ (-2 : ℤ) ≤ Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [zpow_neg, zpow_ofNat]
    have hPQ : P ≤ Q := by
      rw [hQ]
      simpa only [pow_one] using (pow_le_pow_right₀ hP1 (show (1 : ℕ) ≤ 2 by norm_num))
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hPpos.le hPQ 2)
  have hupper := div_le_div_of_nonneg_left (Real.sqrt_nonneg Y) hzpos hz
  have hsub : S ⊆ S' := by
    intro p hp
    obtain ⟨hrange, hprime, hzlower, hzupper⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      ((Finset.mem_range.mp hrange).trans_le (Nat.succ_le_succ (Nat.floor_mono hupper))),
      hprime, hz.trans hzlower, hzupper.trans hupper⟩
  have hpairs : S ×ˢ S ⊆ S' ×ˢ S' := by
    intro x hx
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hx
    exact Finset.mem_product.mpr ⟨hsub h1, hsub h2⟩
  have hnonneg (F : Finset ℕ) : 0 ≤ diag F := by
    unfold diag
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    split_ifs <;> norm_num
  have hcount : diag S ≤ diag S' := by
    unfold diag
    refine (Finset.sum_le_sum (fun x _ => ?_)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hpairs (fun x _ _ => ?_))
    · exact Finset.sum_le_sum_of_subset_of_nonneg hpairs (fun _ _ _ => by split_ifs <;> norm_num)
    · exact Finset.sum_nonneg fun y _ => by split_ifs <;> norm_num
  have hbox (p : ℝ) : band p ⊆ Set.Icc (-(2 * T)) (2 * T) :=
    fun _ ht => Set.mem_Icc.mpr (abs_le.mp ht.2)
  have hslice : Set.Icc T (2 * T) ⊆ band Q := by
    intro t ht
    have ht0 : 0 ≤ t := hTpos.le.trans ht.1
    change Q ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T
    rw [abs_of_nonneg ht0]
    exact ⟨hleft.trans ht.1, ht.2⟩
  have hvol : (∫ t in Set.Icc T (2 * T), diag S') = diag S' * T := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith : T ≤ 2 * T)]
    ring
  have hsliceI : (∫ t in Set.Icc T (2 * T), diag S') ≤ ∫ t in band Q, diag S' := by
    have hInt : IntegrableOn (fun _ : ℝ => diag S') (band Q) :=
      continuous_const.integrableOn_Icc.mono_set (hbox Q)
    exact setIntegral_mono_set hInt (Eventually.of_forall fun _ => hnonneg S')
      (Eventually.of_forall fun _ ht => hslice ht)
  have hwide : (∫ t in band P, diag S) ≤ diag S * (4 * T) := calc
    _ ≤ ∫ t in Set.Icc (-(2 * T)) (2 * T), diag S :=
      setIntegral_mono_set continuous_const.integrableOn_Icc
        (Eventually.of_forall fun _ => hnonneg S) (Eventually.of_forall fun _ ht => hbox P ht)
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith : -(2 * T) ≤ 2 * T)]
      ring
  change (∫ t in {t : ℝ | Q ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * highCutoff Y Q},
      diag S') ≤ Y * Q ^ (-12 : ℤ) / 2 at hprincipal
  rw [hQt] at hprincipal
  have hfour : (4 : ℝ) ≤ P ^ (12 : ℕ) := calc
    _ = (2 : ℝ) ^ 2 := by norm_num
    _ ≤ P ^ 2 := pow_le_pow_left₀ (by norm_num) hP2 2
    _ ≤ _ := pow_le_pow_right₀ hP1 (by norm_num)
  have hbudget : 4 * (Y * Q ^ (-12 : ℤ) / 2) ≤ Y * P ^ (-12 : ℤ) / 2 := by
    rw [hQ]
    simp only [zpow_neg, zpow_ofNat]
    rw [show (P ^ 2) ^ (12 : ℕ) = (P ^ (12 : ℕ)) ^ 2 by ring]
    have hpow : 0 < P ^ (12 : ℕ) := by positivity
    have hinv : 4 * ((P ^ (12 : ℕ)) ^ 2)⁻¹ ≤ (P ^ (12 : ℕ))⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) hpow]
      simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hfour hpow.le
    calc
      _ = (Y / 2) * (4 * ((P ^ (12 : ℕ)) ^ 2)⁻¹) := by ring
      _ ≤ (Y / 2) * (P ^ (12 : ℕ))⁻¹ := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring
  change (∫ t in band P, diag S) ≤ Y * P ^ (-12 : ℤ) / 2
  calc
    _ ≤ diag S * (4 * T) := hwide
    _ ≤ diag S' * (4 * T) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = 4 * (∫ t in Set.Icc T (2 * T), diag S') := by rw [hvol]; ring
    _ ≤ 4 * (∫ t in band Q, diag S') := mul_le_mul_of_nonneg_left hsliceI (by norm_num)
    _ ≤ 4 * (Y * Q ^ (-12 : ℤ) / 2) := mul_le_mul_of_nonneg_left hprincipal (by norm_num)
    _ ≤ _ := hbudget

/-- LEAF. Class MEDIUM. Step 3 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Small-exponent fourth moment on the enlarged middle band: for `0 < B < 1 / 10`
and positive `ε`, the Chebyshev prime count and the Montgomery-Vaughan mean
value theorem applied to the square of the prime factor polynomial bound the
fourth moment over `P ^ 64 / 2 ≤ |t| ≤ 2 * T'` by `Y * P ^ (-12 : ℤ)` for all
sufficiently large X and every primitive Dirichlet character of modulus `q ≥ 2`
up to `P`. -/
theorem leaf_P09_factor_fourth_small_B_t372 (B ε : ℝ)
    (hB : 0 < B) (hB' : B < 1 / 10) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            ‖logPolynomial (factorSupport (Real.sqrt Y) (Task506b.z0 X B ε))
              (fun p => χ p) t‖ ^ 4) ≤ Y * P ^ (-12 : ℤ) := by

  obtain ⟨M0, hM0⟩ := eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)
  have hθ : 0 < 7 / 12 + ε / 2 := by linarith
  have hgap : 0 < 2 - 20 * B := by linarith
  have hlarge : ∀ᶠ L : ℝ in atTop, (8 * 40 ^ 2 : ℝ) ≤ L ^ (2 - 20 * B) :=
    (tendsto_rpow_atTop hgap).eventually (eventually_ge_atTop _)
  filter_upwards [Real.tendsto_log_atTop.eventually hlarge,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ)),
    (tendsto_rpow_atTop (show 0 < (7 / 12 + ε / 2) * (1 / 8) by positivity)).eventually
      (eventually_ge_atTop (max 2 M0)),
    eventually_gt_atTop (0 : ℝ)] with X hL hL1 hX8 hX0
  intro Y P T' q _hq _hqP χ _hχ
  let L := Real.log X
  have hL0 : 0 < L := by linarith
  have hY : 0 < Y := Real.rpow_pos_of_pos hX0 _
  have hP : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hP1 : 1 ≤ P := Real.one_le_rpow hL1 hB.le
  let E := Y ^ (1 / 8 : ℝ)
  have hE : E = X ^ ((7 / 12 + ε / 2) * (1 / 8)) := (Real.rpow_mul hX0.le _ _).symm
  have hE2 : 2 ≤ E := by rw [hE]; exact (le_max_left _ _).trans hX8
  have hEM0 : M0 ≤ E := by rw [hE]; exact (le_max_right _ _).trans hX8
  have hE0 : 0 < E := by linarith
  have hpow (k : ℕ) : Y ^ ((1 / 8 : ℝ) * k) = E ^ k := Real.rpow_mul_natCast hY.le _ _
  have hY8 : Y = E ^ 8 := by
    rw [← hpow]; norm_num
  have hY4 : Y ^ (1 / 4 : ℝ) = E ^ 2 := by
    rw [← hpow]; norm_num
  have hY2 : Real.sqrt Y = E ^ 4 := by
    rw [Real.sqrt_eq_rpow, ← hpow]; norm_num
  let M := E ^ 2 * P ^ 2
  have hMeq : Real.sqrt Y / Task506b.z0 X B ε = M := by
    change Real.sqrt Y / (Y ^ (1 / 4 : ℝ) * P ^ (-2 : ℤ)) = M
    rw [hY2, hY4, zpow_neg, zpow_ofNat]
    dsimp only [M]
    field_simp
  have hTeq : T' = E ^ 3 * P ^ 4 := by
    change highCutoff Y P * P ^ 2 = _
    unfold highCutoff
    rw [hY2, show Y ^ (1 / 8 : ℝ) = E from rfl]
    field_simp [hE0.ne']
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP1
  have hME : E ≤ M := by
    dsimp only [M]
    nlinarith
  have hM0' : 0 < M := by linarith
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let N := ⌊M⌋₊
  have hN : 0 < N := Nat.floor_pos.mpr (by linarith)
  have hNM : (N : ℝ) ≤ M := Nat.floor_le hM0'.le
  have hSsub : S ⊆ Nat.primesLE N := by
    intro p hp
    dsimp only [S, factorSupport] at hp
    rw [hMeq] at hp
    obtain ⟨hr, hpr, _⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), hpr⟩
  have hS : ∀ p ∈ S, p.Prime ∧ p ≤ N := fun p hp => (Nat.mem_primesLE.mp (hSsub hp)).symm
  have hlogM : L / 8 ≤ Real.log M := by
    have hlogY : Real.log Y = (7 / 12 + ε / 2) * L := Real.log_rpow hX0 _
    have hlogE : Real.log E = 1 / 8 * Real.log Y := Real.log_rpow hY _
    have hlogP : 0 ≤ Real.log P := Real.log_nonneg hP1
    dsimp only [M]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hlogE, hlogY]
    push_cast
    nlinarith
  have hcard : (S.card : ℝ) ≤ 40 * M / L := by
    have h1 : (S.card : ℝ) ≤ Nat.primeCounting N := by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast Finset.card_le_card hSsub
    have h2 := hM0 M (hEM0.trans hME)
    have hlog4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      linarith
    have hlogMpos : 0 < Real.log M := by linarith
    calc (S.card : ℝ) ≤ (Real.log 4 + 1) * M / Real.log M := h1.trans h2
      _ ≤ 4 * M / Real.log M := by gcongr; linarith
      _ ≤ 4 * M / (L / 8) := by gcongr
      _ ≤ 40 * M / L := by
        rw [div_div_eq_mul_div]
        apply div_le_div_of_nonneg_right _ hL0.le
        linarith
  have hT0 : 0 ≤ T' := by rw [hTeq]; positivity
  have hcont : Continuous (fun t : ℝ => ‖logPolynomial S (fun p => χ p) t‖ ^ 4) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hband : (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
      ‖logPolynomial S (fun p => χ p) t‖ ^ 4) ≤
      ∫ t in Set.Icc (-(2 * T')) (2 * T'), ‖logPolynomial S (fun p => χ p) t‖ ^ 4 :=
    setIntegral_mono_set hcont.integrableOn_Icc
      (Eventually.of_forall fun t => by positivity)
      (Eventually.of_forall fun t ht => abs_le.mp ht.2)
  have hmv := prime_fourth_moment_mean_value_q4w8 S (fun p => χ p) N hN hS
    (fun p _ => χ.norm_le_one _) (2 * T') (by positivity)
  have hM2 : M ^ 2 = E ^ 4 * P ^ 4 := by dsimp only [M]; ring
  have hlen : 2 * T' + (N : ℝ) ^ 2 ≤ 2 * M ^ 2 := by
    have hN2 : (N : ℝ) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hNM 2
    have hT2 : 2 * T' ≤ M ^ 2 := by
      rw [hTeq, hM2]
      calc 2 * (E ^ 3 * P ^ 4) = (2 * E ^ 3) * P ^ 4 := by ring
        _ ≤ E ^ 4 * P ^ 4 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc 2 * E ^ 3 ≤ E * E ^ 3 := mul_le_mul_of_nonneg_right hE2 (by positivity)
            _ = E ^ 4 := by ring
    linarith
  have hP20 : P ^ 20 = L ^ (20 * B) := by
    change (L ^ B) ^ 20 = _
    rw [← Real.rpow_mul_natCast hL0.le]
    congr 1
    push_cast
    ring
  have hbudget : 8 * 40 ^ 2 * P ^ 20 ≤ L ^ 2 := by
    calc 8 * 40 ^ 2 * P ^ 20 ≤ L ^ (2 - 20 * B) * P ^ 20 := by gcongr
      _ = L ^ 2 := by
        rw [hP20, ← Real.rpow_add hL0, sub_add_cancel, Real.rpow_two]
  refine hband.trans (hmv.trans ?_)
  calc 4 * (2 * T' + (N : ℝ) ^ 2) * (S.card : ℝ) ^ 2
      ≤ 4 * (2 * M ^ 2) * (40 * M / L) ^ 2 := by gcongr
    _ = 8 * 40 ^ 2 * P ^ 8 * Y / L ^ 2 := by
      rw [hY8]; dsimp only [M]; ring
    _ ≤ Y * P ^ (-12 : ℤ) := by
      rw [zpow_neg, zpow_ofNat, ← div_eq_mul_inv Y, div_le_div_iff₀ (by positivity) (by positivity)]
      have : 8 * 40 ^ 2 * P ^ 8 * Y * P ^ 12 = (8 * 40 ^ 2 * P ^ 20) * Y := by ring
      rw [this, mul_comm Y]
      gcongr


/-- At and above the small-exponent threshold, the elementary
fourth-moment budget exceeds the required logarithm bound. -/
theorem p09_fourth_mean_value_budget_lt_t959
    (L B C : ℝ) (hL : 1 ≤ L) (hB : 1 / 10 ≤ B) (hC : 1 < C) :
    L ^ (2 : ℕ) < C * (L ^ B) ^ (20 : ℕ) := by
  have hLpos : 0 < L := by linarith
  rw [← Real.rpow_mul_natCast hLpos.le]
  have hpow : L ^ (2 : ℕ) ≤ L ^ (B * (20 : ℕ)) := by
    rw [← Real.rpow_two]
    apply Real.rpow_le_rpow_of_exponent_le hL
    push_cast
    linarith
  have hstrict : L ^ (2 : ℕ) < C * L ^ (2 : ℕ) := by
    nlinarith only [mul_pos (sub_pos.mpr hC) (sq_pos_of_pos hLpos)]
  exact hstrict.trans_le (mul_le_mul_of_nonneg_left hpow (by linarith))

/-- CONDITIONAL on `leaf_P09_offdiag_le_fourth_moment_t387`,
`leaf_P09_fourth_small_values_t387`, `leaf_P09_fourth_intermediate_values_t387`
and `leaf_P09_factor_poly_sup_bound_t387`.
LEAF. Class MEDIUM. Step 4 of `leaf_P09_nonprincipal_factor_fourth_moment_t369`.
Off-diagonal oscillatory fourth-moment bound for `1 / 10 ≤ B`: for positive `ε`
at most `7 / 18`, every conductor `q` from `2` to `P`, and every primitive
Dirichlet character `χ` modulo `q`, the band integral over
`P ^ 64 / 2 ≤ |t| ≤ 2 * T'` of the real part of the off-diagonal double
exponential sum for `factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)` is at
most `Y * P ^ (-12 : ℤ) / 2` for all sufficiently large X. -/
theorem leaf_P09_factor_fourth_offdiag_t372 (B ε : ℝ)
    (hB : 1 / 10 ≤ B) (hε : 0 < ε) (hε' : ε ≤ 7 / 18) :
    ∀ᶠ X : ℝ in atTop, let Y := windowY X ε
      let P := Real.log X ^ B
      let T' := highCutoff Y P * P ^ 2
      let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
      ∀ (q : ℕ), 2 ≤ q → (q : ℝ) ≤ P →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          (∫ t in {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'},
            (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
              if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
                (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
                  LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
                  star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re) ≤
            Y * P ^ (-12 : ℤ) / 2 := by
  filter_upwards [leaf_P09_fourth_small_values_t387 B ε hB hε hε',
    leaf_P09_fourth_intermediate_values_t387 B ε hB hε hε',
    leaf_P09_factor_poly_sup_bound_t387 B ε hB hε hε'] with X hsmall hmid hsup
  dsimp only at hsmall hmid hsup ⊢
  intro q hq hqP χ hχ
  let Y := windowY X ε
  let P := Real.log X ^ B
  let T' := highCutoff Y P * P ^ 2
  let S := factorSupport (Real.sqrt Y) (Task506b.z0 X B ε)
  let V := Y ^ (3 / 16 : ℝ) * P ^ (-10 : ℤ)
  let W := Y ^ (1 / 4 : ℝ) * P ^ (-40 : ℤ)
  let f : ℝ → ℝ := fun t => ‖logPolynomial S (fun p => χ p) t‖
  let band : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T'}
  let smallSet : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T' ∧ f t ≤ V}
  let midSet : Set ℝ := {t : ℝ | P ^ (64 : ℕ) / 2 ≤ |t| ∧ |t| ≤ 2 * T' ∧ V < f t ∧ f t ≤ W}
  have hS : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hred := leaf_P09_offdiag_le_fourth_moment_t387 S hS q χ (P ^ (64 : ℕ) / 2) (2 * T')
  have hpolyCont : Continuous (fun t : ℝ => logPolynomial S (fun p => χ p) t) := by
    unfold logPolynomial LeanLab.PNTPort.LargeSieve.e
    fun_prop
  have hfCont : Continuous f := hpolyCont.norm
  have hf4Cont : Continuous (fun t : ℝ => f t ^ 4) := hfCont.pow 4
  have hbandMeas : MeasurableSet band := by
    dsimp only [band]
    measurability
  have hmidMeas : MeasurableSet midSet := by
    have hEq : midSet = band ∩ (f ⁻¹' Set.Ioc V W) := by
      ext t
      simp only [midSet, band, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioc,
        Set.mem_ofPred_eq, and_assoc]
    rw [hEq]
    exact hbandMeas.inter (measurableSet_Ioc.preimage hfCont.measurable)
  have hdisj : Disjoint smallSet midSet := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    linarith [ht1.2.2, ht2.2.2.1]
  have hunion : band = smallSet ∪ midSet := by
    ext t
    simp only [band, smallSet, midSet, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hW : f t ≤ W := hsup q hq hqP χ hχ t h1 h2
      rcases le_or_gt (f t) V with hle | hgt
      · exact Or.inl ⟨h1, h2, hle⟩
      · exact Or.inr ⟨h1, h2, hgt, hW⟩
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _, _⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
  have hbox : band ⊆ Set.Icc (-(2 * T')) (2 * T') :=
    fun _ ht => Set.mem_Icc.mpr (abs_le.mp ht.2)
  have hbandInt : IntegrableOn (fun t : ℝ => f t ^ 4) band :=
    (hf4Cont.integrableOn_Icc (a := -(2 * T')) (b := 2 * T')).mono_set hbox
  have hsmallInt : IntegrableOn (fun t : ℝ => f t ^ 4) smallSet :=
    hbandInt.mono_set (fun _ ht => ⟨ht.1, ht.2.1⟩)
  have hmidInt : IntegrableOn (fun t : ℝ => f t ^ 4) midSet :=
    hbandInt.mono_set (fun _ ht => ⟨ht.1, ht.2.1⟩)
  have hsplit : (∫ t in band, f t ^ 4) =
      (∫ t in smallSet, f t ^ 4) + (∫ t in midSet, f t ^ 4) := by
    rw [hunion]
    exact setIntegral_union hdisj hmidMeas hsmallInt hmidInt
  have h1 : (∫ t in smallSet, f t ^ 4) ≤ Y * P ^ (-12 : ℤ) / 4 :=
    hsmall q hq hqP χ hχ
  have h2 : (∫ t in midSet, f t ^ 4) ≤ Y * P ^ (-12 : ℤ) / 4 :=
    hmid q hq hqP χ hχ
  calc
    (∫ t in band,
      (∑ x ∈ S ×ˢ S, ∑ y ∈ S ×ˢ S,
        if x.1 * x.2 = y.1 * y.2 then (0 : ℂ) else
          (χ x.1 * χ x.2) * star (χ y.1 * χ y.2) *
            LeanLab.PNTPort.LargeSieve.e (Real.log ((x.1 * x.2 : ℕ) : ℝ) * t) *
            star (LeanLab.PNTPort.LargeSieve.e (Real.log ((y.1 * y.2 : ℕ) : ℝ) * t))).re)
        ≤ ∫ t in band, f t ^ 4 := hred
    _ = (∫ t in smallSet, f t ^ 4) + (∫ t in midSet, f t ^ 4) := hsplit
    _ ≤ Y * P ^ (-12 : ℤ) / 4 + Y * P ^ (-12 : ℤ) / 4 := add_le_add h1 h2
    _ = Y * P ^ (-12 : ℤ) / 2 := by ring

end

end LeanLab.KumchevLiu2007.BlockSplit628
