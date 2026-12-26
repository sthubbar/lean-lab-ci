/-
P0069 pages 11 and 12, Lemma 1 display 3.4.
The finite row estimate specializes Montgomery page 64 Lemma 8.1.
The proof establishes the tapered analytic estimate and keeps the short time scale explicit.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp492b
import LeanLab.BHP1997.CriticalLine605
import LeanLab.BHP1997.Decomp492a
import LeanLab.BHP1997.Decomp513b
import LeanLab.BHP1997.Gallagher605
import LeanLab.BHP1997.Decomp530a
import LeanLab.BHP1997.Decomp488a
import LeanLab.PerelliPintz1992.DivisorBound
import LeanLab.Linnik.ExplicitFormula.Kernel

namespace LeanLab.BHP1997.SplitDecomp513a829

open Classical Complex Finset
open scoped ComplexConjugate

/-- LEAF. Class MEDIUM. P0069 page 12, Montgomery page 64 Lemma 8.1 and Huxley
page 165 display 2.5. A bound on each absolute Gram row gives the square mean. -/
theorem halasz_montgomery_of_row_sum {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (S : Finset ι) (x : E) (y : ι → E) {M : ℝ}
    (hM : 0 ≤ M) (hrow : ∀ r ∈ S, ∑ s ∈ S, ‖inner ℂ (y r) (y s)‖ ≤ M) :
    ∑ r ∈ S, ‖inner ℂ x (y r)‖ ^ 2 ≤ M * ‖x‖ ^ 2 := by
  let c (r : ι) := inner ℂ (y r) x
  let w := ∑ r ∈ S, c r • y r
  let A := ∑ r ∈ S, ‖c r‖ ^ 2
  let k (r s : ι) := ‖inner ℂ (y r) (y s)‖
  have hsym (r s : ι) : k r s = k s r := by
    change ‖inner ℂ (y r) (y s)‖ = ‖inner ℂ (y s) (y r)‖
    rw [← inner_conj_symm (𝕜 := ℂ) (y r) (y s), RCLike.norm_conj]
  have hsingle (r s : ι) :
      ‖conj (c r) * (c s * inner ℂ (y r) (y s))‖ ≤
        (‖c r‖ ^ 2 * k r s + ‖c s‖ ^ 2 * k s r) / 2 := by
    rw [← hsym r s, norm_mul, norm_conj, norm_mul]
    change ‖c r‖ * (‖c s‖ * k r s) ≤ _
    rw [← mul_assoc, ← add_mul, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (‖c r‖ - ‖c s‖)])
      (norm_nonneg _)
  have hhalf : ∑ r ∈ S, ∑ s ∈ S, (‖c r‖ ^ 2 * k r s + ‖c s‖ ^ 2 * k s r) / 2 =
      ∑ r ∈ S, ‖c r‖ ^ 2 * ∑ s ∈ S, k r s := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun r s => ‖c s‖ ^ 2 * k s r)]
    simp only [← Finset.mul_sum]
    ring
  have hw : ‖w‖ ^ 2 ≤ M * A := by
    calc
      ‖w‖ ^ 2 = (∑ r ∈ S, ∑ s ∈ S,
          conj (c r) * (c s * inner ℂ (y r) (y s))).re := by
        rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
        change (inner ℂ w w).re = _
        congr 1
        simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r _
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ ≤ ‖∑ r ∈ S, ∑ s ∈ S, conj (c r) * (c s * inner ℂ (y r) (y s))‖ :=
        re_le_norm _
      _ ≤ ∑ r ∈ S, ∑ s ∈ S, ‖conj (c r) * (c s * inner ℂ (y r) (y s))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => norm_sum_le _ _)
      _ ≤ ∑ r ∈ S, ∑ s ∈ S, (‖c r‖ ^ 2 * k r s + ‖c s‖ ^ 2 * k s r) / 2 :=
        Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hsingle r s
      _ = ∑ r ∈ S, ‖c r‖ ^ 2 * ∑ s ∈ S, k r s := hhalf
      _ ≤ ∑ r ∈ S, ‖c r‖ ^ 2 * M :=
        Finset.sum_le_sum fun r hr => mul_le_mul_of_nonneg_left (hrow r hr) (sq_nonneg _)
      _ = M * A := by rw [← Finset.sum_mul, mul_comm]
  have hval : inner ℂ x w = (A : ℂ) := by
    simp only [w, inner_sum, inner_smul_right, A, ofReal_sum, ofReal_pow]
    apply Finset.sum_congr rfl
    intro r _
    rw [← inner_conj_symm (𝕜 := ℂ) x (y r)]
    change c r * conj (c r) = (‖c r‖ : ℂ) ^ 2
    rw [Complex.mul_conj, ← Complex.sq_norm, ofReal_pow]
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hA : A ≤ M * ‖x‖ ^ 2 := by
    rcases eq_or_lt_of_le hA0 with hzero | hpos
    · rw [← hzero]
      exact mul_nonneg hM (sq_nonneg _)
    · have hcs := norm_inner_le_norm (𝕜 := ℂ) x w
      rw [hval, norm_real, Real.norm_eq_abs, abs_of_nonneg hA0] at hcs
      have hsq := pow_le_pow_left₀ hA0 hcs 2
      rw [mul_pow] at hsq
      have hm := mul_le_mul_of_nonneg_left hw (sq_nonneg ‖x‖)
      exact (mul_le_mul_iff_right₀ hpos).mp (by nlinarith only [hsq, hm])
  convert hA using 1
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  rw [← inner_conj_symm (𝕜 := ℂ) x (y r), RCLike.norm_conj]

/-- LEAF. Class MEDIUM. Montgomery page 64 display 8.2 and page 68 taper.
Nonnegative weights may taper below one outside the support of the coefficients.
The square mean is bounded by the weighted Gram row bound times the coefficient energy. -/
theorem weighted_square_sum_of_row {ι ν : Type*} [Fintype ν]
    (S : Finset ι) (a : ν → ℂ) (f : ι → ν → ℂ) (b : ν → ℝ)
    (hb : ∀ n, 0 ≤ b n) (ha : ∀ n, a n ≠ 0 → 1 ≤ b n) {M : ℝ} (hM : 0 ≤ M)
    (hrow : ∀ r ∈ S, ∑ s ∈ S, ‖∑ n, (b n : ℂ) * conj (f r n) * f s n‖ ≤ M) :
    (∑ r ∈ S, ‖∑ n, a n * f r n‖ ^ 2) ≤ M * ∑ n, ‖a n‖ ^ 2 := by
  let x : EuclideanSpace ℂ ν :=
    WithLp.toLp 2 (fun n => conj (a n) / (Real.sqrt (b n) : ℂ))
  let y : ι → EuclideanSpace ℂ ν := fun r =>
    WithLp.toLp 2 (fun n => (Real.sqrt (b n) : ℂ) * f r n)
  have heval (r : ι) : inner ℂ x (y r) = ∑ n, a n * f r n := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro n _
    simp only [x, y, RCLike.inner_apply, map_div₀, conj_conj, conj_ofReal]
    by_cases hz : a n = 0
    · simp [hz]
    · have h := (Real.sqrt_pos.mpr (zero_lt_one.trans_le (ha n hz))).ne'
      have hs : (Real.sqrt (b n) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
      field_simp
  have hgram (r s : ι) : inner ℂ (y r) (y s) =
      ∑ n, (b n : ℂ) * conj (f r n) * f s n := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro n _
    simp only [y, RCLike.inner_apply, map_mul, conj_ofReal]
    have hsq : (Real.sqrt (b n) : ℂ) ^ 2 = (b n : ℂ) := by
      exact_mod_cast Real.sq_sqrt (hb n)
    calc
      _ = (Real.sqrt (b n) : ℂ) ^ 2 * conj (f r n) * f s n := by ring
      _ = _ := by rw [hsq]
  have henergy : ‖x‖ ^ 2 ≤ ∑ n, ‖a n‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro n _
    simp only [x, norm_div, norm_conj, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt (hb n)]
    by_cases hz : a n = 0
    · simp [hz]
    · exact div_le_self (sq_nonneg _) (ha n hz)
  have h := halasz_montgomery_of_row_sum S x y hM (by simpa only [hgram] using hrow)
  simp_rw [heval] at h
  exact h.trans (mul_le_mul_of_nonneg_left henergy hM)

/-- Montgomery page 157 display II.1 on the imaginary axis. The finite sum has
the linear taper used on page 68 in the proof of display 8.8. -/
noncomputable def tapered_character_sum {q : ℕ} (N : ℕ)
    (χ : DirichletCharacter ℂ q) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((1 - (n : ℝ) / N : ℝ) : ℂ) * χ (n : ZMod q) *
    Complex.exp (-((Real.log n * t : ℝ) : ℂ) * Complex.I)

/-- LEAF. Class MEDIUM. P0069 page 12 and Montgomery page 68, the taper
specialization of the square mean in Lemma 8.1. -/
theorem tapered_square_sum_of_row {q N : ℕ} [NeZero q]
    (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ) {c1 c2 F M : ℝ}
    (hlo : 0 < c1 * F) (hN : 0 < N) (hNF : ⌊c2 * F⌋₊ ≤ N) (hM : 0 ≤ M)
    (hrow : ∀ p ∈ S, ∑ r ∈ S,
      ‖tapered_character_sum (2 * N) (p.2⁻¹ * r.2) (r.1 - p.1)‖ ≤ M) :
    (∑ p ∈ S, ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖ ^ 2) ≤
      (2 * M) * MeanSquareC165.energy a c1 c2 F := by
  classical
  let A := (Finset.range (⌊c2 * F⌋₊ + 1)).filter
    (fun n : ℕ => c1 * F < n ∧ (n : ℝ) < c2 * F)
  let U := Finset.Icc 1 (2 * N)
  let z (n : ℕ) : ℂ := if n ∈ A then a n / (n : ℂ) ^ (1 / 2 : ℂ) else 0
  let θ (t : ℝ) (n : ℕ) : ℂ := Complex.exp (-((Real.log n * t : ℝ) : ℂ) * Complex.I)
  let f (p : ℝ × DirichletCharacter ℂ q) (n : ℕ) := p.2 (n : ZMod q) * θ p.1 n
  let b (n : ℕ) := 2 * (1 - (n : ℝ) / (2 * N : ℕ))
  have hA (n : ℕ) (hn : n ∈ A) : 0 < (n : ℝ) ∧ n ≤ N := by
    obtain ⟨hr, hlo', _⟩ := mem_filter.mp hn
    exact ⟨hlo.trans hlo', (Nat.le_of_lt_succ (mem_range.mp hr)).trans hNF⟩
  have hsub : A ⊆ U := by
    intro n hn
    have hn0 : 0 < n := by exact_mod_cast (hA n hn).1
    exact mem_Icc.mpr ⟨by omega, (hA n hn).2.trans (by omega)⟩
  have hden : 0 < ((2 * N : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * N by omega)
  have hb (n : U) : 0 ≤ b n := by
    have hn : (n : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
      exact_mod_cast (mem_Icc.mp n.property).2
    dsimp [b]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr ((div_le_one hden).mpr hn))
  have hsupport (n : U) (hn : z n ≠ 0) : 1 ≤ b n := by
    have hnA : (n : ℕ) ∈ A := by
      by_contra hnA
      exact hn (by simp [z, hnA])
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast (hA n hnA).2
    have h := (div_le_iff₀ hden).mpr (show (n : ℝ) ≤ 1 / 2 * ((2 * N : ℕ) : ℝ) by
      push_cast
      linarith)
    dsimp [b]
    linarith
  have hpoly (p : ℝ × DirichletCharacter ℂ q) :
      ∑ n : U, z n * f p n = Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1) := by
    rw [Finset.sum_coe_sort U (fun n : ℕ => z n * f p n), ← Finset.sum_subset hsub
      (by intro n _ hn; simp [z, hn])]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [z, hn, ↓reduceIte, f, θ, ← mul_assoc]
    exact Decomp513a.critical_line_term n (hA n hn).1 (a n) (p.2 (n : ZMod q)) p.1
  have henergy : ∑ n : U, ‖z n‖ ^ 2 = MeanSquareC165.energy a c1 c2 F := by
    rw [Finset.sum_coe_sort U (fun n : ℕ => ‖z n‖ ^ 2), ← Finset.sum_subset hsub
      (by intro n _ hn; simp [z, hn])]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [z, hn, ↓reduceIte]
    exact Decomp513a.critical_line_coefficient_norm_sq n (hA n hn).1 (a n)
  have hphase (p r n) : conj (θ p n) * θ r n = θ (r - p) n := by
    simp only [θ, ← Complex.exp_conj, map_neg, map_mul, conj_ofReal, conj_I,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hgram (p r : ℝ × DirichletCharacter ℂ q) :
      ∑ n : U, (b n : ℂ) * conj (f p n) * f r n =
        2 * tapered_character_sum (2 * N) (p.2⁻¹ * r.2) (r.1 - p.1) := by
    rw [Finset.sum_coe_sort U (fun n : ℕ => (b n : ℂ) * conj (f p n) * f r n),
      tapered_character_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    have hchar : conj (p.2 (n : ZMod q)) = p.2⁻¹ (n : ZMod q) := MulChar.star_apply' _ _
    simp only [b, f, Complex.ofReal_mul, Complex.ofReal_ofNat, map_mul, hchar, MulChar.mul_apply]
    have hθ : Complex.exp (-(↑(Real.log n) * ↑(r.1 - p.1)) * Complex.I) =
        θ (r.1 - p.1) n := by simp [θ]
    rw [hθ, ← hphase]
    ring
  have h := weighted_square_sum_of_row S (fun n : U => z n)
    (fun p (n : U) => f p n) (fun n : U => b n) hb hsupport
    (show 0 ≤ 2 * M by positivity) (by
      intro p hp
      simp only [hgram, norm_mul, Complex.norm_ofNat, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow p hp) (by norm_num))
  simpa only [hpoly, henergy] using h

/-- LEAF. Class MEDIUM. Montgomery page 68 after display 8.17.
Within a single character fiber the sum of the principal pole decay is uniformly bounded. -/
theorem principal_gram_row_decay :
    ∃ J : ℝ, 0 < J ∧ ∀ {q : ℕ} (S : Finset (ℝ × DirichletCharacter ℂ q)),
      Thm4.WellSpaced S → ∀ p : ℝ × DirichletCharacter ℂ q,
      (∑ r ∈ S, if p.2 = r.2 then 1 / (|r.1 - p.1| + 2) ^ 2 else 0) ≤ J := by
  classical
  let b (j : ℤ) := 1 / |(j : ℝ) + 1 / 2| ^ (2 : ℕ)
  have hs : Summable b := by
    simpa only [b, Real.rpow_two] using
      (Real.summable_one_div_int_add_rpow (1 / 2) 2).mpr (by norm_num)
  have hb (j : ℤ) : 0 ≤ b j := by dsimp [b]; positivity
  have htotal : 0 ≤ ∑' j : ℤ, b j := tsum_nonneg hb
  refine ⟨1 + ∑' j : ℤ, b j, add_pos_of_pos_of_nonneg zero_lt_one htotal, ?_⟩
  intro q S hS p
  let A := S.filter (fun r => p.2 = r.2)
  let j (r : ℝ × DirichletCharacter ℂ q) := ⌊r.1 - p.1⌋
  have hj (r : ℝ × DirichletCharacter ℂ q) :
      |(j r : ℝ) + 1 / 2| ≤ |r.1 - p.1| + 2 := by
    have hlo := Int.floor_le (r.1 - p.1)
    have hhi := Int.lt_floor_add_one (r.1 - p.1)
    change (j r : ℝ) ≤ _ at hlo
    change _ < (j r : ℝ) + 1 at hhi
    exact abs_le.mpr ⟨by linarith [neg_abs_le (r.1 - p.1)],
      by linarith [le_abs_self (r.1 - p.1)]⟩
  have hinj : Set.InjOn j A := by
    intro r hr s hs' hjrs
    have hr' := Finset.mem_filter.mp hr
    have hs'' := Finset.mem_filter.mp hs'
    by_contra hrs
    have h := hS r hr'.1 s hs''.1 hrs (hr'.2.symm.trans hs''.2)
    have hrlo : (j r : ℝ) ≤ r.1 - p.1 := Int.floor_le _
    have hrhi : r.1 - p.1 < (j r : ℝ) + 1 := Int.lt_floor_add_one _
    have hslo : (j s : ℝ) ≤ s.1 - p.1 := Int.floor_le _
    have hshi : s.1 - p.1 < (j s : ℝ) + 1 := Int.lt_floor_add_one _
    rw [← hjrs] at hslo hshi
    have hclose : |r.1 - s.1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    exact (not_lt_of_ge h) hclose
  have hpos (k : ℤ) : 0 < |(k : ℝ) + 1 / 2| := by
    apply abs_pos.mpr
    intro hz
    have hh : (2 * k + 1 : ℤ) = 0 := by
      exact_mod_cast (show 2 * (k : ℝ) + 1 = 0 by linarith)
    omega
  rw [← Finset.sum_filter]
  change ∑ r ∈ A, 1 / (|r.1 - p.1| + 2) ^ 2 ≤ _
  calc
    _ ≤ ∑ r ∈ A, b (j r) := by
      apply Finset.sum_le_sum
      intro r _
      apply one_div_le_one_div_of_le (sq_pos_of_pos (hpos (j r)))
      exact pow_le_pow_left₀ (abs_nonneg _) (hj r) 2
    _ = ∑ k ∈ A.image j, b k := (Finset.sum_image hinj).symm
    _ ≤ ∑' k : ℤ, b k := hs.sum_le_tsum _ (fun k _ => hb k)
    _ ≤ _ := by linarith


/-- LEAF. Class EASY. P0069 page 12 and Montgomery page 68 display 8.17.
The local square mean with only the square root of qH and no additive scale
fails on arbitrarily short intervals with several characters at one height. -/
theorem local_square_mean_without_time_floor_false (K : ℝ) :
    ∃ (q : ℕ) (x H : ℝ) (S : Finset (ℝ × DirichletCharacter ℂ q)),
      12 ≤ x ∧ 1 ≤ q ∧ (q : ℝ) ≤ x ∧ 0 < H ∧ Thm4.WellSpaced S ∧ (∀ p ∈ S, 0 ≤ p.1 ∧ p.1 < H) ∧
      K * (2 + (S.card : ℝ) * (Real.sqrt ((q : ℝ) * H) * Real.log x)) <
        ∑ p ∈ S, ‖Thm4.dirPoly (fun n => if n = 1 then (1 : ℂ) else 0)
          (1 / 4) 1 2 p.2 (Thm4.half p.1)‖ ^ 2 := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * |K| + 2)
  obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes n
  let : NeZero q := ⟨hq.ne_zero⟩
  let S : Finset (ℝ × DirichletCharacter ℂ q) :=
    Finset.univ.image (fun χ : DirichletCharacter ℂ q => ((0 : ℝ), χ))
  have hcard : S.card = q - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_univ,
      ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_prime hq]
  let R : ℝ := S.card
  have hqn' : (n : ℝ) ≤ q := by exact_mod_cast hqn
  have hR : 3 * |K| + 1 < R := by
    change _ < (S.card : ℝ)
    rw [hcard, Nat.cast_sub hq.one_lt.le, Nat.cast_one]
    linarith
  have hR0 : 0 < R := by linarith [abs_nonneg K]
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  let x : ℝ := q + 12
  have hx : 12 ≤ x := by dsimp [x]; linarith
  have hqx : (q : ℝ) ≤ x := by dsimp [x]; linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  let H := 1 / ((q : ℝ) * (R * Real.log x) ^ 2)
  have hH : 0 < H := by dsimp [H]; positivity
  have htime (p : ℝ × DirichletCharacter ℂ q) (hp : p ∈ S) : p.1 = 0 := by
    obtain ⟨χ, _, rfl⟩ := Finset.mem_image.mp hp
    rfl
  refine ⟨q, x, H, S, hx, hq.one_lt.le, hqx, hH, ?_, ?_, ?_⟩
  · intro p hp r hr hne heq
    exact (hne (Prod.ext ((htime p hp).trans (htime r hr).symm) heq)).elim
  · intro p hp
    rw [htime p hp]
    exact ⟨le_rfl, hH⟩
  · have hphase (χ : DirichletCharacter ℂ q) (t : ℝ) :
        Thm4.dirPoly (fun n => if n = 1 then (1 : ℂ) else 0)
          (1 / 4) 1 2 χ (Thm4.half t) = 1 := by
      have hset : (Finset.range (⌊(1 : ℝ) * 2⌋₊ + 1)).filter
          (fun n : ℕ => (1 / 4 : ℝ) * 2 < n ∧ (n : ℝ) < 1 * 2) = {1} := by
        ext m
        simp only [mem_filter, mem_range, mem_singleton]
        norm_num
        constructor
        · rintro ⟨_, ha, hb⟩
          have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro he; subst he; norm_num at ha)
          have hm2 : m ≤ 1 := by exact_mod_cast hb
          omega
        · rintro rfl
          norm_num
      have hone : χ (1 : ZMod q) = 1 := map_one χ
      unfold Thm4.dirPoly
      rw [hset]
      simp only [Finset.sum_singleton, ↓reduceIte, Nat.cast_one, hone, one_mul, Complex.one_cpow,
        div_one]
    simp only [hphase, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
    change K * (2 + R * (Real.sqrt ((q : ℝ) * H) * Real.log x)) < R
    have hsmall : (q : ℝ) * H = ((R * Real.log x)⁻¹) ^ 2 := by
      dsimp [H]
      field_simp
    rw [hsmall, Real.sqrt_sq (inv_nonneg.mpr (mul_nonneg hR0.le hl.le))]
    have hone : R * ((R * Real.log x)⁻¹ * Real.log x) = 1 := by
      field_simp
    rw [hone]
    linarith [le_abs_self K]


/-- LEAF. Class MEDIUM. P0069 page 12 and Montgomery page 68 display 8.17.
For a window of length at least two, the tapered character estimate supplies
the local square mean with the length term free of a logarithmic factor.
Conditional on the explicit bound for the tapered sum. -/
theorem long_window_square_mean_of_taper
    (hkernel : ∃ C : ℝ, 0 < C ∧ ∀ {q N : ℕ}, 1 ≤ q → 1 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        ‖tapered_character_sum N χ t‖ ≤ C *
          (Real.sqrt ((q : ℝ) * (|t| + 2)) * Real.log ((q : ℝ) * (|t| + 2)) +
            if χ = 1 then (N : ℝ) / (|t| + 2) ^ 2 else 0))
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x F T H : ℝ} {q : ℕ}
      (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ),
      1 ≤ F → 2 < T → T ≤ x / 4 → 1 ≤ q → (q : ℝ) ≤ x → 2 ≤ H →
      Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
      (∀ p ∈ S, ∀ r ∈ S, |r.1 - p.1| ≤ H) →
      (∑ p ∈ S, ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖ ^ 2) ≤
        K * MeanSquareC165.energy a c1 c2 F *
          (F + (S.card : ℝ) * (Real.sqrt H * (Real.sqrt q * Real.log x))) := by
  classical
  obtain ⟨C, hC, hkernel⟩ := hkernel
  obtain ⟨J, hJ, hJrow⟩ := principal_gram_row_decay
  let D := max 4 (2 * (1 + c2) * J)
  have hD : 0 < D := (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
  refine ⟨2 * C * D, by positivity, ?_⟩
  intro x F T H q S a hF hT hTx hq hqx hH hs ht hd
  let : NeZero q := ⟨by omega⟩
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hx : 8 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  let N := max 1 ⌊c2 * F⌋₊
  have hN : 1 ≤ N := le_max_left _ _
  have hNF : ⌊c2 * F⌋₊ ≤ N := le_max_right _ _
  have hNbound : (N : ℝ) ≤ (1 + c2) * F := by
    dsimp [N]
    push_cast
    exact max_le (by nlinarith [mul_nonneg hc2.le (zero_le_one.trans hF)])
      ((Nat.floor_le (by positivity : 0 ≤ c2 * F)).trans (by linarith))
  let B := Real.sqrt H * (Real.sqrt (q : ℝ) * Real.log x)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hoff (p : ℝ × DirichletCharacter ℂ q) (hp : p ∈ S) (r) (hr : r ∈ S) :
      Real.sqrt ((q : ℝ) * (|r.1 - p.1| + 2)) *
        Real.log ((q : ℝ) * (|r.1 - p.1| + 2)) ≤ 4 * B := by
    have habs : |r.1 - p.1| ≤ |r.1| + |p.1| := by
      simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le r.1 0 p.1
    have hΔT : |r.1 - p.1| ≤ 2 * T := by linarith [ht r hr, ht p hp]
    have hxΔ : |r.1 - p.1| + 2 ≤ x := by linarith
    have hprod0 : 0 < (q : ℝ) * (|r.1 - p.1| + 2) := by positivity
    have hlog : Real.log ((q : ℝ) * (|r.1 - p.1| + 2)) ≤ 2 * Real.log x := by
      have hprod : (q : ℝ) * (|r.1 - p.1| + 2) ≤ x * x :=
        mul_le_mul hqx hxΔ (by positivity) (by linarith)
      have h := Real.log_le_log hprod0 hprod
      have hx0 : x ≠ 0 := by linarith
      rw [Real.log_mul hx0 hx0] at h
      simpa only [two_mul] using h
    have hsqrt : Real.sqrt ((q : ℝ) * (|r.1 - p.1| + 2)) ≤
        2 * Real.sqrt H * Real.sqrt (q : ℝ) := by
      rw [show (q : ℝ) * (|r.1 - p.1| + 2) = (|r.1 - p.1| + 2) * (q : ℝ) by ring,
        Real.sqrt_mul (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      calc
        _ ≤ Real.sqrt (4 * H) := Real.sqrt_le_sqrt (by linarith [hd p hp r hr])
        _ = 2 * Real.sqrt H := by
          rw [Real.sqrt_mul (by norm_num)]
          norm_num
    calc
      _ ≤ (2 * Real.sqrt H * Real.sqrt (q : ℝ)) * (2 * Real.log x) :=
        mul_le_mul hsqrt hlog (by
          apply Real.log_nonneg
          have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
          exact one_le_mul_of_one_le_of_one_le hq' (by linarith [abs_nonneg (r.1 - p.1)]))
          (by positivity)
      _ = _ := by dsimp [B]; ring
  have hrow (p : ℝ × DirichletCharacter ℂ q) (hp : p ∈ S) :
      (∑ r ∈ S, ‖tapered_character_sum (2 * N) (p.2⁻¹ * r.2) (r.1 - p.1)‖) ≤
        C * D * (F + (S.card : ℝ) * B) := by
    calc
      _ ≤ ∑ r ∈ S, C * (4 * B +
          (2 * (N : ℝ)) * (if p.2 = r.2 then 1 / (|r.1 - p.1| + 2) ^ 2 else 0)) := by
        apply Finset.sum_le_sum
        intro r hr
        refine (hkernel hq (show 1 ≤ 2 * N by omega) _ _).trans ?_
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply add_le_add (hoff p hp r hr)
        have hprincipal : p.2⁻¹ * r.2 = 1 ↔ p.2 = r.2 := by rw [inv_mul_eq_one]
        by_cases he : p.2 = r.2
        · simp [he, div_eq_mul_inv, mul_assoc]
        · have he' : p.2⁻¹ * r.2 ≠ 1 := mt hprincipal.mp he
          simp [he, he']
      _ = C * ((S.card : ℝ) * (4 * B) +
          (2 * (N : ℝ)) * ∑ r ∈ S, if p.2 = r.2 then 1 / (|r.1 - p.1| + 2) ^ 2 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        congr 2
        exact (Finset.mul_sum ..).symm
      _ ≤ C * (D * ((S.card : ℝ) * B) + D * F) := by
        apply mul_le_mul_of_nonneg_left _ hC.le
        apply add_le_add
        · have h := mul_le_mul_of_nonneg_right (le_max_left 4 (2 * (1 + c2) * J))
            (mul_nonneg (Nat.cast_nonneg S.card) hB)
          simpa only [D, mul_left_comm] using h
        · calc
            _ ≤ (2 * (N : ℝ)) * J :=
              mul_le_mul_of_nonneg_left (by
                convert hJrow S hs p using 1
                apply Finset.sum_congr rfl
                intro r _
                by_cases he : p.2 = r.2 <;> simp [he]) (by positivity)
            _ ≤ (2 * (1 + c2) * J) * F := by
              have h := mul_le_mul_of_nonneg_right hNbound (show 0 ≤ 2 * J by positivity)
              convert h using 1 <;> ring
            _ ≤ D * F := mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)
      _ = _ := by ring
  have h := tapered_square_sum_of_row S a (mul_pos hc1 (by linarith)) hN hNF
    (by positivity : 0 ≤ C * D * (F + (S.card : ℝ) * B)) hrow
  exact h.trans_eq (by ring)

/-- LEAF. Class EASY. P0069 page 11 displays 3.3 and 3.4.
In the low threshold range the ordinary square mean suffices. -/
theorem mean_square_low_threshold {R C G F Q T L V : ℝ}
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hQ : 0 ≤ Q)
    (hT : 0 ≤ T) (hL : 0 ≤ L) (hV : 0 < V)
    (hmoment : R * V ^ 2 ≤ C * L * (Q * T + F) * G)
    (hthreshold : V ^ 4 ≤ G ^ 2 * F * L) :
    R ≤ C * L * (G * F / V ^ 2) + C * (G ^ 3 * F * Q * T * L ^ 2 / V ^ 6) := by
  have hv2 := sq_pos_of_pos hV
  have h := mul_le_mul_of_nonneg_right hthreshold
    (show 0 ≤ C * L * G * Q * T / V ^ 6 by positivity)
  calc
    R ≤ (C * L * (Q * T + F) * G) / V ^ 2 := (le_div_iff₀ hv2).mpr hmoment
    _ = C * L * (G * F / V ^ 2) + V ^ 4 * (C * L * G * Q * T / V ^ 6) := by
      field_simp
      ring
    _ ≤ _ := (add_le_add_right h _).trans_eq (by ring)


/-- LEAF. Class EASY. P0069 page 12 and Huxley page 166 displays 2.7 to 2.9.
When the Huxley cut has length at least two, the supplied local square mean
gives the two cardinality terms. -/
theorem huxley_long_cut {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    {C G F Q T L V : ℝ} (hC : 0 < C) (hG : 0 < G)
    (hF : 0 ≤ F) (hQ : 0 < Q) (hT : 0 ≤ T) (hL : 0 < L) (hV : 0 < V)
    (ht : ∀ p ∈ S, |t p| ≤ T)
    (hlarge : 8 * C ^ 2 * G ^ 2 * Q * L ^ 2 ≤ V ^ 4)
    (hlong : ∀ H : ℝ, 2 ≤ H → ∀ u : ℝ,
      let R := ((S.filter fun p => u ≤ t p ∧ t p < u + H).card : ℝ)
      R ^ 2 * V ^ 2 ≤ C * G * (R * F + R ^ 2 * (Real.sqrt H * (Real.sqrt Q * L)))) :
    (S.card : ℝ) ≤ 2 * C * (G * F / V ^ 2) +
      (16 * C ^ 3) * (G ^ 3 * F * Q * T * L ^ 2 / V ^ 6) := by
  let L' := Real.sqrt Q * L
  have hL' : 0 < L' := mul_pos (Real.sqrt_pos.mpr hQ) hL
  have hLsq : L' ^ 2 = Q * L ^ 2 := by simp [L', mul_pow, Real.sq_sqrt hQ.le]
  let H := V ^ 4 / (4 * C ^ 2 * G ^ 2 * L' ^ 2)
  have hH : 2 ≤ H := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [hLsq]
    linarith
  have h := Decomp492b.huxley_subdivision S t hC hG hL' hV hF hT ht (hlong H hH)
  rw [hLsq] at h
  exact h.trans_eq (by ring)

section MontgomeryContour

open MeasureTheory
open scoped Real
open LeanLab.Linnik.ExplicitFormula (KK KK_integrable KK_continuous kernel_perron wK_eq cpow_div_eq')

/-- LEAF. Class EASY. Montgomery page 159, linear taper inversion on the
right line. The Cesaro kernel gives this formula after a unit shift. -/
theorem linear_taper_perron {y : ℝ} (hy : 0 < y) :
    (1 / (2 * π) : ℂ) * ∫ v : ℝ, (y : ℂ) ^ (-((2 : ℂ) + v * I)) * KK 1 v =
      (max 0 (1 - y) : ℝ) := by
  have hyc : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hterm (v : ℝ) :
      (y : ℂ) ^ (-((1 : ℂ) + v * I)) / (((1 : ℂ) + v * I + 1) * ((1 : ℂ) + v * I + 2)) =
        (y : ℂ) * ((y : ℂ) ^ (-((2 : ℂ) + v * I)) * KK 1 v) := by
    rw [show -((1 : ℂ) + v * I) = 1 + -((2 : ℂ) + v * I) by ring,
      Complex.cpow_add _ _ hyc, Complex.cpow_one]
    simp only [KK, ofReal_one]
    ring
  have h := kernel_perron (c := 1) hy zero_lt_one
  simp only [ofReal_one, hterm, integral_const_mul, wK_eq, ofReal_mul] at h
  apply mul_left_cancel₀ hyc
  exact (by
    calc
      _ = (1 / (2 * π) : ℂ) * ((y : ℂ) *
          ∫ v : ℝ, (y : ℂ) ^ (-((2 : ℂ) + v * I)) * KK 1 v) := by ring
      _ = _ := h)

/-- LEAF. Class MEDIUM. Montgomery page 159, the right vertical line
representation of the tapered sum from display II.1. -/
theorem tapered_character_sum_mellin {q N : ℕ} [NeZero q] (hN : 0 < N)
    (χ : DirichletCharacter ℂ q) (t : ℝ) :
    tapered_character_sum N χ t =
      (1 / (2 * π) : ℂ) * ∫ v : ℝ,
        χ.LFunction (2 + ((t + v : ℝ) : ℂ) * I) * (N : ℂ) ^ ((2 : ℂ) + v * I) * KK 1 v := by
  classical
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  let s (v : ℝ) : ℂ := 2 + v * I
  let θ (n : ℕ) := Complex.exp (-((Real.log n * t : ℝ) : ℂ) * Complex.I)
  let a (n : ℕ) : ℂ := if n = 0 then 0 else χ (n : ZMod q) * θ n
  let f (n : ℕ) (v : ℝ) :=
    a n * ((((n : ℝ) / N : ℝ) : ℂ) ^ (-s v) * KK 1 v)
  have ha (n : ℕ) : ‖a n‖ ≤ 1 := by
    by_cases hn : n = 0
    · simp [a, hn]
    · have hθ : ‖θ n‖ = 1 := by
        dsimp [θ]
        rw [Complex.norm_exp]
        simp only [Complex.mul_re, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im,
          mul_zero, neg_zero, zero_mul, sub_zero, Real.exp_zero]
      simpa only [a, hn, ↓reduceIte, norm_mul, hθ, mul_one] using χ.norm_le_one (n : ZMod q)
  have hnorm (n : ℕ) (v : ℝ) :
      ‖f n v‖ ≤ ((N : ℝ) ^ 2 / (n : ℝ) ^ 2) * ‖KK 1 v‖ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f, a]
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    have hnN := div_pos hn0 hN0
    have hnrepr : ‖(((n : ℝ) / N : ℝ) : ℂ) ^ (-s v)‖ = (N : ℝ) ^ 2 / (n : ℝ) ^ 2 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hnN]
      have hre : (-s v).re = -((2 : ℕ) : ℝ) := by simp [s]
      rw [hre, Real.rpow_neg hnN.le, Real.rpow_natCast, div_pow, inv_div]
    simp only [f, norm_mul, hnrepr]
    exact mul_le_of_le_one_left (mul_nonneg (by positivity) (norm_nonneg _)) (ha n)
  have hk : Integrable (KK 1) := KK_integrable zero_le_one
  have hfi (n : ℕ) : Integrable (f n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f, a]
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    have hnN : (((n : ℝ) / N : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (div_pos hn0 hN0).ne'
    have hc : Continuous (f n) := by
      dsimp [f]
      exact continuous_const.mul
        ((Continuous.const_cpow (by fun_prop) (Or.inl hnN)).mul (KK_continuous zero_le_one))
    exact Integrable.mono' (hk.norm.const_mul ((N : ℝ) ^ 2 / (n : ℝ) ^ 2))
      hc.aestronglyMeasurable (Filter.Eventually.of_forall (hnorm n))
  have hsN : Summable (fun n : ℕ => (N : ℝ) ^ 2 / (n : ℝ) ^ 2) := by
    simpa only [div_eq_mul_inv, one_mul] using
      ((Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)).mul_left ((N : ℝ) ^ 2)
  have hfs : Summable fun n : ℕ => ∫ v : ℝ, ‖f n v‖ := by
    have h := hsN.mul_right (∫ v : ℝ, ‖KK 1 v‖)
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) _ h
    intro n
    rw [← integral_const_mul]
    exact integral_mono (hfi n).norm (hk.norm.const_mul _) (hnorm n)
  have hright (v : ℝ) : (∑' n : ℕ, f n v) =
      χ.LFunction (2 + ((t + v : ℝ) : ℂ) * I) * (N : ℂ) ^ s v * KK 1 v := by
    rw [χ.LFunction_eq_LSeries (by simp), LSeries, ← tsum_mul_right, ← tsum_mul_right]
    congr 1
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f, a]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    have htph : θ n = (n : ℂ) ^ (-((t : ℂ) * I)) := by
      dsimp [θ]
      rw [Complex.cpow_def_of_ne_zero hn0]
      congr 1
      simp only [← Complex.natCast_log, ofReal_mul]
      ring
    have hadd : (2 : ℂ) + ((t + v : ℝ) : ℂ) * I = s v + (t : ℂ) * I := by
      dsimp [s]
      push_cast
      ring
    rw [LSeries.term_of_ne_zero hn.ne', hadd, Complex.cpow_add _ _ hn0]
    simp only [f, a, hn.ne', ↓reduceIte, htph]
    rw [cpow_div_eq' hnr hN0 (s v)]
    simp only [ofReal_natCast, Complex.cpow_neg]
    ring
  let c : ℂ := 1 / (2 * π)
  have hleft (n : ℕ) :
      c * (∫ v : ℝ, f n v) = a n * (max 0 (1 - (n : ℝ) / N) : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [f, a]
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [show f n = fun v => a n * ((((n : ℝ) / N : ℝ) : ℂ) ^ (-s v) * KK 1 v) by rfl,
      integral_const_mul, mul_left_comm c]
    exact congrArg (a n * ·) (linear_taper_perron (div_pos hn0 hN0))
  have hFin :
      ∑' n : ℕ, a n * (max 0 (1 - (n : ℝ) / N) : ℝ) = tapered_character_sum N χ t := by
    rw [tsum_eq_sum (s := Finset.Icc 1 N)]
    · unfold tapered_character_sum
      apply Finset.sum_congr rfl
      intro n hn
      have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      have hnr : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
      rw [max_eq_right (sub_nonneg.mpr ((div_le_one hN0).mpr hnr))]
      simp only [a, hn0, ↓reduceIte, θ]
      ring
    · intro n hn
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [a]
      have hnN : (N : ℝ) ≤ n := by
        have hn' : N ≤ n := by
          rw [Finset.mem_Icc] at hn
          omega
        exact_mod_cast hn'
      rw [max_eq_left (sub_nonpos.mpr ((one_le_div hN0).mpr hnN))]
      simp
  have h := integral_tsum_of_summable_integral_norm hfi hfs
  calc
    _ = ∑' n : ℕ, a n * (max 0 (1 - (n : ℝ) / N) : ℝ) := hFin.symm
    _ = ∑' n : ℕ, c * ∫ v : ℝ, f n v := tsum_congr fun n => (hleft n).symm
    _ = c * ∑' n : ℕ, ∫ v : ℝ, f n v := tsum_mul_left
    _ = c * ∫ v : ℝ, ∑' n : ℕ, f n v := congrArg (c * ·) h
    _ = _ := by simp_rw [hright, c, s]

/-- LEAF. Class EASY. Montgomery page 160 after display II.3.
The first Schwarz factor before taking its square root is at most five pi
over the distance of the line to the origin. -/
theorem montgomery_rational_integral {d : ℝ} (hd : 0 < d) (hdh : d ≤ 1 / 2) :
    (∫ v : ℝ, (1 + d ^ 2 + v ^ 2) /
      ((d ^ 2 + v ^ 2) * ((1 - d) ^ 2 + v ^ 2))) ≤ 5 * π / d := by
  let f (v : ℝ) := (1 + d ^ 2 + v ^ 2) / ((d ^ 2 + v ^ 2) * ((1 - d) ^ 2 + v ^ 2))
  let g (v : ℝ) := (d ^ 2 + v ^ 2)⁻¹
  have hd1 : 0 < 1 - d := by linarith
  have hscale (v : ℝ) : g v = (d ^ 2)⁻¹ * (1 + (d⁻¹ * v) ^ 2)⁻¹ := by
    dsimp [g]
    field_simp
  have hg : Integrable g := by
    rw [show g = (fun v => (d ^ 2)⁻¹ * (1 + (d⁻¹ * v) ^ 2)⁻¹) from funext hscale]
    exact (integrable_inv_one_add_mul_sq (inv_ne_zero hd.ne')).const_mul (d ^ 2)⁻¹
  have hmass : ∫ v : ℝ, g v = π / d := by
    simp_rw [hscale, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hd)]
    field_simp
  have hf0 (v : ℝ) : 0 ≤ f v := by dsimp [f]; positivity
  have hfg (v : ℝ) : f v ≤ 5 * g v := by
    have hs₁ := pow_le_pow_left₀ hd.le hdh 2
    have hs₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (show (1 / 2 : ℝ) ≤ 1 - d by linarith) 2
    have ht : 1 + d ^ 2 + v ^ 2 ≤ 5 * ((1 - d) ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg v]
    dsimp [f, g]
    rw [div_mul_eq_div_div_swap, div_eq_mul_inv (a := (1 + d ^ 2 + v ^ 2) / _)]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ht) (by positivity)
  have hf_cont : Continuous f := by
    dsimp [f]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun v => (by positivity : 0 <
      (d ^ 2 + v ^ 2) * ((1 - d) ^ 2 + v ^ 2)).ne')
  have hf : Integrable f := (hg.const_mul 5).mono' hf_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf0 v)]
      exact hfg v))
  calc
    _ ≤ ∫ v : ℝ, 5 * g v := integral_mono hf (hg.const_mul 5) hfg
    _ = _ := by rw [integral_const_mul, hmass]; ring

/-- LEAF. Class EASY. Montgomery page 159, the principal-character pole in
display II.1. The residue numerator is bounded by the taper length and the
denominator gives inverse square time decay. -/
theorem montgomery_principal_pole_bound {N : ℝ} (hN : 0 < N) (t : ℝ)
    {r : ℂ} (hr : ‖r‖ ≤ 1) :
    ‖r * (N : ℂ) ^ (1 - (t : ℂ) * I) /
      ((1 - (t : ℂ) * I) * (2 - (t : ℂ) * I))‖ ≤
      5 * N / (|t| + 2) ^ 2 := by
  have hn : ‖(N : ℂ) ^ (1 - (t : ℂ) * I)‖ = N := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hN]
    simp
  have h1 : ‖(1 : ℂ) - (t : ℂ) * I‖ ^ 2 = 1 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simpa [sub_eq_add_neg, Complex.ofReal_neg] using Complex.normSq_add_mul_I 1 (-t)
  have h2 : ‖(2 : ℂ) - (t : ℂ) * I‖ ^ 2 = 4 + t ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have h := Complex.normSq_add_mul_I 2 (-t)
    norm_num at h
    simpa [sub_eq_add_neg, Complex.ofReal_neg] using h
  have hle : ‖(1 : ℂ) - (t : ℂ) * I‖ ≤ ‖(2 : ℂ) - (t : ℂ) * I‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [h1, h2]; linarith)
  have ht : (|t| + 2) ^ 2 ≤ 5 * ‖(1 : ℂ) - (t : ℂ) * I‖ ^ 2 := by
    rw [h1, add_sq, sq_abs]
    nlinarith [sq_nonneg (2 * |t| - 1), sq_abs t]
  have hprod : (|t| + 2) ^ 2 ≤ 5 * (‖(1 : ℂ) - (t : ℂ) * I‖ * ‖(2 : ℂ) - (t : ℂ) * I‖) := by
    refine ht.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [sq]
    exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hp : 0 < (|t| + 2) ^ 2 := by positivity
  have hd : 0 < ‖(1 : ℂ) - (t : ℂ) * I‖ * ‖(2 : ℂ) - (t : ℂ) * I‖ := by
    linarith [hp.trans_le hprod]
  rw [norm_div, norm_mul, hn, norm_mul]
  apply (div_le_div_iff₀ hd hp).mpr
  calc
    _ ≤ N * (|t| + 2) ^ 2 :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hr hN.le).trans_eq (one_mul _)) hp.le
    _ ≤ N * (5 * (‖(1 : ℂ) - (t : ℂ) * I‖ * ‖(2 : ℂ) - (t : ℂ) * I‖)) :=
      mul_le_mul_of_nonneg_left hprod hN.le
    _ = _ := by ring

end MontgomeryContour

section MontgomeryWeight

open MeasureTheory LeanLab.Linnik.U1394Fejer
open scoped Real

/-- LEAF. Class EASY. Montgomery page 160, the square weight after display II.3.
Two Fejer translates majorize the inverse square weight on the full line. -/
theorem inverse_square_le_two_fejer (u : ℝ) :
    (1 + u ^ 2)⁻¹ ≤ 2 * π ^ 2 * (fej u + fej (u + 1 / 2)) := by
  have hf (v : ℝ) : Real.sin (π * v) ^ 2 = (π * v) ^ 2 * fej v := by
    by_cases hv : v = 0
    · simp [hv]
    · rw [fej_ne hv]
      field_simp
  have he : π * (u + 1 / 2) = π * u + π / 2 := by ring
  have htotal : (π * u) ^ 2 * fej u + (π * (u + 1 / 2)) ^ 2 * fej (u + 1 / 2) = 1 := by
    rw [← hf u, ← hf (u + 1 / 2), he, Real.sin_add_pi_div_two, Real.sin_sq_add_cos_sq]
  have hb (d : ℝ) (hd : d ^ 2 ≤ 2 * (1 + u ^ 2)) :
      (π * d) ^ 2 ≤ 2 * π ^ 2 * (1 + u ^ 2) := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left hd (sq_nonneg π)).trans_eq (by ring)
  rw [← one_div]
  apply (div_le_iff₀ (by positivity : 0 < 1 + u ^ 2)).mpr
  have h := add_le_add
    (mul_le_mul_of_nonneg_right (hb u (by nlinarith [sq_nonneg u])) (fej_nonneg u))
    (mul_le_mul_of_nonneg_right (hb (u + 1 / 2) (by nlinarith [sq_nonneg (u - 1 / 2)]))
      (fej_nonneg (u + 1 / 2)))
  calc
    1 = _ := htotal.symm
    _ ≤ _ := h
    _ = _ := by ring

/-- LEAF. Class MEDIUM. Montgomery pages 158 to 160, a finite estimate for the
coefficient pairs in the positive smoothing argument. A fixed ratio band costs one
power of the index when the coefficients have absolute size at most n to minus one minus d. -/
theorem multiplicative_band_energy (S : Finset ℕ) (a : ℕ → ℂ) {B d : ℝ}
    (hB : 1 ≤ B) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hS : ∀ n ∈ S, 0 < n) (ha : ∀ n ∈ S, ‖a n‖ ≤ (n : ℝ) ^ (-1 - d)) :
    (∑ n ∈ S, ∑ m ∈ S.filter (fun m : ℕ => (n : ℝ) / B ≤ m ∧ (m : ℝ) ≤ B * n),
      ‖a n‖ * ‖a m‖) ≤ 2 * B ^ 3 * ∑ n ∈ S, (n : ℝ) ^ (-1 - 2 * d) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  let A := S.filter (fun m : ℕ => (n : ℝ) / B ≤ m ∧ (m : ℝ) ≤ B * n)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hS n hn
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hS n hn
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hcard : (A.card : ℝ) ≤ 2 * B * n := by
    have hsub : A ⊆ Finset.range (⌊B * (n : ℝ)⌋₊ + 1) := by
      intro m hm
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ((Finset.mem_filter.mp hm).2.2)))
    have hc : (A.card : ℝ) ≤ (⌊B * (n : ℝ)⌋₊ : ℝ) + 1 := by
      exact_mod_cast (show A.card ≤ ⌊B * (n : ℝ)⌋₊ + 1 by
        simpa using Finset.card_le_card hsub)
    have hBn : 1 ≤ B * (n : ℝ) := one_le_mul_of_one_le_of_one_le hB hn1
    linarith [Nat.floor_le (by positivity : 0 ≤ B * (n : ℝ))]
  have hpower (m : ℕ) (hm : m ∈ A) :
      (m : ℝ) ^ (-1 - d) ≤ B ^ 2 * (n : ℝ) ^ (-1 - d) := by
    have hbound := (Finset.mem_filter.mp hm).2.1
    calc
      _ ≤ ((n : ℝ) / B) ^ (-1 - d) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hn0 hB0) hbound (by linarith)
      _ = B ^ (1 + d) * (n : ℝ) ^ (-1 - d) := by
        rw [Real.div_rpow hn0.le hB0.le, show -1 - d = -(1 + d) by ring,
          Real.rpow_neg hB0.le, div_inv_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by
          have h := Real.rpow_le_rpow_of_exponent_le hB (show 1 + d ≤ 2 by linarith)
          simpa only [Real.rpow_two] using h) (by positivity)
  let W := (n : ℝ) ^ (-1 - d)
  calc
    _ ≤ ∑ _m ∈ A, W * (B ^ 2 * W) := by
      apply Finset.sum_le_sum
      intro m hm
      exact mul_le_mul (ha n hn) ((ha m (Finset.mem_filter.mp hm).1).trans (hpower m hm))
        (norm_nonneg _) (by dsimp [W]; positivity)
    _ = (A.card : ℝ) * (W * (B ^ 2 * W)) := by simp
    _ ≤ (2 * B * n) * (W * (B ^ 2 * W)) :=
      mul_le_mul_of_nonneg_right hcard (by dsimp [W]; positivity)
    _ = _ := by
      have hid : (n : ℝ) * W * W = (n : ℝ) ^ (-1 - 2 * d) := by
        dsimp [W]
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
        congr 1
        ring
      rw [← hid]
      ring


open LeanLab.PNTPort.LargeSieve (e_add norm_e)

private noncomputable abbrev e (x : ℝ) : ℂ := LeanLab.PNTPort.LargeSieve.e x

/-- LEAF. Class MEDIUM. Montgomery pages 158 to 160, the finite smoothed
square bound used for the second factor in display II.3. The ratio band
from the Fourier support gives a bound independent of the truncation. -/
theorem finite_log_series_weighted_square (S : Finset ℕ) (a : ℕ → ℂ) {d : ℝ}
    (hd : 0 ≤ d) (hd1 : d ≤ 1) (hS : ∀ n ∈ S, 0 < n)
    (ha : ∀ n ∈ S, ‖a n‖ ≤ (n : ℝ) ^ (-1 - d)) :
    (∫ v : ℝ, ‖∑ n ∈ S, a n * e (-Real.log n / (2 * π) * v)‖ ^ 2 *
      (1 + v ^ 2)⁻¹) ≤
      8 * π ^ 2 * Real.exp (2 * π) ^ 3 * ∑ n ∈ S, (n : ℝ) ^ (-1 - 2 * d) := by
  classical
  let B := Real.exp (2 * π)
  let freq (n : ℕ) := -Real.log n / (2 * π)
  let P (b : ℕ → ℂ) (v : ℝ) := ∑ n ∈ S, b n * e (freq n * v)
  let W := ∑ n ∈ S, (n : ℝ) ^ (-1 - 2 * d)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hB0 : 0 < B := Real.exp_pos _
  have hratio (n m : ℕ) (hn : n ∈ S) (hm : m ∈ S)
      (h : |freq n - freq m| < 1) : (n : ℝ) / B ≤ m ∧ (m : ℝ) ≤ B * n := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast hS n hn
    have hm0 : 0 < (m : ℝ) := by exact_mod_cast hS m hm
    have hid : freq n - freq m = (Real.log m - Real.log n) / (2 * π) := by
      dsimp [freq]
      ring
    rw [hid, abs_div, abs_of_pos (show 0 < 2 * π by positivity), div_lt_one (by positivity)] at h
    have hb := abs_lt.mp h
    have hnm := Real.exp_le_exp.mpr (show Real.log n - Real.log m ≤ 2 * π by linarith [hb.1])
    have hmn := Real.exp_le_exp.mpr hb.2.le
    rw [Real.exp_sub, Real.exp_log hn0, Real.exp_log hm0] at hnm
    rw [Real.exp_sub, Real.exp_log hm0, Real.exp_log hn0] at hmn
    exact ⟨(div_le_iff₀ hB0).mpr (by
      have := (div_le_iff₀ hm0).mp hnm
      simpa only [B, mul_comm] using this), (div_le_iff₀ hn0).mp hmn⟩
  have hsmooth (b : ℕ → ℂ) (hb : ∀ n ∈ S, ‖b n‖ ≤ (n : ℝ) ^ (-1 - d)) :
      (∫ v : ℝ, ‖P b v‖ ^ 2 * fej v) ≤ 2 * B ^ 3 * W := by
    have hE := congrArg Complex.re
      (Gallagher605.fejer_exponential_energy S b freq (show (0 : ℝ) < 1 by norm_num))
    simp only [one_mul, inv_one, ofReal_one, div_one, Complex.ofReal_re] at hE
    change (∫ v : ℝ, ‖P b v‖ ^ 2 * fej v) = _ at hE
    rw [hE]
    calc
      _ ≤ ‖∑ n ∈ S, ∑ m ∈ S,
          b n * (starRingEnd ℂ) (b m) * (tri (freq n - freq m) : ℂ)‖ := Complex.re_le_norm _
      _ ≤ ∑ n ∈ S, ∑ m ∈ S,
          ‖b n * (starRingEnd ℂ) (b m) * (tri (freq n - freq m) : ℂ)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => norm_sum_le _ _)
      _ ≤ ∑ n ∈ S, ∑ m ∈ S.filter (fun m : ℕ => (n : ℝ) / B ≤ m ∧ (m : ℝ) ≤ B * n),
          ‖b n‖ * ‖b m‖ := by
        simp only [Finset.sum_filter]
        apply Finset.sum_le_sum
        intro n hn
        apply Finset.sum_le_sum
        intro m hm
        by_cases h : (n : ℝ) / B ≤ m ∧ (m : ℝ) ≤ B * n
        · have htri0 : 0 ≤ tri (freq n - freq m) := le_max_left _ _
          have htri1 : tri (freq n - freq m) ≤ 1 :=
            max_le (by norm_num) (by linarith [abs_nonneg (freq n - freq m)])
          rw [ite_eq_left h, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg htri0]
          exact mul_le_of_le_one_right (by positivity) htri1
        · have hgap : 1 ≤ |freq n - freq m| :=
            le_of_not_gt fun hh => h (hratio n m hn hm hh)
          have hz : tri (freq n - freq m) = 0 := max_eq_left (by linarith)
          simp [h, hz]
      _ ≤ _ := multiplicative_band_energy S b hB hd hd1 hS hb
  let b (n : ℕ) := a n * e (freq n * (-1 / 2))
  have hb (n : ℕ) (hn : n ∈ S) : ‖b n‖ ≤ (n : ℝ) ^ (-1 - d) := by
    simpa only [b, norm_mul, norm_e, mul_one] using ha n hn
  have hshift (v : ℝ) : P a v = P b (v + 1 / 2) := by
    apply Finset.sum_congr rfl
    intro n _
    dsimp [b]
    rw [mul_assoc, ← e_add]
    congr 2
    ring
  have hI (b : ℕ → ℂ) : Integrable (fun v => ‖P b v‖ ^ 2 * fej v) := by
    simpa only [one_mul] using Gallagher605.integrable_fejer_energy S b freq
      (show (0 : ℝ) < 1 by norm_num)
  have hIshift : Integrable (fun v => ‖P a v‖ ^ 2 * fej (v + 1 / 2)) := by
    simp_rw [hshift]
    exact (hI b).comp_add_right _
  have heq : (∫ v : ℝ, ‖P a v‖ ^ 2 * fej (v + 1 / 2)) =
      ∫ v : ℝ, ‖P b v‖ ^ 2 * fej v := by
    simp_rw [hshift]
    exact integral_add_right_eq_self (fun v => ‖P b v‖ ^ 2 * fej v) _
  have hpt (v : ℝ) : ‖P a v‖ ^ 2 * (1 + v ^ 2)⁻¹ ≤
      (2 * π ^ 2) * (‖P a v‖ ^ 2 * fej v + ‖P a v‖ ^ 2 * fej (v + 1 / 2)) := by
    exact (mul_le_mul_of_nonneg_left (inverse_square_le_two_fejer v) (sq_nonneg _)).trans_eq (by ring)
  have hmajor := ((hI a).add hIshift).const_mul (2 * π ^ 2)
  have hcont : Continuous (fun v => ‖P a v‖ ^ 2 * (1 + v ^ 2)⁻¹) := by
    apply Continuous.mul
    · apply Continuous.pow
      apply Continuous.norm
      unfold P e LeanLab.PNTPort.LargeSieve.e
      exact continuous_finsetSum _ (fun n _ => by fun_prop)
    · exact (by fun_prop : Continuous (fun v : ℝ => 1 + v ^ 2)).inv₀
        (fun v => (by positivity : (0 : ℝ) < 1 + v ^ 2).ne')
  have hp : Integrable (fun v => ‖P a v‖ ^ 2 * (1 + v ^ 2)⁻¹) :=
    hmajor.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact hpt v)
  calc
    _ ≤ ∫ v : ℝ, (2 * π ^ 2) * (‖P a v‖ ^ 2 * fej v + ‖P a v‖ ^ 2 * fej (v + 1 / 2)) :=
      integral_mono hp hmajor hpt
    _ = (2 * π ^ 2) * ((∫ v : ℝ, ‖P a v‖ ^ 2 * fej v) + ∫ v : ℝ, ‖P b v‖ ^ 2 * fej v) := by
      rw [integral_const_mul, integral_add (hI a) hIshift, heq]
    _ ≤ (2 * π ^ 2) * (2 * B ^ 3 * W + 2 * B ^ 3 * W) :=
      mul_le_mul_of_nonneg_left (add_le_add (hsmooth a ha) (hsmooth b hb)) (by positivity)
    _ = _ := by dsimp [B, W]; ring

open Filter
open scoped Topology

/-- LEAF. Class MEDIUM. Montgomery page 160, the second square factor in
display II.3. The bound comes from the finite smoothed comparison on the
absolutely convergent line and passage to the Dirichlet series. -/
theorem dirichlet_right_weighted_square {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    (∫ v : ℝ, ‖χ.LFunction (((1 + d : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2 *
      (1 + v ^ 2)⁻¹) ≤ 8 * π ^ 2 * Real.exp (2 * π) ^ 3 *
        ∑' n : ℕ, (n : ℝ) ^ (-1 - 2 * d) := by
  classical
  let B := Real.exp (2 * π)
  let σ : ℝ := 1 + d
  let s (v : ℝ) : ℂ := (σ : ℂ) + ((t + v : ℝ) : ℂ) * I
  let a (n : ℕ) := LSeries.term (fun n : ℕ => χ (n : ZMod q)) (s 0) n
  let S (N : ℕ) := (Finset.range N).erase 0
  let P (N : ℕ) (v : ℝ) := ∑ n ∈ S N, a n * e (-Real.log n / (2 * π) * v)
  let f (v : ℝ) := χ.LFunction (s v)
  let w (v : ℝ) := (1 + v ^ 2)⁻¹
  let C := ∑' n : ℕ, (n : ℝ) ^ (-1 - d)
  have hterm_norm (n : ℕ) (v : ℝ) :
      ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) (s v) n‖ ≤ (n : ℝ) ^ (-1 - d) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [LSeries.term_zero, norm_zero, Nat.cast_zero]
      exact Real.rpow_nonneg (by norm_num) _
    rw [LSeries.term_of_ne_zero hn.ne', norm_div, Complex.norm_natCast_cpow_of_pos hn]
    have hσ : (s v).re = σ := by simp [s]
    rw [hσ]
    have h := div_le_div_of_nonneg_right (χ.norm_le_one (n : ZMod q))
      (show 0 ≤ (n : ℝ) ^ σ by positivity)
    simpa only [one_div, ← Real.rpow_neg (Nat.cast_nonneg n), show -σ = -1 - d by dsimp [σ]; ring]
      using h
  have hterms (n : ℕ) (v : ℝ) :
      a n * e (-Real.log n / (2 * π) * v) =
        LSeries.term (fun n : ℕ => χ (n : ZMod q)) (s v) n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have he : e (-Real.log n / (2 * π) * v) = (n : ℂ) ^ (-((v : ℂ) * I)) := by
      rw [Complex.cpow_def_of_ne_zero hn0]
      unfold e LeanLab.PNTPort.LargeSieve.e
      congr 1
      simp only [← Complex.natCast_log, ofReal_mul, ofReal_div, ofReal_neg, ofReal_ofNat]
      have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
    have hs : s v = s 0 + (v : ℂ) * I := by
      simp only [s, ofReal_add, ofReal_zero, add_zero]
      ring
    simp only [a, LSeries.term_of_ne_zero hn.ne', he, hs, Complex.cpow_add _ _ hn0, Complex.cpow_neg]
    ring
  have hC : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - d)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hCsq : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - 2 * d)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hp (N : ℕ) (v : ℝ) : ‖P N v‖ ≤ C := by
    calc
      _ ≤ ∑ n ∈ S N, ‖a n * e (-Real.log n / (2 * π) * v)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ S N, (n : ℝ) ^ (-1 - d) :=
        Finset.sum_le_sum fun n _ => (hterms n v).symm ▸ hterm_norm n v
      _ ≤ C := hC.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hpt (v : ℝ) : Tendsto (fun N => P N v) atTop (𝓝 (f v)) := by
    have hsum : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ (n : ZMod q)) (s v) n) :=
      hC.of_norm_bounded (fun n => hterm_norm n v)
    have hlim := hsum.hasSum.tendsto_sum_nat
    unfold f
    rw [χ.LFunction_eq_LSeries (by simp [s, σ]; linarith)]
    refine hlim.congr (fun N => ?_)
    simp only [P, hterms]
    by_cases hN : N = 0
    · subst N
      simp [S]
    · simpa only [S, LSeries.term_zero, add_zero] using
        (Finset.sum_erase_add
          (fun n : ℕ => LSeries.term (fun n => χ (n : ZMod q)) (s v) n)
          (s := Finset.range N) (a := 0)
          (Finset.mem_range.mpr (Nat.pos_of_ne_zero hN))).symm
  have hwi : Integrable w := integrable_inv_one_add_sq
  have hw0 (v : ℝ) : 0 ≤ w v := by dsimp [w]; positivity
  have hfmeas (N : ℕ) : AEStronglyMeasurable (fun v => ‖P N v‖ ^ 2 * w v) volume := by
    have hP : Continuous (P N) := by
      unfold P e LeanLab.PNTPort.LargeSieve.e
      exact continuous_finsetSum _ (fun _ _ => by fun_prop)
    have hw : Continuous w := by
      dsimp [w]
      exact (by fun_prop : Continuous (fun v : ℝ => 1 + v ^ 2)).inv₀
        (fun v => (by positivity : 0 < (1 : ℝ) + v ^ 2).ne')
    exact ((hP.norm.pow 2).mul hw).aestronglyMeasurable
  have hInt : Tendsto (fun N => ∫ v : ℝ, ‖P N v‖ ^ 2 * w v) atTop
      (𝓝 (∫ v : ℝ, ‖f v‖ ^ 2 * w v)) := by
    apply tendsto_integral_of_dominated_convergence (fun v => C ^ 2 * w v) hfmeas
      (hwi.const_mul _)
    · intro N
      exact Filter.Eventually.of_forall (fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hw0 v))]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hp N v) 2) (hw0 v))
    · exact Filter.Eventually.of_forall (fun v => ((hpt v).norm.pow 2).mul_const (w v))
  apply le_of_tendsto hInt
  apply Filter.Eventually.of_forall
  intro N
  have hFin := finite_log_series_weighted_square (S N) a hd.le hd1
    (fun n hn => Nat.pos_of_ne_zero (Finset.mem_erase.mp hn).1) (fun n _ => hterm_norm n 0)
  exact hFin.trans (mul_le_mul_of_nonneg_left
    (hCsq.sum_le_tsum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)) (by positivity))

end MontgomeryWeight

section MontgomeryStrip

open LeanLab.BHP1997.Decomp530a

/-- LEAF. Class MEDIUM. Montgomery page 159, the functional equation bound
on the shifted line, before the right-line primitive L-function is estimated. -/
theorem montgomery_left_functional_factor {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) {d : ℝ} (hd : 0 < d) (hdh : d < 1 / 2) :
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    let s : ℂ := ((-d : ℝ) : ℂ) + t * I
    ‖χ.LFunction s‖ ≤ 4 * ((q : ℝ) * (|t| + 2)) ^ (1 / 2 + d) *
      ‖χ.primitiveCharacter⁻¹.LFunction (1 - s)‖ := by
  classical
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let s : ℂ := ((-d : ℝ) : ℂ) + t * I
  let ψ := χ.primitiveCharacter
  have hsre : s.re = -d := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hs0 : s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [hsre, zero_re] at this
    linarith
  have hs1 : 1 < (1 - s).re := by simp only [sub_re, one_re, hsre]; linarith
  have hsne : s ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp only [hsre, one_re] at this
    linarith
  have hg := gamma_quotient_normalization hd hdh leaf_rademacher_gamma_ratio ψ s hsre
  rw [hsim] at hg
  have hprim :
      ‖ψ.LFunction s‖ ≤ ((χ.conductor : ℝ) * (|t| + 2)) ^ (1 / 2 + d) *
        ‖ψ⁻¹.LFunction (1 - s)‖ := by
    rw [primitive_functional_equation ψ χ.primitiveCharacter_isPrimitive hs0 hs1,
      norm_mul, norm_mul, norm_mul, rootNumber_norm ψ χ.primitiveCharacter_isPrimitive,
      mul_one, Complex.norm_natCast_cpow_of_pos (NeZero.pos χ.conductor),
      show (1 / 2 - s).re = 1 / 2 + d by simp [hsre]]
    rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity : 0 ≤ |t| + 2)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by positivity)) (norm_nonneg _)
  have hEuler := induced_euler_product_bound χ.conductor_dvd_level (NeZero.pos q) ψ hd.le t
  have hlevel := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level ψ (s := s) (Or.inr hsne)
  change DirichletCharacter.LFunction (DirichletCharacter.changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter) s = _ at hlevel
  rw [χ.changeLevel_primitiveCharacter] at hlevel
  have hq : (χ.conductor : ℝ) * ((q / χ.conductor : ℕ) : ℝ) = q := by
    exact_mod_cast Nat.mul_div_cancel' χ.conductor_dvd_level
  change ‖χ.LFunction s‖ ≤ _
  rw [hlevel, norm_mul]
  calc
    _ ≤ (((χ.conductor : ℝ) * (|t| + 2)) ^ (1 / 2 + d) *
        ‖ψ⁻¹.LFunction (1 - s)‖) * (4 * ((q / χ.conductor : ℕ) : ℝ) ^ (1 / 2 + d)) :=
      mul_le_mul hprim hEuler (norm_nonneg _) (by positivity)
    _ = 4 * (((χ.conductor : ℝ) * (|t| + 2)) *
        ((q / χ.conductor : ℕ) : ℝ)) ^ (1 / 2 + d) * ‖ψ⁻¹.LFunction (1 - s)‖ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ (χ.conductor : ℝ) * (|t| + 2)) (Nat.cast_nonneg _)]
      ring
    _ = _ := by rw [mul_right_comm (χ.conductor : ℝ) (|t| + 2), hq]

/-- LEAF. Class MEDIUM. Montgomery page 159, polynomial growth on
the horizontal edges of the taper contour. Use the uniform two-edge
interpolation bound for the entire pole-subtracted L-function. -/
theorem montgomery_regular_strip_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (t : ℝ) {d σ : ℝ}, 0 < d → d < 1 / 2 → -d ≤ σ → σ ≤ 1 + d →
      ‖regularPart χ ((σ : ℂ) + t * I)‖ ≤
        K * (5 + 4 / d) * ((q : ℝ) * (|t| + 2)) ^ ((1 + d - σ) / 2) := by
  let K : ℝ := 3 * Real.exp 4
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro q inst χ t d σ hd hdh hσl hσr
  let P := (q : ℝ) * (|t| + 2)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hP : 0 < P := by positivity
  let A := 5 + 4 / d
  let α := 1 / 2 + d
  have hA : 0 < A := by dsimp [A]; positivity
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hα1 : α ≤ 1 := by dsimp [α]; linarith
  let f := regularPart χ
  have hf : Differentiable ℂ f := regularPart_entire χ
  have hleft (u : ℝ) : ‖f (((-d : ℝ) : ℂ) + u * I)‖ ≤
      A * ((q : ℝ) * (|u| + 2)) ^ α := by
    let s : ℂ := ((-d : ℝ) : ℂ) + u * I
    have hsre : s.re = -d := by simp [s]
    have hs : s ≠ 1 := by
      intro he
      have := congrArg Complex.re he
      simp only [hsre, one_re] at this
      linarith
    have hdist : 1 ≤ ‖s - 1‖ := by
      have h := Complex.abs_re_le_norm (s - 1)
      simp only [sub_re, one_re, hsre, abs_of_nonpos (by linarith : -d - 1 ≤ 0)] at h
      linarith
    have hpinv : 1 / ‖s - 1‖ ≤ 1 := by
      simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hdist
    have h1 : 1 ≤ ((q : ℝ) * (|u| + 2)) ^ α :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg u])) hα
    have h := all_character_left_bound hd (G := 1) (by norm_num)
      (fun q _ ψ z hz => by
        simpa only [one_mul] using gamma_quotient_normalization hd hdh
          leaf_rademacher_gamma_ratio ψ z hz) χ u
    have hp := (pole_norm_bounds χ hs).1
    have h1' := hpinv.trans h1
    change ‖regularPart χ s‖ ≤ _
    change ‖χ.LFunction s‖ ≤ (4 * 1 * (1 + 1 / d)) * ((q : ℝ) * (|u| + 2)) ^ α at h
    refine (hp.trans (add_le_add h h1')).trans_eq ?_
    dsimp [A]
    ring
  have hright (u : ℝ) : ‖f (((1 + d : ℝ) : ℂ) + u * I)‖ ≤ A := by
    refine (regularPart_right_bound hd χ u).trans ?_
    dsimp [A]
    rw [show 1 + 2 / d = 1 + 2 * (1 / d) by ring, show 5 + 4 / d = 5 + 4 * (1 / d) by ring]
    linarith [show 0 ≤ 1 / d by positivity]
  obtain ⟨C, c, hC, hc, hgrowth⟩ := leaf_regularPart_finite_order_growth hd hdh χ
  let g (z : ℂ) := f (z + t * I) * Complex.exp (z ^ 2)
  have hg : Differentiable ℂ g := (hf.comp (by fun_prop)).mul (by fun_prop)
  have hnorm (z : ℂ) : ‖g z‖ = ‖f (z + t * I)‖ * Real.exp (z.re ^ 2 - z.im ^ 2) := by
    rw [show g z = f (z + t * I) * Complex.exp (z ^ 2) by rfl, norm_mul, Complex.norm_exp]
    congr 2
    rw [pow_two, mul_re]
    ring
  have hre (z : ℂ) (hl : -d ≤ z.re) (hr : z.re ≤ 1 + d) : z.re ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (show 0 ≤ 2 - z.re by linarith) (show 0 ≤ 2 + z.re by linarith)]
  have hgl (z : ℂ) (hz : z.re = -d) : ‖g z‖ ≤ K * A * P ^ α := by
    have he : z + t * I = (((-d : ℝ) : ℂ) + ((z.im + t : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp [hz]
    rw [hnorm, he]
    have ht : |z.im + t| + 2 ≤ (|t| + 2) * (|z.im| + 2) :=
      (by nlinarith [abs_add_le z.im t, abs_nonneg z.im, abs_nonneg t,
        mul_nonneg (abs_nonneg z.im) (abs_nonneg t)])
    have hph : ((q : ℝ) * (|z.im + t| + 2)) ^ α ≤ P ^ α * (|z.im| + 2) := by
      calc
        _ ≤ (P * (|z.im| + 2)) ^ α := by
          apply Real.rpow_le_rpow (by positivity) _ hα
          dsimp [P]
          nlinarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg q)]
        _ = P ^ α * (|z.im| + 2) ^ α := Real.mul_rpow hP.le (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_self_of_one_le (by linarith [abs_nonneg z.im]) hα1) (by positivity)
    have hdamp : (|z.im| + 2) * Real.exp (z.re ^ 2 - z.im ^ 2) ≤ K := by
      calc
        _ ≤ (|z.im| + 2) * Real.exp (4 - z.im ^ 2) := by
          gcongr
          exact hre z (by rw [hz]) (by rw [hz]; linarith)
        _ = Real.exp 4 * ((|z.im| + 2) * Real.exp (-(z.im ^ 2))) := by
          rw [sub_eq_add_neg, Real.exp_add]
          ring
        _ ≤ K := by
          dsimp [K]
          linarith only [mul_le_mul_of_nonneg_left (gaussian_linear_decay z.im) (Real.exp_pos 4).le]
    calc
      _ ≤ (A * (P ^ α * (|z.im| + 2))) * Real.exp (z.re ^ 2 - z.im ^ 2) :=
        mul_le_mul_of_nonneg_right ((hleft _).trans (mul_le_mul_of_nonneg_left hph hA.le))
          (Real.exp_pos _).le
      _ = (A * P ^ α) * ((|z.im| + 2) * Real.exp (z.re ^ 2 - z.im ^ 2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hdamp (by positivity)).trans_eq (by ring)
  have hgr (z : ℂ) (hz : z.re = 1 + d) : ‖g z‖ ≤ K * A := by
    have he : z + t * I = (((1 + d : ℝ) : ℂ) + ((z.im + t : ℝ) : ℂ) * I) := by
      apply Complex.ext <;> simp [hz]
    rw [hnorm, he]
    have he4 : z.re ^ 2 - z.im ^ 2 ≤ 4 := by
      linarith [hre z (by rw [hz]; linarith) (by rw [hz]), sq_nonneg z.im]
    refine (mul_le_mul (hright _) (Real.exp_le_exp.mpr he4) (by positivity) hA.le).trans ?_
    dsimp [K]
    nlinarith [mul_nonneg hA.le (Real.exp_pos 4).le]
  have hgg (z : ℂ) (hl : -d ≤ z.re) (hr : z.re ≤ 1 + d) :
      ‖g z‖ ≤ C * Real.exp 4 * Real.exp (|z.im + t| ^ c) := by
    have h := hgrowth (z + t * I) (by simpa using hl) (by simpa using hr)
    rw [hnorm]
    have he4 : z.re ^ 2 - z.im ^ 2 ≤ 4 := by linarith [hre z hl hr, sq_nonneg z.im]
    refine (mul_le_mul h (Real.exp_le_exp.mpr he4) (by positivity) (by positivity)).trans_eq ?_
    simp [Complex.add_im, Complex.mul_im]
    ring
  have hge := finite_order_three_lines (l := -d) (u := 1 + d)
    (a := K * A * P ^ α) (b := K * A) (C := C * Real.exp 4) (c := c) (t₀ := t)
    (by linarith) (by positivity) (by positivity) (by positivity) hc g hg hgg hgl hgr
    (z := (σ : ℂ)) (by simpa using hσl) (by simpa using hσr)
  let w : ℝ := (σ + d) / (1 + d + d)
  have hge' : ‖f ((σ : ℂ) + t * I)‖ ≤ (K * A * P ^ α) ^ (1 - w) * (K * A) ^ w := by
    simp only [hnorm, ofReal_re, ofReal_im, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero,
      sub_neg_eq_add] at hge
    exact (le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (sq_nonneg σ))).trans hge
  have hw : α * (1 - w) = (1 + d - σ) / 2 := by
    dsimp [α, w]
    field_simp [show 1 + d + d ≠ 0 by linarith]
    ring
  have hRA : 0 < K * A := mul_pos hK hA
  calc
    _ ≤ (K * A * P ^ α) ^ (1 - w) * (K * A) ^ w := hge'
    _ = _ := by
      rw [Real.mul_rpow hRA.le (by positivity), ← Real.rpow_mul hP.le, hw]
      calc
        _ = ((K * A) ^ (1 - w) * (K * A) ^ w) * P ^ ((1 + d - σ) / 2) := by ring
        _ = _ := by rw [← Real.rpow_add hRA, sub_add_cancel, Real.rpow_one]

/-- LEAF. Class EASY. Montgomery page 159, the residue at the origin.
Choose the left contour distance as one over four plus the conductor logarithm. -/
theorem montgomery_axis_residue_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      ‖χ.LFunction ((t : ℂ) * I)‖ ≤ K * Real.sqrt ((q : ℝ) * (|t| + 2)) *
        (4 + Real.log ((q : ℝ) * (|t| + 2))) := by
  obtain ⟨K, hK, hstrip⟩ := montgomery_regular_strip_bound
  refine ⟨6 * K * Real.exp 1 + 1, by positivity, ?_⟩
  intro q inst χ t
  let P := (q : ℝ) * (|t| + 2)
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (NeZero.pos q)
  have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg t])
  have hP : 0 < P := zero_lt_one.trans_le hP1
  have hPl : 0 ≤ Real.log P := Real.log_nonneg hP1
  let d := (4 + Real.log P)⁻¹
  have hd : 0 < d := inv_pos.mpr (by positivity)
  have hd4 : d ≤ 1 / 4 := by
    dsimp [d]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4)
      (show 4 ≤ 4 + Real.log P by linarith)
  have hdh : d < 1 / 2 := by linarith
  let A := 5 + 4 / d
  let f := regularPart χ
  have hreg : ‖f (t * I)‖ ≤ K * A * P ^ ((1 + d) / 2) := by
    simpa only [ofReal_zero, zero_add, sub_zero] using
      hstrip χ t hd hdh (show -d ≤ 0 by linarith) (show 0 ≤ 1 + d by linarith)
  have hE : P ^ (d / 2) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hP]
    apply Real.exp_le_exp.mpr
    dsimp [d]
    have h := (div_le_one (by positivity : 0 < 4 + Real.log P)).mpr
      (show Real.log P ≤ 4 + Real.log P by linarith)
    rw [div_eq_mul_inv] at h
    linarith
  have hbound : ‖f (t * I)‖ ≤ K * A * Real.sqrt P * Real.exp 1 := by
    refine hreg.trans ?_
    rw [show (1 + d) / 2 = 1 / 2 + d / 2 by ring, Real.rpow_add hP, ← Real.sqrt_eq_rpow,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have hpos : 0 < 4 + Real.log P := by positivity
  have hAlog : A ≤ 6 * (4 + Real.log P) := by
    have hAeq : A = 5 + 4 * (4 + Real.log P) := by dsimp [A, d]; field_simp
    linarith [hAeq]
  have hpole : 1 / ‖(t : ℂ) * I - 1‖ ≤ 1 := by
    have hnorm := Complex.abs_re_le_norm ((t : ℂ) * I - 1)
    have hdist : 1 ≤ ‖(t : ℂ) * I - 1‖ := by simpa using hnorm
    simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hdist
  have hne : (t : ℂ) * I ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  have hp := (pole_norm_bounds χ hne).2
  have hb : 1 ≤ Real.sqrt P * (4 + Real.log P) :=
    one_le_mul_of_one_le_of_one_le (Real.le_sqrt_of_sq_le (by simpa using hP1))
      (by linarith)
  calc
    _ ≤ ‖f (t * I)‖ + 1 := by exact hp.trans (add_le_add_right hpole _)
    _ ≤ K * A * Real.sqrt P * Real.exp 1 + 1 := add_le_add_left hbound _
    _ ≤ K * (6 * (4 + Real.log P)) * Real.sqrt P * Real.exp 1 + Real.sqrt P * (4 + Real.log P) :=
      add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hAlog hK.le) (Real.sqrt_nonneg _)) (Real.exp_pos _).le) hb
    _ = _ := by ring

end MontgomeryStrip

section MontgomeryContour

open MeasureTheory Filter Asymptotics Set
open scoped Topology

/-- Montgomery page 159, the integrand for the tapered Perron contour.
The variable carries the real abscissa and the unshifted height. -/
noncomputable def montgomery_mellin_integrand {q N : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (t : ℝ) (z : ℂ) : ℂ :=
  χ.LFunction (z + (t : ℂ) * I) * (N : ℂ) ^ z / (z * (z + 1))

/-- LEAF. Class MEDIUM. Montgomery page 159, the finite residue theorem
for the taper. The pole at the origin and the possible Dirichlet pole
are inside the rectangle. The additional rational pole is outside. -/
theorem montgomery_rectangle_residues {q N : ℕ} [NeZero q] (hN : 0 < N)
    (χ : DirichletCharacter ℂ q) (t : ℝ) {d Y : ℝ}
    (hd : 0 < d) (hd1 : d < 1) (hY : |t| < Y) :
    RectangleIntegral' (montgomery_mellin_integrand (N := N) χ t)
      (((-d : ℝ) : ℂ) + ((-Y : ℝ) : ℂ) * I) (2 + (Y : ℂ) * I) =
    χ.LFunction ((t : ℂ) * I) +
      Decomp530a.poleResidue χ * (N : ℂ) ^ (1 - (t : ℂ) * I) /
        ((1 - (t : ℂ) * I) * (2 - (t : ℂ) * I)) := by
  classical
  let z : ℂ := ((-d : ℝ) : ℂ) + ((-Y : ℝ) : ℂ) * I
  let w : ℂ := 2 + (Y : ℂ) * I
  let p : ℂ := 1 - (t : ℂ) * I
  let S : Finset ℂ := {0, p}
  let f := montgomery_mellin_integrand (N := N) χ t
  let P (s : ℂ) := (N : ℂ) ^ s
  let L (s : ℂ) := χ.LFunction (s + (t : ℂ) * I)
  let R (s : ℂ) := Decomp530a.regularPart χ (s + (t : ℂ) * I)
  let r := Decomp530a.poleResidue χ
  let A (s : ℂ) := if s = 0 then L 0 else r * P p / (p * (p + 1))
  have hz : z.re = -d ∧ z.im = -Y := by simp [z]
  have hw : w.re = 2 ∧ w.im = Y := by simp [w]
  have hp : p.re = 1 ∧ p.im = -t := by simp [p]
  have hp0 : p ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [hp.1] at he
  have hp1 : p + 1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    norm_num [hp.1] at he
  have hY0 : 0 < Y := (abs_nonneg _).trans_lt hY
  have hre : z.re ≤ w.re := by rw [hz.1, hw.1]; linarith
  have him : z.im ≤ w.im := by rw [hz.2, hw.2]; linarith
  have hS : ∀ s ∈ S, Rectangle z w ∈ 𝓝 s := by
    intro s hs
    rw [rectangle_mem_nhds_iff, Set.uIoo_of_le hre, Set.uIoo_of_le him, Complex.mem_reProdIm]
    simp only [hz.1, hz.2, hw.1, hw.2, Set.mem_Ioo]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · simp only [zero_re, zero_im]
      exact ⟨⟨by linarith, by norm_num⟩, by constructor <;> linarith⟩
    · rw [hp.1, hp.2]
      exact ⟨⟨by linarith, by norm_num⟩, by
        rcases abs_lt.mp hY with ⟨h₁, h₂⟩
        constructor <;> linarith⟩
  have hpole (s : ℂ) (hs : s ≠ p) : s + (t : ℂ) * I ≠ 1 := by
    intro h
    apply hs
    dsimp [p]
    linear_combination h
  have hL (s : ℂ) (hs : s ≠ p) : DifferentiableAt ℂ L s := by
    exact (χ.differentiableAt_LFunction _ (Or.inl (hpole s hs))).comp s (by fun_prop)
  have hP : Differentiable ℂ P :=
    differentiable_id.const_cpow (Or.inl (by exact_mod_cast hN.ne'))
  have hden (s : ℂ) : DifferentiableAt ℂ (fun v : ℂ => v * (v + 1)) s := by fun_prop
  have hDiff : HolomorphicOn f (Rectangle z w \ (S : Set ℂ)) := by
    intro s hs
    have hn : s ≠ 0 ∧ s ≠ p := by
      simpa only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or] using hs.2
    have hn1 : s + 1 ≠ 0 := by
      intro he
      have hh := hs.1.1
      rw [Set.uIcc_of_le hre, hz.1, hw.1] at hh
      have he' := congrArg Complex.re he
      simp only [add_re, one_re, zero_re] at he'
      linarith [hh.1]
    apply DifferentiableAt.differentiableWithinAt
    change DifferentiableAt ℂ (fun s => L s * P s / (s * (s + 1))) s
    exact ((hL s hn.2).mul (hP s)).div (by fun_prop) (mul_ne_zero hn.1 hn1)
  have hbound (g : ℂ → ℂ) (a : ℂ) (hg : DifferentiableAt ℂ g a) :
      (fun s => (g s - g a) / (s - a)) =O[𝓝[≠] a] (1 : ℂ → ℂ) := by
    have hb := hg.hasDerivAt.tendsto_slope.isBigO_one ℂ
    exact hb.congr' (Filter.Eventually.of_forall (slope_def_field g a)) Filter.EventuallyEq.rfl
  have hnear : ∀ s ∈ S, (f - fun v => A s / (v - s)) =O[𝓝[≠] s] (1 : ℂ → ℂ) := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · let g (v : ℂ) := L v * P v / (v + 1)
      have hg : DifferentiableAt ℂ g 0 :=
        ((hL 0 (Ne.symm hp0)).mul (hP 0)).div (by fun_prop) (by norm_num)
      refine (hbound g 0 hg).congr' (Filter.Eventually.of_forall fun v => ?_) Filter.EventuallyEq.rfl
      change (g v - g 0) / (v - 0) = f v - A 0 / (v - 0)
      simp only [g, P, A, f, montgomery_mellin_integrand, L, sub_zero, Complex.cpow_zero,
        mul_one, zero_add, div_one, ↓reduceIte]
      rw [sub_div, div_div, mul_comm (v + 1) v]
    · let g (v : ℂ) := r * P v / (v * (v + 1))
      let h (v : ℂ) := R v * P v / (v * (v + 1))
      have hg : DifferentiableAt ℂ g p :=
        ((differentiableAt_const _).mul (hP p)).div (hden p) (mul_ne_zero hp0 hp1)
      have hh : ContinuousAt h p := by
        have hR : Differentiable ℂ R := (Decomp530a.regularPart_entire χ).comp (by fun_prop)
        exact (((hR p).mul (hP p)).div (hden p) (mul_ne_zero hp0 hp1)).continuousAt
      have hB : h =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
        (hh.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
      refine ((hbound g p hg).add hB).congr' ?_ Filter.EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with v hv
      have hvp : v ≠ p := hv
      have hdecomp := Decomp530a.LFunction_eq_regularPart_add_pole χ (hpole v hvp)
      rw [show v + (t : ℂ) * I - 1 = v - p by dsimp [p]; ring] at hdecomp
      change L v = R v + r / (v - p) at hdecomp
      change (g v - g p) / (v - p) + h v = f v - A p / (v - p)
      have hA : A p = g p := by simp [A, g, hp0]
      rw [hA, sub_div]
      change _ = L v * P v / (v * (v + 1)) - _
      rw [hdecomp, add_mul, add_div]
      dsimp [g, h]
      ring
  have hm := DecompC165a.Contour230.residueTheorem_finset hre him S A hS hDiff hnear
  rw [show S = insert 0 {p} from rfl, Finset.sum_insert (by simpa using Ne.symm hp0),
    Finset.sum_singleton] at hm
  simpa only [A, P, L, ite_eq_left rfl, ite_eq_right hp0, zero_add,
    show p + 1 = 2 - (t : ℂ) * I by dsimp [p]; ring] using hm

/-- LEAF. Class EASY. Montgomery page 159, passage from rectangular
contours to the full vertical integrals when the horizontal edges vanish. -/
theorem montgomery_vertical_shift_of_rectangles (f : ℂ → ℂ) (a b : ℝ) (R : ℂ)
    (ha : Integrable (fun v : ℝ => f ((a : ℂ) + (v : ℂ) * I)))
    (hb : Integrable (fun v : ℝ => f ((b : ℂ) + (v : ℂ) * I)))
    (hl : Tendsto (fun Y : ℝ => HIntegral f a b (-Y)) atTop (𝓝 0))
    (hu : Tendsto (fun Y : ℝ => HIntegral f a b Y) atTop (𝓝 0))
    (hR : ∀ᶠ Y : ℝ in atTop,
      RectangleIntegral' f ((a : ℂ) + ((-Y : ℝ) : ℂ) * I) ((b : ℂ) + (Y : ℂ) * I) = R) :
    VerticalIntegral' f b = R + VerticalIntegral' f a := by
  have hv (c : ℝ) (hc : Integrable (fun v : ℝ => f ((c : ℂ) + (v : ℂ) * I))) :
      Tendsto (fun Y : ℝ => VIntegral f c (-Y) Y) atTop (𝓝 (VerticalIntegral f c)) := by
    unfold VIntegral VerticalIntegral
    exact (intervalIntegral_tendsto_integral hc tendsto_neg_atTop_atBot tendsto_id).const_smul I
  have h := (((hl.sub hu).add (hv b hb)).sub (hv a ha)).const_smul (1 / (2 * (Real.pi : ℂ) * I))
  have he : (1 / (2 * (Real.pi : ℂ) * I)) • (0 - 0 + VerticalIntegral f b - VerticalIntegral f a) = R := by
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [hR] with Y hY
    simpa only [RectangleIntegral', RectangleIntegral, add_re, add_im, mul_re, mul_im,
      ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, mul_one, sub_zero, zero_add, add_zero]
      using hY.symm
  rw [sub_self, zero_add, smul_sub] at he
  exact sub_eq_iff_eq_add.mp he

/-- LEAF. Class MEDIUM. Montgomery page 160 display II.3.
Cauchy Schwarz combines the rational kernel and the weighted square mean
on the right line to yield a bound proportional to the inverse line distance. -/
theorem montgomery_right_rational_cauchy :
    ∃ K : ℝ, 0 < K ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (t : ℝ) {d : ℝ}, 0 < d → d ≤ 1 / 2 →
      let f (v : ℝ) := ‖χ.LFunction (((1 + d : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ /
        (‖((-d : ℝ) : ℂ) + (v : ℂ) * I‖ * ‖((1 - d : ℝ) : ℂ) + (v : ℂ) * I‖)
      Integrable f ∧ (∫ v : ℝ, f v) ≤ K / d := by
  let C : ℝ := 8 * Real.pi ^ 2 * Real.exp (2 * Real.pi) ^ 3
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨Real.sqrt (5 * Real.pi * C), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro q inst χ t d hd hd2
  let s (v : ℝ) : ℂ := ((1 + d : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I
  let f (v : ℝ) := ‖χ.LFunction (s v)‖
  let R (v : ℝ) := ‖((-d : ℝ) : ℂ) + (v : ℂ) * I‖ * ‖((1 - d : ℝ) : ℂ) + (v : ℂ) * I‖
  let x (v : ℝ) := Real.sqrt (1 + v ^ 2) / R v
  let y (v : ℝ) := f v / Real.sqrt (1 + v ^ 2)
  have hR (v : ℝ) : R v ^ 2 = (d ^ 2 + v ^ 2) * ((1 - d) ^ 2 + v ^ 2) := by
    dsimp [R]
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  have hd1 : 0 < 1 - d := by linarith
  have hR0 (v : ℝ) : 0 < R v := by
    have hsq : 0 < R v ^ 2 := by rw [hR]; positivity
    have hn : 0 ≤ R v := by dsimp [R]; positivity
    exact lt_of_le_of_ne hn (by
      intro he
      rw [← he] at hsq
      norm_num at hsq)
  have hS (v : ℝ) : 0 < Real.sqrt (1 + v ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hf0 (v : ℝ) : 0 ≤ f v := norm_nonneg _
  have hx0 (v : ℝ) : 0 ≤ x v := div_nonneg (hS v).le (hR0 v).le
  have hy0 (v : ℝ) : 0 ≤ y v := div_nonneg (hf0 v) (hS v).le
  have hf : Continuous f := by
    apply Continuous.norm
    apply continuous_iff_continuousAt.mpr
    intro v
    have hv : (s v).re = 1 + d := by simp [s]
    have hne : s v ≠ 1 := fun h => by
      have he := congrArg Complex.re h
      simp only [hv, one_re] at he
      linarith
    exact (χ.differentiableAt_LFunction _ (Or.inl hne)).continuousAt.comp
      (by fun_prop : ContinuousAt s v)
  have hRcon : Continuous R := by unfold R; fun_prop
  have hScon : Continuous (fun v : ℝ => Real.sqrt (1 + v ^ 2)) := by fun_prop
  have hx : Continuous x := hScon.div hRcon (fun v => (hR0 v).ne')
  have hy : Continuous y := hf.div hScon (fun v => (hS v).ne')
  have hxsq (v : ℝ) : x v ^ 2 = (1 + v ^ 2) / ((d ^ 2 + v ^ 2) * ((1 - d) ^ 2 + v ^ 2)) := by
    rw [show x v = _ from rfl, div_pow, Real.sq_sqrt (by positivity), hR]
  have hysq (v : ℝ) : y v ^ 2 = f v ^ 2 * (1 + v ^ 2)⁻¹ := by
    rw [show y v = _ from rfl, div_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
  have hxdom (v : ℝ) : x v ^ 2 ≤ 5 * (d ^ 2 + v ^ 2)⁻¹ := by
    rw [hxsq, div_mul_eq_div_div_swap, div_eq_mul_inv (a := (1 + v ^ 2) / _)]
    refine mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (show (1 / 2 : ℝ) ≤ 1 - d by linarith) 2
    nlinarith [sq_nonneg v]
  have hscale (v : ℝ) : (d ^ 2 + v ^ 2)⁻¹ =
      (d ^ 2)⁻¹ * (1 + (d⁻¹ * v) ^ 2)⁻¹ := by field_simp
  have hi : Integrable (fun v : ℝ => (d ^ 2 + v ^ 2)⁻¹) := by
    simp_rw [hscale]
    exact (integrable_inv_one_add_mul_sq (inv_ne_zero hd.ne')).const_mul _
  have hxi : Integrable (fun v => x v ^ 2) :=
    (hi.const_mul 5).mono' (hx.pow 2).aestronglyMeasurable (Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hxdom v)
  have hfb (v : ℝ) : f v ≤ 1 + 1 / d := by
    have hs : (s v).re = 1 + d := by simp [s]
    have h := Repair499Euler.LFunction_norm_le χ (show 1 < (s v).re by rw [hs]; linarith)
    simpa only [f, hs, add_sub_cancel_left] using h
  have hyi : Integrable (fun v => y v ^ 2) := by
    exact (integrable_inv_one_add_sq.const_mul ((1 + 1 / d) ^ 2)).mono'
      (hy.pow 2).aestronglyMeasurable (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hysq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hf0 v) (hfb v) 2) (by positivity))
  have hxB : (∫ v : ℝ, x v ^ 2) ≤ 5 * Real.pi / d := by
    refine (integral_mono hxi (hi.const_mul 5) hxdom).trans_eq ?_
    simp_rw [hscale, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hd)]
    field_simp
  have hyB : (∫ v : ℝ, y v ^ 2) ≤ C / d := by
    simp_rw [hysq]
    refine (dirichlet_right_weighted_square χ t hd (by linarith)).trans ?_
    have h := Repair499Euler.pseries_le (1 + 2 * d) (by linarith)
    rw [show -(1 + 2 * d) = -1 - 2 * d by ring, show 1 + 2 * d - 1 = 2 * d by ring] at h
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ hC.le
    refine h.trans ?_
    rw [← one_div]
    apply (le_div_iff₀ hd).mpr
    rw [add_mul, div_mul_eq_mul_div, one_mul, show d / (2 * d) = 1 / 2 by field_simp]
    linarith
  have hxLp := (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mpr hxi
  have hyLp := (memLp_two_iff_integrable_sq hy.aestronglyMeasurable).mpr hyi
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (Eventually.of_forall hx0) (Eventually.of_forall hy0) (by simpa using hxLp) (by simpa using hyLp)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
  have he (v : ℝ) : x v * y v = f v / R v := by dsimp [x, y]; field_simp
  have hfint : Integrable (fun v => x v * y v) := hxLp.integrable_mul hyLp
  refine ⟨by simpa only [he] using hfint, ?_⟩
  change (∫ v : ℝ, f v / R v) ≤ _
  simp_rw [← he]
  calc
    _ ≤ Real.sqrt (∫ v : ℝ, x v ^ 2) * Real.sqrt (∫ v : ℝ, y v ^ 2) := h
    _ ≤ Real.sqrt (5 * Real.pi / d) * Real.sqrt (C / d) :=
      mul_le_mul (Real.sqrt_le_sqrt hxB) (Real.sqrt_le_sqrt hyB) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity), show 5 * Real.pi / d * (C / d) = 5 * Real.pi * C / d ^ 2 by ring,
        Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]

/-- LEAF. Class MEDIUM. Montgomery page 160, the part of the shifted line
where the height in the functional equation grows with the contour variable.
A power of the height divided by the two simple factors is uniformly integrable. -/
theorem montgomery_power_rational_integral :
    ∃ K : ℝ, 0 < K ∧ ∀ {d : ℝ}, 0 < d → d ≤ 1 / 4 →
      let f (v : ℝ) := |v| ^ (1 / 2 + d) /
        (‖((-d : ℝ) : ℂ) + (v : ℂ) * I‖ * ‖((1 - d : ℝ) : ℂ) + (v : ℂ) * I‖)
      Integrable f ∧ (∫ v : ℝ, f v) ≤ K := by
  let g₀ : ℝ → ℝ := (Set.Ioc 0 1).indicator (fun v : ℝ => 2 * v ^ (-(1 / 2) : ℝ))
  let g₁ : ℝ → ℝ := (Set.Ioi 1).indicator (fun v : ℝ => v ^ (-(5 / 4) : ℝ))
  let g (v : ℝ) := g₀ |v| + g₁ |v|
  have hg₀ : Integrable g₀ := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)).const_mul 2
  have hg₁ : Integrable g₁ := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
  have hg : Integrable g := by
    have hpos : IntegrableOn g (Ioi 0) := by
      apply (hg₀.add hg₁).integrableOn.congr_fun _ measurableSet_Ioi
      intro v hv
      simp [g, abs_of_pos (show 0 < v from hv), Pi.add_apply]
    have hneg : IntegrableOn g (Iic 0) := by
      have hci : IntegrableOn g (Ici (0 : ℝ)) := Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hpos
      have h := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).2 hci
      simpa only [Function.comp_def, abs_neg, neg_preimage, neg_Ici, neg_zero, g] using h
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  have hg0 (v : ℝ) : 0 ≤ g v := by
    apply add_nonneg
    · exact indicator_nonneg (fun _ _ => mul_nonneg (by norm_num) (Real.rpow_nonneg (abs_nonneg v) _)) _
    · exact indicator_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg v) _) _
  have hgi : 0 ≤ ∫ v : ℝ, g v := integral_nonneg (show 0 ≤ g from hg0)
  refine ⟨1 + (∫ v : ℝ, g v), add_pos_of_pos_of_nonneg zero_lt_one hgi, ?_⟩
  intro d hd hd4
  let z (v : ℝ) : ℂ := ((-d : ℝ) : ℂ) + (v : ℂ) * I
  let w (v : ℝ) : ℂ := ((1 - d : ℝ) : ℂ) + (v : ℂ) * I
  let f (v : ℝ) := |v| ^ (1 / 2 + d) / (‖z v‖ * ‖w v‖)
  have hd1 : 0 < 1 - d := by linarith
  have hz (v : ℝ) : d ≤ ‖z v‖ ∧ |v| ≤ ‖z v‖ := by
    have h := And.intro (Complex.abs_re_le_norm (z v)) (Complex.abs_im_le_norm (z v))
    simpa only [z, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, zero_mul, sub_zero, zero_add, add_zero, abs_neg, abs_of_pos hd] using h
  have hw (v : ℝ) : 1 - d ≤ ‖w v‖ ∧ |v| ≤ ‖w v‖ := by
    have h := And.intro (Complex.abs_re_le_norm (w v)) (Complex.abs_im_le_norm (w v))
    simpa only [w, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, zero_mul, sub_zero, zero_add, add_zero, abs_of_pos hd1] using h
  have hR (v : ℝ) : 0 < ‖z v‖ * ‖w v‖ :=
    mul_pos (hd.trans_le (hz v).1) (hd1.trans_le (hw v).1)
  have hf0 (v : ℝ) : 0 ≤ f v := div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hR v).le
  have hfg (v : ℝ) : f v ≤ g v := by
    by_cases hzero : v = 0
    · subst v
      have he : f 0 = 0 := by
        simp only [f, abs_zero, Real.zero_rpow (show (1 / 2 : ℝ) + d ≠ 0 by linarith), zero_div]
      rw [he]
      exact hg0 0
    have hv : 0 < |v| := abs_pos.mpr hzero
    have hrw : |v| ^ (1 / 2 + d) / |v| = |v| ^ (d - 1 / 2) := by
      rw [show (1 / 2 : ℝ) + d = (d - 1 / 2) + 1 by ring, Real.rpow_add_one hv.ne']
      exact mul_div_cancel_right₀ _ hv.ne'
    by_cases hv1 : |v| ≤ 1
    · have hm : |v| ∈ Ioc (0 : ℝ) 1 := ⟨hv, hv1⟩
      rw [show g v = 2 * |v| ^ (-(1 / 2) : ℝ) by simp [g, g₀, g₁, hm, not_lt.mpr hv1]]
      calc
        _ ≤ |v| ^ (1 / 2 + d) / (|v| * (1 / 2)) := by
          apply div_le_div_of_nonneg_left (Real.rpow_nonneg hv.le _) (by positivity)
          exact mul_le_mul (hz v).2 (by linarith [(hw v).1]) (by norm_num) (norm_nonneg _)
        _ = 2 * |v| ^ (d - 1 / 2) := by rw [div_mul_eq_div_div, hrw]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hv hv1 (by linarith)) (by norm_num)
    · have hv1' : 1 < |v| := lt_of_not_ge hv1
      have hm : |v| ∉ Ioc (0 : ℝ) 1 := fun h => hv1 h.2
      rw [show g v = |v| ^ (-(5 / 4) : ℝ) by simp [g, g₀, g₁, hm, hv1']]
      calc
        _ ≤ |v| ^ (1 / 2 + d) / (|v| * |v|) := by
          apply div_le_div_of_nonneg_left (Real.rpow_nonneg hv.le _) (by positivity)
          exact mul_le_mul (hz v).2 (hw v).2 hv.le (norm_nonneg _)
        _ = |v| ^ (d - 3 / 2) := by
          rw [div_mul_eq_div_div, hrw,
            show d - 1 / 2 = (d - 3 / 2) + 1 by ring, Real.rpow_add_one hv.ne']
          exact mul_div_cancel_right₀ _ hv.ne'
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hv1'.le (by linarith)
  have hf : Continuous f := by
    apply Continuous.div
    · exact (continuous_abs : Continuous fun x : ℝ => |x|).rpow_const (fun _ => Or.inr (by linarith))
    · unfold z w
      fun_prop
    · exact fun v => (hR v).ne'
  have hfi : Integrable f := hg.mono' hf.aestronglyMeasurable (Eventually.of_forall fun v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0 v)]
    exact hfg v)
  exact ⟨hfi, (integral_mono hfi hg hfg).trans (by linarith)⟩

/-- LEAF. Class MEDIUM. Montgomery pages 159 and 160.
The shifted taper contour is absolutely integrable and has the uniform
bound obtained from the functional equation and the two real integrals. -/
theorem montgomery_left_integral_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ {q N : ℕ} [NeZero q], 0 < N →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ) {d : ℝ}, 0 < d → d ≤ 1 / 4 →
      let f (v : ℝ) := montgomery_mellin_integrand (N := N) χ t
        (((-d : ℝ) : ℂ) + (v : ℂ) * I)
      Integrable f ∧ (∫ v : ℝ, ‖f v‖) ≤
        K * ((q : ℝ) * (|t| + 2)) ^ (1 / 2 + d) / d := by
  obtain ⟨A, hA, hCauchy⟩ := montgomery_right_rational_cauchy
  obtain ⟨B, hB, hTail⟩ := montgomery_power_rational_integral
  refine ⟨8 * (A + 2 * B), by positivity, ?_⟩
  intro q N inst hN χ t d hd hd4
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter⁻¹
  let τ := |t| + 2
  let α := 1 / 2 + d
  let z (v : ℝ) : ℂ := ((-d : ℝ) : ℂ) + (v : ℂ) * I
  let w (v : ℝ) : ℂ := ((1 - d : ℝ) : ℂ) + (v : ℂ) * I
  let D (v : ℝ) := ‖z v‖ * ‖w v‖
  let s (v : ℝ) : ℂ := ((1 + d : ℝ) : ℂ) + ((-t + v : ℝ) : ℂ) * I
  let l (v : ℝ) := ‖ψ.LFunction (s (-v))‖
  let g (v : ℝ) := l v / D v
  let h (v : ℝ) := |v| ^ α / D v
  let f (v : ℝ) := montgomery_mellin_integrand (N := N) χ t (z v)
  have hτ : 1 ≤ τ := by dsimp [τ]; linarith [abs_nonneg t]
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hα₁ : α ≤ 1 := by dsimp [α]; linarith
  have hd1 : 0 < 1 - d := by linarith
  have hsum (v : ℝ) : z v + 1 = w v := by
    apply Complex.ext
    · simp [z, w]; ring
    · simp [z, w]
  have hD (v : ℝ) : 0 < D v := by
    have hz : d ≤ ‖z v‖ := by simpa [z, abs_of_pos hd] using Complex.abs_re_le_norm (z v)
    have hw : 1 - d ≤ ‖w v‖ := by simpa [w, abs_of_pos hd1] using Complex.abs_re_le_norm (w v)
    exact mul_pos (hd.trans_le hz) (hd1.trans_le hw)
  have hDneg (v : ℝ) : D (-v) = D v := by
    have hz : z (-v) = star (z v) := by simp [z]
    have hw : w (-v) = star (w v) := by simp [w]
    simp only [D, hz, hw, norm_star]
  have hg : Integrable g ∧ (∫ v : ℝ, g v) ≤ A / d := by
    let g₀ (v : ℝ) := ‖ψ.LFunction (s v)‖ / D v
    have hg₀ : Integrable g₀ ∧ (∫ v : ℝ, g₀ v) ≤ A / d :=
      hCauchy ψ (-t) hd (by linarith)
    have hcomp : g = g₀ ∘ Neg.neg := by
      funext v
      simp only [Function.comp_apply, g, g₀, l, hDneg]
    rw [hcomp]
    exact ⟨((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hg₀.1,
      by simpa only [Function.comp_apply, integral_neg_eq_self] using hg₀.2⟩
  have hhi : Integrable h ∧ (∫ v : ℝ, h v) ≤ B := hTail hd hd4
  have hl (v : ℝ) : l v ≤ 1 + 1 / d := by
    have hr : (s (-v)).re = 1 + d := by simp [s]
    have hb := Repair499Euler.LFunction_norm_le ψ (show 1 < (s (-v)).re by rw [hr]; linarith)
    simpa only [l, hr, add_sub_cancel_left] using hb
  have hphase (v : ℝ) : (|t + v| + 2) ^ α ≤ 2 * (τ ^ α + |v| ^ α) := by
    have hbase : |t + v| + 2 ≤ 2 * max τ |v| := by
      dsimp [τ]
      linarith [abs_add_le t v, le_max_left (|t| + 2) |v|, le_max_right (|t| + 2) |v|]
    calc
      _ ≤ (2 * max τ |v|) ^ α := Real.rpow_le_rpow (by positivity) hbase hα
      _ = 2 ^ α * (max τ |v|) ^ α :=
        Real.mul_rpow (by norm_num) (le_trans (abs_nonneg v) (le_max_right _ _))
      _ ≤ 2 * (τ ^ α + |v| ^ α) := by
        apply mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) hα₁) _ (by positivity) (by norm_num)
        rcases le_total τ |v| with he | he
        · rw [max_eq_right he]; exact le_add_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
        · rw [max_eq_left he]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hfbound (v : ℝ) : ‖f v‖ ≤ 8 * (q : ℝ) ^ α * (τ ^ α * g v + (1 + 1 / d) * h v) := by
    have hz : (z v).re = -d := by simp [z]
    have hs : z v + (t : ℂ) * I = ((-d : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I := by
      simp only [z, ofReal_add]
      ring
    have hdual : 1 - (z v + (t : ℂ) * I) = s (-v) := by
      apply Complex.ext <;> simp [z, s]
    have hb := montgomery_left_functional_factor χ (t + v) hd (by linarith)
    change ‖χ.LFunction (((-d : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ≤ _ at hb
    rw [← hs] at hb
    change _ ≤ 4 * ((q : ℝ) * (|t + v| + 2)) ^ α * ‖ψ.LFunction (1 - (z v + (t : ℂ) * I))‖ at hb
    rw [hdual, Real.mul_rpow (Nat.cast_nonneg _) (by positivity)] at hb
    have hNpow : ‖(N : ℂ) ^ z v‖ ≤ 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hN, hz]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
    have hphase' : 4 * ((q : ℝ) ^ α * (|t + v| + 2) ^ α) ≤
        4 * (q : ℝ) ^ α * (2 * (τ ^ α + |v| ^ α)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hphase v) (by positivity)
    have hL := hb.trans (mul_le_mul_of_nonneg_right hphase' (norm_nonneg _))
    change ‖χ.LFunction (z v + (t : ℂ) * I) * (N : ℂ) ^ z v / (z v * (z v + 1))‖ ≤ _
    rw [norm_div, norm_mul, norm_mul, hsum]
    calc
      _ ≤ (4 * (q : ℝ) ^ α * (2 * (τ ^ α + |v| ^ α)) * l v) / D v := by
        apply div_le_div_of_nonneg_right _ (hD v).le
        exact (mul_le_of_le_one_right (norm_nonneg _) hNpow).trans hL
      _ = 8 * (q : ℝ) ^ α * (τ ^ α * g v + l v * h v) := by dsimp [g, h]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add_right (mul_le_mul_of_nonneg_right (hl v)
          (div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hD v).le)) _
  have hfcon : Continuous f := by
    have hχ : Continuous (fun v => χ.LFunction (z v + (t : ℂ) * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro v
      have hne : z v + (t : ℂ) * I ≠ 1 := by
        intro he
        have hr := congrArg Complex.re he
        simp [z] at hr
        linarith
      have hχ := (χ.differentiableAt_LFunction _ (Or.inl hne)).continuousAt
      have hzv : ContinuousAt (fun u : ℝ => z u + (t : ℂ) * I) v := by unfold z; fun_prop
      exact ContinuousAt.comp' (f := fun u : ℝ => z u + (t : ℂ) * I) (x := v) hχ hzv
    have hpow : Continuous (fun v => (N : ℂ) ^ z v) :=
      Continuous.const_cpow (by unfold z; fun_prop) (Or.inl (by exact_mod_cast hN.ne'))
    apply Continuous.div (hχ.mul hpow)
    · unfold z; fun_prop
    · intro v he
      have hn := congrArg norm he
      exact (hD v).ne' (by simpa only [D, norm_mul, norm_zero, hsum] using hn)
  have hmajor : Integrable (fun v => 8 * (q : ℝ) ^ α *
      (τ ^ α * g v + (1 + 1 / d) * h v)) :=
    ((hg.1.const_mul _).add (hhi.1.const_mul _)).const_mul _
  have hfi : Integrable f := hmajor.mono' hfcon.aestronglyMeasurable (Eventually.of_forall hfbound)
  have hd' : 1 + 1 / d ≤ 2 / d := by
    apply (le_div_iff₀ hd).mpr
    field_simp
    linarith
  refine ⟨hfi, (integral_mono hfi.norm hmajor hfbound).trans ?_⟩
  simp only [integral_const_mul, integral_add (hg.1.const_mul _) (hhi.1.const_mul _)]
  have hτpow : 1 ≤ τ ^ α := Real.one_le_rpow hτ hα
  calc
    _ ≤ 8 * (q : ℝ) ^ α * (τ ^ α * (A / d) + (2 / d) * B) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hg.2 (by positivity))
        (mul_le_mul hd' hhi.2 (integral_nonneg (show 0 ≤ h from fun v =>
          div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hD v).le)) (by positivity))) (by positivity)
    _ ≤ 8 * (q : ℝ) ^ α * (τ ^ α * (A / d) + (2 / d) * B * τ ^ α) := by
      apply mul_le_mul_of_nonneg_left (add_le_add_right _ _) (by positivity)
      exact le_mul_of_one_le_right (by positivity) hτpow
    _ = _ := by rw [Real.mul_rpow (Nat.cast_nonneg _) (by positivity : 0 ≤ τ)]; ring

/-- LEAF. Class MEDIUM. Montgomery page 159, the horizontal edges vanish
when the two-sided height of the tapered Perron rectangle tends to infinity. -/
theorem montgomery_horizontal_integrals_tendsto_zero {q N : ℕ} [NeZero q] (hN : 0 < N)
    (χ : DirichletCharacter ℂ q) (t : ℝ) {d : ℝ} (hd : 0 < d) (hdh : d < 1 / 2) :
    Tendsto (fun Y : ℝ => HIntegral (montgomery_mellin_integrand (N := N) χ t) (-d) 2 (-Y))
        atTop (𝓝 0) ∧
      Tendsto (fun Y : ℝ => HIntegral (montgomery_mellin_integrand (N := N) χ t) (-d) 2 Y)
        atTop (𝓝 0) := by
  obtain ⟨K, hK, hstrip⟩ := montgomery_regular_strip_bound
  let A : ℝ := 5 + 4 / d
  let C : ℝ := 4 * (K * A * q + A + 1) * (N : ℝ) ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hNN : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL (u σ : ℝ) (hu : |t| + 1 ≤ |u|) (hσl : -d ≤ σ) (hσr : σ ≤ 2) :
      ‖χ.LFunction ((σ : ℂ) + ((u + t : ℝ) : ℂ) * I)‖ ≤
        4 * (K * A * q + A + 1) * |u| := by
    let s : ℂ := (σ : ℂ) + ((u + t : ℝ) : ℂ) * I
    have hsre : s.re = σ := by simp [s]
    have hsi : s.im = u + t := by simp [s]
    have hu1 : 1 ≤ |u| := by linarith [abs_nonneg t]
    by_cases hσ : σ ≤ 1 + d
    · let P := (q : ℝ) * (|u + t| + 2)
      have hP1 : 1 ≤ P := one_le_mul_of_one_le_of_one_le hq (by linarith [abs_nonneg (u + t)])
      have hP : P ≤ (q : ℝ) * (4 * |u|) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
        linarith [abs_add_le u t]
      have hb : 1 ≤ ‖s - 1‖ := by
        have h := Complex.abs_im_le_norm (s - 1)
        simp only [sub_im, one_im, hsi, sub_zero] at h
        have hh := abs_add_le (u + t) (-t)
        rw [abs_neg, show u + t + -t = u by ring] at hh
        linarith
      have hs : s ≠ 1 := fun h => by simp [h] at hb; linarith
      have hc : 1 / ‖s - 1‖ ≤ 1 := by
        simpa using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hb
      have hstrip' : ‖Decomp530a.regularPart χ s‖ ≤ K * A * P ^ ((1 + d - σ) / 2) :=
        hstrip χ (u + t) hd hdh hσl hσ
      have hR : ‖Decomp530a.regularPart χ s‖ ≤ K * A * ((q : ℝ) * (4 * |u|)) :=
        hstrip'.trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_self_of_one_le hP1 (by linarith)).trans hP) (by positivity))
      refine ((Decomp530a.pole_norm_bounds χ hs).2.trans (add_le_add hR hc)).trans ?_
      nlinarith [mul_nonneg hA.le (abs_nonneg u)]
    · have hs : 1 < s.re := by rw [hsre]; linarith
      have h := Repair499Euler.LFunction_norm_le χ hs
      have hq' : 1 / (s.re - 1) ≤ 1 / d :=
        one_div_le_one_div_of_le hd (by rw [hsre]; linarith)
      refine (h.trans (add_le_add (le_refl 1) hq')).trans ?_
      have hA' : 1 + 1 / d ≤ A := by
        dsimp [A]
        rw [show 4 / d = 4 * (1 / d) by ring]
        linarith [show 0 ≤ 1 / d by positivity]
      have hs₁ : A ≤ K * A * q + A + 1 := by nlinarith [show 0 ≤ K * A * q by positivity]
      have hs₂ := le_mul_of_one_le_right (show 0 ≤ K * A * q + A + 1 by positivity) hu1
      exact hA'.trans (hs₁.trans (hs₂.trans (by
        nlinarith [mul_nonneg (show 0 ≤ K * A * q + A + 1 by positivity) (abs_nonneg u)])))
  have hbound (u σ : ℝ) (hu : |t| + 1 ≤ |u|) (hσl : -d ≤ σ) (hσr : σ ≤ 2) :
      ‖montgomery_mellin_integrand (N := N) χ t ((σ : ℂ) + (u : ℂ) * I)‖ ≤ C / |u| := by
    let z : ℂ := (σ : ℂ) + (u : ℂ) * I
    have hz : z.re = σ ∧ z.im = u := by simp [z]
    have hu0 : 0 < |u| := by linarith [abs_nonneg t]
    have hzn : |u| ≤ ‖z‖ := by simpa only [hz.2] using Complex.abs_im_le_norm z
    have hzn1 : |u| ≤ ‖z + 1‖ := by
      simpa only [add_im, one_im, add_zero, hz.2] using Complex.abs_im_le_norm (z + 1)
    have hpow : ‖(N : ℂ) ^ z‖ ≤ (N : ℝ) ^ 2 := by
      rw [Complex.norm_natCast_cpow_of_pos hN, hz.1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hNN (by norm_num; exact hσr)
    have hzadd : z + (t : ℂ) * I = (σ : ℂ) + ((u + t : ℝ) : ℂ) * I := by
      simp only [z, ofReal_add]
      ring
    change ‖montgomery_mellin_integrand (N := N) χ t z‖ ≤ _
    rw [montgomery_mellin_integrand, norm_div, norm_mul, norm_mul, hzadd]
    calc
      _ ≤ (4 * (K * A * q + A + 1) * |u| * (N : ℝ) ^ 2) / (|u| * |u|) :=
        div_le_div₀ (by positivity) (mul_le_mul (hL u σ hu hσl hσr) hpow (norm_nonneg _) (by positivity))
          (by positivity) (mul_le_mul hzn hzn1 hu0.le (norm_nonneg _))
      _ = _ := by dsimp [C]; field_simp
  have hT (k : ℝ) (hk : |k| = 1) :
      Tendsto (fun Y : ℝ => HIntegral (montgomery_mellin_integrand (N := N) χ t) (-d) 2 (k * Y))
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hz : Tendsto (fun Y : ℝ => ((2 + d) * C) * Y⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul ((2 + d) * C)
    refine squeeze_zero' (f := fun Y : ℝ => ‖HIntegral (montgomery_mellin_integrand (N := N) χ t) (-d) 2 (k * Y)‖)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
    filter_upwards [eventually_ge_atTop (|t| + 1)] with Y hY
    have hY0 : 0 < Y := by linarith [abs_nonneg t]
    have huk : |k * Y| = Y := by rw [abs_mul, hk, one_mul, abs_of_pos hY0]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun σ : ℝ => montgomery_mellin_integrand (N := N) χ t ((σ : ℂ) + ((k * Y : ℝ) : ℂ) * I))
      (a := -d) (b := 2) (C := C / Y) (fun σ hσ => by
        rw [Set.uIoc_of_le (by linarith : -d ≤ 2)] at hσ
        simpa only [huk] using hbound (k * Y) σ (by rwa [huk]) hσ.1.le hσ.2)
    exact h.trans_eq (by
      rw [sub_neg_eq_add, abs_of_pos (show (0 : ℝ) < 2 + d by linarith), div_eq_mul_inv]
      ring)
  exact ⟨by simpa using hT (-1) (by norm_num), by simpa using hT 1 (by norm_num)⟩

open LeanLab.Linnik.ExplicitFormula (KK KK_integrable KK_continuous)

/-- LEAF. Class MEDIUM. Montgomery page 159, the tapered sum after moving
the contour to the left of zero. The two residues and the full shifted
vertical integral are retained. -/
theorem tapered_character_sum_shifted_mellin {q N : ℕ} [NeZero q] (hN : 0 < N)
    (χ : DirichletCharacter ℂ q) (t : ℝ) {d : ℝ} (hd : 0 < d) (hd4 : d ≤ 1 / 4) :
    tapered_character_sum N χ t =
      χ.LFunction ((t : ℂ) * I) +
        Decomp530a.poleResidue χ * (N : ℂ) ^ (1 - (t : ℂ) * I) /
          ((1 - (t : ℂ) * I) * (2 - (t : ℂ) * I)) +
        (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ,
          montgomery_mellin_integrand (N := N) χ t (((-d : ℝ) : ℂ) + (v : ℂ) * I) := by
  let f := montgomery_mellin_integrand (N := N) χ t
  let z (v : ℝ) : ℂ := 2 + (v : ℂ) * I
  let R := χ.LFunction ((t : ℂ) * I) +
    Decomp530a.poleResidue χ * (N : ℂ) ^ (1 - (t : ℂ) * I) /
      ((1 - (t : ℂ) * I) * (2 - (t : ℂ) * I))
  have hf (v : ℝ) : f (z v) = χ.LFunction (2 + ((t + v : ℝ) : ℂ) * I) *
      (N : ℂ) ^ z v * KK 1 v := by
    have he : z v + (t : ℂ) * I = 2 + ((t + v : ℝ) : ℂ) * I := by
      simp only [z, ofReal_add]
      ring
    change χ.LFunction (z v + (t : ℂ) * I) * (N : ℂ) ^ z v / (z v * (z v + 1)) = _
    rw [he, div_eq_mul_inv]
    congr 1
    unfold KK
    have h1 : ((1 : ℂ) + (v : ℂ) * I + 1) = z v := by unfold z; ring
    have h2 : ((1 : ℂ) + (v : ℂ) * I + 2) = z v + 1 := by unfold z; ring
    simp only [ofReal_one, h1, h2, one_div]
  have hr : Integrable (fun v : ℝ => f (z v)) := by
    have hL : Continuous (fun v : ℝ => χ.LFunction (2 + ((t + v : ℝ) : ℂ) * I)) := by
      apply continuous_iff_continuousAt.mpr
      intro v
      let F (u : ℝ) : ℂ := 2 + ((t + u : ℝ) : ℂ) * I
      have hF : ContinuousAt F v := by unfold F; fun_prop
      have hre : (F v).re = 2 := by simp [F]
      have hne : F v ≠ 1 := fun he => by rw [he, one_re] at hre; norm_num at hre
      exact (χ.differentiableAt_LFunction _ (Or.inl hne)).continuousAt.comp hF
    have hP : Continuous (fun v => (N : ℂ) ^ z v) :=
      Continuous.const_cpow (by unfold z; fun_prop) (Or.inl (by exact_mod_cast hN.ne'))
    simp_rw [hf]
    apply ((KK_integrable zero_le_one).norm.const_mul (2 * (N : ℝ) ^ 2)).mono'
      ((hL.mul hP).mul (KK_continuous zero_le_one)).aestronglyMeasurable
    apply Eventually.of_forall
    intro v
    have hre : (2 + ((t + v : ℝ) : ℂ) * I).re = 2 := by simp
    have h := Repair499Euler.LFunction_norm_le χ (show 1 < (2 + ((t + v : ℝ) : ℂ) * I).re by
      rw [hre]; norm_num)
    have hL' : ‖χ.LFunction (2 + ((t + v : ℝ) : ℂ) * I)‖ ≤ 2 := by norm_num [hre] at h ⊢; exact h
    simp only [Pi.mul_apply]
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hN,
      show (z v).re = (2 : ℕ) by simp [z], Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL' (sq_nonneg _)) (norm_nonneg _)
  obtain ⟨K, hK, hleft⟩ := montgomery_left_integral_bound
  obtain ⟨hl, hu⟩ := montgomery_horizontal_integrals_tendsto_zero hN χ t hd (by linarith)
  have hRect : ∀ᶠ Y : ℝ in atTop, RectangleIntegral' f
      (((-d : ℝ) : ℂ) + ((-Y : ℝ) : ℂ) * I) ((2 : ℝ) + (Y : ℂ) * I) = R := by
    filter_upwards [eventually_gt_atTop |t|] with Y hY
    simpa only [ofReal_ofNat] using montgomery_rectangle_residues hN χ t hd (by linarith) hY
  have hshift := montgomery_vertical_shift_of_rectangles f (-d) 2 R
    (hleft hN χ t hd hd4).1 (by simpa only [ofReal_ofNat] using hr) hl hu hRect
  have hV (a : ℝ) : VerticalIntegral' f a = (1 / (2 * (Real.pi : ℂ))) *
      ∫ v : ℝ, f ((a : ℂ) + (v : ℂ) * I) := by
    rw [VerticalIntegral', VerticalIntegral, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    congr 1
    field_simp [Complex.I_ne_zero]
  rw [hV, hV, ofReal_ofNat] at hshift
  have hi : (∫ v : ℝ, χ.LFunction (2 + ((t + v : ℝ) : ℂ) * I) * (N : ℂ) ^ z v * KK 1 v) =
      ∫ v : ℝ, f (z v) := integral_congr_ae (Eventually.of_forall fun v => (hf v).symm)
  rw [tapered_character_sum_mellin hN χ t, hi]
  exact hshift

/-- LEAF. Class MEDIUM. Montgomery page 157 display II.1 on the imaginary axis.
The principal pole is retained separately. This is the cited input at page 68
display 8.17. -/
theorem leaf_montgomery_tapered_kernel :
    ∃ C : ℝ, 0 < C ∧ ∀ {q N : ℕ}, 1 ≤ q → 1 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q) (t : ℝ),
        ‖tapered_character_sum N χ t‖ ≤ C *
          (Real.sqrt ((q : ℝ) * (|t| + 2)) * Real.log ((q : ℝ) * (|t| + 2)) +
            if χ = 1 then (N : ℝ) / (|t| + 2) ^ 2 else 0) := by
  obtain ⟨A, hA, hAxis⟩ := montgomery_axis_residue_bound
  obtain ⟨B, hB, hLeft⟩ := montgomery_left_integral_bound
  let C := (A + Real.exp 1 * B) * (1 + 4 / Real.log 2) + 5
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro q N hq hN χ t
  let : NeZero q := ⟨by omega⟩
  have hN' : 0 < N := by omega
  have hQ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let P := (q : ℝ) * (|t| + 2)
  have hP2 : 2 ≤ P := by
    change 2 ≤ (q : ℝ) * (|t| + 2)
    nlinarith [abs_nonneg t, mul_nonneg (show 0 ≤ (q : ℝ) - 1 by linarith) (abs_nonneg t)]
  have hP : 0 < P := by linarith
  have hlog : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP2
  have hlog' : 0 < Real.log P := hlog2.trans_le hlog
  let d := (4 + Real.log P)⁻¹
  have hd : 0 < d := inv_pos.mpr (by positivity)
  have hd4 : d ≤ 1 / 4 := by
    dsimp [d]
    simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4)
      (show 4 ≤ 4 + Real.log P by linarith)
  have hdp : P ^ d ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hP]
    apply Real.exp_le_exp.mpr
    dsimp [d]
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr (by linarith)
  let f (v : ℝ) := montgomery_mellin_integrand (N := N) χ t
    (((-d : ℝ) : ℂ) + (v : ℂ) * I)
  have hL := hLeft hN' χ t hd hd4
  have hnorm : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, f v‖ ≤ ∫ v : ℝ, ‖f v‖ := by
    have hCnorm : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1 := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      exact (div_le_one (by positivity)).mpr (by linarith [Real.pi_gt_three])
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hCnorm).trans (norm_integral_le_integral_norm _)
  have hleftB : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, f v‖ ≤
      Real.exp 1 * B * Real.sqrt P * (4 + Real.log P) := by
    refine (hnorm.trans hL.2).trans ?_
    change B * P ^ (1 / 2 + d) / d ≤ _
    rw [Real.rpow_add hP, ← Real.sqrt_eq_rpow]
    calc
      _ ≤ B * (Real.sqrt P * Real.exp 1) / d :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdp (Real.sqrt_nonneg _)) hB.le) hd.le
      _ = _ := by dsimp [d]; field_simp
  let pole := Decomp530a.poleResidue χ * (N : ℂ) ^ (1 - (t : ℂ) * I) /
    ((1 - (t : ℂ) * I) * (2 - (t : ℂ) * I))
  let J := if χ = 1 then (N : ℝ) / (|t| + 2) ^ 2 else 0
  have hJ : 0 ≤ J := by dsimp [J]; split <;> positivity
  have hpole : ‖pole‖ ≤ 5 * J := by
    by_cases he : χ = 1
    · have h := montgomery_principal_pole_bound (N := (N : ℝ)) (by exact_mod_cast hN') t
        (Decomp530a.poleResidue_norm_le χ)
      simpa only [pole, J, ite_eq_left he, ofReal_natCast, mul_div_assoc] using h
    · simp [pole, J, Decomp530a.poleResidue, he]
  have hlogB : 4 + Real.log P ≤ (1 + 4 / Real.log 2) * Real.log P := by
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 / Real.log 2 by positivity)
    have he : 4 / Real.log 2 * Real.log 2 = 4 := by field_simp
    nlinarith [h]
  have hC₁ : (A + Real.exp 1 * B) * (1 + 4 / Real.log 2) ≤ C := by dsimp [C]; linarith
  have hC₂ : 5 ≤ C := by
    dsimp [C]
    linarith [show 0 ≤ (A + Real.exp 1 * B) * (1 + 4 / Real.log 2) by positivity]
  rw [tapered_character_sum_shifted_mellin hN' χ t hd hd4]
  suffices he : ‖χ.LFunction ((t : ℂ) * I) + pole + (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, f v‖ ≤
      C * (Real.sqrt P * Real.log P + J) by
    by_cases hχ : χ = 1 <;> simpa only [f, pole, P, J, hχ, ite_true, ite_false] using he
  calc
    _ ≤ (‖χ.LFunction ((t : ℂ) * I)‖ + ‖pole‖) + ‖(1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, f v‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (A * Real.sqrt P * (4 + Real.log P) + 5 * J) +
        Real.exp 1 * B * Real.sqrt P * (4 + Real.log P) :=
      add_le_add (add_le_add (hAxis χ t) hpole) hleftB
    _ = ((A + Real.exp 1 * B) * Real.sqrt P) * (4 + Real.log P) + 5 * J := by ring
    _ ≤ ((A + Real.exp 1 * B) * (1 + 4 / Real.log 2)) * (Real.sqrt P * Real.log P) + 5 * J :=
      (add_le_add_left (mul_le_mul_of_nonneg_left hlogB (by positivity)) _).trans_eq (by ring)
    _ ≤ C * (Real.sqrt P * Real.log P) + C * J :=
      add_le_add (mul_le_mul_of_nonneg_right hC₁ (by positivity)) (mul_le_mul_of_nonneg_right hC₂ hJ)
    _ = C * (Real.sqrt P * Real.log P + J) := by ring

end MontgomeryContour

section CenteredSampling

open MeasureTheory
open MeanSquareC165

/-- LEAF. Class EASY. P0069 pages 11 and 12, continuous mean value sampling.
Center the logarithmic derivative at the scale F. The coefficient energy
then costs a constant depending only on the two fixed endpoints. -/
theorem centered_log_weight_energy_le (a : ℕ → ℂ) {c1 c2 F : ℝ}
    (hc1 : 0 < c1) (hc2 : c1 < c2) (hF : 0 < F) :
    energy (fun n => ((Real.log n - Real.log F : ℝ) : ℂ) * a n) c1 c2 F ≤
      (|Real.log c1| + |Real.log c2|) ^ 2 * energy a c1 c2 F := by
  unfold energy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
  have hpos : 0 < (n : ℝ) := (mul_pos hc1 hF).trans hlo
  have hl := Real.log_le_log (mul_pos hc1 hF) hlo.le
  have hu := Real.log_le_log hpos hhi.le
  rw [Real.log_mul hc1.ne' hF.ne'] at hl
  rw [Real.log_mul (hc1.trans hc2).ne' hF.ne'] at hu
  have hbound : |Real.log n - Real.log F| ≤ |Real.log c1| + |Real.log c2| := by
    apply abs_le.mpr
    constructor
    · linarith [neg_abs_le (Real.log c1), abs_nonneg (Real.log c2)]
    · linarith [le_abs_self (Real.log c2), abs_nonneg (Real.log c1)]
  rw [norm_mul, norm_real, Real.norm_eq_abs, mul_pow]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbound 2) (sq_nonneg _))
    hpos.le).trans_eq ?_
  ring

/-- LEAF. Class MEDIUM. P0069 pages 11 and 12, sampling on a fixed
multiplicative band. Multiplication by the unit phase from log F keeps
the values unchanged in norm and bounds the centered derivative. -/
theorem centered_dirPoly_derivative (a : ℕ → ℂ) {c1 c2 F : ℝ} {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hlo : 0 < c1 * F) (t : ℝ) :
    let u (v : ℝ) := Complex.exp ((((Real.log F * v : ℝ) : ℂ)) * I)
    let a' (n : ℕ) := ((Real.log n - Real.log F : ℝ) : ℂ) * a n
    HasDerivAt (fun v => u v * Thm4.dirPoly a c1 c2 F χ (Thm4.half v))
      (u t * (-I * Thm4.dirPoly a' c1 c2 F χ (Thm4.half t))) t := by
  let u (v : ℝ) := Complex.exp (((Real.log F * v : ℝ) : ℂ) * I)
  have hu : HasDerivAt u (u t * ((Real.log F : ℂ) * I)) t := by
    have hcast : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using! Complex.ofRealCLM.hasDerivAt (x := t)
    have he := ((hcast.const_mul (Real.log F : ℂ)).mul_const I).cexp
    simpa only [u, ofReal_mul, mul_one] using he
  have hp := Decomp513b.dirPoly_hasDerivAt a c1 c2 F χ hlo t
  convert hu.mul hp using 1
  unfold Thm4.dirPoly
  simp only [ofReal_sub, sub_mul]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-- LEAF. Class MEDIUM. P0069 page 11 display 3.3 and page 12 sampling.
The continuous fixed-modulus mean value yields a logarithm-free sampled
mean value after centering the frequencies on the fixed multiplicative band. -/
theorem hybrid_mean_square_without_log_of_continuous
    (hcont : ∀ {q : ℕ} [NeZero q] (a : ℕ → ℂ) {c1 c2 F T : ℝ}, 0 < c1 * F → 1 ≤ T →
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖Thm4.dirPoly a c1 c2 F χ (Thm4.half t)‖ ^ 2) ≤
        (2 * Real.pi ^ 3) * ((q : ℝ) * T + c2 * F) * energy a c1 c2 F)
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {F T : ℝ}, 0 < F → 1 ≤ T →
      ∀ (a : ℕ → ℂ) (S : Finset (ℝ × DirichletCharacter ℂ q)), Thm4.WellSpaced S →
      (∀ p ∈ S, |p.1| ≤ T) →
      (∑ p ∈ S, ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖ ^ 2) ≤
        C * ((q : ℝ) * T + F) * energy a c1 c2 F := by
  let D := |Real.log c1| + |Real.log c2|
  let K := 2 * Real.pi ^ 3
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hc2' : 0 < c2 := hc1.trans hc2
  refine ⟨(2 + D ^ 2) * K * (2 + c2), by positivity, ?_⟩
  intro q inst F T hF hT a S hs ht
  let H := K * ((q : ℝ) * (T + 1) + c2 * F)
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hlo : 0 < c1 * F := mul_pos hc1 hF
  let u (v : ℝ) := Complex.exp (((Real.log F * v : ℝ) : ℂ) * I)
  let a' (n : ℕ) := ((Real.log n - Real.log F : ℝ) : ℂ) * a n
  let f (χ : DirichletCharacter ℂ q) (t : ℝ) := u t * Thm4.dirPoly a c1 c2 F χ (Thm4.half t)
  let g (χ : DirichletCharacter ℂ q) (t : ℝ) := u t * (-I * Thm4.dirPoly a' c1 c2 F χ (Thm4.half t))
  have hu : Continuous u := by unfold u; fun_prop
  have hunorm (v : ℝ) : ‖u v‖ = 1 := by simp [u, Complex.norm_exp]
  have hfnorm (χ : DirichletCharacter ℂ q) (t : ℝ) :
      ‖f χ t‖ = ‖Thm4.dirPoly a c1 c2 F χ (Thm4.half t)‖ := by
    simp only [f, norm_mul, hunorm, one_mul]
  have hgnorm (χ : DirichletCharacter ℂ q) (t : ℝ) :
      ‖g χ t‖ = ‖Thm4.dirPoly a' c1 c2 F χ (Thm4.half t)‖ := by
    simp only [g, norm_mul, hunorm, norm_neg, Complex.norm_I, one_mul]
  have hf (χ : DirichletCharacter ℂ q) (t : ℝ) : HasDerivAt (f χ) (g χ t) t :=
    centered_dirPoly_derivative a χ hlo t
  have hg (χ : DirichletCharacter ℂ q) : Continuous (g χ) :=
    hu.mul (continuous_const.mul (Decomp513b.dirPoly_contDiff a' c1 c2 F χ hlo).continuous)
  have hsample := Decomp513a.character_square_sampling_scaled S f g hf hg hs
    (show 0 ≤ T by linarith) (by norm_num : (0 : ℝ) < 1) ht
  have hmoment (b : ℕ → ℂ) :
      (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..(T + 1),
        ‖Thm4.dirPoly b c1 c2 F χ (Thm4.half t)‖ ^ 2) ≤ H * energy b c1 c2 F := by
    refine (Finset.sum_le_sum fun χ _ => ?_).trans (hcont b hlo (by linarith : 1 ≤ T + 1))
    have hc := (Decomp513b.dirPoly_contDiff b c1 c2 F χ hlo).continuous.norm.pow 2
    exact intervalIntegral.integral_mono_interval
      (by linarith : -(T + 1) ≤ -T) (by linarith : -T ≤ T + 1) le_rfl
      (Filter.Eventually.of_forall (fun _ => sq_nonneg _)) (hc.intervalIntegrable _ _)
  have hA : (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..(T + 1), ‖f χ t‖ ^ 2) ≤
      H * energy a c1 c2 F := by simpa only [hfnorm] using hmoment a
  have hB : (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..(T + 1), ‖g χ t‖ ^ 2) ≤
      H * (D ^ 2 * energy a c1 c2 F) := by
    simp only [hgnorm]
    exact (hmoment a').trans (mul_le_mul_of_nonneg_left (centered_log_weight_energy_le a hc1 hc2 hF) hH)
  have hE : 0 ≤ energy a c1 c2 F :=
    Finset.sum_nonneg (fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hbracket : (q : ℝ) * (T + 1) + c2 * F ≤ (2 + c2) * ((q : ℝ) * T + F) := by
    have hqT : (q : ℝ) ≤ (q : ℝ) * T := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hT (show 0 ≤ (q : ℝ) by positivity)
    nlinarith [mul_nonneg hc2'.le (show 0 ≤ (q : ℝ) * T by positivity)]
  have hs' : (∑ p ∈ S, ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖ ^ 2) ≤
      2 * (∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..(T + 1), ‖f χ t‖ ^ 2) +
        ∑ χ : DirichletCharacter ℂ q, ∫ t in (-T)..(T + 1), ‖g χ t‖ ^ 2 := by
    simpa only [hfnorm, show (1 : ℝ) + 1 = 2 by norm_num, inv_one, one_mul] using hsample
  refine hs'.trans ?_
  calc
    _ ≤ 2 * (H * energy a c1 c2 F) + H * (D ^ 2 * energy a c1 c2 F) :=
      add_le_add (mul_le_mul_of_nonneg_left hA (by norm_num)) hB
    _ = ((2 + D ^ 2) * K) * ((q : ℝ) * (T + 1) + c2 * F) * energy a c1 c2 F := by dsimp [H]; ring
    _ ≤ ((2 + D ^ 2) * K) * ((2 + c2) * ((q : ℝ) * T + F)) * energy a c1 c2 F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbracket (by positivity)) hE
    _ = _ := by ring

/-- LEAF. Class EASY. P0069 page 11 displays 3.3 and 3.4.
A logarithm-free mean square controls the count when either the fourth
power threshold is low or the conductor-height product is small. -/
theorem mean_square_logfree_threshold {R C D G F Q T L V : ℝ}
    (hC : 0 ≤ C) (hD : 1 ≤ D) (hG : 0 ≤ G) (hF : 0 ≤ F) (hQ : 0 ≤ Q)
    (hT : 0 ≤ T) (hL : 1 ≤ L) (hV : 0 < V)
    (hmoment : R * V ^ 2 ≤ C * (Q * T + F) * G)
    (hshort : V ^ 4 ≤ D * G ^ 2 * F * L ^ 2 ∨ Q * T ≤ F * L ^ 2) :
    R ≤ (2 * C * D) * L ^ 2 * (G * F / V ^ 2 + G ^ 3 * F * Q * T / V ^ 6) := by
  let A := G * F / V ^ 2
  let B := G ^ 3 * F * Q * T / V ^ 6
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL2 : 1 ≤ L ^ 2 := by
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hL 2
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  have hM := (le_div_iff₀ (sq_pos_of_pos hV)).mpr hmoment
  rcases hshort with ht | hqT
  · have hb := mul_le_mul_of_nonneg_right ht (show 0 ≤ C * G * Q * T / V ^ 6 by positivity)
    have hc : C * (G * Q * T / V ^ 2) ≤ (C * D * L ^ 2) * B := by
      dsimp [B]
      convert hb using 1 <;> field_simp
    calc
      _ ≤ C * A + C * (G * Q * T / V ^ 2) := hM.trans_eq (by dsimp [A]; ring)
      _ ≤ (C * D * L ^ 2) * A + (C * D * L ^ 2) * B :=
        add_le_add (mul_le_mul_of_nonneg_right (by
          rw [mul_assoc]
          exact le_mul_of_one_le_right hC (one_le_mul_of_one_le_of_one_le hD hL2)) hA) hc
      _ = (C * D * L ^ 2) * (A + B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (mul_nonneg hC hD0) (sq_nonneg L)]) (add_nonneg hA hB)
  · have hsum : Q * T + F ≤ 2 * L ^ 2 * F := by
      nlinarith [mul_nonneg hF (sub_nonneg.mpr hL2)]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hC) hG
    calc
      _ ≤ C * (2 * L ^ 2 * F) * G / V ^ 2 :=
        hM.trans (div_le_div_of_nonneg_right hh (sq_nonneg V))
      _ = ((2 * C) * L ^ 2) * A := by dsimp [A]; ring
      _ ≤ ((2 * C * D) * L ^ 2) * A := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (show 0 ≤ 2 * C by positivity) hD) (sq_nonneg L)) hA
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hB) (by positivity)

/-- LEAF. Class EASY. P0069 page 11 displays 3.3 and 3.4.
The scalar square-mean implication is false even with no logarithmic loss.
These parameters are a test of the numerical hypotheses of that implication. -/
theorem logfree_moment_insufficient_in_short_scale (K : ℝ) :
    ∃ (x F V R : ℝ) (q : ℕ), 12 ≤ x ∧ 2 ≤ F ∧ F ≤ x ∧ 0 < V ∧ 1 ≤ q ∧
      (q : ℝ) ≤ x ∧ R * V ^ 2 ≤ 3 * (q : ℝ) + F ∧
      F * Real.log x ^ 2 < V ^ 4 ∧ V ^ 4 < 8 * (q : ℝ) * Real.log x ^ 2 ∧
      K * Real.log x ^ 2 * (F / V ^ 2 + F * (q : ℝ) * 3 / V ^ 6) < R := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1024 (1024 * (|K| + 1)))
  let y : ℝ := n
  have hy0 : 1024 < y := (le_max_left _ _).trans_lt hn
  have hy1 : 1 ≤ y := by linarith
  have hy : 0 < y := by linarith
  have hyK : 1024 * (|K| + 1) < y := (le_max_right _ _).trans_lt hn
  have hyn : 1 ≤ n := by exact_mod_cast (show (1 : ℝ) ≤ (n : ℝ) from hy1)
  let x := y ^ 8
  let F := y ^ 4
  let V := y ^ 2
  let Q : ℕ := n ^ 8
  let L := Real.log x
  have hQ : (Q : ℝ) = x := by dsimp [Q, x, y]; norm_num
  have hF : 2 ≤ F := by
    exact (le_of_lt (show 2 < y by linarith)).trans (le_self_pow₀ hy1 (by decide))
  have hFx : F ≤ x := by exact pow_le_pow_right₀ hy1 (by decide)
  have hx : 12 ≤ x := by
    exact (le_of_lt (show 12 < y by linarith)).trans (le_self_pow₀ hy1 (by decide))
  have hL : 1 ≤ L := by
    have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ x by linarith [Real.exp_one_lt_three])
    simpa only [L, Real.log_exp] using h
  have hL2 : 1 ≤ L ^ 2 := by
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hL 2
  have hup : L ^ 2 ≤ 256 * y := by
    have h := Real.log_le_rpow_div hy.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [← Real.sqrt_eq_rpow] at h
    have h' : L ≤ 16 * Real.sqrt y := by
      dsimp [L, x]
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith
    have hsq := pow_le_pow_left₀ (show 0 ≤ L by linarith) h' 2
    rw [mul_pow, Real.sq_sqrt hy.le] at hsq
    norm_num at hsq ⊢
    exact hsq
  have hFbig : 256 * y < F := by
    have h₁ : 256 * y < y * y := mul_lt_mul_of_pos_right (by linarith : 256 < y) hy
    exact h₁.trans_le (by
      rw [← pow_two]
      exact pow_le_pow_right₀ hy1 (by decide))
  refine ⟨x, F, V, F, Q, hx, hF, hFx, by positivity, one_le_pow₀ hyn, hQ.le, ?_, ?_, ?_, ?_⟩
  · have he : F * V ^ 2 = (Q : ℝ) := by rw [hQ]; dsimp [F, V, x]; ring
    rw [he]
    linarith [show 0 ≤ (Q : ℝ) by positivity, show 0 ≤ F by positivity]
  · have h := mul_lt_mul_of_pos_left (hup.trans_lt hFbig) (show 0 < F by positivity)
    convert h using 1
    dsimp [F, V]
    ring
  · have he : V ^ 4 = (Q : ℝ) := by rw [hQ]; dsimp [V, x]; ring
    rw [he]
    have hpos : 0 < (Q : ℝ) := by rw [hQ]; dsimp [x]; positivity
    have h := mul_le_mul_of_nonneg_left hL2 (show 0 ≤ 8 * (Q : ℝ) by positivity)
    linarith
  · have hterm : F / V ^ 2 + F * (Q : ℝ) * 3 / V ^ 6 = 4 := by
      rw [hQ]
      dsimp [F, V, x]
      field_simp
      ring
    rw [hterm]
    calc
      _ ≤ |K| * L ^ 2 * 4 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg L)) (by norm_num)
      _ ≤ |K| * (256 * y) * 4 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hup (abs_nonneg K)) (by norm_num)
      _ ≤ (1024 * (|K| + 1)) * y := by nlinarith
      _ < y * y := mul_lt_mul_of_pos_right hyK hy
      _ ≤ F := by rw [← pow_two]; exact pow_le_pow_right₀ hy1 (by decide)

/-- LEAF. Class EASY. P0069 page 12, coefficient energy for a polynomial power.
Summing coefficients over fibers costs at most the largest fiber size in the
sum of squared norms. -/
theorem finite_fiber_square_energy {ι ν : Type*} [DecidableEq ν] (S : Finset ι) (p : ι → ν) (a : ι → ℂ)
    {M : ℝ} (hM : ∀ m ∈ S.image p, ((S.filter fun i => p i = m).card : ℝ) ≤ M) :
    (∑ m ∈ S.image p, ‖∑ i ∈ S.filter (fun i => p i = m), a i‖ ^ 2) ≤
      M * ∑ i ∈ S, ‖a i‖ ^ 2 := by
  calc
    _ ≤ ∑ m ∈ S.image p, M * ∑ i ∈ S.filter (fun i => p i = m), ‖a i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro m hm
      let U := S.filter (fun i => p i = m)
      calc
        _ ≤ (∑ i ∈ U, ‖a i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (U.card : ℝ) * ∑ i ∈ U, ‖a i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
        _ ≤ _ := mul_le_mul_of_nonneg_right (hM m hm) (by positivity)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem p hi)]

/-- LEAF. Class MEDIUM. P0069 page 12, the cubic polynomial coefficient
multiplicity. The number of triples of positive factors bounded by U with a fixed product
is bounded by a constant times every fixed positive power of U. -/
theorem bounded_triple_product_fiber {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (U : ℝ),
      (∀ n ∈ S, 0 < n ∧ (n : ℝ) ≤ U) → ∀ {m : ℕ},
      m ∈ (S.product (S.product S)).image (fun t => t.1 * t.2.1 * t.2.2) →
      (((S.product (S.product S)).filter (fun t => t.1 * t.2.1 * t.2.2 = m)).card : ℝ) ≤ C * U ^ δ := by
  obtain ⟨K, hK, hk⟩ := PerelliPintz1992.Section6.divisors_card_le_rpow
    (δ / 6) (by positivity)
  refine ⟨K ^ 2, sq_pos_of_pos hK, ?_⟩
  intro S U hS m hm
  obtain ⟨t, ht, htm⟩ := Finset.mem_image.mp hm
  have ht₁ := hS t.1 (Finset.mem_product.mp ht).1
  have ht₂ := hS t.2.1 (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1
  have ht₃ := hS t.2.2 (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2
  have hm0 : 0 < m := htm ▸ Nat.mul_pos (Nat.mul_pos ht₁.1 ht₂.1) ht₃.1
  have hU : 0 < U := (show 0 < (t.1 : ℝ) by exact_mod_cast ht₁.1).trans_le ht₁.2
  have hmU : (m : ℝ) ≤ U ^ 3 := by
    have he : (m : ℝ) = (t.1 : ℝ) * t.2.1 * t.2.2 := by exact_mod_cast htm.symm
    rw [he, pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul ht₁.2 ht₂.2 (Nat.cast_nonneg _) hU.le) ht₃.2
      (Nat.cast_nonneg _) (by positivity)
  let A := (S.product (S.product S)).filter (fun t => t.1 * t.2.1 * t.2.2 = m)
  have hcard : A.card ≤ m.divisors.card ^ 2 := by
    rw [pow_two, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun t : ℕ × ℕ × ℕ => (t.1, t.2.1))
    · intro u hu
      have hprod := (Finset.mem_filter.mp hu).2
      change (u.1, u.2.1) ∈ m.divisors.product m.divisors
      apply Finset.mem_product.mpr
      refine ⟨Nat.mem_divisors.mpr ⟨?_, hm0.ne'⟩, Nat.mem_divisors.mpr ⟨?_, hm0.ne'⟩⟩
      · exact ⟨u.2.1 * u.2.2, hprod.symm.trans (by exact mul_assoc _ _ _)⟩
      · exact ⟨u.1 * u.2.2, hprod.symm.trans (by
          change u.1 * u.2.1 * u.2.2 = u.2.1 * (u.1 * u.2.2)
          ac_rfl)⟩
    · intro u hu v hv he
      have huv := Prod.mk.inj he
      have hmu := (Finset.mem_filter.mp hu).2
      have hmv := (Finset.mem_filter.mp hv).2
      have hne : u.1 * u.2.1 ≠ 0 := by
        intro hh
        rw [hh, zero_mul] at hmu
        exact hm0.ne' hmu.symm
      refine Prod.ext huv.1 (Prod.ext huv.2 ?_)
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne)
      simpa only [← huv.1, ← huv.2] using hmu.trans hmv.symm
  change (A.card : ℝ) ≤ _
  calc
    _ ≤ (m.divisors.card : ℝ) ^ 2 := by exact_mod_cast hcard
    _ ≤ (K * (m : ℝ) ^ (δ / 6 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hk m hm0.ne') 2
    _ = K ^ 2 * (m : ℝ) ^ (δ / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((m : ℝ) ^ (δ / 6 : ℝ)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg m), show (δ / 6 : ℝ) * (2 : ℕ) = δ / 3 by push_cast; ring]
    _ ≤ K ^ 2 * (U ^ (3 : ℕ)) ^ (δ / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hmU (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [← Real.rpow_natCast U 3, ← Real.rpow_mul hU.le,
        show ((3 : ℕ) : ℝ) * (δ / 3) = δ by push_cast; ring]

/-- LEAF. Class MEDIUM. P0069 page 12, taking a polynomial power.
The cube has length scale F cubed and energy at most a constant times any fixed positive power of F
times the cube of the original energy. -/
theorem dirPoly_cube_energy {c1 c2 δ : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℕ → ℂ) {F : ℝ}, 0 < F →
      ∃ b : ℕ → ℂ,
        (∀ {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ),
          Thm4.dirPoly b (c1 ^ 3) (c2 ^ 3) (F ^ 3) χ s = Thm4.dirPoly a c1 c2 F χ s ^ 3) ∧
        MeanSquareC165.energy b (c1 ^ 3) (c2 ^ 3) (F ^ 3) ≤
          C * F ^ δ * MeanSquareC165.energy a c1 c2 F ^ 3 := by
  obtain ⟨K, hK, hcard⟩ := bounded_triple_product_fiber hδ
  have hc2' : 0 < c2 := hc1.trans hc2
  refine ⟨K * c2 ^ δ, by positivity, ?_⟩
  intro a F hF
  let S := (Finset.range (⌊c2 * F⌋₊ + 1)).filter
    (fun n : ℕ => c1 * F < n ∧ (n : ℝ) < c2 * F)
  let Y := S.product (S.product S)
  let p (t : ℕ × ℕ × ℕ) := t.1 * t.2.1 * t.2.2
  let U := Y.image p
  let raw (t : ℕ × ℕ × ℕ) := a t.1 * a t.2.1 * a t.2.2
  let b (n : ℕ) := ∑ t ∈ Y.filter (fun t => p t = n), raw t
  let α (n : ℕ) := a n / (n : ℂ) ^ (1 / 2 : ℂ)
  let w (t : ℕ × ℕ × ℕ) := raw t / (p t : ℂ) ^ (1 / 2 : ℂ)
  let S' := (Finset.range (⌊c2 ^ 3 * F ^ 3⌋₊ + 1)).filter
    (fun n : ℕ => c1 ^ 3 * F ^ 3 < n ∧ (n : ℝ) < c2 ^ 3 * F ^ 3)
  have hlo : 0 < c1 * F := mul_pos hc1 hF
  have hS (n : ℕ) (hn : n ∈ S) : c1 * F < n ∧ (n : ℝ) < c2 * F := (Finset.mem_filter.mp hn).2
  have hpos (n : ℕ) (hn : n ∈ S) : 0 < (n : ℝ) := hlo.trans (hS n hn).1
  have hmul (u x y z : ℝ) (hu : 0 < u) (hx : u < x) (hy : u < y) (hz : u < z) :
      u ^ 3 < x * y * z := by
    rw [pow_succ, pow_two]
    have hxy := mul_lt_mul_of_pos_right hx hu
    have hxy' := hxy.trans (mul_lt_mul_of_pos_left hy (hu.trans hx))
    exact (mul_lt_mul_of_pos_right hxy' hu).trans
      (mul_lt_mul_of_pos_left hz (mul_pos (hu.trans hx) (hu.trans hy)))
  have hmul' (u x y z : ℝ) (hx0 : 0 < x) (hy0 : 0 < y) (hz0 : 0 < z)
      (hx : x < u) (hy : y < u) (hz : z < u) : x * y * z < u ^ 3 := by
    rw [pow_succ, pow_two]
    have hu := hx0.trans hx
    have hxy := mul_lt_mul_of_pos_right hx hy0
    have hxy' := hxy.trans (mul_lt_mul_of_pos_left hy hu)
    exact (mul_lt_mul_of_pos_right hxy' hz0).trans (mul_lt_mul_of_pos_left hz (mul_pos hu hu))
  have hU (n : ℕ) (hn : n ∈ U) : c1 ^ 3 * F ^ 3 < n ∧ (n : ℝ) < c2 ^ 3 * F ^ 3 := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hn
    have h₁ := (Finset.mem_product.mp ht).1
    have h₂ := (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1
    have h₃ := (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2
    dsimp only [p]
    push_cast
    rw [← mul_pow, ← mul_pow]
    exact ⟨hmul _ _ _ _ hlo (hS _ h₁).1 (hS _ h₂).1 (hS _ h₃).1,
      hmul' _ _ _ _ (hpos _ h₁) (hpos _ h₂) (hpos _ h₃)
        (hS _ h₁).2 (hS _ h₂).2 (hS _ h₃).2⟩
  have hsub : U ⊆ S' := by
    intro n hn
    have hh := hU n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_floor hh.2.le)), hh⟩
  have hzero (n : ℕ) (hn : n ∉ U) : b n = 0 := by
    have he : Y.filter (fun t => p t = n) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro t ht htp
      exact hn (Finset.mem_image.mpr ⟨t, ht, htp⟩)
    simp [b, he]
  have hEα : (∑ n ∈ S, ‖α n‖ ^ 2) = MeanSquareC165.energy a c1 c2 F := by
    exact Finset.sum_congr rfl (fun n hn => Decomp513a.critical_line_coefficient_norm_sq n (hpos n hn) (a n))
  have hcast (t : ℕ × ℕ × ℕ) (s : ℂ) :
      (p t : ℂ) ^ s = (t.1 : ℂ) ^ s * (t.2.1 : ℂ) ^ s * (t.2.2 : ℂ) ^ s := by
    dsimp [p]
    rw [Nat.cast_mul (t.1 * t.2.1) t.2.2, Complex.natCast_mul_natCast_cpow,
      Nat.cast_mul t.1 t.2.1, Complex.natCast_mul_natCast_cpow]
  have hsum {R : Type} [CommSemiring R] (f : ℕ → R) :
      (∑ t ∈ Y, f t.1 * f t.2.1 * f t.2.2) = (∑ n ∈ S, f n) ^ 3 := by
    change (∑ t ∈ S ×ˢ (S ×ˢ S), f t.1 * f t.2.1 * f t.2.2) = _
    rw [Finset.sum_product' S (S ×ˢ S) (fun n u => f n * f u.1 * f u.2)]
    have he (n : ℕ) :
        (∑ u ∈ S ×ˢ S, f n * f u.1 * f u.2) = f n * ((∑ m ∈ S, f m) * (∑ k ∈ S, f k)) := by
      rw [Finset.sum_product' S S (fun m k => f n * f m * f k)]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      rw [mul_assoc]
    simp_rw [he, ← Finset.sum_mul]
    rw [pow_succ, pow_two, mul_assoc]
  have hW (t : ℕ × ℕ × ℕ) : w t = α t.1 * α t.2.1 * α t.2.2 := by
    change raw t / (p t : ℂ) ^ (1 / 2 : ℂ) = _
    rw [hcast]
    dsimp [α, raw]
    ring
  have hWsum : (∑ t ∈ Y, ‖w t‖ ^ 2) = MeanSquareC165.energy a c1 c2 F ^ 3 := by
    simp only [hW, norm_mul, mul_pow]
    rw [hsum (fun n => ‖α n‖ ^ 2), hEα]
  have hbW (m : ℕ) : ∑ t ∈ Y.filter (fun t => p t = m), w t = b m / (m : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show b m = _ from rfl, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [w, (Finset.mem_filter.mp ht).2]
  refine ⟨b, ?_, ?_⟩
  · intro q χ s
    have hfactor (t : ℕ × ℕ × ℕ) :
        raw t * χ (p t : ZMod q) / (p t : ℂ) ^ s =
        (a t.1 * χ (t.1 : ZMod q) / (t.1 : ℂ) ^ s) *
          (a t.2.1 * χ (t.2.1 : ZMod q) / (t.2.1 : ℂ) ^ s) *
          (a t.2.2 * χ (t.2.2 : ZMod q) / (t.2.2 : ℂ) ^ s) := by
      rw [hcast]
      simp only [raw, p, Nat.cast_mul, map_mul]
      ring
    have hval (m : ℕ) : (∑ t ∈ Y.filter (fun t => p t = m), raw t * χ (p t : ZMod q) / (p t : ℂ) ^ s) =
        b m * χ (m : ZMod q) / (m : ℂ) ^ s := by
      rw [show b m = _ from rfl, Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]
    change (∑ m ∈ S', b m * χ (m : ZMod q) / (m : ℂ) ^ s) = _
    rw [← Finset.sum_subset hsub (by
      intro m hm hn
      rw [hzero m hn, zero_mul, zero_div])]
    have hsumFib := Finset.sum_fiberwise_of_maps_to (s := Y) (t := U) (g := p)
      (fun t ht => Finset.mem_image_of_mem p ht)
      (fun t => raw t * χ (p t : ZMod q) / (p t : ℂ) ^ s)
    calc
      _ = ∑ t ∈ Y, raw t * χ (p t : ZMod q) / (p t : ℂ) ^ s :=
        (Finset.sum_congr rfl (fun m _ => (hval m).symm)).trans hsumFib
      _ = _ := by
        simp_rw [hfactor]
        exact hsum (fun n => a n * χ (n : ZMod q) / (n : ℂ) ^ s)
  · change (∑ m ∈ S', ‖b m‖ ^ 2 / (m : ℝ)) ≤ _
    rw [← Finset.sum_subset hsub (by
      intro m hm hn
      rw [hzero m hn, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div])]
    have hE : (∑ m ∈ U, ‖b m‖ ^ 2 / (m : ℝ)) =
        ∑ m ∈ U, ‖∑ t ∈ Y.filter (fun t => p t = m), w t‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [hbW, Decomp513a.critical_line_coefficient_norm_sq m
        ((mul_pos (pow_pos hc1 _) (pow_pos hF _)).trans (hU m hm).1)]
    rw [hE]
    have hc (m : ℕ) (hm : m ∈ U) : ((Y.filter fun t => p t = m).card : ℝ) ≤ K * (c2 * F) ^ δ :=
      hcard S (c2 * F) (fun n hn => ⟨by exact_mod_cast hpos n hn, (hS n hn).2.le⟩) hm
    have he := finite_fiber_square_energy Y p w (M := K * (c2 * F) ^ δ) hc
    exact he.trans_eq (by rw [hWsum, Real.mul_rpow hc2'.le hF.le]; ring)

/-- P0069 pages 11 and 12, displays 3.3 and 3.4.
The centered square mean of the cube supplies the cubic term whenever
the conductor-height product dominates the length to the power two plus delta. -/
theorem large_values_of_cube_above_power
    (hcont : ∀ {q : ℕ} [NeZero q] (a : ℕ → ℂ) {c1 c2 F T : ℝ}, 0 < c1 * F → 1 ≤ T →
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖Thm4.dirPoly a c1 c2 F χ (Thm4.half t)‖ ^ 2) ≤
        (2 * Real.pi ^ 3) * ((q : ℝ) * T + c2 * F) * MeanSquareC165.energy a c1 c2 F)
    {c1 c2 δ : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {F T V : ℝ}, 1 ≤ F → 1 ≤ T →
      0 < V → F ^ (2 + δ) ≤ (q : ℝ) * T →
      ∀ (a : ℕ → ℂ) (S : Finset (ℝ × DirichletCharacter ℂ q)), Thm4.WellSpaced S →
      (∀ p ∈ S, |p.1| ≤ T) →
      (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
      (S.card : ℝ) ≤ C * (MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  obtain ⟨A, hA, hcube⟩ := dirPoly_cube_energy hc1 hc2 hδ
  obtain ⟨M, hM, hmean⟩ := hybrid_mean_square_without_log_of_continuous hcont
    (pow_pos hc1 3) (pow_lt_pow_left₀ hc2 hc1.le (by decide : (3 : ℕ) ≠ 0))
  refine ⟨2 * M * A, by positivity, ?_⟩
  intro q inst F T V hF1 hT hV hFT a S hs ht hv
  have hF : 0 < F := zero_lt_one.trans_le hF1
  obtain ⟨b, hb, he⟩ := hcube a hF
  let G := MeanSquareC165.energy a c1 c2 F
  have hG : 0 ≤ G := Finset.sum_nonneg (fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hGT : 0 ≤ (q : ℝ) * T := mul_nonneg (Nat.cast_nonneg q) (by linarith)
  have hB := hmean (pow_pos hF 3) hT b S hs ht
  have hVb (p : ℝ × DirichletCharacter ℂ q) (hp : p ∈ S) :
      V ^ 3 ≤ ‖Thm4.dirPoly b (c1 ^ 3) (c2 ^ 3) (F ^ 3) p.2 (Thm4.half p.1)‖ := by
    rw [hb, norm_pow]
    exact pow_le_pow_left₀ hV.le (hv p hp) 3
  have h := MeanSquareC165.cardinal_of_square_sum S
    (fun p => Thm4.dirPoly b (c1 ^ 3) (c2 ^ 3) (F ^ 3) p.2 (Thm4.half p.1))
    (pow_pos hV 3) hVb hB
  have hpow : ((q : ℝ) * T + F ^ 3) * F ^ δ ≤ 2 * F * ((q : ℝ) * T) := by
    have h₁ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_self_of_one_le hF1 hδ1) hGT
    have h₂ := mul_le_mul_of_nonneg_left hFT hF.le
    have heq : F ^ 3 * F ^ δ = F * F ^ (2 + δ) := by
      calc
        _ = F ^ ((3 : ℝ) + δ) := by
          have h3 : F ^ (3 : ℝ) = F ^ (3 : ℕ) := by
            simpa only [Nat.cast_ofNat] using Real.rpow_natCast F 3
          rw [Real.rpow_add hF, h3]
        _ = F ^ ((1 : ℝ) + (2 + δ)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hF, Real.rpow_one]
    rw [add_mul, heq]
    nlinarith only [h₁, h₂]
  calc
    _ ≤ _ := h
    _ ≤ (M * ((q : ℝ) * T + F ^ 3) * (A * F ^ δ * G ^ 3)) / (V ^ 3) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_mul_of_nonneg_left he (by positivity)
    _ = (M * A * G ^ 3 * (((q : ℝ) * T + F ^ 3) * F ^ δ)) / (V ^ 3) ^ 2 := by ring
    _ ≤ _ := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity))
      (sq_nonneg _)).trans_eq (by dsimp [G]; ring)

/-- LEAF. Class MEDIUM. P0069 pages 11 and 12, the count from a cubed polynomial.
When the conductor-height product exceeds F to the power nine quarters,
the sampled square mean of the cube supplies the second term of display 3.4. -/
theorem large_values_of_cube_in_conductor_height
    (hcont : ∀ {q : ℕ} [NeZero q] (a : ℕ → ℂ) {c1 c2 F T : ℝ}, 0 < c1 * F → 1 ≤ T →
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖Thm4.dirPoly a c1 c2 F χ (Thm4.half t)‖ ^ 2) ≤
        (2 * Real.pi ^ 3) * ((q : ℝ) * T + c2 * F) * MeanSquareC165.energy a c1 c2 F)
    {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : c1 < c2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] {F T V : ℝ}, 1 ≤ F → 1 ≤ T →
      0 < V → F ^ (9 / 4 : ℝ) ≤ (q : ℝ) * T →
      ∀ (a : ℕ → ℂ) (S : Finset (ℝ × DirichletCharacter ℂ q)), Thm4.WellSpaced S →
      (∀ p ∈ S, |p.1| ≤ T) →
      (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
      (S.card : ℝ) ≤ C * (MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  simpa only [show (2 : ℝ) + 1 / 4 = 9 / 4 by norm_num] using
    large_values_of_cube_above_power hcont hc1 hc2
      (show (0 : ℝ) < 1 / 4 by norm_num) (show (1 / 4 : ℝ) ≤ 1 by norm_num)

/-- LEAF. Class EASY. P0069 page 12, the preliminary square mean
before Huxley subdivision. Use one window of diameter twice the height. -/
theorem preliminary_hybrid_square_mean {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x F T : ℝ} {q : ℕ}
      (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ),
      1 ≤ F → 2 < T → T ≤ x / 4 → 1 ≤ q → (q : ℝ) ≤ x →
      Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
      (∑ p ∈ S, ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖ ^ 2) ≤
        C * Real.log x * (F + Real.sqrt ((q : ℝ) * T) * (S.card : ℝ)) *
          MeanSquareC165.energy a c1 c2 F := by
  obtain ⟨K, hK, hlong⟩ := long_window_square_mean_of_taper leaf_montgomery_tapered_kernel hc1 hc2
  refine ⟨2 * K, by positivity, ?_⟩
  intro x F T q S a hF hT hTx hq hqx hs ht
  let L := Real.log x
  let G := MeanSquareC165.energy a c1 c2 F
  have hG : 0 ≤ G := Finset.sum_nonneg (fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hT0 : 0 ≤ T := by linarith
  have hL : 1 ≤ L := by
    have hxe : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_three]
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hdiam (p : ℝ × DirichletCharacter ℂ q) (hp : p ∈ S) (r) (hr : r ∈ S) :
      |r.1 - p.1| ≤ 2 * T := by
    have h := abs_sub_le r.1 0 p.1
    simp only [sub_zero, zero_sub, abs_neg] at h
    linarith [ht p hp, ht r hr]
  have h := hlong (H := 2 * T) S a hF hT hTx hq hqx (by linarith) hs ht hdiam
  have hsqrt : Real.sqrt (2 * T) * Real.sqrt q ≤ 2 * Real.sqrt ((q : ℝ) * T) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, ← Real.sqrt_mul hT0, mul_comm T]
    exact mul_le_mul_of_nonneg_right
      ((Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)).trans_eq
        (Real.sqrt_sq (by norm_num))) (Real.sqrt_nonneg _)
  have hFt : F ≤ 2 * L * F :=
    le_mul_of_one_le_left (zero_le_one.trans hF) (by linarith)
  have hRt : Real.sqrt (2 * T) * (Real.sqrt q * L) ≤ 2 * Real.sqrt ((q : ℝ) * T) * L := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsqrt (by linarith)
  calc
    _ ≤ _ := h
    _ ≤ K * G * (2 * L * F + (S.card : ℝ) * (2 * Real.sqrt ((q : ℝ) * T) * L)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add hFt (mul_le_mul_of_nonneg_left hRt (Nat.cast_nonneg _))) (mul_nonneg hK.le hG)
    _ = _ := by dsimp [L, G]; ring

/-- LEAF. Class EASY. P0069 page 11, the pointwise bound from the
coefficient energy. The number of support indices controls the square. -/
theorem dirPoly_pointwise_energy_bound (a : ℕ → ℂ) {c1 c2 F : ℝ}
    {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℝ) (hc1 : 0 < c1) (hc2 : 0 < c2) (hF : 1 ≤ F) :
    ‖Thm4.dirPoly a c1 c2 F χ (Thm4.half t)‖ ^ 2 ≤
      (c2 + 1) * F * MeanSquareC165.energy a c1 c2 F := by
  let N := ⌊c2 * F⌋₊
  let U := (Finset.range (N + 1)).filter (fun n : ℕ => c1 * F < n ∧ (n : ℝ) < c2 * F)
  let b (n : ℕ) := a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t
  let G := MeanSquareC165.energy a c1 c2 F
  have hGt : 0 ≤ G := Finset.sum_nonneg (fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hF0 : 0 < F := zero_lt_one.trans_le hF
  have hsingle (n : ℕ) (hn : n ∈ U) : ‖b n‖ ^ 2 ≤ ‖a n‖ ^ 2 / (n : ℝ) := by
    have hnp : 0 < (n : ℝ) := (mul_pos hc1 hF0).trans (Finset.mem_filter.mp hn).2.1
    change ‖a n * χ (n : ZMod q) / (n : ℂ) ^ Thm4.half t‖ ^ 2 ≤ _
    rw [← Decomp513a.critical_line_term n hnp (a n) (χ n) t, norm_mul, norm_mul,
      Complex.norm_exp]
    have he : (-((Real.log n * t : ℝ) : ℂ) * I).re = 0 := by
      simp only [mul_re, neg_re, neg_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, neg_zero, zero_mul, sub_zero]
    rw [he, Real.exp_zero, mul_one]
    have h : ‖a n / (n : ℂ) ^ (1 / 2 : ℂ)‖ * ‖χ (n : ZMod q)‖ ≤ ‖a n / (n : ℂ) ^ (1 / 2 : ℂ)‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
    exact (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h 2).trans_eq
      (Decomp513a.critical_line_coefficient_norm_sq n hnp (a n))
  have hCard : (U.card : ℝ) ≤ (c2 + 1) * F := by
    have hcard : U.card ≤ N + 1 := by
      simpa only [Finset.card_range] using Finset.card_le_card (Finset.filter_subset _ (Finset.range (N + 1)))
    have hN : (N : ℝ) ≤ c2 * F := Nat.floor_le (by positivity)
    have hcard' : (U.card : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  change ‖∑ n ∈ U, b n‖ ^ 2 ≤ (c2 + 1) * F * G
  calc
    _ ≤ (∑ n ∈ U, ‖b n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (U.card : ℝ) * ∑ n ∈ U, ‖b n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (c2 + 1) * F * G := mul_le_mul hCard (Finset.sum_le_sum hsingle)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- LEAF. Class EASY. Huxley page 166 display 2.9, at unit subdivision.
When different samples also have separated heights, each unit window
contains at most one sample. -/
theorem card_of_globally_separated_heights {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    {T : ℝ} (hT : 0 ≤ T) (ht : ∀ p ∈ S, |t p| ≤ T)
    (hs : ∀ p ∈ S, ∀ r ∈ S, p ≠ r → 1 ≤ |t p - t r|) :
    (S.card : ℝ) ≤ 2 * T + 1 := by
  have hlocal (u : ℝ) : ((S.filter fun p => u ≤ t p ∧ t p < u + 1).card : ℝ) ≤ 1 := by
    have hn : (S.filter fun p => u ≤ t p ∧ t p < u + 1).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro p hp r hr
      by_contra hne
      obtain ⟨hp, hp'⟩ := Finset.mem_filter.mp hp
      obtain ⟨hr, hr'⟩ := Finset.mem_filter.mp hr
      have hδ : |t p - t r| < 1 := abs_lt.mpr ⟨by linarith [hp'.1, hr'.2], by linarith [hp'.2, hr'.1]⟩
      exact (not_lt_of_ge (hs p hp r hr hne)) hδ
    exact_mod_cast hn
  simpa only [div_one, mul_one] using
    Decomp492b.card_le_of_local_intervals S t hT (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 1) ht hlocal

/-- LEAF. Class EASY. P0069 page 12 and Huxley page 166.
At short scales the count follows from unit subdivision if all distinct
samples have separated heights, even when their characters differ. -/
theorem short_time_count_of_separated_heights {c1 c2 K x F T V : ℝ}
    {q : ℕ} (a : ℕ → ℂ) (S : Finset (ℝ × DirichletCharacter ℂ q))
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hK : 0 < K) (hL : 1 ≤ Real.log x)
    (hF : 1 ≤ F) (hT : 0 ≤ T) (hV : 0 < V)
    (ht : ∀ p ∈ S, |p.1| ≤ T)
    (hs : ∀ p ∈ S, ∀ r ∈ S, p ≠ r → 1 ≤ |p.1 - r.1|)
    (hv : ∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖)
    (hshort : V ^ 4 ≤ 8 * K ^ 2 * MeanSquareC165.energy a c1 c2 F ^ 2 *
      (q : ℝ) * Real.log x ^ 2) :
    (S.card : ℝ) ≤ (c2 + 1) * (1 + 16 * K ^ 2) * Real.log x ^ 2 *
      (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
        MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  let G := MeanSquareC165.energy a c1 c2 F
  let A := G * F / V ^ 2
  let B := G ^ 3 * F * (q : ℝ) * T / V ^ 6
  let L := Real.log x
  have hG : 0 ≤ G := Finset.sum_nonneg (fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hF0 : 0 ≤ F := zero_le_one.trans hF
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hL2 : 1 ≤ L ^ 2 := by
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hL 2
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    have hpoint := dirPoly_pointwise_energy_bound a p.2 p.1 hc1 hc2 hF
    have h1 : 1 ≤ (c2 + 1) * A := by
      have h := (pow_le_pow_left₀ hV.le (hv p hp) 2).trans hpoint
      rw [show (c2 + 1) * A = ((c2 + 1) * F * G) / V ^ 2 by dsimp [A]; ring]
      exact (le_div_iff₀ (sq_pos_of_pos hV)).mpr (by simpa only [one_mul] using h)
    have hcount := card_of_globally_separated_heights S Prod.fst hT ht hs
    have hBA : A * T ≤ 8 * K ^ 2 * L ^ 2 * B := by
      have h := mul_le_mul_of_nonneg_right hshort (show 0 ≤ G * F * T / V ^ 6 by positivity)
      dsimp [A, B, G, L]
      convert h using 1 <;> field_simp <;> ring
    have hLA : A ≤ L ^ 2 * A := le_mul_of_one_le_left hA hL2
    calc
      _ ≤ 2 * T + 1 := hcount
      _ ≤ (c2 + 1) * (2 * (A * T) + A) := by
        exact (le_mul_of_one_le_right (by positivity : 0 ≤ 2 * T + 1) h1).trans_eq (by ring)
      _ ≤ (c2 + 1) * (2 * (8 * K ^ 2 * L ^ 2 * B) + L ^ 2 * A) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hBA (by norm_num)) hLA)
          (by positivity)
      _ ≤ (c2 + 1) * (1 + 16 * K ^ 2) * L ^ 2 * (A + B) := by
        have h : 0 ≤ (c2 + 1) * L ^ 2 * (16 * K ^ 2 * A + B) := by positivity
        nlinarith only [h]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    change 0 ≤ (c2 + 1) * (1 + 16 * K ^ 2) * L ^ 2 * (A + B)
    positivity

/-- P0069 pages 11 and 12, display 3.4, with unit subdivision as in Huxley
page 166. A bound on the number of sampled characters controls the short-scale count
even when distinct characters share a height. -/
theorem short_scale_count_by_character_support {c1 c2 K x F T V : ℝ}
    {q : ℕ} (a : ℕ → ℂ) (S : Finset (ℝ × DirichletCharacter ℂ q))
    (hc1 : 0 < c1) (hc2 : 0 < c2) (hF : 1 ≤ F) (hT : 1 ≤ T) (hV : 0 < V)
    (hs : Thm4.WellSpaced S) (ht : ∀ p ∈ S, |p.1| ≤ T)
    (hv : ∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖)
    (hshort : V ^ 4 ≤ 8 * K ^ 2 * energy a c1 c2 F ^ 2 * (q : ℝ) * Real.log x ^ 2) :
    (S.card : ℝ) ≤ 24 * K ^ 2 * (c2 + 1) * ((S.image Prod.snd).card : ℝ) *
      Real.log x ^ 2 * (energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  classical
  let M : ℝ := (S.image Prod.snd).card
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hlocal (u : ℝ) : ((S.filter fun p => u ≤ p.1 ∧ p.1 < u + 1).card : ℝ) ≤ M := by
    let U := S.filter fun p => u ≤ p.1 ∧ p.1 < u + 1
    have hinj : Set.InjOn Prod.snd (U : Set (ℝ × DirichletCharacter ℂ q)) := by
      intro p hp r hr he
      obtain ⟨hpS, hpU⟩ := Finset.mem_filter.mp hp
      obtain ⟨hrS, hrU⟩ := Finset.mem_filter.mp hr
      by_contra hn
      have hgap : |p.1 - r.1| < 1 :=
        abs_lt.mpr ⟨by linarith [hpU.1, hrU.2], by linarith [hpU.2, hrU.1]⟩
      exact (not_lt_of_ge (hs p hpS r hrS hn he)) hgap
    have hsub : U.image Prod.snd ⊆ S.image Prod.snd :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    change (U.card : ℝ) ≤ ((S.image Prod.snd).card : ℝ)
    exact_mod_cast (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  have hT0 : 0 ≤ T := zero_le_one.trans hT
  have hcount : (S.card : ℝ) ≤ (2 * T + 1) * M := by
    simpa only [div_one] using
      Decomp492b.card_le_of_local_intervals S Prod.fst hT0 (H := 1) one_pos hM ht hlocal
  let G := energy a c1 c2 F
  let A := G * F / V ^ 2
  let B := G ^ 3 * F * (q : ℝ) * T / V ^ 6
  have hG : 0 ≤ G :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  change (S.card : ℝ) ≤ 24 * K ^ 2 * (c2 + 1) * M * Real.log x ^ 2 * B
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    have hpv := (pow_le_pow_left₀ hV.le (hv p hp) 2).trans
      (dirPoly_pointwise_energy_bound a p.2 p.1 hc1 hc2 hF)
    have hA : 1 ≤ (c2 + 1) * A := by
      rw [show (c2 + 1) * A = ((c2 + 1) * F * G) / V ^ 2 by dsimp [A]; ring]
      exact (le_div_iff₀ (sq_pos_of_pos hV)).mpr (by simpa only [one_mul] using hpv)
    have hAT : A * T ≤ 8 * K ^ 2 * Real.log x ^ 2 * B := by
      have hF0 : 0 ≤ F := zero_le_one.trans hF
      have h := mul_le_mul_of_nonneg_right hshort (show 0 ≤ G * F * T / V ^ 6 by positivity)
      dsimp [A, B, G]
      convert h using 1 <;> field_simp <;> ring
    calc
      _ ≤ (2 * T + 1) * M := hcount
      _ ≤ (3 * T) * M := mul_le_mul_of_nonneg_right (by linarith) hM
      _ ≤ (3 * T) * M * ((c2 + 1) * A) := le_mul_of_one_le_right (by positivity) hA
      _ = 3 * M * (c2 + 1) * (A * T) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hAT (by positivity : 0 ≤ 3 * M * (c2 + 1))).trans_eq
        (by ring)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    have hF0 : 0 ≤ F := zero_le_one.trans hF
    dsimp [B]
    positivity

/-- P0069 pages 11 and 12, display 3.4, unit subdivision.
The cubic term controls the count when the number of sampled characters
is at most the linear energy term. -/
theorem small_character_support_count_t12509 {c1 c2 K x F T V : ℝ} {q : ℕ}
    (hF : 0 ≤ F) (hT : 1 ≤ T) (hV : 0 < V)
    (a : ℕ → ℂ) (S : Finset (ℝ × DirichletCharacter ℂ q))
    (hs : Thm4.WellSpaced S) (ht : ∀ p ∈ S, |p.1| ≤ T)
    (hM : ((S.image Prod.snd).card : ℝ) ≤ energy a c1 c2 F * F / V ^ 2)
    (hshort : V ^ 4 ≤ 8 * K ^ 2 * energy a c1 c2 F ^ 2 * (q : ℝ) * Real.log x ^ 2) :
    (S.card : ℝ) ≤ 24 * K ^ 2 * Real.log x ^ 2 *
      (energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  classical
  let M := ((S.image Prod.snd).card : ℝ)
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hlocal (u : ℝ) :
      ((S.filter (fun p : ℝ × DirichletCharacter ℂ q =>
          u ≤ p.1 ∧ p.1 < u + 1)).card : ℝ) ≤ M := by
    let U := S.filter (fun p : ℝ × DirichletCharacter ℂ q => u ≤ p.1 ∧ p.1 < u + 1)
    have hinj : Set.InjOn Prod.snd (U : Set (ℝ × DirichletCharacter ℂ q)) := by
      intro p hp r hr he
      obtain ⟨hpS, hpU⟩ := Finset.mem_filter.mp hp
      obtain ⟨hrS, hrU⟩ := Finset.mem_filter.mp hr
      by_contra hne
      have hgap : |p.1 - r.1| < 1 :=
        abs_lt.mpr ⟨by linarith [hpU.1, hrU.2], by linarith [hpU.2, hrU.1]⟩
      exact (not_lt_of_ge (hs p hpS r hrS hne he)) hgap
    have hsub : U.image Prod.snd ⊆ S.image Prod.snd :=
      Finset.image_subset_image (Finset.filter_subset _ _)
    change (U.card : ℝ) ≤ ((S.image Prod.snd).card : ℝ)
    exact_mod_cast (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
  have hT0 : 0 ≤ T := (zero_le_one : (0 : ℝ) ≤ 1).trans hT
  have hcount : (S.card : ℝ) ≤ (2 * T + 1) * M := by
    simpa only [div_one] using
      Decomp492b.card_le_of_local_intervals S Prod.fst hT0 (H := 1) one_pos hM0 ht hlocal
  let G := energy a c1 c2 F
  have hG : 0 ≤ G :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hscale : (G * F / V ^ 2) * T ≤ 8 * K ^ 2 * Real.log x ^ 2 *
      (G ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
    have hh := mul_le_mul_of_nonneg_right hshort
      (show 0 ≤ G * F * T / V ^ 6 by positivity)
    dsimp [G] at hh ⊢
    convert hh using 1 <;> field_simp
  calc
    _ ≤ (2 * T + 1) * M := hcount
    _ ≤ (3 * T) * M := mul_le_mul_of_nonneg_right (by linarith) hM0
    _ ≤ (3 * T) * (G * F / V ^ 2) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = 3 * ((G * F / V ^ 2) * T) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by ring)

/-- P0069 page 12, the preliminary hybrid square mean after a large gap.
When the threshold dominates the off-diagonal Halasz factor, the count
is absorbed by the linear term of display 3.4. -/
theorem card_of_preliminary_gap_t12509 {x F T V C G : ℝ} {q : ℕ}
    {c1 c2 : ℝ} (S : Finset (ℝ × DirichletCharacter ℂ q)) (a : ℕ → ℂ)
    (hC : 0 ≤ C) (hG : 0 ≤ G) (hL : 0 ≤ Real.log x) (hF : 0 ≤ F) (hV : 0 < V)
    (hv : ∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖)
    (hmoment : (∑ p ∈ S, ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖ ^ 2) ≤
      C * Real.log x * (F + Real.sqrt ((q : ℝ) * T) * (S.card : ℝ)) * G)
    (hgap : 2 * C * Real.log x * Real.sqrt ((q : ℝ) * T) * G ≤ V ^ 2) :
    (S.card : ℝ) ≤ 2 * C * Real.log x * (G * F / V ^ 2) := by
  let R := (S.card : ℝ)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hsq := MeanSquareC165.cardinal_of_square_sum S
    (fun p => Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)) hV hv hmoment
  have hRV : R * V ^ 2 ≤ C * Real.log x * (F + Real.sqrt ((q : ℝ) * T) * R) * G :=
    (le_div_iff₀ (sq_pos_of_pos hV)).mp hsq
  have hmain : R * V ^ 2 ≤ C * Real.log x * F * G +
      (C * Real.log x * Real.sqrt ((q : ℝ) * T) * G) * R := by
    convert hRV using 1
    ring
  have hoff : (C * Real.log x * Real.sqrt ((q : ℝ) * T) * G) * R ≤ (V ^ 2 / 2) * R :=
    mul_le_mul_of_nonneg_right (by linarith) hR
  have hhalf : R * (V ^ 2 / 2) ≤ C * Real.log x * F * G := by
    have hsub : R * V ^ 2 - (V ^ 2 / 2) * R ≤ C * Real.log x * F * G := by
      linarith
    convert hsub using 1
    ring
  have hVhalf : 0 < V ^ 2 / 2 := by positivity
  have hRle : R ≤ (C * Real.log x * F * G) / (V ^ 2 / 2) :=
    (le_div_iff₀ hVhalf).mpr hhalf
  refine hRle.trans_eq ?_
  field_simp

/-- LEAF. Class MEDIUM. P0069 page 11 display 3.4 and page 12.
The residual estimate below the minimum length in Huxley subdivision.
The centered square mean handles the complementary ranges of the modulus,
conductor-height product and threshold. The cubic moment covers a
conductor-height product at least F to the power nine quarters. Unit
subdivision covers sets whose heights are separated across characters. -/
theorem leaf_hybrid_short_scale_core :
    ∀ B c1 c2 K : ℝ, 0 < c1 → c1 < c2 → 0 < K → ∃ C : ℝ, 0 < C ∧
      ∀ x F T V : ℝ, ∀ q : ℕ, ∀ S : Finset (ℝ × DirichletCharacter ℂ q),
      ∀ a : ℕ → ℂ, Thm4.CoeffBound a B →
        2 ≤ x → 2 ≤ F → F ≤ x → 2 < T → T ≤ x / 4 → 1 ≤ q → (q : ℝ) ≤ x → 0 < V →
        Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        (∃ p ∈ S, ∃ r ∈ S, p.2 ≠ r.2 ∧ |p.1 - r.1| < 1) →
        F < (q : ℝ) → F * Real.log x ^ 2 < (q : ℝ) * T →
        (q : ℝ) * T < F ^ (9 / 4 : ℝ) →
        max 1 (8 * K ^ 2) * MeanSquareC165.energy a c1 c2 F ^ 2 * F * Real.log x ^ 2 < V ^ 4 →
        V ^ 4 < 8 * K ^ 2 * MeanSquareC165.energy a c1 c2 F ^ 2 *
          (q : ℝ) * Real.log x ^ 2 →
        (S.card : ℝ) ≤ C * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
            MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  intro B c1 c2 K hc1 hc2 hK
  have hc2pos : 0 < c2 := hc1.trans hc2
  obtain ⟨Cwin, hCwin, hlong⟩ :=
    long_window_square_mean_of_taper leaf_montgomery_tapered_kernel hc1 hc2pos
  obtain ⟨Cpre, hCpre, hpre⟩ := preliminary_hybrid_square_mean hc1 hc2pos
  let C := 2 * Cwin + 16 * Cwin ^ 3 + 2 * Cpre + 24 * K ^ 2 + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hCpos, ?_⟩
  intro x F T V q S a _ha hx hF hFx hT hTx hq hqx hV hs ht hv _hclose _hqF _hsc _hpow _hlo hhi
  let G := energy a c1 c2 F
  let L := Real.log x
  let A := G * F / V ^ 2
  let P := G ^ 3 * F * (q : ℝ) * T / V ^ 6
  have hF0 : 0 < F := by linarith
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hT0 : 0 < T := by linarith
  have hx8 : 8 < x := by linarith
  have hL1 : 1 ≤ L := by
    have hxe : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_three]
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hLsq : 1 ≤ L ^ 2 := by
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hL1 2
  have hG : 0 ≤ G :=
    Finset.sum_nonneg fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hAP : 0 ≤ A + P := add_nonneg hA hP
  have hscale (u : ℝ) (hu : u ≤ C) : u * L ^ 2 * (A + P) ≤ C * L ^ 2 * (A + P) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (sq_nonneg L)) hAP
  change (S.card : ℝ) ≤ C * L ^ 2 * (A + P)
  rcases eq_or_lt_of_le hG with hGz | hGp
  · have hzero := Decomp492a.large_values_empty_of_zero_energy (mul_pos hc1 hF0)
      hGz.symm hV S hv
    rw [hzero, Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (mul_nonneg hCpos.le (sq_nonneg L)) hAP
  · by_cases hhu : 8 * Cwin ^ 2 * G ^ 2 * (q : ℝ) * L ^ 2 ≤ V ^ 4
    · have hlocal (H : ℝ) (hH : 2 ≤ H) (u : ℝ) :
          let U := S.filter fun p => u ≤ p.1 ∧ p.1 < u + H
          let R := (U.card : ℝ)
          R ^ 2 * V ^ 2 ≤ Cwin * G * (R * F + R ^ 2 * (Real.sqrt H * (Real.sqrt q * L))) := by
        classical
        intro U R
        have hsub : U ⊆ S := Finset.filter_subset _ _
        have hdiam (p : ℝ × DirichletCharacter ℂ q) (hp : p ∈ U) (r) (hr : r ∈ U) :
            |r.1 - p.1| ≤ H := by
          have hpu := (Finset.mem_filter.mp hp).2
          have hru := (Finset.mem_filter.mp hr).2
          exact abs_le.mpr ⟨by linarith [hpu.2, hru.1], by linarith [hpu.1, hru.2]⟩
        have hW : Thm4.WellSpaced U := fun p hp r hr => hs p (hsub hp) r (hsub hr)
        have hm := hlong (x := x) (F := F) (T := T) (H := H) U a (by linarith) hT hTx hq hqx hH hW
          (fun p hp => ht p (hsub hp)) hdiam
        have hb := MeanSquareC165.cardinal_of_square_sum U
          (fun p => Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)) hV (fun p hp => hv p (hsub hp)) hm
        have h := (le_div_iff₀ (sq_pos_of_pos hV)).mp hb
        have hm' := mul_le_mul_of_nonneg_left h (show 0 ≤ R by positivity)
        change R * (R * V ^ 2) ≤ _ at hm'
        exact le_trans (by ring_nf; rfl) (hm'.trans_eq (by ring))
      have hcut := huxley_long_cut S Prod.fst hCwin hGp hF0.le hq0 hT0.le hL hV ht hhu hlocal
      have hbound : (S.card : ℝ) ≤ (2 * Cwin + 16 * Cwin ^ 3) * L ^ 2 * (A + P) := by
        have h1 : 2 * Cwin * A ≤ (2 * Cwin) * L ^ 2 * A := by
          have : 2 * Cwin ≤ (2 * Cwin) * L ^ 2 :=
            le_mul_of_one_le_right (by positivity) hLsq
          exact mul_le_mul_of_nonneg_right this hA
        have h2 : (16 * Cwin ^ 3) * (G ^ 3 * F * (q : ℝ) * T * L ^ 2 / V ^ 6) =
            (16 * Cwin ^ 3) * L ^ 2 * P := by
          dsimp [P]; ring
        calc
          _ ≤ 2 * Cwin * A + (16 * Cwin ^ 3) * (G ^ 3 * F * (q : ℝ) * T * L ^ 2 / V ^ 6) :=
            hcut
          _ ≤ (2 * Cwin) * L ^ 2 * A + (16 * Cwin ^ 3) * L ^ 2 * P :=
            add_le_add h1 (le_of_eq h2)
          _ ≤ (2 * Cwin + 16 * Cwin ^ 3) * L ^ 2 * A +
              (2 * Cwin + 16 * Cwin ^ 3) * L ^ 2 * P :=
            add_le_add
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ 16 * Cwin ^ 3 by positivity])
                  (sq_nonneg L)) hA)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith [hCwin.le]) (sq_nonneg L)) hP)
          _ = _ := by ring
      exact hbound.trans (hscale _ (by
        have : 0 ≤ 2 * Cpre + 24 * K ^ 2 + 1 := by positivity
        dsimp [C]; linarith))
    · by_cases hgap : 2 * Cpre * L * Real.sqrt ((q : ℝ) * T) * G ≤ V ^ 2
      · have hm := hpre (x := x) (F := F) (T := T) S a (by linarith) hT hTx hq hqx hs ht
        have hcard := card_of_preliminary_gap_t12509 (c1 := c1) (c2 := c2) S a hCpre.le hG hL.le
          hF0.le hV hv hm hgap
        have hbound : (S.card : ℝ) ≤ (2 * Cpre) * L ^ 2 * (A + P) := by
          have hLA : 2 * Cpre * L * A ≤ (2 * Cpre) * L ^ 2 * A := by
            have : L ≤ L ^ 2 := by nlinarith [hL1]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left this (by positivity)) hA
          calc
            _ ≤ 2 * Cpre * L * A := by simpa only [A, mul_assoc] using hcard
            _ ≤ (2 * Cpre) * L ^ 2 * A := hLA
            _ ≤ (2 * Cpre) * L ^ 2 * (A + P) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hP) (by positivity)
        exact hbound.trans (hscale _ (by
          have : 0 ≤ 2 * Cwin + 16 * Cwin ^ 3 + 24 * K ^ 2 + 1 := by positivity
          dsimp [C]; linarith))
      · by_cases hM : ((S.image Prod.snd).card : ℝ) ≤ G * F / V ^ 2
        · have hcard := small_character_support_count_t12509 (c1 := c1) (c2 := c2) (K := K)
            (x := x) hF0.le (by linarith : 1 ≤ T) hV a S hs ht hM hhi.le
          have hbound : (S.card : ℝ) ≤ (24 * K ^ 2) * L ^ 2 * (A + P) := by
            have hB : (S.card : ℝ) ≤ 24 * K ^ 2 * L ^ 2 * P := by
              simpa only [L, P, mul_assoc] using hcard
            exact hB.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (by positivity))
          exact hbound.trans (hscale _ (by
            have : 0 ≤ 2 * Cwin + 16 * Cwin ^ 3 + 2 * Cpre + 1 := by positivity
            dsimp [C]; linarith))
        · sorry

/-- P0069 pages 11 and 12. Centered sampling removes the low thresholds
from the short-scale branch and handles the case where the modulus is within
the polynomial length. The remaining short-scale estimate is an explicit premise. -/
theorem hybrid_short_scale_of_refined
    (hcont : ∀ {q : ℕ} [NeZero q] (a : ℕ → ℂ) {c1 c2 F T : ℝ}, 0 < c1 * F → 1 ≤ T →
      (∑ χ : DirichletCharacter ℂ q,
        ∫ t in (-T)..T, ‖Thm4.dirPoly a c1 c2 F χ (Thm4.half t)‖ ^ 2) ≤
        (2 * Real.pi ^ 3) * ((q : ℝ) * T + c2 * F) * energy a c1 c2 F)
    (hcore : type_of% leaf_hybrid_short_scale_core) :
    ∀ B c1 c2 K : ℝ, 0 < c1 → c1 < c2 → 0 < K → ∃ C : ℝ, 0 < C ∧
      ∀ x F T V : ℝ, ∀ q : ℕ, ∀ S : Finset (ℝ × DirichletCharacter ℂ q),
      ∀ a : ℕ → ℂ, Thm4.CoeffBound a B →
        2 ≤ x → 2 ≤ F → F ≤ x → 2 < T → T ≤ x / 4 → 1 ≤ q → (q : ℝ) ≤ x → 0 < V →
        Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
        (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
        MeanSquareC165.energy a c1 c2 F ^ 2 * F * Real.log x < V ^ 4 →
        V ^ 4 < 8 * K ^ 2 * MeanSquareC165.energy a c1 c2 F ^ 2 *
          (q : ℝ) * Real.log x ^ 2 →
        (S.card : ℝ) ≤ C * Real.log x ^ 2 *
          (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
            MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6) := by
  intro B c1 c2 K hc1 hc2 hK
  obtain ⟨M, hM, hmoment⟩ := hybrid_mean_square_without_log_of_continuous hcont hc1 hc2
  obtain ⟨J, hJ, hcube⟩ := large_values_of_cube_in_conductor_height hcont hc1 hc2
  obtain ⟨N, hN, hshort⟩ := hcore B c1 c2 K hc1 hc2 hK
  let D := max 1 (8 * K ^ 2)
  let E := (c2 + 1) * (1 + 16 * K ^ 2)
  have hE : 0 < E := by have := hc1.trans hc2; dsimp [E]; positivity
  have hD : 1 ≤ D := le_max_left _ _
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  refine ⟨2 * M * D + N + J + E, by positivity, ?_⟩
  intro x F T V q S a ha hx hF hFx hT hTx hq hqx hV hs ht hv hlo hhi
  let : NeZero q := ⟨by omega⟩
  let G := MeanSquareC165.energy a c1 c2 F
  let L := Real.log x
  let A := G * F / V ^ 2
  let P := G ^ 3 * F * (q : ℝ) * T / V ^ 6
  have hF0 : 0 < F := by linarith
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ L := by
    have hxe : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_three]
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hG : 0 ≤ G :=
    Finset.sum_nonneg (fun n _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hc (C : ℝ) (hC : C ≤ 2 * M * D + N + J + E) (h : (S.card : ℝ) ≤ C * L ^ 2 * (A + P)) :
      (S.card : ℝ) ≤ (2 * M * D + N + J + E) * L ^ 2 * (A + P) :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg L))
      (add_nonneg hA hP))
  change (S.card : ℝ) ≤ (2 * M * D + N + J + E) * L ^ 2 * (A + P)
  by_cases hsmall : V ^ 4 ≤ D * G ^ 2 * F * L ^ 2 ∨ (q : ℝ) * T ≤ F * L ^ 2
  · have hsquare := hmoment hF0 (by linarith : 1 ≤ T) a S hs ht
    have hcard := MeanSquareC165.cardinal_of_square_sum S
      (fun p => Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)) hV hv hsquare
    have h := mean_square_logfree_threshold hM.le hD hG hF0.le (Nat.cast_nonneg q) hT0.le hL hV
      ((le_div_iff₀ (sq_pos_of_pos hV)).mp hcard) hsmall
    exact hc (2 * M * D) (by linarith) h
  · by_cases hpow : F ^ (9 / 4 : ℝ) ≤ (q : ℝ) * T
    · have h := hcube (show 1 ≤ F by linarith) (by linarith : 1 ≤ T) hV hpow a S hs ht hv
      have hL2 : 1 ≤ L ^ 2 := by
        simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hL 2
      have hh : J * P ≤ J * L ^ 2 * (A + P) :=
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hJ.le hL2) hP).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hA) (by positivity))
      exact hc J (by
        linarith [show 0 ≤ 2 * M * D by positivity]) (h.trans hh)
    · by_cases hsep : ∀ p ∈ S, ∀ r ∈ S, p ≠ r → 1 ≤ |p.1 - r.1|
      · have h := short_time_count_of_separated_heights a S hc1 (hc1.trans hc2) hK hL
          (by linarith : 1 ≤ F) hT0.le hV ht hsep hv hhi.le
        exact hc E (by linarith [show 0 ≤ 2 * M * D by positivity]) h
      · have hclose : ∃ p ∈ S, ∃ r ∈ S, p.2 ≠ r.2 ∧ |p.1 - r.1| < 1 := by
          push Not at hsep
          obtain ⟨p, hp, r, hr, hne, hgap⟩ := hsep
          exact ⟨p, hp, r, hr, fun he => (not_lt_of_ge (hs p hp r hr hne he)) hgap, hgap⟩
        have hcut : D * G ^ 2 * F * L ^ 2 < V ^ 4 := lt_of_not_ge (fun h => hsmall (Or.inl h))
        have hscale : F * L ^ 2 < (q : ℝ) * T := lt_of_not_ge (fun h => hsmall (Or.inr h))
        have hqF : F < (q : ℝ) := by
          by_contra! h
          have hDq : 8 * K ^ 2 * (q : ℝ) ≤ D * F :=
            mul_le_mul (le_max_right _ _) h (Nat.cast_nonneg q) hD0.le
          have hab := mul_le_mul_of_nonneg_right hDq (show 0 ≤ G ^ 2 * L ^ 2 by positivity)
          change V ^ 4 < 8 * K ^ 2 * G ^ 2 * (q : ℝ) * L ^ 2 at hhi
          have hab' : 8 * K ^ 2 * G ^ 2 * (q : ℝ) * L ^ 2 ≤ D * G ^ 2 * F * L ^ 2 := by
            calc
              _ = 8 * K ^ 2 * (q : ℝ) * (G ^ 2 * L ^ 2) := by ring
              _ ≤ D * F * (G ^ 2 * L ^ 2) := hab
              _ = _ := by ring
          exact (not_lt_of_ge hab') (hcut.trans hhi)
        have h := hshort x F T V q S a ha hx hF hFx hT hTx hq hqx hV hs ht hv hclose hqF hscale (lt_of_not_ge hpow) hcut hhi
        exact hc N (by linarith [show 0 ≤ 2 * M * D by positivity]) h

end CenteredSampling

/-- P0069 page 11 display 3.4. Conditional on Montgomery's tapered sum
estimate and the remaining short scale. The mean square supplies the
low threshold case and the finite Huxley cut supplies the long scale. -/
theorem hybrid_large_values_from_leaves
    (hmean : MeanSquareC165.Lemma1MeanSquare)
    (hkernel : type_of% leaf_montgomery_tapered_kernel)
    (hshort :
      ∀ B c1 c2 K : ℝ, 0 < c1 → c1 < c2 → 0 < K → ∃ C : ℝ, 0 < C ∧
        ∀ x F T V : ℝ, ∀ q : ℕ, ∀ S : Finset (ℝ × DirichletCharacter ℂ q),
        ∀ a : ℕ → ℂ, Thm4.CoeffBound a B →
          2 ≤ x → 2 ≤ F → F ≤ x → 2 < T → T ≤ x / 4 → 1 ≤ q → (q : ℝ) ≤ x → 0 < V →
          Thm4.WellSpaced S → (∀ p ∈ S, |p.1| ≤ T) →
          (∀ p ∈ S, V ≤ ‖Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)‖) →
          MeanSquareC165.energy a c1 c2 F ^ 2 * F * Real.log x < V ^ 4 →
          V ^ 4 < 8 * K ^ 2 * MeanSquareC165.energy a c1 c2 F ^ 2 *
            (q : ℝ) * Real.log x ^ 2 →
          (S.card : ℝ) ≤ C * Real.log x ^ 2 *
            (MeanSquareC165.energy a c1 c2 F * F / V ^ 2 +
              MeanSquareC165.energy a c1 c2 F ^ 3 * F * (q : ℝ) * T / V ^ 6)) :
    MeanSquareC165.Lemma1LargeValues := by
  intro B c1 c2 hc1 hc2
  obtain ⟨M, hM, hmean⟩ := hmean B c1 c2 hc1 hc2
  obtain ⟨C, hC, hlong⟩ := long_window_square_mean_of_taper hkernel hc1 (hc1.trans hc2)
  obtain ⟨D, hD, hshort⟩ := hshort B c1 c2 C hc1 hc2 hC
  let K := D + M + 2 * C + 16 * C ^ 3
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro x F T V q S a ha hx hF hFx hT hTx hq hqx hV hs ht hv
  let G := MeanSquareC165.energy a c1 c2 F
  let L := Real.log x
  let A := G * F / V ^ 2
  let Q := G ^ 3 * F * (q : ℝ) * T / V ^ 6
  have hF0 : 0 < F := by linarith
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ L := by
    have hxe : Real.exp 1 ≤ x := by linarith [Real.exp_one_lt_three]
    simpa only [L, Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hxe
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hG : 0 ≤ G := by
    apply Finset.sum_nonneg
    intro n _
    positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hLsq : 1 ≤ L ^ 2 := by
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) hL1 2
  have hKscale : K ≤ K * L ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left hLsq hK.le
  have hnormalize {u w : ℝ} (hu : u ≤ K * L ^ 2) (hw : w ≤ K)
      (h : (S.card : ℝ) ≤ u * A + w * (L ^ 2 * Q)) :
      (S.card : ℝ) ≤ K * L ^ 2 * (A + Q) := by
    calc
      _ ≤ u * A + w * (L ^ 2 * Q) := h
      _ ≤ K * L ^ 2 * A + K * (L ^ 2 * Q) :=
        add_le_add (mul_le_mul_of_nonneg_right hu hA)
          (mul_le_mul_of_nonneg_right hw (by positivity))
      _ = _ := by ring
  change (S.card : ℝ) ≤ K * L ^ 2 * (A + Q)
  rcases eq_or_lt_of_le hG with hGz | hGp
  · have hzero := Decomp492a.large_values_empty_of_zero_energy (mul_pos hc1 hF0)
        hGz.symm hV S hv
    rw [hzero]
    simpa using mul_nonneg (mul_nonneg hK.le (sq_nonneg L)) (add_nonneg hA hQ)
  by_cases hlow : V ^ 4 ≤ G ^ 2 * F * L
  · have hmoment := hmean x F T q S a ha hx hF hFx hT hTx hq hqx hs ht
    have hb := MeanSquareC165.cardinal_of_square_sum S
      (fun p => Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)) hV hv hmoment
    have h := mean_square_low_threshold hM.le hG hq0.le hT0.le hL.le hV
      ((le_div_iff₀ (sq_pos_of_pos hV)).mp hb) hlow
    have hMK : M ≤ K := by dsimp [K]; nlinarith only [hD, hC, show 0 ≤ 16 * C ^ 3 by positivity]
    have hML : M * L ≤ K * L ^ 2 :=
      (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hL1)]) hM.le).trans
        (mul_le_mul_of_nonneg_right hMK (sq_nonneg L))
    apply hnormalize hML hMK
    exact h.trans_eq (by dsimp [A, Q]; ring)
  · by_cases hhu : 8 * C ^ 2 * G ^ 2 * (q : ℝ) * L ^ 2 ≤ V ^ 4
    · have hlocal (H : ℝ) (hH : 2 ≤ H) (u : ℝ) :
          let U := S.filter fun p => u ≤ p.1 ∧ p.1 < u + H
          let R := (U.card : ℝ)
          R ^ 2 * V ^ 2 ≤ C * G * (R * F + R ^ 2 * (Real.sqrt H * (Real.sqrt q * L))) := by
        classical
        intro U R
        have hsub : U ⊆ S := Finset.filter_subset _ _
        have hdiam (p : ℝ × DirichletCharacter ℂ q) (hp : p ∈ U) (r) (hr : r ∈ U) :
            |r.1 - p.1| ≤ H := by
          have hpu := (Finset.mem_filter.mp hp).2
          have hru := (Finset.mem_filter.mp hr).2
          exact abs_le.mpr ⟨by linarith [hpu.2, hru.1], by linarith [hpu.1, hru.2]⟩
        have hW : Thm4.WellSpaced U := fun p hp r hr => hs p (hsub hp) r (hsub hr)
        have hm := hlong (x := x) (F := F) (T := T) (H := H) U a (by linarith) hT hTx hq hqx hH hW
          (fun p hp => ht p (hsub hp)) hdiam
        have hb := MeanSquareC165.cardinal_of_square_sum U
          (fun p => Thm4.dirPoly a c1 c2 F p.2 (Thm4.half p.1)) hV (fun p hp => hv p (hsub hp)) hm
        have h := (le_div_iff₀ (sq_pos_of_pos hV)).mp hb
        have hm' := mul_le_mul_of_nonneg_left h (show 0 ≤ R by positivity)
        change R * (R * V ^ 2) ≤ _ at hm'
        exact le_trans (by ring_nf; rfl) (hm'.trans_eq (by ring))
      have h := huxley_long_cut S Prod.fst hC hGp hF0.le hq0 hT0.le hL hV ht hhu hlocal
      have hcK : 2 * C ≤ K := by dsimp [K]; nlinarith only [hD, hM, show 0 ≤ 16 * C ^ 3 by positivity]
      have hcK' : 16 * C ^ 3 ≤ K := by dsimp [K]; linarith only [hD, hM, hC]
      exact hnormalize (hcK.trans hKscale) hcK' (h.trans_eq (by dsimp [A, Q]; ring))
    · have h := hshort x F T V q S a ha hx hF hFx hT hTx hq hqx hV hs ht hv
        (lt_of_not_ge hlow) (lt_of_not_ge hhu)
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (show D ≤ K by
          dsimp [K]
          linarith only [hM, hC, show 0 ≤ 16 * C ^ 3 by positivity]) (sq_nonneg L))
        (add_nonneg hA hQ))

end LeanLab.BHP1997.SplitDecomp513a829
