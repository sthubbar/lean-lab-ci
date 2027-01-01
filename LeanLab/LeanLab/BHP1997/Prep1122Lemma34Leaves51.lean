/-
P0069 Baker Harman Pintz 1997, Lemma 34 on pages 49 and 50, conclusion 5.1 on page 43.
Burst burst-20261122, session S49, wave 3. Split of the three HARD leaves `l34s_f_lemma30`,
`l34s_g_big_lemma33` and `l34s_g_small_iterate` of Prep1122Lemma34Split51 on the branch
claude/BHP1997-upD_lemma34_51. The results `l34L_f_lemma30`, `l34L_g_big_lemma33` and
`l34L_g_small_iterate` below have the exact statements of those leaves and no sorry of their own.

The paper works one dyadic block at a time: Lemma 30 on page 44 is stated for n ~ N, and on
page 49 "Let h_m be the contribution to g_m from n ~ N, p1 ~ P". Each leaf is reduced here to
its dyadic blocks, n ~ 2^j and p1 ~ 2^i read as Nat.log 2 n = j and Nat.log 2 p1 = i.

PROVED here: `l34L_sum`, 5.1 with E and its size passes to a sum of at most log^e x pieces
with E the union, by Cauchy's inequality; `l34L_card`, there are at most log^2 x dyadic blocks
below 2Y; `l34L_mem`; `l34L_g_decomp`, the double dyadic split of g_m; the three leaf statements.
LEAF: one HARD leaf per unit, the paper's statement for one dyadic block, uniform in the block.
QUESTION: the paper's proofs of these blocks use Lemma 2, display 3.3 and Lemma 5 besides
Theorem 4 and Lemma 9; the leaves take only Theorem 4 and Lemma 9 as hypotheses.
New file, no new definition, no existing statement changed.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Lemma34DyadicGlue51
import LeanLab.BHP1997.SPLIT_l34L_g_big_block
import LeanLab.BHP1997.SPLIT_l34L_g_small_block
import LeanLab.BHP1997.SPLIT_l34s_gs_lemma30

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- A divisor or prime factor of `m` in J has its dyadic index below `log2 2Y + 1`. PROVED. -/
theorem l34L_mem {ε x : ℝ} {m k : ℕ} (hm : m ∈ rightInterval ε x) (hk : k ≤ m) :
    Nat.log 2 k ∈ Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1) := by
  unfold rightInterval at hm
  exact Finset.mem_range.2 (Nat.lt_succ_of_le
    (Nat.log_mono_right (hk.trans (Finset.mem_Ioc.1 hm).2)))

/-- P0069 page 49: there are `O(log x)` dyadic blocks below `2Y`, here at most `log^2 x` of
them for large x. PROVED. -/
theorem l34L_card {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 9 / 20) : ∃ C0 : ℝ, ∀ x : ℝ, C0 ≤ x →
    (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1 ≤ Real.log x ^ 2 := by
  refine ⟨Real.exp 4, fun x hx => ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hL : 4 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hx1 : 1 ≤ x := le_trans (by have := Real.add_one_le_exp 4; linarith) hx
  have hY : x ^ (11 / 20 + ε) ≤ x := by
    calc x ^ (11 / 20 + ε) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg hx0.le _
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hlog : (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) ≤ 2 * (Real.log 2 + Real.log x) := by
    rcases Nat.eq_zero_or_pos ⌊2 * x ^ (11 / 20 + ε)⌋₊ with h0 | hpos
    · rw [h0, Nat.log_zero_right]; push_cast; linarith
    · have h1 := Nat.pow_log_le_self 2 hpos.ne'
      have h2 : ((2 : ℝ) ^ (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊)) ≤
          ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : ((⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℕ) : ℝ) ≤ 2 * x :=
        (Nat.floor_le (by linarith)).trans (by linarith)
      have h4 : (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) * Real.log 2 ≤
          Real.log 2 + Real.log x := by
        rw [← Real.log_pow, ← Real.log_mul (by norm_num) hx0.ne']
        exact Real.log_le_log (by positivity) (h2.trans h3)
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊)]
  nlinarith

/-- P0069 page 49: the double dyadic split of g_m, by n ~ 2^j and p1 ~ 2^i, the h_m of page 49.
PROVED. -/
theorem l34L_g_decomp {ε x : ℝ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (a : ℕ → ℝ) (g : ℕ → ℕ → ℝ) {m : ℕ} (hm : m ∈ rightInterval ε x) :
    ∑ n ∈ m.divisors.filter P, a n * ∑ p ∈ (m / n).primeFactors.filter Q, g n p =
      ∑ ji ∈ Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1) ×ˢ
          Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1),
        ∑ n ∈ (m.divisors.filter P).filter (fun n : ℕ => Nat.log 2 n = ji.1),
          a n * ∑ p ∈ ((m / n).primeFactors.filter Q).filter (fun p : ℕ => Nat.log 2 p = ji.2),
            g n p := by
  symm
  rw [Finset.sum_product]
  calc _ = ∑ j ∈ Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1),
        ∑ n ∈ (m.divisors.filter P).filter (fun n : ℕ => Nat.log 2 n = j),
          a n * ∑ p ∈ (m / n).primeFactors.filter Q, g n p := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp only
        symm
        calc _ = ∑ n ∈ (m.divisors.filter P).filter (fun n : ℕ => Nat.log 2 n = j),
              ∑ y ∈ Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1),
                a n * ∑ p ∈ ((m / n).primeFactors.filter Q).filter
                  (fun p : ℕ => Nat.log 2 p = y), g n p := by
              refine Finset.sum_congr rfl (fun n hn => ?_)
              rw [← Finset.mul_sum]
              congr 1
              refine (Finset.sum_fiberwise_of_maps_to (fun p hp => l34L_mem hm ?_) _).symm
              exact (Nat.le_of_mem_primeFactors (Finset.mem_filter.1 hp).1).trans
                (Nat.div_le_self m n)
          _ = _ := Finset.sum_comm
    _ = _ := Finset.sum_fiberwise_of_maps_to
        (fun n hn => l34L_mem hm (Nat.divisor_le (Finset.mem_filter.1 hn).1)) _

/-- Extract uniform bounds from bounds for every scale-dependent selection of indices.
This makes the uniformity on P0069 page 3 explicit when using Lemma 30 on page 44. -/
theorem l34L_uniform_of_selections {ι : Type*} [Inhabited ι] (P : ℝ → ℝ → ι → Prop)
    (hmono : ∀ C D x i, C ≤ D → P C x i → P D x i)
    (h : ∀ select : ℝ → ι, ∃ C : ℝ, ∀ x ≥ C, P C x (select x)) :
    ∃ C : ℝ, ∀ x ≥ C, ∀ i, P C x i := by
  classical
  by_contra hn
  push Not at hn
  choose y hy i hbad using hn
  let K : ℕ → ℝ :=
    Nat.rec 0 fun n previous => max (y previous + 1) (n + 1 : ℝ)
  have hK (n : ℕ) : (n : ℝ) ≤ K n := by
    cases n with
    | zero => simp [K]
    | succ n => simpa only [K, Nat.cast_succ] using
        (le_max_right (y (K n) + 1) (n + 1 : ℝ))
  have hinj : Function.Injective (fun n => y (K n)) := by
    apply StrictMono.injective
    refine strictMono_nat_of_lt_succ fun n => ?_
    calc
      y (K n) < y (K n) + 1 := lt_add_of_pos_right _ zero_lt_one
      _ ≤ K (n + 1) := le_max_left _ _
      _ ≤ y (K (n + 1)) := hy _
  let select (x : ℝ) : ι :=
    if he : ∃ n : ℕ, y (K n) = x then i (K (Classical.choose he)) else default
  obtain ⟨C, hC⟩ := h select
  obtain ⟨n, hn⟩ := exists_nat_ge C
  have hCn : C ≤ K n := hn.trans (hK n)
  have hselect : select (y (K n)) = i (K n) := by
    have he : ∃ j : ℕ, y (K j) = y (K n) := ⟨n, rfl⟩
    dsimp only [select]
    rw [dite_eq_left he, hinj (Classical.choose_spec he)]
  have hp := hC (y (K n)) (hCn.trans (hy (K n)))
  rw [hselect] at hp
  exact hbad (K n) (hmono C (K n) (y (K n)) (i (K n)) hCn hp)

/-- CONDITIONAL on Theorem 4, Lemma 9 and the general Lemma 30 estimate.
A family of coefficients satisfying displays 3.1 and 5.5 uniformly in its index obeys a
uniform display 5.1 with exceptional sets chosen independently of the saving exponent.
P0069 pages 3, 43 and 44. -/
theorem l34L_lemma30_uniform_family (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (b : ℕ → ℝ → ℕ → ℝ) {B : ℝ}
    (hb : ∃ C : ℝ, ∀ j x n, |b j x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B)
    (hsupp : ∀ j x, 0 < x → ∀ n : ℕ,
      (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε) < (n : ℝ) →
        b j x n = 0) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors, b j x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let coeff (j : ℕ) (x : ℝ) (m : ℕ) := ∑ n ∈ m.divisors,
    b j x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ)))
  let budget (A x : ℝ) (q : ℕ) := (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A)
  let scale (A' x : ℝ) (q : ℕ) :=
    Y x / (Y x / (q * sieveQ ε x)) ^ 2 * Real.log x ^ (-A')
  let energy (j : ℕ) (x : ℝ) (q : ℕ) (E : Finset (DirichletCharacter ℂ q)) :=
    ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E).filter (· ≠ 1),
      ∫ t in (-(Y x))..(Y x),
        ‖∑ m ∈ rightInterval ε x, (coeff j x m : ℂ) * χ (m : ZMod q) /
          (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
          ((Y x / (q * sieveQ ε x)) ^ 2 + t ^ 2)
  have hmin (j : ℕ) (A x : ℝ) (q : ℕ) :
      ∃ E : Finset (DirichletCharacter ℂ q),
        (E.card : ℝ) ≤ max 0 (budget A x q) ∧
          ∀ E' : Finset (DirichletCharacter ℂ q),
            (E'.card : ℝ) ≤ max 0 (budget A x q) → energy j x q E ≤ energy j x q E' := by
    let domain := (Finset.univ : Finset (DirichletCharacter ℂ q)).powerset.filter
      (fun E => (E.card : ℝ) ≤ max 0 (budget A x q))
    have hdom : domain.Nonempty := ⟨∅, by simp [domain]⟩
    obtain ⟨E, hE, hminE⟩ := Finset.exists_min_image domain (energy j x q) hdom
    refine ⟨E, (Finset.mem_filter.mp hE).2, fun E' hE' => hminE E' ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ E'), hE'⟩
  choose E hEcard hEmin using hmin
  refine ⟨E, fun A hA A' hA' => ?_⟩
  let P (C x : ℝ) (j : ℕ) := 1 ≤ x ∧ ∀ q, 1 ≤ q → q ≤ sieveQ ε x →
    energy j x q (E j A x q) ≤ C * scale A' x q
  have hscale (x : ℝ) (q : ℕ) (hx : 1 ≤ x) : 0 ≤ scale A' x q :=
    mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ x) _) (sq_nonneg _))
      (Real.rpow_nonneg (Real.log_nonneg hx) _)
  have hMono (C D x : ℝ) (j : ℕ) (hCD : C ≤ D) (hP : P C x j) : P D x j :=
    ⟨hP.1, fun q hq1 hqQ => (hP.2 q hq1 hqQ).trans
      (mul_le_mul_of_nonneg_right hCD (hscale x q hP.1))⟩
  have hsel (select : ℝ → ℕ) : ∃ C : ℝ, ∀ x ≥ C, P C x (select x) := by
    obtain ⟨C₀, hC₀⟩ := hb
    obtain ⟨E', hE'⟩ := leaf_l34s_lemma30_gen h4 h9 hε hε8
      (fun x n => b (select x) x n) ⟨C₀, fun x n => hC₀ (select x) x n⟩
      (fun x hx n hn => hsupp (select x) x hx n hn)
    obtain ⟨C, hC⟩ := hE' (A + 1) (by linarith) A' hA'
    refine ⟨max C (Real.exp (max 1 (|C| + 1))), fun x hx => ?_⟩
    have hxC := (le_max_left C (Real.exp (max 1 (|C| + 1)))).trans hx
    have hxexp := (le_max_right C (Real.exp (max 1 (|C| + 1)))).trans hx
    have hx0 := (Real.exp_pos _).trans_le hxexp
    have hL := (Real.le_log_iff_exp_le hx0).mpr hxexp
    have hL1 : 1 ≤ Real.log x := (le_max_left _ _).trans hL
    have hLC : |C| + 1 ≤ Real.log x := (le_max_right _ _).trans hL
    have hL0 : 0 < Real.log x := by linarith
    have hx1 := Real.log_nonneg_iff hx0 |>.mp hL0.le
    refine ⟨hx1, fun q hq1 hqQ => ?_⟩
    obtain ⟨hc, hI⟩ := hC x hxC q hq1 hqQ
    have hcap : (E' (A + 1) x q).card ≤ max 0 (budget A x q) := by
      have hfac : C / Real.log x ^ (2 : ℕ) ≤ 1 := by
        apply (div_le_one (by positivity)).mpr
        nlinarith [le_abs_self C, sq_nonneg (Real.log x - 1)]
      have hbudget : 0 ≤ budget A x q :=
        mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg hL0.le _)
      calc
        _ ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * (A + 1)) := hc
        _ = (C / Real.log x ^ (2 : ℕ)) * budget A x q := by
          rw [show -2 * (A + 1) = -2 * A - 2 by ring, Real.rpow_sub hL0, Real.rpow_two]
          unfold budget
          ring
        _ ≤ budget A x q := mul_le_of_le_one_left hbudget hfac
        _ ≤ _ := le_max_right _ _
    simp only [mul_assoc C] at hI
    exact (hEmin (select x) A x q _ hcap).trans
      (hI.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hscale x q hx1)))
  obtain ⟨C, hC⟩ := l34L_uniform_of_selections P hMono hsel
  refine ⟨max C 1, fun x hx j q hq1 hqQ => ?_⟩
  have hp := hMono C (max C 1) x j (le_max_left _ _) (hC x ((le_max_left _ _).trans hx) j)
  have hNonneg : 0 ≤ budget A x q :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Real.rpow_nonneg (Real.log_nonneg hp.1) _)
  have hcard := hEcard j A x q
  rw [max_eq_right hNonneg] at hcard
  refine ⟨?_, ?_⟩
  · calc
      (E j A x q).card ≤ budget A x q := hcard
      _ = 1 * budget A x q := (one_mul _).symm
      _ ≤ max C 1 * budget A x q := mul_le_mul_of_nonneg_right (le_max_right _ _) hNonneg
      _ = _ := by unfold budget; ring
  · rw [mul_assoc]
    exact hp.2 q hq1 hqQ

/-- CONDITIONAL on Theorem 4, Lemma 9 and the general Lemma 30 estimate.
P0069 page 44, Lemma 30 for one dyadic block n ~ N, N = 2^j, as used on page 49,
"Here f_m satisfies (5.1) and (5.2) by Lemma 30", the part for 5.1 on page 43 with the page 19
set E and its size from page 3. The coefficients are b_m = sum over nl = m, n ~ N,
n <= Y^(1/2 + theta2/4 - 2 eps), of a_n psi(l, w), w = exp(log^(9/10) x) from page 25, so N
satisfies 5.5. Uniform in j, as the Remark on page 3 makes implied constants depend on A only.
The proof on pages 44 and 45 uses Lemma 9, display 3.3 and the estimate 4.13. CONDITIONAL on
the cited Theorem 4 and Lemma 9. HARD. -/
theorem l34L_f_block (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ j : ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E j A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E j A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = j),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  classical
  let Y (x : ℝ) := x ^ (11 / 20 + ε)
  let e : ℝ := 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε
  let b (j : ℕ) (x : ℝ) (n : ℕ) :=
    if (n : ℝ) ≤ (Y x) ^ e ∧ Nat.log 2 n = j then a x n else 0
  have hb : ∃ C : ℝ, ∀ j x n, |b j x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B := by
    obtain ⟨C, hC⟩ := ha
    have hC0 : 0 ≤ C := by
      have h := hC 0 1
      simp at h
      exact (abs_nonneg _).trans h
    refine ⟨C, fun j x n => ?_⟩
    dsimp only [b]
    split_ifs
    · exact hC x n
    · simpa only [abs_zero] using mul_nonneg hC0
        (Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) n.divisors.card) B)
  have hsupp : ∀ j x, 0 < x → ∀ n : ℕ,
      (Y x) ^ (e + ε) < (n : ℝ) → b j x n = 0 := by
    intro j x hx n hn
    refine ite_eq_right_iff.mpr fun h => ?_
    have hY0 : 0 < Y x := Real.rpow_pos_of_pos hx _
    by_cases hx1 : 1 ≤ x
    · have hY1 : 1 ≤ Y x := Real.one_le_rpow hx1 (by linarith)
      have hpow := Real.rpow_le_rpow_of_exponent_le hY1 (show e ≤ e + ε by linarith)
      exact (not_lt_of_ge (h.1.trans hpow) hn).elim
    · have hY1 : Y x < 1 := Real.rpow_lt_one hx.le (lt_of_not_ge hx1) (by linarith)
      have he : 0 < e := by dsimp [e]; linarith
      have hpow : (Y x) ^ e < 1 := Real.rpow_lt_one hY0.le hY1 he
      have hn0 : 0 < n := by exact_mod_cast (Real.rpow_pos_of_pos hY0 (e + ε)).trans hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn0
      linarith [h.1]
  have hrange : e + ε = 1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - ε := by dsimp [e]; ring
  rw [hrange] at hsupp
  simpa only [b, Finset.filter_filter, Finset.sum_filter, ite_mul, zero_mul] using
    l34L_lemma30_uniform_family h4 h9 hε hε8 b hb hsupp


/-- CONDITIONAL on Theorem 4, Lemma 9 and the inputs to
`l34Lsplit_big_low` and `l34Lsplit_big_high`. P0069 pages 43, 49 and 50. -/
theorem l34L_g_big_block (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ × ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ji : ℕ × ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E ji A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E ji A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = ji.1),
                  a x n * ∑ p ∈ ((m / n).primeFactors.filter (fun p : ℕ =>
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)).filter
                      (fun p : ℕ => Nat.log 2 p = ji.2),
                    upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  exact l34L_g_big_block_split h4 h9 hε hε8 a ha

/-- CONDITIONAL on Theorem 4, Lemma 9 and the inputs to
`l34Lsplit_small_low` and `l34Lsplit_small_high`. P0069 pages 43 and 50. -/
theorem l34L_g_small_block (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℕ × ℕ → ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ ji : ℕ × ℕ, ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E ji A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E ji A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ (m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
                    (fun n : ℕ => Nat.log 2 n = ji.1),
                  a x n * ∑ p ∈ ((m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε)).filter
                      (fun p : ℕ => Nat.log 2 p = ji.2),
                    upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  exact l34L_g_small_block_split h4 h9 hε hε8 a ha

/-- P0069 page 49, the exact statement of the leaf `l34s_f_lemma30` of Prep1122Lemma34Split51:
f_m satisfies 5.1 by Lemma 30. PROVED from the LEAF `l34L_f_block` by the dyadic split of n and
`l34L_sum`. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem l34L_f_lemma30 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  have hε1 : ε ≤ 9 / 20 := by norm_num at hε8 ⊢; linarith
  obtain ⟨C0, hC0⟩ := l34L_card hε hε1
  obtain ⟨E, hE⟩ := l34L_f_block h4 h9 hε hε8 a ha
  refine l34L_sum (ε := ε) 2 (fun x => Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1))
    (fun j x m => ∑ n ∈ (m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
        (fun n : ℕ => Nat.log 2 n = j),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * upperRough (m / n) (Real.exp (Real.log x ^ (9 / 10 : ℝ))))
    ⟨C0, fun x hx => by rw [Finset.card_range]; push_cast; exact hC0 x hx⟩
    ⟨0, fun x _ m hm => (Finset.sum_fiberwise_of_maps_to
      (fun n hn => l34L_mem hm (Nat.divisor_le (Finset.mem_filter.1 hn).1)) _).symm⟩
    ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  exact ⟨C, fun x hx j _ q hq1 hq2 => hC x hx j q hq1 hq2⟩

/-- `(K : ℝ)^2 ≤ log^4 x` from `K ≤ log^2 x`, for the double dyadic split. PROVED. -/
theorem l34L_card2 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 9 / 20) : ∃ C0 : ℝ, ∀ x : ℝ, C0 ≤ x →
    (((Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1) ×ˢ
      Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1)).card : ℕ) : ℝ) ≤
      Real.log x ^ 4 := by
  obtain ⟨C0, hC0⟩ := l34L_card hε hε1
  refine ⟨C0, fun x hx => ?_⟩
  rw [Finset.card_product, Finset.card_range]
  push_cast
  have h := hC0 x hx
  have h0 : (0 : ℝ) ≤ (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1 := by positivity
  calc ((Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1) *
        ((Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ : ℝ) + 1) ≤ Real.log x ^ 2 * Real.log x ^ 2 :=
        mul_le_mul h h h0 (h0.trans h)
    _ = Real.log x ^ 4 := by ring

/-- P0069 pages 49 and 50, the exact statement of the leaf `l34s_g_big_lemma33` of
Prep1122Lemma34Split51. PROVED from the LEAF `l34L_g_big_block` by the double dyadic split
`l34L_g_decomp` and `l34L_sum`. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem l34L_g_big_lemma33 (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
                    upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  have hε1 : ε ≤ 9 / 20 := by norm_num at hε8 ⊢; linarith
  obtain ⟨E, hE⟩ := l34L_g_big_block h4 h9 hε hε8 a ha
  refine l34L_sum (ε := ε) 4 (fun x => Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1) ×ˢ
      Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1))
    (fun ji x m => ∑ n ∈ (m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
        (fun n : ℕ => Nat.log 2 n = ji.1),
      a x n * ∑ p ∈ ((m / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε)).filter
          (fun p : ℕ => Nat.log 2 p = ji.2),
        upperRough (m / n / p : ℕ) (p : ℝ))
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
          (x ^ (11 / 20 + ε)) ^ ε ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
        upperRough (m / n / p : ℕ) (p : ℝ))
    (l34L_card2 hε hε1)
    ⟨0, fun x _ m hm => l34L_g_decomp _ _ (a x) (fun n p => upperRough (m / n / p : ℕ) (p : ℝ)) hm⟩
    ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  exact ⟨C, fun x hx ji _ q hq1 hq2 => hC x hx ji q hq1 hq2⟩

/-- P0069 page 50, the exact statement of the leaf `l34s_g_small_iterate` of
Prep1122Lemma34Split51. PROVED from the LEAF `l34L_g_small_block` by the double dyadic split
`l34L_g_decomp` and `l34L_sum`. CONDITIONAL on the cited Theorem 4 and Lemma 9. -/
theorem l34L_g_small_iterate (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) (a : ℝ → ℕ → ℝ) {B : ℝ}
    (ha : ∃ C : ℝ, ∀ x n, |a x n| ≤ C * ((n.divisors.card : ℕ) : ℝ) ^ B) :
    ∃ E : ℝ → ℝ → (q : ℕ) → Finset (DirichletCharacter ℂ q),
      ∀ A : ℝ, 0 < A → ∀ A' : ℝ, 0 < A' → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
        1 ≤ q → q ≤ sieveQ ε x →
        ((E A x q).card : ℝ) ≤ C * (q : ℝ) ^ (1 / 2 : ℝ) * Real.log x ^ (-2 * A) ∧
        ∑ χ ∈ ((Finset.univ : Finset (DirichletCharacter ℂ q)) \ E A x q).filter (· ≠ 1),
          ∫ t in (-x ^ (11 / 20 + ε))..(x ^ (11 / 20 + ε)),
            ‖∑ m ∈ rightInterval ε x,
                ((∑ n ∈ m.divisors.filter (fun n : ℕ =>
                    (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
                  a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
                      Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
                    upperRough (m / n / p : ℕ) (p : ℝ) : ℝ) : ℂ) *
                χ (m : ZMod q) / (m : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 /
              ((x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2 + t ^ 2) ≤
          C * (x ^ (11 / 20 + ε) / (x ^ (11 / 20 + ε) / (q * sieveQ ε x)) ^ 2) *
            Real.log x ^ (-A') := by
  have hε1 : ε ≤ 9 / 20 := by norm_num at hε8 ⊢; linarith
  obtain ⟨E, hE⟩ := l34L_g_small_block h4 h9 hε hε8 a ha
  refine l34L_sum (ε := ε) 4 (fun x => Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1) ×ˢ
      Finset.range (Nat.log 2 ⌊2 * x ^ (11 / 20 + ε)⌋₊ + 1))
    (fun ji x m => ∑ n ∈ (m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε))).filter
        (fun n : ℕ => Nat.log 2 n = ji.1),
      a x n * ∑ p ∈ ((m / n).primeFactors.filter (fun p : ℕ =>
          Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε)).filter
          (fun p : ℕ => Nat.log 2 p = ji.2),
        upperRough (m / n / p : ℕ) (p : ℝ))
    (fun x m => ∑ n ∈ m.divisors.filter (fun n : ℕ =>
        (n : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ (1 / 2 + (2 * (1 / 16 - 1 / 10 ^ 5)) / 4 - 2 * ε)),
      a x n * ∑ p ∈ (m / n).primeFactors.filter (fun p : ℕ =>
          Real.exp (Real.log x ^ (9 / 10 : ℝ)) ≤ (p : ℝ) ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ ε),
        upperRough (m / n / p : ℕ) (p : ℝ))
    (l34L_card2 hε hε1)
    ⟨0, fun x _ m hm => l34L_g_decomp _ _ (a x) (fun n p => upperRough (m / n / p : ℕ) (p : ℝ)) hm⟩
    ⟨E, fun A hA A' hA' => ?_⟩
  obtain ⟨C, hC⟩ := hE A hA A' hA'
  exact ⟨C, fun x hx ji _ q hq1 hq2 => hC x hx ji q hq1 hq2⟩

end LeanLab.BHP1997.DecompC165d
