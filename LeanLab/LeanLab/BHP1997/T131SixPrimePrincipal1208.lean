/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Split of the HARD LEAF `T131SixPrimeChar1208.leaf_sixPrime_principal`, on branch
claude/BHP1997-S3-01-char. The declaration `sixPrime_principal_of_leaves` has its exact
statement and is proved from two new LEAF pieces with no other gap. The first piece is now
PROVED, by transplant of the private proof `t131_sixPrime_principal_mod_one` of
T131SixPrimeChar1208.lean (sibling session, 2026-12-14); the second stays OPEN:
- for large x and q at most a power of log x, the principal character mod q is 1 on the six
  prime count, since every prime factor is at least x to the power 0.10, so the I1 average
  against it is the average against the trivial character mod 1, EASY;
- the I1 density of the six prime count with no character, HARD.
This file does not import the split files, so that it can merge on its own.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.T131SixPrimeCountKernel1208
import LeanLab.BHP1997.T131PrincipalIntegral1208
import LeanLab.BHP1997.T131ReferenceError1208
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.T131SixPrimeChar1208
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131SixPrimePrincipal1208
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators
open Filter MeasureTheory

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, the cutoffs of Lemma 28, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

/-- P0069 page 42, the count of six prime tuples n1 to n6 with product k, n5 at most n6, and
exponents of n1 to n5 in the region D, whose density the integral of page 42 measures. -/
local notation "sixPrime" D => (fun (x : ℝ) (k : ℕ) =>
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
    (1 : ℝ))

/-
Transplanted private helpers, copied verbatim from T131SixPrimeChar1208.lean (branch
omos/BHP1997-T131SixPrimeChar1208-c, sibling session of 2026-12-14), where they are PROVED.
They are private in that module, so they are re-stated here; nothing is restated that the
new file does not need. The originals are t131_eventually_left_end_I1, t131_region42_bounds,
t131_eventually_log_pow_lt_rpow and t131_sixPrime_principal_mod_one.
-/

/-- For large `x` the left end of I1 is at least 3x/4. PROVED (verbatim from
`SPLIT_leaf_upper_sifted_tapered.eventually_left_end_I1`). -/
private theorem t131_eventually_left_end_I1 :
    ∀ᶠ x : ℝ in atTop, 3 / 4 * x ≤ x - referenceWidth x := by
  filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hL : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hL3 : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have he : Real.exp (-3 * Real.log x ^ (1 / 3 : ℝ)) ≤ Real.exp (-3) :=
    Real.exp_le_exp.mpr (by linarith)
  have h3 : (4 : ℝ) ≤ Real.exp 3 := by
    have := Real.add_one_le_exp (3 : ℝ); linarith
  have hm3 : Real.exp (-3) ≤ 1 / 4 := by
    rw [Real.exp_neg]
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h3
  have hw : referenceWidth x ≤ x * (1 / 4) := by
    unfold referenceWidth
    exact mul_le_mul_of_nonneg_left (he.trans hm3) hx0.le
  linarith

/-- The numeric content of `Region42`: every exponent is at least `0.1` and the five exponents
sum to at most `5/6`. -/
private theorem t131_region42_bounds {a : Fin 5 → ℝ} (h : a ∈ Region42) :
    (∀ i, (0.1 : ℝ) ≤ a i) ∧ (∑ i, a i) ≤ 5 / 6 := by
  obtain ⟨h01, h12, h23, h34, h45, -, h3, -⟩ := h
  have hsum : (∑ i, a i) = a 0 + a 1 + a 2 + a 3 + a 4 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [hsum] at h45 ⊢
  have hchain : a 0 + a 1 + a 2 + a 3 ≤ 4 * a 4 := by linarith only [h01, h12, h23, h34]
  have hS5 : a 0 + a 1 + a 2 + a 3 + a 4 ≤ 5 * a 4 := by linarith only [hchain]
  have hS56 : a 0 + a 1 + a 2 + a 3 + a 4 ≤ 5 / 6 := by linarith only [hS5, h45]
  have h3le : a 3 ≤ 0.18 := by linarith only [h45, h34, h3]
  have h0 : (0.1 : ℝ) ≤ a 0 := by linarith only [h3, h12, h23, h3le]
  refine ⟨fun i => ?_, hS56⟩
  fin_cases i <;> dsimp <;> linarith only [h0, h01, h12, h23, h34]

/-- For every `A > 0` the modulus bound `log x ^ A` is eventually below `x ^ (1/20)`. -/
private theorem t131_eventually_log_pow_lt_rpow (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A < x ^ (0.05 : ℝ) := by
  have hr : 0 < 0.05 / (4 * A) := by positivity
  have hxA : 0.05 / (4 * A) * A = 0.0125 := by
    field_simp
    ring
  have hstep : ∀ᶠ x : ℝ in atTop,
      Real.log x ≤ x ^ (0.05 / (4 * A)) / (0.05 / (4 * A)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact Real.log_le_rpow_div (by linarith) hr
  filter_upwards [hstep, eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.0125)).eventually_ge_atTop
      ((0.05 / (4 * A)) ^ (-A))] with x h1 hx h2
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hlogA : Real.log x ^ A ≤ (x ^ (0.05 / (4 * A)) / (0.05 / (4 * A))) ^ A :=
    Real.rpow_le_rpow (Real.log_nonneg (by linarith)) h1 hA.le
  have hrw : (x ^ (0.05 / (4 * A)) / (0.05 / (4 * A))) ^ A =
      x ^ (0.0125 : ℝ) * (0.05 / (4 * A)) ^ (-A) := by
    rw [Real.div_rpow (Real.rpow_nonneg hx0 _) hr.le, ← Real.rpow_mul hx0, hxA,
      div_eq_mul_inv, ← Real.rpow_neg hr.le]
  calc Real.log x ^ A
      ≤ x ^ (0.0125 : ℝ) * (0.05 / (4 * A)) ^ (-A) := hlogA.trans_eq hrw
    _ ≤ x ^ (0.0125 : ℝ) * x ^ (0.0125 : ℝ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = x ^ (0.025 : ℝ) := by rw [← Real.rpow_add (by linarith : (0 : ℝ) < x)]; norm_num
    _ < x ^ (0.05 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx (by norm_num)

/-- `leaf_sixPrime_principal_mod_one` of `T131SixPrimePrincipal1208`, PROVED: every prime factor
of a counted `k` is at least `x ^ (1/20)`, which eventually exceeds the modulus, so the
principal character mod `q` and the trivial character mod `1` agree term by term. -/
private theorem t131_sixPrime_principal_mod_one (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) =
        referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) := by
  filter_upwards [t131_eventually_log_pow_lt_rpow A hA, t131_eventually_left_end_I1,
    eventually_ge_atTop (4 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop (10 : ℝ)]
    with x hsmall hleft hx4 hlog10
  intro q hq hqA
  have hx0 : 0 < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hℓ : 0 < Real.log x := Real.log_pos (by linarith)
  have hqx : (q : ℝ) < x ^ (0.05 : ℝ) := lt_of_le_of_lt hqA hsmall
  have hfac : ∀ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k ≠ 0 →
      ∀ p : ℕ, p.Prime → p ∣ k → x ^ (0.05 : ℝ) ≤ (p : ℝ) := by
    intro k hk hz p hp hpk
    have hkI := Finset.mem_Ioc.mp hk
    let T : Finset (Fin 6 → ℕ) := (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5)
    have hzT : T.sum (fun _ => (1 : ℝ)) ≠ 0 := hz
    obtain ⟨n, hnT⟩ : T.Nonempty := by
      rcases Finset.eq_empty_or_nonempty T with h | h
      · rw [h] at hzT
        simp at hzT
      · exact h
    obtain ⟨-, hprod, hD', hprime, -⟩ := Finset.mem_filter.mp hnT
    obtain ⟨hexp, hsum5⟩ := t131_region42_bounds (hD _ hD')
    have hcast : ∀ j : Fin 5, x ^ (0.1 : ℝ) ≤ (n j.castSucc : ℝ) := by
      intro j
      have hj : (0.1 : ℝ) ≤ Real.log (n j.castSucc : ℝ) / Real.log x := hexp j
      rw [le_div_iff₀ hℓ] at hj
      have hpos : (0 : ℝ) < (n j.castSucc : ℝ) := by
        have hpj := (hprime j.castSucc).pos
        exact_mod_cast hpj
      have hlogeq : (0.1 : ℝ) * Real.log x = Real.log (x ^ (0.1 : ℝ)) :=
        (Real.log_rpow hx0 0.1).symm
      rw [hlogeq] at hj
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 0.1) hpos).mp hj
    have hlast : x ^ (0.05 : ℝ) ≤ (n (Fin.last 5) : ℝ) := by
      have hk3 : (3 / 4) * x ≤ (k : ℝ) := by
        have h1 : (⌊x - referenceWidth x⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hkI.1
        have h2 : x - referenceWidth x < (⌊x - referenceWidth x⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        linarith only [h1, h2, hleft]
      have hlogk : 0.9 * Real.log x ≤ Real.log (k : ℝ) := by
        have h1 : Real.log (3 / 4 * x) ≤ Real.log (k : ℝ) :=
          Real.log_le_log (by linarith) hk3
        have h2 : Real.log (3 / 4 * x) = Real.log (3 / 4) + Real.log x :=
          Real.log_mul (by norm_num) (by linarith)
        have h3 : -(1 / 3 : ℝ) ≤ Real.log (3 / 4) := by
          have h4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
          have h5 : Real.log (4 / 3) = -Real.log (3 / 4) := by
            rw [← Real.log_inv]
            norm_num
          linarith only [h4, h5]
        linarith only [h1, h2, h3, hlog10]
      have hlogprod : Real.log (k : ℝ) = ∑ i : Fin 6, Real.log (n i : ℝ) := by
        rw [← hprod, Nat.cast_prod, Real.log_prod]
        intro i _
        exact_mod_cast (hprime i).ne_zero
      have hsplit : (∑ i : Fin 6, Real.log (n i : ℝ)) =
          (∑ j : Fin 5, Real.log (n j.castSucc : ℝ)) + Real.log (n (Fin.last 5) : ℝ) :=
        Fin.sum_univ_castSucc _
      have hS : (∑ j : Fin 5, Real.log (n j.castSucc : ℝ)) =
          Real.log x * (∑ j : Fin 5, Real.log (n j.castSucc : ℝ) / Real.log x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_comm (Real.log x), div_mul_cancel₀ _ hℓ.ne']
      have hsum_bound : (∑ j : Fin 5, Real.log (n j.castSucc : ℝ)) ≤ Real.log x * (5 / 6) := by
        rw [hS]
        exact mul_le_mul_of_nonneg_left hsum5 hℓ.le
      have hloglast : Real.log (n (Fin.last 5) : ℝ)
          = Real.log (k : ℝ) - (∑ j : Fin 5, Real.log (n j.castSucc : ℝ)) := by
        rw [hlogprod, hsplit]
        ring
      have hkey : 0.05 * Real.log x ≤ Real.log (n (Fin.last 5) : ℝ) := by
        have hmid : 0.05 * Real.log x ≤
            Real.log (k : ℝ) - (∑ j : Fin 5, Real.log (n j.castSucc : ℝ)) := by
          nlinarith only [hlogk, hsum_bound, hℓ]
        linarith only [hloglast, hmid]
      have hpos : (0 : ℝ) < (n (Fin.last 5) : ℝ) := by
        have hpj := (hprime (Fin.last 5)).pos
        exact_mod_cast hpj
      have hlogeq : Real.log (x ^ (0.05 : ℝ)) = 0.05 * Real.log x := Real.log_rpow hx0 0.05
      rw [← hlogeq] at hkey
      exact (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 0.05) hpos).mp hkey
    have hmono : x ^ (0.05 : ℝ) ≤ x ^ (0.1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hdvd : p ∣ ∏ i, n i := by
      rw [hprod]
      exact hpk
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
    have hpeq : p = n i := (Nat.prime_dvd_prime_iff_eq hp (hprime i)).mp hi
    rw [hpeq]
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact hmono.trans (hcast j)
    · exact hlast
  unfold referenceAverage
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  by_cases hz : (sixPrime D) x k = 0
  · simp [hz]
  · have hc : Nat.Coprime k q := by
      by_contra hnc
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd (show k.gcd q ≠ 1 from hnc)
      have hpk : p ∣ k := hpg.trans (Nat.gcd_dvd_left k q)
      have hpq : p ≤ q := Nat.le_of_dvd (by omega) (hpg.trans (Nat.gcd_dvd_right k q))
      have hge := hfac k hk hz p hp hpk
      have hle : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
      linarith only [hge, hle, hqx]
    have hq1 : (1 : DirichletCharacter ℂ q) (k : ZMod q) = 1 :=
      MulChar.one_apply ((ZMod.isUnit_iff_coprime k q).mpr hc)
    have h11 : (1 : DirichletCharacter ℂ 1) (k : ZMod 1) = 1 := by
      rw [Subsingleton.elim (k : ZMod 1) 1, map_one]
    simp only [hq1, h11, mul_one]

/-- LEAF: P0069 page 42, the principal character on the six prime count. Class EASY. PROVED: every
prime factor of a counted k is one of n1 to n6, each at least x to the power 0.10 by the
page 42 region, and x to the power 0.10 exceeds log x to the power A for large x; so k is
prime to q and the principal character mod q is 1 at k, as is the trivial character mod 1.
The proof is the private t131_sixPrime_principal_mod_one of T131SixPrimeChar1208.lean,
transplanted above verbatim because it is private in that module. -/
theorem leaf_sixPrime_principal_mod_one (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) =
        referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) :=
  t131_sixPrime_principal_mod_one D hD A hA

/-- The principal `I1` average of the six prime count is the plain count over the width of `I1`:
the trivial character is `1` at every integer. Needed to pass from the count to the average in
`leaf_sixPrime_trivial_density`; the same identity is `t131_principal_average_eq_count` in
T131SixPrimeChar1208.lean. -/
private theorem t131_principal_average_eq_count (D : (Fin 5 → ℝ) → Prop) (x : ℝ) :
    referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) =
      ((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k : ℝ) : ℂ) /
        (referenceWidth x : ℂ) := by
  classical
  have hone : ∀ n : ℕ, (1 : DirichletCharacter ℂ 1) (n : ZMod 1) = 1 := fun n => by
    rw [Subsingleton.elim (n : ZMod 1) 1, map_one]
  unfold referenceAverage
  rw [Complex.ofReal_sum]
  simp only [hone, mul_one]

/-- For real `S, w, v, L` with `w` and `L` positive, the complex expression
`S / w - v / L` has norm `|(S - v w / L) / w|`. Stated on plain real variables so that no
coercion push ever unfolds a term of the caller. -/
private theorem t131_norm_div_sub_div (S w v L : ℝ) (hw : 0 < w) (hL : 0 < L) :
    ‖(S : ℂ) / (w : ℂ) - (v : ℂ) / (L : ℂ)‖ = |(S - v * w / L) / w| := by
  have h : (S : ℂ) / (w : ℂ) - (v : ℂ) / (L : ℂ) = (((S - v * w / L) / w : ℝ) : ℂ) := by
    have hwC : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
    have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    push_cast
    field_simp
  rw [h, Complex.norm_real, Real.norm_eq_abs]

/-- For real `S, w, v, L`, the complex expression `S - v w / L` has norm `|S - v w / L|`. -/
private theorem t131_norm_real_sub_div (S w v L : ℝ) :
    ‖(S : ℂ) - (v : ℂ) * (w : ℂ) / (L : ℂ)‖ = |S - v * w / L| := by
  have h : (S : ℂ) - (v : ℂ) * (w : ℂ) / (L : ℂ) = ((S - v * w / L : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs]

/-- P0069 page 42, the reference interval asymptotic with the density given by
the integral over the discarded polytope. The count has every logarithmic saving
relative to width divided by log x. -/
theorem sixPrime_count_density_integral (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    let v : ℝ := ∫ a in {a | D a}, 1 / ((∏ i, a i) * (1 - ∑ i, a i))
    0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        ‖((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k : ℝ) : ℂ) -
          (v : ℂ) * (referenceWidth x : ℂ) / (Real.log x : ℂ)‖ ≤
          C * referenceWidth x / Real.log x * Real.log x ^ (-A) := by
  let v : ℝ := ∫ a in {a | D a}, 1 / ((∏ i, a i) * (1 - ∑ i, a i))
  have hDms : MeasurableSet {a | D a} := by
    obtain ⟨m, c, b, hc⟩ := hpoly
    have hset : {a | D a} = ⋂ l, {a : Fin 5 → ℝ | ∑ j, c l j * a j ≤ b l} := by
      ext a
      simp [hc]
    rw [hset]
    exact (isClosed_iInter fun l => isClosed_le (by fun_prop) continuous_const).measurableSet
  obtain ⟨hv0, hvI⟩ := T131PrincipalIntegral1208.region42_integral_bounds D hDms hD
  refine ⟨hv0, hvI, ?_⟩
  intro A hA
  obtain ⟨K, hK, hθ⟩ := T131ReferenceError1208.eventually_theta_power_band
  let C : ℝ := 6 * (10 ^ (6 : ℕ) * (3 * K + 1)) + 22 * 10 ^ (6 : ℕ)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  suffices ∀ᶠ x : ℝ in atTop,
      ‖((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k : ℝ) : ℂ) -
        (v : ℂ) * (referenceWidth x : ℂ) / (Real.log x : ℂ)‖ ≤
        C * referenceWidth x / Real.log x * Real.log x ^ (-A) by
    obtain ⟨X, hX⟩ := eventually_atTop.mp this
    exact ⟨C, X, hX⟩
  filter_upwards [hθ, T131ReferenceError1208.eventually_atom_le_reference_square,
    T131ReferenceError1208.eventually_reference_fraction_le_log_rpow (A + 1),
    T131ReferenceError1208.eventually_reference_fraction_le_log_rpow 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (max 10 (30 * K)),
    eventually_ge_atTop (3 : ℝ)]
    with x hθx hatom hδA hδL hlog hx
  have hx1 : 1 < x := by linarith
  have hx0 : 0 < x := by linarith
  let L := Real.log x
  let δ := Real.exp (-3 * L ^ (1 / 3 : ℝ))
  let η := -Real.log (1 - δ) / L
  let W := referenceWidth x
  have hw : W = x * δ := rfl
  have hL : 0 < L := Real.log_pos hx1
  have hL10 : 10 ≤ L := (le_max_left _ _).trans hlog
  have hLK : 30 * K ≤ L := (le_max_right _ _).trans hlog
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδL' : δ ≤ L⁻¹ := by
    simpa only [L, δ, Real.rpow_neg hL.le, Real.rpow_one] using hδL
  have hδprod : δ * L ≤ 1 := (le_div_iff₀ hL).mp (by simpa only [one_div] using hδL')
  have hδsmall : δ ≤ 1 / 10 := hδL'.trans
    (by simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 10) hL10)
  have hδ1 : δ < 1 := by linarith
  have hδsq : δ ^ (2 : ℕ) = Real.exp (-6 * L ^ (1 / 3 : ℝ)) := by
    change (Real.exp (-3 * L ^ (1 / 3 : ℝ))) ^ (2 : ℕ) = _
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num; ring
  have he0 : 0 ≤ K * δ ^ (2 : ℕ) := by positivity
  have he1 : 3 * (K * δ ^ (2 : ℕ)) ≤ 1 / 10 := by
    have h1 := (mul_le_mul_of_nonneg_left hLK hδ0.le).trans hδprod
    have hh : δ ^ (2 : ℕ) ≤ δ := by nlinarith only [mul_nonneg hδ0.le (sub_nonneg.mpr hδ1.le)]
    have h2 := mul_le_mul_of_nonneg_left hh hK.le
    nlinarith only [h1, h2]
  have hθ' : ∀ t ∈ Set.Icc (x ^ (1 / 10 : ℝ)) x,
      |Chebyshev.theta t - t| ≤ (K * δ ^ (2 : ℕ)) * t := by
    intro t ht
    rw [hδsq]
    simpa only [L, mul_right_comm] using hθx t ht
  have hηD : η ≤ 2 * δ / L := div_le_div_of_nonneg_right
    (T131ReferenceError1208.neg_log_one_sub_le_two_mul hδ0.le (by linarith)) hL.le
  have hη1 : η ≤ 1 / 15 := by
    refine hηD.trans ((div_le_iff₀ hL).mpr ?_)
    linarith only [hδsmall, hL10]
  have hη2 : η ≤ 2 * δ := hηD.trans (div_le_self (by positivity) (by linarith))
  have hδdiv : δ / L ≤ δ := div_le_self hδ0.le (by linarith)
  let S := ∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k
  let J := ∫ z, T131PrincipalKernel1208.windowKernel D L η z
  have hWfrac : 1 - W / x = 1 - δ := by rw [hw, mul_div_cancel_left₀ δ hx0.ne']
  have ha := T131SixPrimeCountKernel1208.sixPrime_count_eq_kernel D hD hx
  change (∫ z, T131PrincipalKernel1208.windowKernel D L (-Real.log (1 - W / x) / L) z
    ∂Measure.pi (fun _ : Fin 6 => T131PrimeLogMass1208.logPrimeMeasure x)) = S / x at ha
  rw [hWfrac] at ha
  have hprime := T131PrincipalKernel1208.windowKernel_prime_comparison D η hpoly
    hx1 hL10 he0 he1 hθ'
  rw [ha] at hprime
  have hp : |S / x - J| ≤ 6 * (10 ^ (6 : ℕ) * (3 * K + 1)) * δ ^ (2 : ℕ) := by
    have hatom' : (x ^ (1 / 10 : ℝ))⁻¹ ≤ δ ^ (2 : ℕ) := by simpa only [hδsq, L] using hatom
    calc
      _ ≤ 6 * (10 ^ (6 : ℕ) * (3 * (K * δ ^ (2 : ℕ)) + (x ^ (1 / 10 : ℝ))⁻¹)) := hprime
      _ ≤ 6 * (10 ^ (6 : ℕ) * (3 * (K * δ ^ (2 : ℕ)) + δ ^ (2 : ℕ))) := by gcongr
      _ = _ := by ring
  have hcont := T131PrincipalIntegral1208.windowKernel_integral_error D hDms hD hpoly hL hδ0.le hδ1 hη1
  have hi : |J - δ / L * v| ≤ (22 * 10 ^ (6 : ℕ)) * δ ^ (2 : ℕ) := by
    calc
      _ ≤ (11 * 10 ^ (6 : ℕ)) * η * (δ / L) := hcont
      _ ≤ (11 * 10 ^ (6 : ℕ)) * (2 * δ) * δ := by
        have hη0 : 0 ≤ η := div_nonneg
          (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))) hL.le
        gcongr
      _ = _ := by ring
  have hfinal : |S / x - δ / L * v| ≤ C * δ ^ (2 : ℕ) := by
    exact (abs_sub_le _ J _).trans (by dsimp [C]; nlinarith only [hp, hi])
  have hδA' : δ ≤ L⁻¹ * L ^ (-A) := by
    change δ ≤ (Real.log x) ^ (-(A + 1)) at hδA
    change δ ≤ L ^ (-(A + 1)) at hδA
    rwa [show -(A + 1) = -1 + (-A) by ring, Real.rpow_add hL,
      Real.rpow_neg hL.le, Real.rpow_one] at hδA
  change ‖(S : ℂ) - (v : ℂ) * (W : ℂ) / (L : ℂ)‖ ≤ C * W / L * L ^ (-A)
  rw [t131_norm_real_sub_div, show S - v * W / L = x * (S / x - δ / L * v) by
    rw [hw]
    field_simp, abs_mul, abs_of_pos hx0]
  calc
    _ ≤ x * (C * δ ^ (2 : ℕ)) := mul_le_mul_of_nonneg_left hfinal hx0.le
    _ = C * W * δ := by rw [hw]; ring
    _ ≤ C * W * (L⁻¹ * L ^ (-A)) := mul_le_mul_of_nonneg_left hδA' (mul_nonneg hC (referenceWidth_pos hx0).le)
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- P0069 page 42, the count asymptotic with a density bounded by the full
discarded region integral. -/
theorem leaf_sixPrime_count_density (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        ‖((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k : ℝ) : ℂ) -
          (v : ℂ) * (referenceWidth x : ℂ) / (Real.log x : ℂ)‖ ≤
          C * referenceWidth x / Real.log x * Real.log x ^ (-A) := by
  obtain ⟨hv₀, hvI, hc⟩ :=
    T131SixPrimeChar1208.c5_sixPrime_count_density D hD hpoly
  refine ⟨_, hv₀, hvI, fun A hA => ?_⟩
  obtain ⟨C, X, _, hX⟩ := hc (A + 1) (by linarith)
  refine ⟨C, max X 3, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  let L := Real.log x
  let y := referenceWidth x
  let v := ∫ α in {α | D α}, 1 / ((∏ i, α i) * (1 - ∑ i, α i))
  let K := ∑ k ∈ Finset.Ioc ⌊x - y⌋₊ ⌊x⌋₊, (sixPrime D) x k
  have hL : 0 < L := Real.log_pos ((by norm_num : (1 : ℝ) < 3).trans_le hx3)
  change ‖(K : ℂ) - (v : ℂ) * (y : ℂ) / (L : ℂ)‖ ≤ C * y / L * L ^ (-A)
  rw [show (K : ℂ) - (v : ℂ) * (y : ℂ) / (L : ℂ) = ((K - y / L * v : ℝ) : ℂ) by
    push_cast
    ring, Complex.norm_real, Real.norm_eq_abs]
  have h := hX x ((le_max_left _ _).trans hx)
  change |K - y / L * v| ≤ C * y * L ^ (-(A + 1)) at h
  have he : L ^ (-(A + 1)) = L ^ (-A) / L := by
    calc
      _ = L ^ (-A - 1) := by congr 1; ring
      _ = L ^ (-A) / L ^ (1 : ℝ) := Real.rpow_sub hL _ _
      _ = _ := by rw [Real.rpow_one]
  rw [he] at h
  exact h.trans_eq (by ring)

/-- The page 42 density at modulus one with its exact integral coefficient. -/
private theorem sixPrime_trivial_density_integral (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    let v : ℝ := ∫ a in {a | D a}, 1 / ((∏ i, a i) * (1 - ∑ i, a i))
    0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) -
          (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  let v : ℝ := ∫ a in {a | D a}, 1 / ((∏ i, a i) * (1 - ∑ i, a i))
  obtain ⟨hv0, hvI, hT⟩ := sixPrime_count_density_integral D hD hpoly
  refine ⟨hv0, hvI, fun A hA => ?_⟩
  obtain ⟨C, X0, hC⟩ := hT A hA
  refine ⟨|C|, max X0 (Real.exp 1), fun x hx => ?_⟩
  have hxX : X0 ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hxe
  have hL : 0 < Real.log x := by linarith
  have hw : 0 < referenceWidth x := by unfold referenceWidth; positivity
  have hLp : 0 < Real.log x ^ (-A) := Real.rpow_pos_of_pos hL _
  have hbound := hC x hxX
  rw [t131_principal_average_eq_count]
  rw [t131_norm_div_sub_div (w := referenceWidth x) (L := Real.log x) (v := v)
    (S := (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k : ℝ)) hw hL,
    abs_div, abs_of_pos hw, div_le_iff₀ hw]
  have hb : |((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k : ℝ) -
      v * referenceWidth x / Real.log x)| ≤
      C * referenceWidth x / Real.log x * Real.log x ^ (-A) := by
    have hthis := hbound
    rw [t131_norm_real_sub_div (v := v) (w := referenceWidth x) (L := Real.log x)
      (S := (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime D) x k : ℝ))] at hthis
    exact hthis
  have h1 : C * referenceWidth x / Real.log x * Real.log x ^ (-A) ≤
      |C| * referenceWidth x / Real.log x * Real.log x ^ (-A) := by
    have hCw : C * referenceWidth x ≤ |C| * referenceWidth x :=
      mul_le_mul_of_nonneg_right (le_abs_self C) hw.le
    have hstep : C * referenceWidth x / Real.log x ≤ |C| * referenceWidth x / Real.log x := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right hCw (by positivity : (0:ℝ) ≤ (Real.log x)⁻¹)
    exact mul_le_mul_of_nonneg_right hstep hLp.le
  have h2a : |C| * referenceWidth x / Real.log x ≤ |C| * referenceWidth x := by
    rw [div_le_iff₀ hL]
    calc |C| * referenceWidth x = |C| * referenceWidth x * 1 := by ring
      _ ≤ |C| * referenceWidth x * Real.log x := by
          apply mul_le_mul_of_nonneg_left hL1
            (by positivity : (0:ℝ) ≤ |C| * referenceWidth x)
  have h2 : |C| * referenceWidth x / Real.log x * Real.log x ^ (-A) ≤
      |C| * Real.log x ^ (-A) * referenceWidth x := by
    have hstep := mul_le_mul_of_nonneg_right h2a hLp.le
    calc |C| * referenceWidth x / Real.log x * Real.log x ^ (-A)
        ≤ |C| * referenceWidth x * Real.log x ^ (-A) := hstep
      _ = |C| * Real.log x ^ (-A) * referenceWidth x := by ring_nf
  exact hb.trans (h1.trans h2)

/-- LEAF: P0069 page 42, the I1 density of the six prime count of one discarded C5 region,
with no character. Class HARD. By the prime number theorem with the de la Vallee Poussin
error for p6 in I1 divided by p1 to p5, an interval of length at least x to the power 0.15
times exp of minus 3 log x to the 1/3, and the prime sums over p1 to p5 as Riemann sums of
the polytope D, the I1 average is v over log x up to every power of log x, where v is the
integral over D of 1 over alpha1 to alpha5 times 1 minus their sum, at most the integral
over the page 42 region. -/
theorem leaf_sixPrime_trivial_density (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) -
          (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  exact ⟨_, sixPrime_trivial_density_integral D hD hpoly⟩

/-- `Region42` is a measurable set: it is cut out by finitely many comparisons of continuous
functions on a finite dimensional real vector space. -/
private theorem measurableSet_region42 : MeasurableSet Region42 := by
  measurability

/-- The six prime count vanishes below `2 ^ 6 = 64`: each of the six coordinates is a prime, so
the product `k` is at least `2 ^ 6`. Any sum over `k` can therefore drop the small `k` without
changing the count. -/
private theorem t131_sixPrime_count_eq_zero_of_lt (D : (Fin 5 → ℝ) → Prop) (x : ℝ) (k : ℕ)
    (hk : k < 64) : (sixPrime D) x k = 0 := by
  have h : (sixPrime D) x k =
      ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
      (1 : ℝ) := rfl
  rw [h]
  apply Finset.sum_eq_zero
  intro n hn
  exfalso
  obtain ⟨-, hprod, -, hprime, -⟩ := Finset.mem_filter.mp hn
  have hge : ∀ i : Fin 6, 2 ≤ n i := fun i => (hprime i).two_le
  have h64 : (64 : ℕ) ≤ ∏ i : Fin 6, n i := by
    have h1 : (∏ _i : Fin 6, (2 : ℕ)) ≤ ∏ i : Fin 6, n i :=
      Finset.prod_le_prod (fun i _ => hge i)
    simpa using h1
  rw [hprod] at h64
  omega

/-- The six prime count is nonnegative: it is a sum of ones. Needed by any lower bound on the
count, and by monotonicity in the region. -/
private theorem t131_sixPrime_count_nonneg (D : (Fin 5 → ℝ) → Prop) (x : ℝ) (k : ℕ) :
    0 ≤ (sixPrime D) x k := by
  have h : (sixPrime D) x k =
      ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
      (1 : ℝ) := rfl
  rw [h]
  positivity

/-- The six prime count is monotone in the region: a larger region counts more tuples. This is
the sandwiching tool a density proof uses, since the count is what carries the density. -/
private theorem t131_sixPrime_count_mono {D D' : (Fin 5 → ℝ) → Prop}
    (hDD : ∀ α, D α → D' α) (x : ℝ) (k : ℕ) :
    (sixPrime D) x k ≤ (sixPrime D') x k := by
  have hD : (sixPrime D) x k =
      ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
      (1 : ℝ) := rfl
  have hD' : (sixPrime D') x k =
      ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D' (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
      (1 : ℝ) := rfl
  rw [hD, hD']
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hn ⊢
    exact ⟨hn.1, hn.2.1, hDD _ hn.2.2.1, hn.2.2.2⟩
  · intro n _ _
    positivity

/-- The six prime count is at most the sixth power of the divisor count: every coordinate of a
counted tuple divides `k`, and the summand is one. A cruder but unconditional handle on the
count, available with no analytic input. -/
private theorem t131_sixPrime_count_le_card (D : (Fin 5 → ℝ) → Prop) (x : ℝ) (k : ℕ) :
    (sixPrime D) x k ≤ ((k.divisors.card : ℝ)) ^ 6 := by
  have h : (sixPrime D) x k =
      ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
      (1 : ℝ) := rfl
  rw [h]
  have hcard : ((Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5)).card ≤ (k.divisors.card) ^ 6 := by
    calc ((Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5)).card
        ≤ (Fintype.piFinset fun _ : Fin 6 => k.divisors).card := Finset.card_filter_le _ _
      _ = (k.divisors.card) ^ 6 := by simp [Fintype.card_piFinset]
  calc ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
      (1 : ℝ)
      = (((Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
        (fun n => ∏ i, n i = k ∧
          D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
          (∀ i, (n i).Prime) ∧ n 4 ≤ n 5)).card : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k.divisors.card : ℝ)) ^ 6 := by
        have hc : ((((Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
            (fun n => ∏ i, n i = k ∧
              D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
              (∀ i, (n i).Prime) ∧ n 4 ≤ n 5)).card : ℕ) : ℝ)
            ≤ ((k.divisors.card ^ 6 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        simpa using hc

/-- The hypotheses of `leaf_sixPrime_count_density` are satisfiable with the empty region: the
single row `0 * alpha ≤ -1` is false everywhere, so the region is empty and the count is zero.
This is the degenerate instance recorded in `results/BHP1997-T131SixPrimeChar1208-NEXT.md`. -/
private theorem t131_hpoly_empty :
    ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α : Fin 5 → ℝ, (fun _ => False) α ↔ ∀ l, ∑ i, a l i * α i ≤ b l := by
  refine ⟨1, fun _ _ => 0, fun _ => -1, fun α => ?_⟩
  simp

/-- The empty region has zero six prime count: no tuple passes the region condition. -/
private theorem t131_sixPrime_empty (x : ℝ) (k : ℕ) :
    (fun (x : ℝ) (k : ℕ) =>
      ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
          (fun n => ∏ i, n i = k ∧
            (fun _ => False) (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
            (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
        (1 : ℝ)) x k = 0 := by
  simp

/-- The count leaf holds in the degenerate case of the empty region, with `v = 0`: the count is
zero, so every bound is trivial. This shows the leaf of `leaf_sixPrime_count_density` is not
vacuously false, and that its `v` range is attained at an endpoint. -/
theorem leaf_sixPrime_count_density_empty :
    ∃ v : ℝ, 0 ≤ v ∧
      v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x →
        ‖((∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime (fun _ => False)) x k : ℝ) : ℂ) -
          (v : ℂ) * (referenceWidth x : ℂ) / (Real.log x : ℂ)‖ ≤
          C * referenceWidth x / Real.log x * Real.log x ^ (-A) := by
  refine ⟨0, le_rfl, ?_, fun A hA => ⟨0, 0, fun x hx => ?_⟩⟩
  · refine setIntegral_nonneg measurableSet_region42 (fun a ha => ?_)
    obtain ⟨hexp, hsum5⟩ := t131_region42_bounds ha
    have h1 : (0.1 : ℝ) ≤ a 0 := hexp 0
    have h2 : (0 : ℝ) < ∏ i, a i := by
      apply Finset.prod_pos
      intro i _
      linarith [hexp i]
    have h3 : (0 : ℝ) < 1 - ∑ i, a i := by linarith
    have : (0 : ℝ) < (∏ i, a i) * (1 - ∑ i, a i) := mul_pos h2 h3
    exact le_of_lt (one_div_pos.mpr this)
  · have hzero : (∑ k ∈ Finset.Ioc ⌊x - referenceWidth x⌋₊ ⌊x⌋₊, (sixPrime (fun _ => False)) x k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      exact t131_sixPrime_empty x k
    rw [hzero]
    simp

/-- The principal character gives the same exact page 42 density for every allowed modulus. -/
theorem sixPrime_principal_density_integral (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    let v : ℝ := ∫ a in {a | D a}, 1 / ((∏ i, a i) * (1 - ∑ i, a i))
    0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
          ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) -
            (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  obtain ⟨hv0, hvI, hT⟩ := sixPrime_trivial_density_integral D hD hpoly
  refine ⟨hv0, hvI, fun A hA => ?_⟩
  obtain ⟨C, X1, h1⟩ := hT A hA
  obtain ⟨X2, h2⟩ := eventually_atTop.mp (leaf_sixPrime_principal_mod_one D hD A hA)
  refine ⟨C, max X1 X2, fun x hx q hq hqA => ?_⟩
  rw [h2 x ((le_max_right _ _).trans hx) q hq hqA]
  exact h1 x ((le_max_left _ _).trans hx)

/-- The exact statement of `T131SixPrimeChar1208.leaf_sixPrime_principal`, PROVED from the two
LEAF pieces above. -/
theorem sixPrime_principal_of_leaves (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42)
    (hpoly : ∃ (m : ℕ) (a : Fin m → Fin 5 → ℝ) (b : Fin m → ℝ),
      ∀ α, D α ↔ ∀ l, ∑ i, a l i * α i ≤ b l) :
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ ∫ α in Region42, 1 / ((∏ i, α i) * (1 - ∑ i, α i)) ∧
      ∀ A : ℝ, 0 < A → ∃ C X : ℝ, ∀ x : ℝ, X ≤ x → ∀ q : ℕ,
        1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
          ‖referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) -
            (v : ℂ) / (Real.log x : ℂ)‖ ≤ C * Real.log x ^ (-A) := by
  exact ⟨_, sixPrime_principal_density_integral D hD hpoly⟩

end LeanLab.BHP1997.T131SixPrimePrincipal1208

#print axioms LeanLab.BHP1997.T131SixPrimePrincipal1208.sixPrime_principal_of_leaves
