/-
P0068 Zhan 1991, Theorem 2, the reduction of the middle range `N^{2/3} ≤ A ≤ N L⁻¹` to the small
range `A ≤ N^{2/3}`, page 262 last display and page 263 first line. burst-20261124, unit S9-09.
Source: papers/P0068.pdf, journal pages 262 and 263, and its text copy.
AI-written Lean code, Claude. Checked only by the Lean kernel. Binary Goldbach is OPEN.

Reading. The paper cuts `(N - A, N]` into `J` blocks of length `A₁ ∈ [N^{2/3}/2, N^{2/3}]` and
applies (1.3) to each block with the same `α`. Condition (1.2) for a block asks `q ≤ τ₁` with
`τ₁ = A₁² N⁻¹ L^{-c₁}`, which the `q` of the long window need not meet. The route below first
takes a fresh Dirichlet approximation `a₁/q₁` of `α` with parameter `τ₁ = N^{1/3} L^{-c₁} / 4`:
* if `q₁ ≥ L^{c₂}`, the blockwise step of the paper applies with `a₁/q₁`, LEAF `middle_block_leaf`;
* if `q₁ < L^{c₂}`, `α` is close to a fraction with small denominator, `a/q ≠ a₁/q₁`, so
  `|λ₁| ≥ 1/(2 q q₁)`, and the long sum is a major arc sum with oscillating phase, of size
  about `A L^{-c₁-1}`; this case is not argued in the paper, LEAF `middle_major_leaf`, and it
  needs `c₁` large in terms of `B`.

QUESTION, statement suspected false: `MiddleReduction` of SPLIT_theorem2_1122 quantifies every
`c₁ > 0`. For `c₁ < B - 1` its conclusion fails: with `A = N L⁻¹`, `q` a prime near
`τ = A² N⁻¹ L^{-c₁}`, `a = 1` and `α = 1/q - 1/(qτ)`, condition (1.2) holds, `α A` is about
`L^{c₁+1}`, and by the prime number theorem `S(α; N, A)` is about `A L^{-c₁-1}`, larger than any
`K A L^{-B}`. So `MiddleReduction` holds at such `c₁` only if the small range estimate fails
there for every `K, N₀`, which is not expected. The corrected reduction
`middleReductionLarge_of_leaves` asks `c₁ ≥ c₁m`, and `theorem2_of_ranges_large` assembles
Theorem 2 from it; both are PROVED from the LEAFs.
-/
import LeanLab.Zhan1991.MiddleMajor1124

namespace LeanLab.Zhan1991
open Finset Real

noncomputable section

section DirichletD
open Filter Asymptotics

/-- Page 262, Dirichlet's approximation theorem in the form of condition (1.2): for `Q ≥ 1`
every real `α` has a reduced `a/q` with `1 ≤ q ≤ Q` and `|α - a/q| ≤ 1/(qQ)`. PROVED, burst-20261124
D-extra-1. -/
theorem dirichlet_cond12_aux (α Q : ℝ) (hQ : 1 ≤ Q) :
    ∃ (a : ℤ) (q : ℕ), Cond12 α Q a q (α - a / q) := by
  have hn : 0 < ⌊Q⌋₊ := Nat.floor_pos.mpr hQ
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hn
  set r : ℚ := (j : ℚ) / k with hr
  have hk0' : (0 : ℚ) < k := by exact_mod_cast hk0
  have hden : (r.den : ℤ) ≤ k := by
    have := Rat.den_dvd j k
    rw [Rat.divInt_eq_div] at this
    exact Int.le_of_dvd hk0 this
  refine ⟨r.num, r.den, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · exact r.reduced
  · have hrr : ((r.num : ℝ) / (r.den : ℝ)) = (j : ℝ) / k := by
      have : ((r.num : ℚ) / (r.den : ℚ)) = (j : ℚ) / k := Rat.num_div_den r
      exact_mod_cast this
    rw [hrr]
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
    have hdR : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have hdk : (r.den : ℝ) ≤ k := by exact_mod_cast hden
    have hnQ : (⌊Q⌋₊ : ℝ) + 1 ≥ Q := (Nat.lt_floor_add_one Q).le
    have h1 : |α - j / k| = |k * α - j| / k := by
      rw [show α - j / k = (k * α - j) / k by field_simp]
      rw [abs_div, abs_of_pos hkR]
    rw [h1, div_le_div_iff₀ hkR (by positivity)]
    have hQ0 : 0 < Q := by linarith
    calc |k * α - j| * (r.den * Q) ≤ 1 / (⌊Q⌋₊ + 1) * (k * Q) := by
          apply mul_le_mul hjk (by gcongr) (by positivity) (by positivity)
      _ ≤ 1 / Q * (k * Q) := by gcongr
      _ = 1 * k := by field_simp
  · exact_mod_cast r.den_pos
  · have hdk : (r.den : ℝ) ≤ k := by exact_mod_cast hden
    have hkn' : (k : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast hkn
    linarith [Nat.floor_le (by linarith : (0:ℝ) ≤ Q)]

/-- Page 262, the block parameter `τ₁ = x^{1/3} L^{-c₁} / 4` is at least `1` for large `x`.
PROVED, burst-20261124 D-extra-1. -/
theorem tau1_ge_one (c1 : ℝ) : ∃ N₁ : ℝ, ∀ x : ℝ, N₁ ≤ x →
    1 ≤ x ^ (1 / 3 : ℝ) / 4 * Real.log x ^ (-c1) := by
  have h := (isLittleO_log_rpow_rpow_atTop c1 (by norm_num : (0:ℝ) < 1 / 3)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (Real.exp 1)))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hX x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) h2
  have hL1 : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) h2
  have hLp : 0 < Real.log x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLp.le _),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at h1
  have hc : 0 < Real.log x ^ c1 := Real.rpow_pos_of_pos hLp _
  rw [Real.rpow_neg hLp.le]
  rw [show x ^ (1 / 3 : ℝ) / 4 * (Real.log x ^ c1)⁻¹ = (1 / 4 * x ^ (1 / 3 : ℝ)) / Real.log x ^ c1 by
    field_simp]
  rw [le_div_iff₀ hc]; linarith

end DirichletD

/-- Page 262 last display, the fresh rational approximation behind the block cut; it is
Dirichlet's approximation theorem with parameter `τ₁ = N^{1/3} L^{-c₁} / 4`, which is `≥ 1`
for large `N`. Formerly a LEAF, class EASY; PROVED, burst-20261124 D-extra-1. -/
theorem middle_dirichlet_leaf (c1 : ℝ) :
    ∃ N₁ : ℝ, ∀ N : ℕ, N₁ ≤ N → ∀ α : ℝ, ∃ (a1 : ℤ) (q1 : ℕ),
      Cond12 α ((N : ℝ) ^ (1 / 3 : ℝ) / 4 * Real.log N ^ (-c1)) a1 q1 (α - a1 / q1) := by
  obtain ⟨N₁, h⟩ := tau1_ge_one c1
  exact ⟨N₁, fun N hN α => dirichlet_cond12_aux α _ (h N hN)⟩

private lemma le_rpow_two_thirds {x y : ℝ} (hx : 0 ≤ x)
    (h : y ^ 3 ≤ x ^ 2) : y ≤ x ^ (2 / 3 : ℝ) := by
  have hpow : (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ (2 : ℝ) := by
    rw [← Real.rpow_natCast (x ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
    norm_num
  have h2 : x ^ (2 : ℝ) = x ^ 2 := Real.rpow_natCast x 2
  have hcube : y ^ (3 : ℕ) ≤ (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) := by
    rw [hpow, h2]; exact h
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (Real.rpow_nonneg hx _) hcube

private lemma exists_log_rpow_le_mul_rpow (c δ C : ℝ) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → (Real.log x) ^ c ≤ C * x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop c hδ).bound hC
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h.and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨X, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hX x hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) h2
  have hL1 : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) h2
  have hLp : 0 < Real.log x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hLp.le _),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at h1
  exact h1

private lemma shortWin_eq_Ioc_floor (N : ℕ) (A : ℝ) (h0 : 0 ≤ (N : ℝ) - A) :
    shortWin N A = Finset.Ioc ⌊(N : ℝ) - A⌋₊ N := by
  ext n
  simp only [shortWin, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    have hlt : ((⌊(N : ℝ) - A⌋₊ : ℝ) < (n : ℝ)) :=
      lt_of_le_of_lt (Nat.floor_le h0) h3
    exact_mod_cast hlt
  · rintro ⟨h1, h2⟩
    have h1r : ((⌊(N : ℝ) - A⌋₊ : ℝ) < (n : ℝ)) := by exact_mod_cast h1
    refine ⟨⟨?_, h2⟩, ?_⟩
    · have hn0 : (0 : ℝ) < (n : ℝ) := by
        have : (0 : ℝ) ≤ (⌊(N : ℝ) - A⌋₊ : ℝ) := by positivity
        linarith
      exact_mod_cast hn0
    · have hfl : (N : ℝ) - A < (⌊(N : ℝ) - A⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hle : (⌊(N : ℝ) - A⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
        have hnat : ⌊(N : ℝ) - A⌋₊ + 1 ≤ n := h1
        exact_mod_cast hnat
      linarith

private lemma shortWin_sub_eq_Ioc (a b : ℕ) (hab : a ≤ b) :
    shortWin b ((b : ℝ) - (a : ℝ)) = Finset.Ioc a b := by
  ext n
  simp only [shortWin, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    have hn : (a : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hn
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, h2⟩, ?_⟩
    · have : 0 < n := by omega
      exact this
    · have hn : (a : ℝ) < (n : ℝ) := by exact_mod_cast h1
      linarith

private lemma sum_Ioc_blocks (f : ℕ → ℂ) (m : ℕ → ℕ) :
    ∀ J : ℕ, (∀ b < J, m b ≤ m (b + 1)) →
      ∑ n ∈ Finset.Ioc (m 0) (m J), f n
        = ∑ b ∈ Finset.range J, ∑ n ∈ Finset.Ioc (m b) (m (b + 1)), f n
  | 0, _ => by simp
  | J + 1, hm => by
      have hmJ : m J ≤ m (J + 1) := hm J (Nat.lt_succ_self J)
      have hpre : ∀ b < J, m b ≤ m (b + 1) := fun b hb => hm b (by omega)
      have h0J : m 0 ≤ m J := by
        have hmono0 : ∀ k : ℕ, (∀ b < k, m b ≤ m (b + 1)) → m 0 ≤ m k := by
          intro k hk
          induction k with
          | zero => simp
          | succ k ih =>
              exact le_trans (ih (fun b hb => hk b (by omega))) (hk k (Nat.lt_succ_self k))
        exact hmono0 J hpre
      have hsplit := Finset.sum_Ioc_consecutive f h0J hmJ
      calc ∑ n ∈ Finset.Ioc (m 0) (m (J + 1)), f n
          = (∑ n ∈ Finset.Ioc (m 0) (m J), f n) +
              ∑ n ∈ Finset.Ioc (m J) (m (J + 1)), f n := hsplit.symm
        _ = (∑ b ∈ Finset.range J, ∑ n ∈ Finset.Ioc (m b) (m (b + 1)), f n) +
              ∑ n ∈ Finset.Ioc (m J) (m (J + 1)), f n := by
              rw [sum_Ioc_blocks f m J hpre]
        _ = ∑ b ∈ Finset.range (J + 1), ∑ n ∈ Finset.Ioc (m b) (m (b + 1)), f n := by
              rw [Finset.sum_range_succ]

private lemma cond12_promo_farey (α τ1 τ' lam1 lam' : ℝ) (a1 : ℤ) (q1 : ℕ)
    (a' : ℤ) (q' : ℕ) (h1 : Cond12 α τ1 a1 q1 lam1)
    (h' : Cond12 α τ' a' q' lam') (hq : q' < q1) :
    (1 : ℝ) ≤ (q' : ℝ) / τ1 + (q1 : ℝ) / τ' := by
  obtain ⟨hα1, hgcd1, hlam1, hq1one, hq1τ1⟩ := h1
  obtain ⟨hα', hgcd', hlam', hq'one, hq'τ'⟩ := h'
  have hqpos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast (by omega : 0 < q1)
  have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast (by omega : 0 < q')
  have hτ1pos : 0 < τ1 := by
    have : (1 : ℝ) ≤ τ1 := le_trans (by exact_mod_cast hq1one) hq1τ1
    linarith
  have hτ'pos : 0 < τ' := by
    have : (1 : ℝ) ≤ τ' := le_trans (by exact_mod_cast hq'one) hq'τ'
    linarith
  have hint : (1 : ℤ) ≤ |a' * (q1 : ℤ) - a1 * (q' : ℤ)| := by
    apply Int.one_le_abs
    intro h0
    have hdvd : (q1 : ℤ) ∣ (a1 : ℤ) * (q' : ℤ) := ⟨a', by linarith⟩
    have hcop : IsCoprime (q1 : ℤ) a1 := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hgcd1
    have hleZ : (q1 : ℤ) ≤ (q' : ℤ) :=
      Int.le_of_dvd (by exact_mod_cast (by omega : 0 < q')) (hcop.dvd_of_dvd_mul_left hdvd)
    have hle : q1 ≤ q' := by exact_mod_cast hleZ
    omega
  have hintR : (1 : ℝ) ≤ |(a' : ℝ) * (q1 : ℝ) - (a1 : ℝ) * (q' : ℝ)| := by
    exact_mod_cast hint
  have hfrac : (1 : ℝ) / ((q' : ℝ) * q1) ≤
      |(a' : ℝ) / (q' : ℝ) - (a1 : ℝ) / (q1 : ℝ)| := by
    rw [show (a' : ℝ) / (q' : ℝ) - (a1 : ℝ) / (q1 : ℝ) =
        ((a' : ℝ) * (q1 : ℝ) - (a1 : ℝ) * (q' : ℝ)) / ((q' : ℝ) * q1) by
          field_simp]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (q' : ℝ) * q1)]
    exact div_le_div_of_nonneg_right hintR (by positivity)
  have hdiff : |(a' : ℝ) / (q' : ℝ) - (a1 : ℝ) / (q1 : ℝ)| ≤
      1 / ((q1 : ℝ) * τ1) + 1 / ((q' : ℝ) * τ') := by
    have heq : (a' : ℝ) / (q' : ℝ) - (a1 : ℝ) / (q1 : ℝ) = lam1 - lam' := by
      have e1 : lam1 = α - (a1 : ℝ) / (q1 : ℝ) := by linarith
      have e2 : lam' = α - (a' : ℝ) / (q' : ℝ) := by linarith
      rw [e1, e2]; ring
    rw [heq]
    calc |lam1 - lam'| ≤ |lam1| + |lam'| := abs_sub _ _
      _ ≤ 1 / ((q1 : ℝ) * τ1) + 1 / ((q' : ℝ) * τ') := add_le_add hlam1 hlam'
  have hmain : (1 : ℝ) / ((q' : ℝ) * q1) ≤
      1 / ((q1 : ℝ) * τ1) + 1 / ((q' : ℝ) * τ') := hfrac.trans hdiff
  have hmul := mul_le_mul_of_nonneg_left hmain
    (by positivity : (0 : ℝ) ≤ (q' : ℝ) * q1)
  have hrhs : ((q' : ℝ) * q1) * (1 / ((q1 : ℝ) * τ1) + 1 / ((q' : ℝ) * τ')) =
      (q' : ℝ) / τ1 + (q1 : ℝ) / τ' := by
    field_simp [hqpos.ne', hq'pos.ne', hτ1pos.ne', hτ'pos.ne']
  have hleft : ((q' : ℝ) * q1) * (1 / ((q' : ℝ) * q1)) = 1 := by
    field_simp [hqpos.ne', hq'pos.ne']
  rw [hrhs, hleft] at hmul
  exact hmul
private lemma single_tau_ge (N M : ℕ) (H c1 : ℝ)
    (hNpos : 0 < (N : ℝ)) (hM1 : 1 < (M : ℝ)) (hMhi : (M : ℝ) ≤ (N : ℝ))
    (hHlo : (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤ H) (hc1 : 0 < c1) :
    (36 / 25 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) / 4 * (Real.log (N : ℝ)) ^ (-c1)) ≤
      H ^ 2 / (M : ℝ) * (Real.log (M : ℝ)) ^ (-c1) := by
  have hMpos : 0 < (M : ℝ) := by linarith
  set L : ℝ := Real.log (N : ℝ) with hLdef
  set LM : ℝ := Real.log (M : ℝ) with hLMdef
  have hLpos : 0 < L := by rw [hLdef]; exact Real.log_pos (by linarith)
  have hLMpos : 0 < LM := by rw [hLMdef]; exact Real.log_pos hM1
  have hLMle : LM ≤ L := by
    rw [hLMdef, hLdef]
    exact Real.log_le_log hMpos hMhi
  have hHsq0 : ((3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 ≤ H ^ 2 :=
    pow_le_pow_left₀ (by positivity) hHlo 2
  have hsquare : ((3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 =
      (9 / 25 : ℝ) * (N : ℝ) ^ (4 / 3 : ℝ) := by
    have hN23sq : ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 = (N : ℝ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hNpos.le]
      norm_num
    calc ((3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) ^ 2
        = (3 / 5 : ℝ) ^ 2 * ((N : ℝ) ^ (2 / 3 : ℝ)) ^ 2 := by ring
      _ = (9 / 25 : ℝ) * (N : ℝ) ^ (4 / 3 : ℝ) := by
          rw [hN23sq]; norm_num
  have hH2ge : (9 / 25 : ℝ) * (N : ℝ) ^ (4 / 3 : ℝ) ≤ H ^ 2 := by
    simpa [hsquare] using hHsq0
  have hMinv : (1 : ℝ) / (N : ℝ) ≤ (1 : ℝ) / (M : ℝ) :=
    one_div_le_one_div_of_le hMpos hMhi
  have hN43div : (N : ℝ) ^ (4 / 3 : ℝ) / (N : ℝ) = (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_sub hNpos (4 / 3 : ℝ) 1
    rw [Real.rpow_one] at h
    have h43 : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
    rw [h43] at h
    exact h.symm
  have hdiv : (9 / 25 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ H ^ 2 / (M : ℝ) := by
    have h1 : ((9 / 25 : ℝ) * (N : ℝ) ^ (4 / 3 : ℝ)) * (1 / (N : ℝ)) ≤
        H ^ 2 * (1 / (M : ℝ)) := by
      apply mul_le_mul hH2ge hMinv
      · positivity
      · positivity
    have hleft : ((9 / 25 : ℝ) * (N : ℝ) ^ (4 / 3 : ℝ)) * (1 / (N : ℝ)) =
        (9 / 25 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      calc ((9 / 25 : ℝ) * (N : ℝ) ^ (4 / 3 : ℝ)) * (1 / (N : ℝ))
          = (9 / 25 : ℝ) * ((N : ℝ) ^ (4 / 3 : ℝ) / (N : ℝ)) := by ring
        _ = (9 / 25 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by rw [hN43div]
    have h1' := h1
    rw [hleft] at h1'
    simpa [div_eq_mul_inv] using h1'
  have hLMinv : L ^ (-c1) ≤ LM ^ (-c1) :=
    Real.rpow_le_rpow_of_nonpos hLMpos hLMle (by linarith : -c1 ≤ 0)
  have h1 : ((9 / 25 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) * L ^ (-c1) ≤
      (H ^ 2 / (M : ℝ)) * LM ^ (-c1) :=
    mul_le_mul hdiv hLMinv (Real.rpow_nonneg hLpos.le _) (by positivity)
  calc (36 / 25 : ℝ) * ((N : ℝ) ^ (1 / 3 : ℝ) / 4 * (Real.log (N : ℝ)) ^ (-c1))
      = ((9 / 25 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ)) * L ^ (-c1) := by
        rw [hLdef]; ring
    _ ≤ (H ^ 2 / (M : ℝ)) * LM ^ (-c1) := h1
    _ = H ^ 2 / (M : ℝ) * (Real.log (M : ℝ)) ^ (-c1) := by rw [hLMdef]

private lemma single_dirichlet_promote
    (N M : ℕ) (H c1 c2 : ℝ)
    (hN1000 : 1000 ≤ (N : ℝ))
    (h42 : 4 * (Real.log (N : ℝ)) ^ (c1 + c2) ≤ (11 / 72) * (N : ℝ) ^ (1 / 3 : ℝ))
    (hc1 : 0 < c1) (hc2 : 0 < c2)
    (α lam1 : ℝ) (a1 : ℤ) (q1 : ℕ)
    (hcond : Cond12 α ((N : ℝ) ^ (1 / 3 : ℝ) / 4 * Real.log (N : ℝ) ^ (-c1)) a1 q1 lam1)
    (hq1 : Real.log (N : ℝ) ^ c2 ≤ (q1 : ℝ))
    (hMlo : (N : ℝ) / 2 ≤ (M : ℝ)) (hMhi : (M : ℝ) ≤ (N : ℝ))
    (hHlo : (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤ H) :
    ∃ (a' : ℤ) (q' : ℕ),
      Cond12 α (H ^ 2 / (M : ℝ) * (Real.log (M : ℝ)) ^ (-c1)) a' q' (α - (a' : ℝ) / (q' : ℝ)) ∧
      (Real.log (M : ℝ)) ^ c2 ≤ (q' : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hM1 : (1 : ℝ) < (M : ℝ) := by linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  set L : ℝ := Real.log (N : ℝ) with hLdef
  set LM : ℝ := Real.log (M : ℝ) with hLMdef
  have hLpos : 0 < L := by rw [hLdef]; exact Real.log_pos (by linarith)
  have hLMpos : 0 < LM := by rw [hLMdef]; exact Real.log_pos hM1
  set τ1 : ℝ := (N : ℝ) ^ (1 / 3 : ℝ) / 4 * L ^ (-c1) with hτ1def
  set τ' : ℝ := H ^ 2 / (M : ℝ) * LM ^ (-c1) with hτ'def
  have hτ'ge : (36 / 25 : ℝ) * τ1 ≤ τ' := by
    rw [hτ1def, hτ'def, hLdef, hLMdef]
    exact single_tau_ge N M H c1 hNpos hM1 hMhi hHlo hc1
  obtain ⟨hα, hgcd, hlam, hq1ge1, hq1leτ1raw⟩ := hcond
  have hq1leτ1 : (q1 : ℝ) ≤ τ1 := by simpa [hτ1def, hLdef] using hq1leτ1raw
  have hq1L : L ^ c2 ≤ (q1 : ℝ) := by simpa [hLdef] using hq1
  have hcondτ1 : Cond12 α τ1 a1 q1 lam1 := by
    refine ⟨?_, hgcd, ?_, hq1ge1, hq1leτ1⟩
    · simpa [hτ1def, hLdef] using hα
    · simpa [hτ1def, hLdef] using hlam
  have hτ1ge1 : (1 : ℝ) ≤ τ1 := le_trans (by exact_mod_cast hq1ge1) hq1leτ1
  have hτ'ge1 : (1 : ℝ) ≤ τ' := by linarith
  obtain ⟨a', q', hcond'⟩ := dirichlet_cond12_aux α τ' hτ'ge1
  refine ⟨a', q', ?_, ?_⟩
  · simpa [hτ'def, hLMdef] using hcond'
  · by_contra hnot
    have hq'lt : (q' : ℝ) < LM ^ c2 := by simpa [hLMdef] using lt_of_not_ge hnot
    have hLMle_L : LM ≤ L := by
      rw [hLMdef, hLdef]
      exact Real.log_le_log hMpos hMhi
    have hLMle_Lc : LM ^ c2 ≤ L ^ c2 :=
      Real.rpow_le_rpow hLMpos.le hLMle_L hc2.le
    have hq'lt_q1 : q' < q1 := by
      have h1 : (q' : ℝ) < (q1 : ℝ) := by linarith
      exact_mod_cast h1
    have hfarey := cond12_promo_farey α τ1 τ' lam1 (α - (a' : ℝ) / (q' : ℝ))
      a1 q1 a' q' hcondτ1 hcond' hq'lt_q1
    have hN13pos : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hNpos _
    have hLc1pos : 0 < L ^ c1 := Real.rpow_pos_of_pos hLpos c1
    have hτ1eq : τ1 = (N : ℝ) ^ (1 / 3 : ℝ) / (4 * L ^ c1) := by
      rw [hτ1def, Real.rpow_neg hLpos.le]
      field_simp [hLc1pos.ne']
    have hq'frac : (q' : ℝ) / τ1 ≤ (11 / 72 : ℝ) := by
      have hq'le : (q' : ℝ) ≤ L ^ c2 := le_trans hq'lt.le hLMle_Lc
      calc (q' : ℝ) / τ1 = 4 * (q' : ℝ) * L ^ c1 / (N : ℝ) ^ (1 / 3 : ℝ) := by
            rw [hτ1eq]; field_simp
        _ ≤ 4 * L ^ c2 * L ^ c1 / (N : ℝ) ^ (1 / 3 : ℝ) := by
            gcongr
        _ = 4 * L ^ (c1 + c2) / (N : ℝ) ^ (1 / 3 : ℝ) := by
            have hpow : L ^ c2 * L ^ c1 = L ^ (c1 + c2) := by
              rw [mul_comm, Real.rpow_add hLpos]
            calc 4 * L ^ c2 * L ^ c1 / (N : ℝ) ^ (1 / 3 : ℝ)
                = 4 * (L ^ c2 * L ^ c1) / (N : ℝ) ^ (1 / 3 : ℝ) := by ring
              _ = 4 * L ^ (c1 + c2) / (N : ℝ) ^ (1 / 3 : ℝ) := by rw [hpow]
        _ ≤ (11 / 72 : ℝ) := by
            rw [div_le_iff₀ hN13pos]
            simpa [hLdef, mul_comm, mul_left_comm, mul_assoc] using h42
    have hq1frac : (q1 : ℝ) / τ' ≤ (25 / 36 : ℝ) := by
      calc (q1 : ℝ) / τ' ≤ τ1 / τ' := div_le_div_of_nonneg_right hq1leτ1 (by linarith)
        _ ≤ (25 / 36 : ℝ) := by
            rw [div_le_iff₀ (by linarith : (0 : ℝ) < τ')]
            nlinarith [hτ'ge]
    linarith

private lemma single_window_bound
    (B c1 c2 c3 K N₀ : ℝ) (hB : 0 < B) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hE : Est13 B c1 c2 K N₀ (fun N => (N : ℝ) ^ (3 / 5 : ℝ) * Real.log N ^ c3)
        (fun N => (N : ℝ) ^ (2 / 3 : ℝ)))
    (N : ℕ) (hNlog : 1000 ≤ Real.log N) (hN1000 : 1000 ≤ (N : ℝ))
    (h42 : 4 * (Real.log N) ^ (c1 + c2) ≤ (11 / 72) * (N : ℝ) ^ (1 / 3 : ℝ))
    (h315 : (Real.log N) ^ c3 ≤ (3 / 5) * (N : ℝ) ^ (1 / 15 : ℝ))
    (hN0 : N₀ ≤ (N : ℝ) / 2)
    (α lam1 : ℝ) (a1 : ℤ) (q1 : ℕ)
    (hcond : Cond12 α ((N : ℝ) ^ (1 / 3 : ℝ) / 4 * Real.log N ^ (-c1)) a1 q1 lam1)
    (hq1 : Real.log N ^ c2 ≤ (q1 : ℝ))
    (M : ℕ) (H : ℝ) (hMlo : (N : ℝ) / 2 ≤ (M : ℝ)) (hMhi : (M : ℝ) ≤ (N : ℝ))
    (hHlo : (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤ H)
    (hHhi : H ≤ (M : ℝ) ^ (2 / 3 : ℝ)) :
    ‖Sexp α M H‖ ≤ (max K 0) * (2 : ℝ) ^ B * H * (Real.log N) ^ (-B) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hHnonneg : 0 ≤ H := by
    have h0 : 0 ≤ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by positivity
    linarith
  set L : ℝ := Real.log (N : ℝ) with hLdef
  set LM : ℝ := Real.log (M : ℝ) with hLMdef
  have hLpos : 0 < L := by rw [hLdef]; linarith
  have hM1 : (1 : ℝ) < (M : ℝ) := by linarith
  have hLMpos : 0 < LM := by rw [hLMdef]; exact Real.log_pos hM1
  have hLMle : LM ≤ L := by
    rw [hLMdef, hLdef]
    exact Real.log_le_log (by linarith) hMhi
  have hLMge_half : L / 2 ≤ LM := by
    have hlogdiv : Real.log ((N : ℝ) / 2) = L - Real.log 2 := by
      rw [hLdef, Real.log_div hNpos.ne' (by norm_num)]
    have hlogM := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) / 2) hMlo
    rw [hlogdiv] at hlogM
    have hlog2 : Real.log 2 < 0.7 := by linarith [Real.log_two_lt_d9]
    linarith
  obtain ⟨a', q', hcond', hq'lower⟩ := single_dirichlet_promote N M H c1 c2 hN1000
    (by simpa [hLdef] using h42) hc1 hc2 α lam1 a1 q1
    (by simpa [hLdef] using hcond) (by simpa [hLdef] using hq1) hMlo hMhi hHlo
  have hloM : (M : ℝ) ^ (3 / 5 : ℝ) * Real.log M ^ c3 ≤ H := by
    have hM35 : (M : ℝ) ^ (3 / 5 : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) :=
      Real.rpow_le_rpow (by linarith) hMhi (by norm_num)
    have hLM_c3 : LM ^ c3 ≤ L ^ c3 :=
      Real.rpow_le_rpow hLMpos.le hLMle hc3.le
    have hprod : (M : ℝ) ^ (3 / 5 : ℝ) * LM ^ c3 ≤
        (N : ℝ) ^ (3 / 5 : ℝ) * L ^ c3 :=
      mul_le_mul hM35 hLM_c3 (Real.rpow_nonneg hLMpos.le _)
        (Real.rpow_nonneg hNpos.le _)
    have hstep : (N : ℝ) ^ (3 / 5 : ℝ) * L ^ c3 ≤ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by
      calc (N : ℝ) ^ (3 / 5 : ℝ) * L ^ c3
          ≤ (N : ℝ) ^ (3 / 5 : ℝ) * ((3 / 5 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ)) :=
            mul_le_mul_of_nonneg_left (by simpa [hLdef] using h315) (Real.rpow_nonneg hNpos.le _)
        _ = (3 / 5 : ℝ) * ((N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (1 / 15 : ℝ)) := by ring
        _ = (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hNpos]; norm_num
    have hloM' : (M : ℝ) ^ (3 / 5 : ℝ) * LM ^ c3 ≤ H := by
      rw [hLMdef]; linarith [hprod, hstep, hHlo]
    rwa [hLMdef] at hloM'
  have hMgeN0 : N₀ ≤ (M : ℝ) := by linarith
  have hEst := hE M H α (α - (a' : ℝ) / (q' : ℝ)) a' q'
    hMgeN0 hloM hHhi hcond' hq'lower
  have hEst' : ‖Sexp α M H‖ ≤ K * H * LM ^ (-B) := by
    rw [hLMdef]
    exact hEst
  have hKle : K ≤ max K 0 := le_max_left _ _
  have hstepK : K * H * LM ^ (-B) ≤ (max K 0) * H * LM ^ (-B) := by
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLMpos.le _)
    exact mul_le_mul_of_nonneg_right hKle hHnonneg
  have hpowhalf : ((1 / 2 : ℝ)) ^ (-B) = (2 : ℝ) ^ B := by
    have h2 := Real.rpow_neg_eq_inv_rpow ((2 : ℝ)⁻¹) B
    simpa [one_div] using h2
  have hLMbound : LM ^ (-B) ≤ (2 : ℝ) ^ B * L ^ (-B) := by
    have h := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < L / 2)
      hLMge_half (by linarith : -B ≤ 0)
    have heq : (L / 2) ^ (-B) = (2 : ℝ) ^ B * L ^ (-B) := by
      rw [show L / 2 = (1 / 2 : ℝ) * L by ring, Real.mul_rpow (by norm_num) hLpos.le, hpowhalf]
    rwa [heq] at h
  have hstepL : (max K 0) * H * LM ^ (-B) ≤
      (max K 0) * H * ((2 : ℝ) ^ B * L ^ (-B)) := by
    have hmax0 : 0 ≤ max K 0 := le_trans (le_refl (0 : ℝ)) (le_max_right K 0)
    exact mul_le_mul_of_nonneg_left hLMbound (mul_nonneg hmax0 hHnonneg)
  calc ‖Sexp α M H‖ ≤ K * H * LM ^ (-B) := hEst'
    _ ≤ (max K 0) * H * LM ^ (-B) := hstepK
    _ ≤ (max K 0) * H * ((2 : ℝ) ^ B * L ^ (-B)) := hstepL
    _ = (max K 0) * (2 : ℝ) ^ B * H * (Real.log N) ^ (-B) := by
        rw [hLdef]; ring
private lemma middle_half_floor_ge (N : ℕ) (A : ℝ) (m0 : ℕ) (hN1000 : 1000 ≤ (N : ℝ))
    (hA_hi : A ≤ (N : ℝ) / Real.log N) (hlog : 1000 ≤ Real.log N)
    (hm0def : m0 = ⌊(N : ℝ) - A⌋₊) :
    (99 / 100 : ℝ) * (N : ℝ) ≤ (m0 : ℝ) := by
  have hfl : (N : ℝ) - A < (m0 : ℝ) + 1 := by
    rw [hm0def]; exact Nat.lt_floor_add_one _
  have hAL : A ≤ (N : ℝ) / 1000 := by
    calc A ≤ (N : ℝ) / Real.log N := hA_hi
      _ ≤ (N : ℝ) / 1000 := by gcongr
  linarith

private lemma middle_M23_ge (N M : ℕ) (hNpos : 0 < (N : ℝ))
    (hM : (99 / 100 : ℝ) * (N : ℝ) ≤ (M : ℝ)) :
    (96 / 100 : ℝ) * ((N : ℝ) ^ (2 / 3 : ℝ)) ≤ (M : ℝ) ^ (2 / 3 : ℝ) := by
  have hbase : (99 / 100 : ℝ) * (N : ℝ) ≤ (M : ℝ) := hM
  have hbase_nonneg : 0 ≤ (99 / 100 : ℝ) * (N : ℝ) := by positivity
  have hpow := Real.rpow_le_rpow hbase_nonneg hbase (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hmul : ((99 / 100 : ℝ) * (N : ℝ)) ^ (2 / 3 : ℝ) =
      ((99 / 100 : ℝ) ^ (2 / 3 : ℝ)) * ((N : ℝ) ^ (2 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hNpos.le]
  have hcoe : (96 / 100 : ℝ) ≤ (99 / 100 : ℝ) ^ (2 / 3 : ℝ) := by
    apply le_rpow_two_thirds (by norm_num)
    norm_num
  have h2 := mul_le_mul_of_nonneg_right hcoe (Real.rpow_nonneg hNpos.le (2 / 3 : ℝ))
  calc (96 / 100 : ℝ) * ((N : ℝ) ^ (2 / 3 : ℝ))
      ≤ ((99 / 100 : ℝ) ^ (2 / 3 : ℝ)) * ((N : ℝ) ^ (2 / 3 : ℝ)) := h2
    _ = ((99 / 100 : ℝ) * (N : ℝ)) ^ (2 / 3 : ℝ) := hmul.symm
    _ ≤ (M : ℝ) ^ (2 / 3 : ℝ) := hpow
private theorem middle_block_case1
    (B c1 c2 c3 K N₀ : ℝ) (hB : 0 < B) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hE : Est13 B c1 c2 K N₀ (fun N => (N : ℝ) ^ (3 / 5 : ℝ) * Real.log N ^ c3)
        (fun N => (N : ℝ) ^ (2 / 3 : ℝ)))
    (N : ℕ) (hlog : 1000 ≤ Real.log (N : ℝ)) (hN1000 : 1000 ≤ (N : ℝ))
    (h42 : 4 * (Real.log (N : ℝ)) ^ (c1 + c2) ≤ (11 / 72) * (N : ℝ) ^ (1 / 3 : ℝ))
    (h315 : (Real.log (N : ℝ)) ^ c3 ≤ (3 / 5) * (N : ℝ) ^ (1 / 15 : ℝ))
    (hN₀half : N₀ ≤ (N : ℝ) / 2)
    (A α lam1 : ℝ) (a1 : ℤ) (q1 : ℕ)
    (hNA_lo : (N : ℝ) ^ (2 / 3 : ℝ) ≤ A)
    (hNA_hi : A ≤ (N : ℝ) / Real.log N)
    (hcond : Cond12 α ((N : ℝ) ^ (1 / 3 : ℝ) / 4 * Real.log (N : ℝ) ^ (-c1)) a1 q1 lam1)
    (hq1 : Real.log (N : ℝ) ^ c2 ≤ (q1 : ℝ))
    (hcase : (5 / 4 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤ A) :
    ‖Sexp α N A‖ ≤ (3 * max K 0 * (2 : ℝ) ^ B) * A * (Real.log (N : ℝ)) ^ (-B) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hA_nonneg : 0 ≤ A := le_trans (Real.rpow_nonneg hNpos.le (2 / 3 : ℝ)) hNA_lo
  have hA_le_N : A ≤ (N : ℝ) := by
    calc A ≤ (N : ℝ) / Real.log N := hNA_hi
      _ ≤ (N : ℝ) / 1 :=
            div_le_div_of_nonneg_left hNpos.le zero_lt_one (by linarith)
      _ = (N : ℝ) := by ring
  have h0 : 0 ≤ (N : ℝ) - A := by linarith
  set x : ℝ := (N : ℝ) ^ (2 / 3 : ℝ) with hxdef
  have hxpos : 0 < x := by rw [hxdef]; exact Real.rpow_pos_of_pos hNpos _
  have hx100 : 100 ≤ x := by
    apply le_rpow_two_thirds hNpos.le
    nlinarith [hN1000]
  have hA_ge_x : x ≤ A := by simpa [hxdef] using hNA_lo
  have hcase_x : (5 / 4 : ℝ) * x ≤ A := by simpa [hxdef] using hcase
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * α)
  set m0 : ℕ := ⌊(N : ℝ) - A⌋₊ with hm0def
  have hm0leN : m0 ≤ N := by
    have hfl : (m0 : ℝ) ≤ (N : ℝ) - A := by rw [hm0def]; exact Nat.floor_le h0
    have : (m0 : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast this
  have hm0_ge : (99 / 100 : ℝ) * (N : ℝ) ≤ (m0 : ℝ) :=
    middle_half_floor_ge N A m0 hN1000 hNA_hi hlog hm0def
  set Lint : ℕ := N - m0 with hLintdef
  have hLint_cast : (Lint : ℝ) = (N : ℝ) - (m0 : ℝ) := by
    rw [hLintdef]; exact Nat.cast_sub hm0leN
  have hLint_ge_A : A ≤ (Lint : ℝ) := by
    have hfl : (m0 : ℝ) ≤ (N : ℝ) - A := by rw [hm0def]; exact Nat.floor_le h0
    rw [hLint_cast]; linarith
  have hLint_lt_A1 : (Lint : ℝ) < A + 1 := by
    have hfl : (N : ℝ) - A < (m0 : ℝ) + 1 := by rw [hm0def]; exact Nat.lt_floor_add_one _
    rw [hLint_cast]; linarith
  set H0 : ℝ := (19 / 20 : ℝ) * x with hH0def
  have hH0pos : 0 < H0 := by rw [hH0def]; positivity
  set J : ℕ := ⌊(Lint : ℝ) / H0⌋₊ + 1 with hJdef
  have hJpos : 0 < J := by rw [hJdef]; omega
  have hJposR : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJpos
  have hJge2 : 2 ≤ J := by
    have hratio_ge : (1 : ℝ) ≤ (Lint : ℝ) / H0 := by
      rw [le_div_iff₀ hH0pos]
      have h1 : (19 / 20 : ℝ) * x ≤ (Lint : ℝ) := by linarith [hLint_ge_A, hcase_x]
      rw [hH0def]; linarith
    have hfl : 1 ≤ ⌊(Lint : ℝ) / H0⌋₊ := Nat.le_floor (by simpa using hratio_ge)
    rw [hJdef]; omega
  let m : ℕ → ℕ := fun b => m0 + ⌊((b : ℝ) * (Lint : ℝ) / (J : ℝ))⌋₊
  have hm_cast : ∀ k : ℕ, (m k : ℝ) =
      (m0 : ℝ) + (⌊((k : ℝ) * (Lint : ℝ) / (J : ℝ))⌋₊ : ℝ) := by
    intro k
    simp [m]
  have hm_mono_all : Monotone m := by
    intro a b hab
    simp only [m]
    apply Nat.add_le_add_left
    apply Nat.floor_le_floor
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    have hLnonneg : 0 ≤ (Lint : ℝ) := by positivity
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habR hLnonneg)
      (by positivity)
  have hm_mono : ∀ b < J, m b ≤ m (b + 1) := fun b _ => hm_mono_all (Nat.le_succ b)
  have hm0_0 : m 0 = m0 := by simp [m]
  have hm_J : m J = N := by
    have hfloor : ⌊((J : ℝ) * (Lint : ℝ) / (J : ℝ))⌋₊ = Lint := by
      have hJne : (J : ℝ) ≠ 0 := by positivity
      have h1 : ((J : ℝ) * (Lint : ℝ) / (J : ℝ)) = (Lint : ℝ) := by
        field_simp [hJne]
      rw [h1]; simp
    rw [show m J = m0 + ⌊((J : ℝ) * (Lint : ℝ) / (J : ℝ))⌋₊ from rfl, hfloor, hLintdef]
    exact Nat.add_sub_of_le hm0leN
  have hSexp_Ioc : Sexp α N A = ∑ n ∈ Finset.Ioc m0 N, f n := by
    unfold Sexp
    rw [shortWin_eq_Ioc_floor N A h0, hm0def]
  have hSexp_blocks : Sexp α N A =
      ∑ b ∈ Finset.range J, Sexp α (m (b + 1)) ((m (b + 1) : ℝ) - (m b : ℝ)) := by
    calc Sexp α N A = ∑ n ∈ Finset.Ioc (m 0) (m J), f n := by
          rw [hSexp_Ioc, hm0_0, hm_J]
      _ = ∑ b ∈ Finset.range J, ∑ n ∈ Finset.Ioc (m b) (m (b + 1)), f n :=
            sum_Ioc_blocks f m J hm_mono
      _ = ∑ b ∈ Finset.range J, Sexp α (m (b + 1)) ((m (b + 1) : ℝ) - (m b : ℝ)) := by
            apply Finset.sum_congr rfl
            intro b hb
            have hmono : m b ≤ m (b + 1) := hm_mono_all (Nat.le_succ b)
            unfold Sexp
            rw [shortWin_sub_eq_Ioc (m b) (m (b + 1)) hmono]
  have hLJ_lt_H0 : (Lint : ℝ) / (J : ℝ) < H0 := by
    have hJgt : (Lint : ℝ) / H0 < (J : ℝ) := by
      rw [hJdef]
      have h := Nat.lt_floor_add_one ((Lint : ℝ) / H0)
      push_cast
      linarith
    rw [div_lt_iff₀ hJposR]
    have h := (div_lt_iff₀ hH0pos).mp hJgt
    simpa [mul_comm] using h
  have hLJ_sub1 : (3 / 5 : ℝ) * x ≤ (Lint : ℝ) / (J : ℝ) - 1 := by
    by_cases hJ2 : J = 2
    · have hLJ : (5 / 8 : ℝ) * x ≤ (Lint : ℝ) / (J : ℝ) := by
        rw [hJ2]
        have h1 : (Lint : ℝ) / 2 ≥ A / 2 := by gcongr
        have h2 : (5 / 8 : ℝ) * x ≤ A / 2 := by linarith [hcase_x]
        simpa using le_trans h2 h1
      linarith [hx100]
    · have hJge3 : 3 ≤ J := by omega
      have hJle_floor : (J : ℝ) - 1 = (⌊(Lint : ℝ) / H0⌋₊ : ℝ) := by
        rw [hJdef]; push_cast; ring
      have hfl_le : (⌊(Lint : ℝ) / H0⌋₊ : ℝ) ≤ (Lint : ℝ) / H0 :=
        Nat.floor_le (by positivity)
      have hLint_ge : ((J : ℝ) - 1) * H0 ≤ (Lint : ℝ) := by
        have h1 : (⌊(Lint : ℝ) / H0⌋₊ : ℝ) * H0 ≤ (Lint : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right hfl_le hH0pos.le
          rwa [div_mul_cancel₀ _ hH0pos.ne'] at h2
        simpa [hJle_floor] using h1
      have hratio : (2 / 3 : ℝ) ≤ ((J : ℝ) - 1) / (J : ℝ) := by
        rw [le_div_iff₀ hJposR]
        have hJ3R : (3 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJge3
        linarith
      have hLJ_ge : (19 / 30 : ℝ) * x ≤ (Lint : ℝ) / (J : ℝ) := by
        have h1 : ((2 / 3 : ℝ) * H0) ≤ (((J : ℝ) - 1) / (J : ℝ)) * H0 :=
          mul_le_mul_of_nonneg_right hratio hH0pos.le
        have h2 : (19 / 30 : ℝ) * x = (2 / 3 : ℝ) * H0 := by
          rw [hH0def]; ring
        have h3 : (((J : ℝ) - 1) / (J : ℝ)) * H0 = ((J : ℝ) - 1) * H0 / (J : ℝ) := by ring
        have h4 : ((J : ℝ) - 1) * H0 / (J : ℝ) ≤ (Lint : ℝ) / (J : ℝ) :=
          div_le_div_of_nonneg_right hLint_ge hJposR.le
        linarith
      linarith [hx100]
  have hHb_ge : ∀ b < J, (3 / 5 : ℝ) * x ≤ (m (b + 1) : ℝ) - (m b : ℝ) := by
    intro b hbJ
    have hfloor_next_lt : ((b + 1 : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ) <
        (⌊((b + 1 : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hfloor_b_le : (⌊((b : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) ≤
        (b : ℝ) * (Lint : ℝ) / (J : ℝ) :=
      Nat.floor_le (by positivity)
    have hHb_eq : (m (b + 1) : ℝ) - (m b : ℝ) =
        (⌊((b + 1 : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) -
          (⌊((b : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) := by
      rw [hm_cast (b + 1), hm_cast b]; ring
    have hdiff_ge : (Lint : ℝ) / (J : ℝ) - 1 ≤
        (⌊((b + 1 : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) -
          (⌊((b : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) := by
      have h1 : ((b + 1 : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ) =
          (b : ℝ) * (Lint : ℝ) / (J : ℝ) + (Lint : ℝ) / (J : ℝ) := by
        push_cast; ring
      linarith
    rw [hHb_eq]
    linarith [hLJ_sub1]
  have hHb_le096 : ∀ b < J, (m (b + 1) : ℝ) - (m b : ℝ) ≤ (96 / 100 : ℝ) * x := by
    intro b hbJ
    have hfloor_next_le : (⌊((b + 1 : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) ≤
        ((b + 1 : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ) :=
      Nat.floor_le (by positivity)
    have hfloor_b_ge : ((b : ℝ) * (Lint : ℝ) / (J : ℝ)) - 1 <
        (⌊((b : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) := by
      have h := Nat.lt_floor_add_one ((b : ℝ) * (Lint : ℝ) / (J : ℝ))
      linarith
    have hHb_eq : (m (b + 1) : ℝ) - (m b : ℝ) =
        (⌊((b + 1 : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) -
          (⌊((b : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) := by
      rw [hm_cast (b + 1), hm_cast b]; ring
    have hdiff_le : (⌊((b + 1 : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) -
          (⌊((b : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ)⌋₊ : ℝ) ≤
        (Lint : ℝ) / (J : ℝ) + 1 := by
      have h1 : ((b + 1 : ℕ) : ℝ) * (Lint : ℝ) / (J : ℝ) =
          (b : ℝ) * (Lint : ℝ) / (J : ℝ) + (Lint : ℝ) / (J : ℝ) := by
        push_cast; ring
      linarith
    rw [hHb_eq]
    have hstep : (Lint : ℝ) / (J : ℝ) + 1 ≤ (96 / 100 : ℝ) * x := by
      have h1 : (Lint : ℝ) / (J : ℝ) < (19 / 20 : ℝ) * x := by
        rw [← hH0def]; exact hLJ_lt_H0
      have h2 : (19 / 20 : ℝ) * x + 1 ≤ (96 / 100 : ℝ) * x := by linarith [hx100]
      linarith
    linarith
  have hMb_ge_le : ∀ b < J,
      (99 / 100 : ℝ) * (N : ℝ) ≤ (m (b + 1) : ℝ) ∧ (m (b + 1) : ℝ) ≤ (N : ℝ) := by
    intro b hbJ
    constructor
    · have hle : m0 ≤ m (b + 1) := by
        have := hm_mono_all (Nat.zero_le (b + 1))
        simpa [hm0_0] using this
      have hleR : (m0 : ℝ) ≤ (m (b + 1) : ℝ) := by exact_mod_cast hle
      linarith [hm0_ge]
    · have hle : m (b + 1) ≤ m J := hm_mono_all (by omega)
      rw [hm_J] at hle
      exact_mod_cast hle
  have hnorm_blocks : ‖Sexp α N A‖ ≤
      ∑ b ∈ Finset.range J,
        ((max K 0) * (2 : ℝ) ^ B * ((m (b + 1) : ℝ) - (m b : ℝ)) *
          (Real.log (N : ℝ)) ^ (-B)) := by
    rw [hSexp_blocks]
    calc ‖∑ b ∈ Finset.range J, Sexp α (m (b + 1)) ((m (b + 1) : ℝ) - (m b : ℝ))‖
        ≤ ∑ b ∈ Finset.range J,
            ‖Sexp α (m (b + 1)) ((m (b + 1) : ℝ) - (m b : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ Finset.range J,
            ((max K 0) * (2 : ℝ) ^ B * ((m (b + 1) : ℝ) - (m b : ℝ)) *
              (Real.log (N : ℝ)) ^ (-B)) := by
          apply Finset.sum_le_sum
          intro b hb
          have hbJ : b < J := Finset.mem_range.mp hb
          have hbounds := hMb_ge_le b hbJ
          have hHhi : (m (b + 1) : ℝ) - (m b : ℝ) ≤ (m (b + 1) : ℝ) ^ (2 / 3 : ℝ) := by
            have h1 : (m (b + 1) : ℝ) - (m b : ℝ) ≤ (96 / 100 : ℝ) * x := hHb_le096 b hbJ
            have h2 : (96 / 100 : ℝ) * x ≤ (m (b + 1) : ℝ) ^ (2 / 3 : ℝ) := by
              have h3 := middle_M23_ge N (m (b + 1)) hNpos hbounds.1
              simpa [hxdef] using h3
            linarith
          have hHlo : (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤
              (m (b + 1) : ℝ) - (m b : ℝ) := by
            have := hHb_ge b hbJ
            simpa [hxdef] using this
          have hMlo : (N : ℝ) / 2 ≤ (m (b + 1) : ℝ) := by linarith [hbounds.1, hN1000]
          exact single_window_bound B c1 c2 c3 K N₀ hB hc1 hc2 hc3 hE N hlog hN1000
            h42 h315 hN₀half α lam1 a1 q1 hcond hq1 (m (b + 1))
            ((m (b + 1) : ℝ) - (m b : ℝ)) hMlo hbounds.2 hHlo hHhi
  have hsumH : ∑ b ∈ Finset.range J, ((m (b + 1) : ℝ) - (m b : ℝ)) = (Lint : ℝ) := by
    have h := Finset.sum_range_sub (fun k : ℕ => (m k : ℝ)) J
    rw [hm_J, hm0_0, ← hLint_cast] at h
    exact h
  have hA_ge1 : 1 ≤ A := le_trans (by linarith [hx100]) hA_ge_x
  have hLint_le2A : (Lint : ℝ) ≤ 2 * A := by linarith [hLint_lt_A1, hA_ge1]
  have hmax0 : 0 ≤ max K 0 := le_trans (le_refl (0 : ℝ)) (le_max_right K 0)
  have h2B : 0 ≤ (2 : ℝ) ^ B := Real.rpow_nonneg (by norm_num) B
  have hLnB : 0 ≤ (Real.log (N : ℝ)) ^ (-B) := Real.rpow_nonneg (by linarith) (-B)
  calc ‖Sexp α N A‖
      ≤ ∑ b ∈ Finset.range J,
          ((max K 0) * (2 : ℝ) ^ B * ((m (b + 1) : ℝ) - (m b : ℝ)) *
            (Real.log (N : ℝ)) ^ (-B)) := hnorm_blocks
    _ = (((max K 0) * (2 : ℝ) ^ B) * (Lint : ℝ)) * (Real.log (N : ℝ)) ^ (-B) := by
          rw [← hsumH, Finset.mul_sum, Finset.sum_mul]
    _ ≤ (((max K 0) * (2 : ℝ) ^ B) * (2 * A)) * (Real.log (N : ℝ)) ^ (-B) := by
          apply mul_le_mul_of_nonneg_right _ hLnB
          apply mul_le_mul_of_nonneg_left hLint_le2A
          positivity
    _ ≤ (3 * max K 0 * (2 : ℝ) ^ B) * A * (Real.log (N : ℝ)) ^ (-B) := by
          have hC : 0 ≤ (max K 0) * (2 : ℝ) ^ B * A * (Real.log (N : ℝ)) ^ (-B) := by positivity
          nlinarith
private theorem middle_block_case2
    (B c1 c2 c3 K N₀ : ℝ) (hB : 0 < B) (hc1 : 0 < c1) (hc2 : 0 < c2) (hc3 : 0 < c3)
    (hE : Est13 B c1 c2 K N₀ (fun N => (N : ℝ) ^ (3 / 5 : ℝ) * Real.log N ^ c3)
        (fun N => (N : ℝ) ^ (2 / 3 : ℝ)))
    (N : ℕ) (hlog : 1000 ≤ Real.log (N : ℝ)) (hN1000 : 1000 ≤ (N : ℝ))
    (h42 : 4 * (Real.log (N : ℝ)) ^ (c1 + c2) ≤ (11 / 72) * (N : ℝ) ^ (1 / 3 : ℝ))
    (h315 : (Real.log (N : ℝ)) ^ c3 ≤ (3 / 5) * (N : ℝ) ^ (1 / 15 : ℝ))
    (hN₀half : N₀ ≤ (N : ℝ) / 2)
    (A α lam1 : ℝ) (a1 : ℤ) (q1 : ℕ)
    (hNA_lo : (N : ℝ) ^ (2 / 3 : ℝ) ≤ A)
    (hNA_hi : A ≤ (N : ℝ) / Real.log N)
    (hcond : Cond12 α ((N : ℝ) ^ (1 / 3 : ℝ) / 4 * Real.log (N : ℝ) ^ (-c1)) a1 q1 lam1)
    (hq1 : Real.log (N : ℝ) ^ c2 ≤ (q1 : ℝ))
    (hcase : A < (5 / 4 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) :
    ‖Sexp α N A‖ ≤ (3 * max K 0 * (2 : ℝ) ^ B) * A * (Real.log (N : ℝ)) ^ (-B) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hA_nonneg : 0 ≤ A := le_trans (Real.rpow_nonneg hNpos.le (2 / 3 : ℝ)) hNA_lo
  have hA_le_N : A ≤ (N : ℝ) := by
    calc A ≤ (N : ℝ) / Real.log N := hNA_hi
      _ ≤ (N : ℝ) / 1 :=
            div_le_div_of_nonneg_left hNpos.le zero_lt_one (by linarith)
      _ = (N : ℝ) := by ring
  have h0 : 0 ≤ (N : ℝ) - A := by linarith
  set x : ℝ := (N : ℝ) ^ (2 / 3 : ℝ) with hxdef
  have hxpos : 0 < x := by rw [hxdef]; exact Real.rpow_pos_of_pos hNpos _
  have hx100 : 100 ≤ x := by
    apply le_rpow_two_thirds hNpos.le
    nlinarith [hN1000]
  have hx_le_N : x ≤ (N : ℝ) := by
    rw [hxdef]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
    simpa using Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hA_ge_x : x ≤ A := by simpa [hxdef] using hNA_lo
  have hA_lt_x : A < (5 / 4 : ℝ) * x := by simpa [hxdef] using hcase
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ) * ee ((n : ℝ) * α)
  set m0 : ℕ := ⌊(N : ℝ) - A⌋₊ with hm0def
  set m1 : ℕ := ⌈(N : ℝ) - x⌉₊ with hm1def
  set M : ℕ := ⌊(N : ℝ) - (3 / 10 : ℝ) * x⌋₊ with hMdef
  have hfloor_m0 : (m0 : ℝ) ≤ (N : ℝ) - A := by rw [hm0def]; exact Nat.floor_le h0
  have hfloor_m0_lt : (N : ℝ) - A < (m0 : ℝ) + 1 := by
    rw [hm0def]; exact Nat.lt_floor_add_one _
  have hceil_m1 : (N : ℝ) - x ≤ (m1 : ℝ) := by
    rw [hm1def]; exact Nat.le_ceil _
  have hceil_m1_lt : (m1 : ℝ) < (N : ℝ) - x + 1 := by
    rw [hm1def]; exact Nat.ceil_lt_add_one (by linarith [hx_le_N])
  have hN3x_nonneg : 0 ≤ (N : ℝ) - (3 / 10 : ℝ) * x := by nlinarith [hx_le_N]
  have hfloor_M : (M : ℝ) ≤ (N : ℝ) - (3 / 10 : ℝ) * x := by
    rw [hMdef]; exact Nat.floor_le hN3x_nonneg
  have hfloor_M_lt : (N : ℝ) - (3 / 10 : ℝ) * x < (M : ℝ) + 1 := by
    rw [hMdef]; exact Nat.lt_floor_add_one _
  have hm0_le_m1 : m0 ≤ m1 := by
    have h : (m0 : ℝ) ≤ (m1 : ℝ) := by linarith [hfloor_m0, hceil_m1, hA_ge_x]
    exact_mod_cast h
  have hm1_lt_M : m1 < M := by
    have h : (m1 : ℝ) < (M : ℝ) := by linarith [hceil_m1_lt, hfloor_M_lt, hx100]
    exact_mod_cast h
  have hm1_le_M : m1 ≤ M := le_of_lt hm1_lt_M
  have hM_le_N : M ≤ N := by
    have h : (M : ℝ) ≤ (N : ℝ) := by linarith [hfloor_M, hx_le_N, hNpos]
    exact_mod_cast h
  have hm0_le_M : m0 ≤ M := le_trans hm0_le_m1 hm1_le_M
  have hm1_le_N : m1 ≤ N := le_trans hm1_le_M hM_le_N
  set H1 : ℝ := (N : ℝ) - (m1 : ℝ) with hH1def
  set H2 : ℝ := (M : ℝ) - (m0 : ℝ) with hH2def
  set H3 : ℝ := (M : ℝ) - (m1 : ℝ) with hH3def
  have hSexp_split : Sexp α N A = Sexp α N H1 + Sexp α M H2 - Sexp α M H3 := by
    have hS : Sexp α N A = ∑ n ∈ Finset.Ioc m0 N, f n := by
      unfold Sexp; rw [shortWin_eq_Ioc_floor N A h0, hm0def]
    have hS1 : Sexp α N H1 = ∑ n ∈ Finset.Ioc m1 N, f n := by
      rw [hH1def]; unfold Sexp; rw [shortWin_sub_eq_Ioc m1 N hm1_le_N]
    have hS2 : Sexp α M H2 = ∑ n ∈ Finset.Ioc m0 M, f n := by
      rw [hH2def]; unfold Sexp; rw [shortWin_sub_eq_Ioc m0 M hm0_le_M]
    have hS3 : Sexp α M H3 = ∑ n ∈ Finset.Ioc m1 M, f n := by
      rw [hH3def]; unfold Sexp; rw [shortWin_sub_eq_Ioc m1 M hm1_le_M]
    rw [hS, hS1, hS2, hS3]
    have hsplit1 : (∑ n ∈ Finset.Ioc m1 N, f n) =
        (∑ n ∈ Finset.Ioc m1 M, f n) + ∑ n ∈ Finset.Ioc M N, f n :=
      (Finset.sum_Ioc_consecutive f hm1_le_M hM_le_N).symm
    have hsplit2 : (∑ n ∈ Finset.Ioc m0 M, f n) =
        (∑ n ∈ Finset.Ioc m0 m1, f n) + ∑ n ∈ Finset.Ioc m1 M, f n :=
      (Finset.sum_Ioc_consecutive f hm0_le_m1 hm1_le_M).symm
    have hsplit3 : (∑ n ∈ Finset.Ioc m0 N, f n) =
        (∑ n ∈ Finset.Ioc m0 m1, f n) +
          ((∑ n ∈ Finset.Ioc m1 M, f n) + ∑ n ∈ Finset.Ioc M N, f n) := by
      rw [← hsplit1, ← Finset.sum_Ioc_consecutive f hm0_le_m1 hm1_le_N]
    rw [hsplit3, hsplit2, hsplit1]
    ring
  have hM_ge099 : (99 / 100 : ℝ) * (N : ℝ) ≤ (M : ℝ) := by
    have h0ge := middle_half_floor_ge N A m0 hN1000 hNA_hi hlog hm0def
    have h1 : (m0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm0_le_M
    linarith
  have hM23 : (96 / 100 : ℝ) * x ≤ (M : ℝ) ^ (2 / 3 : ℝ) := by
    have h3 := middle_M23_ge N M hNpos hM_ge099
    simpa [hxdef] using h3
  have hH1_ge : (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤ H1 := by
    rw [hH1def, ← hxdef]
    linarith [hceil_m1_lt, hx100]
  have hH1_le : H1 ≤ (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [hH1def, ← hxdef]
    linarith [hceil_m1]
  have hH2_ge : (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤ H2 := by
    rw [hH2def, ← hxdef]
    linarith [hfloor_M_lt, hfloor_m0, hA_ge_x, hx100]
  have hH2_le096 : H2 ≤ (96 / 100 : ℝ) * x := by
    rw [hH2def]
    linarith [hfloor_M, hfloor_m0_lt, hA_lt_x, hx100]
  have hH3_ge : (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤ H3 := by
    rw [hH3def, ← hxdef]
    linarith [hfloor_M_lt, hceil_m1_lt, hx100]
  have hH3_le096 : H3 ≤ (96 / 100 : ℝ) * x := by
    rw [hH3def]
    linarith [hfloor_M, hceil_m1, hx100]
  have hM_half : (N : ℝ) / 2 ≤ (M : ℝ) := by linarith [hM_ge099, hN1000]
  have hN_half : (N : ℝ) / 2 ≤ (N : ℝ) := by linarith [hN1000]
  have hH2_hi : H2 ≤ (M : ℝ) ^ (2 / 3 : ℝ) := by linarith [hH2_le096, hM23]
  have hH3_hi : H3 ≤ (M : ℝ) ^ (2 / 3 : ℝ) := by linarith [hH3_le096, hM23]
  have hb1 := single_window_bound B c1 c2 c3 K N₀ hB hc1 hc2 hc3 hE N hlog hN1000
    h42 h315 hN₀half α lam1 a1 q1 hcond hq1 N H1 hN_half (le_refl _) hH1_ge hH1_le
  have hb2 := single_window_bound B c1 c2 c3 K N₀ hB hc1 hc2 hc3 hE N hlog hN1000
    h42 h315 hN₀half α lam1 a1 q1 hcond hq1 M H2 hM_half (by exact_mod_cast hM_le_N) hH2_ge hH2_hi
  have hb3 := single_window_bound B c1 c2 c3 K N₀ hB hc1 hc2 hc3 hE N hlog hN1000
    h42 h315 hN₀half α lam1 a1 q1 hcond hq1 M H3 hM_half (by exact_mod_cast hM_le_N) hH3_ge hH3_hi
  have hmax0 : 0 ≤ max K 0 := le_trans (le_refl (0 : ℝ)) (le_max_right K 0)
  have h2B : 0 ≤ (2 : ℝ) ^ B := Real.rpow_nonneg (by norm_num) B
  have hLnB : 0 ≤ (Real.log (N : ℝ)) ^ (-B) := Real.rpow_nonneg (by linarith) (-B)
  have hH1_nonneg : 0 ≤ H1 := by
    have : 0 ≤ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by positivity
    linarith [hH1_ge]
  have hH2_nonneg : 0 ≤ H2 := by
    have : 0 ≤ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by positivity
    linarith [hH2_ge]
  have hH3_nonneg : 0 ≤ H3 := by
    have : 0 ≤ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) := by positivity
    linarith [hH3_ge]
  have hsumH : H1 + H2 + H3 ≤ 3 * A := by
    rw [hH1def, hH2def, hH3def]
    have h1 : (N : ℝ) - (m1 : ℝ) ≤ A := by
      have hle : (N : ℝ) - (m1 : ℝ) ≤ x := by linarith [hceil_m1]
      linarith [hle, hA_ge_x]
    have h2 : (M : ℝ) - (m0 : ℝ) ≤ A := by
      linarith [hfloor_M, hfloor_m0_lt, hx100]
    have h3 : (M : ℝ) - (m1 : ℝ) ≤ A := by
      linarith [hfloor_M, hceil_m1, hA_ge_x, hx100]
    linarith
  calc ‖Sexp α N A‖ = ‖(Sexp α N H1 + Sexp α M H2) - Sexp α M H3‖ := by rw [hSexp_split]
    _ ≤ ‖Sexp α N H1‖ + ‖Sexp α M H2‖ + ‖Sexp α M H3‖ := by
          have h1 := norm_sub_le (Sexp α N H1 + Sexp α M H2) (Sexp α M H3)
          have h2 := norm_add_le (Sexp α N H1) (Sexp α M H2)
          linarith
    _ ≤ ((max K 0) * (2 : ℝ) ^ B * H1 * (Real.log (N : ℝ)) ^ (-B)) +
          ((max K 0) * (2 : ℝ) ^ B * H2 * (Real.log (N : ℝ)) ^ (-B)) +
          ((max K 0) * (2 : ℝ) ^ B * H3 * (Real.log (N : ℝ)) ^ (-B)) := by
          linarith [hb1, hb2, hb3]
    _ = ((max K 0) * (2 : ℝ) ^ B * (H1 + H2 + H3)) * (Real.log (N : ℝ)) ^ (-B) := by ring
    _ ≤ ((max K 0) * (2 : ℝ) ^ B * (3 * A)) * (Real.log (N : ℝ)) ^ (-B) := by
          apply mul_le_mul_of_nonneg_right _ hLnB
          apply mul_le_mul_of_nonneg_left hsumH
          positivity
    _ = (3 * max K 0 * (2 : ℝ) ^ B) * A * (Real.log (N : ℝ)) ^ (-B) := by ring

/-- LEAF: page 262 last display and page 263 first line, the blockwise step of the paper when
the fresh approximation `a₁/q₁` with parameter `τ₁ = N^{1/3} L^{-c₁} / 4` has `q₁ ≥ L^{c₂}`:
cut `(N - A, N]` into blocks whose lengths `A_b` give each block exactly the parameter `τ₁`,
`A_b² / N_b · (log N_b)^{-c₁} = τ₁`, so (1.2) holds on every block, apply (1.3) of the small
range to each and sum, `≪ J · A_b L^{-B} ≪ A L^{-B}`; the last block is closed by a difference
of two such windows, leaving `O(N^{1/3})` terms bounded trivially. Class HARD. -/
theorem middle_block_leaf : ∀ B c1 c2 c3 K N₀ : ℝ, 0 < B → 0 < c1 → 0 < c2 → 0 < c3 →
    Est13 B c1 c2 K N₀ (fun N => (N : ℝ) ^ (3 / 5 : ℝ) * Real.log N ^ c3)
      (fun N => (N : ℝ) ^ (2 / 3 : ℝ)) →
    ∃ K' N₀' : ℝ, ∀ (N : ℕ) (A α : ℝ) (a1 : ℤ) (q1 : ℕ) (lam1 : ℝ), N₀' ≤ N →
      (N : ℝ) ^ (2 / 3 : ℝ) ≤ A → A ≤ (N : ℝ) / Real.log N →
      Cond12 α ((N : ℝ) ^ (1 / 3 : ℝ) / 4 * Real.log N ^ (-c1)) a1 q1 lam1 →
      Real.log N ^ c2 ≤ q1 → ‖Sexp α N A‖ ≤ K' * A * Real.log N ^ (-B) := by
  intro B c1 c2 c3 K N₀ hB hc1 hc2 hc3 hE
  obtain ⟨X1, hX1⟩ := exists_log_rpow_le_mul_rpow (c1 + c2) (1 / 3 : ℝ)
    (11 / 288) (by norm_num) (by norm_num)
  obtain ⟨X2, hX2⟩ := exists_log_rpow_le_mul_rpow c3 (1 / 15 : ℝ)
    (3 / 5) (by norm_num) (by norm_num)
  set N₀' : ℝ := max (max X1 X2) (max (1000 : ℝ) (max (Real.exp 1000) (2 * max N₀ 0))) with hN₀'def
  refine ⟨3 * max K 0 * (2 : ℝ) ^ B, N₀', ?_⟩
  intro N A α a1 q1 lam1 hN hNA_lo hNA_hi hcond hq1
  have hN' : max (max X1 X2) (max (1000 : ℝ) (max (Real.exp 1000) (2 * max N₀ 0))) ≤ (N : ℝ) := by
    simpa [hN₀'def] using hN
  have hX1N : X1 ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_left X1 X2) (le_max_left _ _)) hN'
  have hX2N : X2 ≤ (N : ℝ) :=
    le_trans (le_trans (le_max_right X1 X2) (le_max_left _ _)) hN'
  have hN1000 : (1000 : ℝ) ≤ (N : ℝ) := by
    have hNexp : Real.exp 1000 ≤ (N : ℝ) :=
      le_trans (le_trans (le_trans (le_max_left (Real.exp 1000) _)
        (le_max_right (1000 : ℝ) _)) (le_max_right _ _)) hN'
    have h2 : (1000 : ℝ) ≤ Real.exp 1000 := by
      have h3 := Real.add_one_le_exp (1000 : ℝ)
      linarith
    linarith
  have hNexp : Real.exp 1000 ≤ (N : ℝ) :=
    le_trans (le_trans (le_trans (le_max_left (Real.exp 1000) _)
      (le_max_right (1000 : ℝ) _)) (le_max_right _ _)) hN'
  have hN₀half : N₀ ≤ (N : ℝ) / 2 := by
    have h2N0 : 2 * max N₀ 0 ≤ (N : ℝ) :=
      le_trans (le_trans (le_trans (le_max_right (Real.exp 1000) _)
        (le_max_right (1000 : ℝ) _)) (le_max_right _ _)) hN'
    have hmax : N₀ ≤ max N₀ 0 := le_max_left _ _
    linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos 1000) hNexp
  have hlog : 1000 ≤ Real.log (N : ℝ) := (Real.le_log_iff_exp_le hNpos).mpr hNexp
  have h42 : 4 * (Real.log (N : ℝ)) ^ (c1 + c2) ≤
      (11 / 72) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    have h := hX1 (N : ℝ) hX1N
    linarith
  have h315 : (Real.log (N : ℝ)) ^ c3 ≤ (3 / 5) * (N : ℝ) ^ (1 / 15 : ℝ) :=
    hX2 (N : ℝ) hX2N
  by_cases hcase : (5 / 4 : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) ≤ A
  · exact middle_block_case1 B c1 c2 c3 K N₀ hB hc1 hc2 hc3 hE N hlog hN1000
      h42 h315 hN₀half A α lam1 a1 q1 hNA_lo hNA_hi hcond hq1 hcase
  · exact middle_block_case2 B c1 c2 c3 K N₀ hB hc1 hc2 hc3 hE N hlog hN1000
      h42 h315 hN₀half A α lam1 a1 q1 hNA_lo hNA_hi hcond hq1 (lt_of_not_ge hcase)


/-- Page 262 last display, the case the blockwise step does not cover, not argued in the
paper: (1.2) holds with `τ = A² N⁻¹ L^{-c₁}` and `q ≥ L^{c₂}`, but the fresh approximation with
`τ₁ = N^{1/3} L^{-c₁} / 4` has `q₁ < L^{c₂}`. Then `a/q ≠ a₁/q₁`, `|λ₁| ≥ 1/(2 q q₁)`,
`|λ₁| A ≥ L^{c₁+1} / (2 q₁)`, and the Siegel and Walfisz theorem on the window, `A ≥ N^{2/3}`,
gives `S ≪ (q₁/φ(q₁)) A L^{-c₁-1} + A L^{-B}`. Formerly class HARD; now PROVED from
`cond12_sep` and the LEAF `middle_major_est_leaf` of MiddleMajor1124.lean, burst-20261124
D-extra-2. -/
theorem middle_major_leaf : ∀ B : ℝ, 0 < B → ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∀ c2 : ℝ, 0 < c2 →
    ∃ K N₀ : ℝ, ∀ (N : ℕ) (A α lam : ℝ) (a : ℤ) (q : ℕ) (a1 : ℤ) (q1 : ℕ) (lam1 : ℝ),
      N₀ ≤ N → (N : ℝ) ^ (2 / 3 : ℝ) ≤ A → A ≤ (N : ℝ) / Real.log N →
      Cond12 α (A ^ 2 / N * Real.log N ^ (-c1)) a q lam → Real.log N ^ c2 ≤ q →
      Cond12 α ((N : ℝ) ^ (1 / 3 : ℝ) / 4 * Real.log N ^ (-c1)) a1 q1 lam1 →
      (q1 : ℝ) < Real.log N ^ c2 → ‖Sexp α N A‖ ≤ K * A * Real.log N ^ (-B) :=
  middle_major_of_est

/-- Page 262 last display and page 263 first line, the corrected reduction: for `c₁` large in
terms of `B`, (1.3) on the small range gives (1.3) on `N^{2/3} ≤ A ≤ N L⁻¹`. PROVED from the
three LEAFs `middle_dirichlet_leaf`, `middle_block_leaf`, `middle_major_leaf`. -/
theorem middleReductionLarge_of_leaves : ∀ B : ℝ, 0 < B → ∃ c1m : ℝ, ∀ c1 ≥ c1m,
    ∀ c2 c3 K N₀ : ℝ, 0 < c2 → 0 < c3 →
    Est13 B c1 c2 K N₀ (fun N => (N : ℝ) ^ (3 / 5 : ℝ) * Real.log N ^ c3)
      (fun N => (N : ℝ) ^ (2 / 3 : ℝ)) →
    ∃ K' N₀' : ℝ, Est13 B c1 c2 K' N₀' (fun N => (N : ℝ) ^ (2 / 3 : ℝ))
      (fun N => (N : ℝ) / Real.log N) := by
  intro B hB
  obtain ⟨c1m, hmaj⟩ := middle_major_leaf B hB
  refine ⟨max c1m 1, fun c1 hc1 c2 c3 K N₀ hc2 hc3 hE => ?_⟩
  have hc1pos : 0 < c1 := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hc1)
  obtain ⟨Kb, Nb, hblock⟩ := middle_block_leaf B c1 c2 c3 K N₀ hB hc1pos hc2 hc3 hE
  obtain ⟨Km, Nm, hmaj'⟩ := hmaj c1 (le_trans (le_max_left _ _) hc1) c2 hc2
  obtain ⟨N₁, hdir⟩ := middle_dirichlet_leaf c1
  refine ⟨max Kb Km, max (max Nb Nm) N₁, ?_⟩
  intro N A α lam a q hN hlo hhi hcond hq
  have hNb : Nb ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNm : Nm ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hA : 0 ≤ A := le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) hlo
  have hX : 0 ≤ A * Real.log N ^ (-B) :=
    mul_nonneg hA (Real.rpow_nonneg (Real.log_natCast_nonneg N) _)
  have key : ∀ K', K' ≤ max Kb Km →
      K' * A * Real.log N ^ (-B) ≤ max Kb Km * A * Real.log N ^ (-B) := by
    intro K' hK'
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hK' hX
  obtain ⟨a1, q1, h1⟩ := hdir N hN1 α
  rcases le_or_gt (Real.log N ^ c2) (q1 : ℝ) with hq1 | hq1
  · exact le_trans (hblock N A α a1 q1 _ hNb hlo hhi h1 hq1) (key _ (le_max_left _ _))
  · exact le_trans (hmaj' N A α lam a q a1 q1 _ hNm hlo hhi hcond hq h1 hq1)
      (key _ (le_max_right _ _))

/-- Theorem 2 from the three ranges of pages 262 and 263, with the corrected middle reduction
that asks `c₁` large. PROVED from its three hypotheses, as `theorem2_of_ranges`. -/
theorem theorem2_of_ranges_large (hs : SmallRange)
    (hr : ∀ B : ℝ, 0 < B → ∃ c1m : ℝ, ∀ c1 ≥ c1m, ∀ c2 c3 K N₀ : ℝ, 0 < c2 → 0 < c3 →
      Est13 B c1 c2 K N₀ (fun N => (N : ℝ) ^ (3 / 5 : ℝ) * Real.log N ^ c3)
        (fun N => (N : ℝ) ^ (2 / 3 : ℝ)) →
      ∃ K' N₀' : ℝ, Est13 B c1 c2 K' N₀' (fun N => (N : ℝ) ^ (2 / 3 : ℝ))
        (fun N => (N : ℝ) / Real.log N))
    (hl : LargeRange) : Theorem2 := by
  intro B hB
  obtain ⟨a1, h1⟩ := hs B hB
  obtain ⟨a2, h2⟩ := hr B hB
  obtain ⟨a3, h3⟩ := hl B hB
  set C1 := max (max a1 a3) (max a2 1) with hC1
  have hC1a1 : a1 ≤ C1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hC1a3 : a3 ≤ C1 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hC1a2 : a2 ≤ C1 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc1 : (0 : ℝ) < C1 :=
    lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨b1, h1'⟩ := h1 C1 hC1a1
  obtain ⟨b3, h3'⟩ := h3 C1 hC1a3
  set C2 := max (max b1 b3) 1 with hC2
  obtain ⟨c3, hc3, K1, N1, e1⟩ := h1' C2 (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨K3, N3, e3⟩ := h3' C2 (le_trans (le_max_right _ _) (le_max_left _ _))
  have hc2 : (0 : ℝ) < C2 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨K2, N2, e2⟩ := h2 C1 hC1a2 C2 c3 K1 N1 hc2 hc3 e1
  refine ⟨C1, C2, c3, hc1, hc2, hc3, max (max K1 K2) K3, max (max N1 N2) N3, ?_⟩
  intro N A α lam a q hN hlo hhi hcond hq
  have hL : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hA : 0 ≤ A := le_trans (by positivity) hlo
  have hX : 0 ≤ A * Real.log N ^ (-B) := mul_nonneg hA (Real.rpow_nonneg hL _)
  have key : ∀ K', K' ≤ max (max K1 K2) K3 →
      K' * A * Real.log N ^ (-B) ≤ max (max K1 K2) K3 * A * Real.log N ^ (-B) := by
    intro K' hK'
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right hK' hX
  have hN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N3 ≤ N := le_trans (le_max_right _ _) hN
  rcases le_total A ((N : ℝ) ^ (2 / 3 : ℝ)) with h | h
  · exact le_trans (e1 N A α lam a q hN1 hlo h hcond hq)
      (key _ (le_trans (le_max_left _ _) (le_max_left _ _)))
  · rcases le_total A ((N : ℝ) / Real.log N) with h' | h'
    · exact le_trans (e2 N A α lam a q hN2 h h' hcond hq)
        (key _ (le_trans (le_max_right _ _) (le_max_left _ _)))
    · exact le_trans (e3 N A α lam a q hN3 h' hhi hcond hq) (key _ (le_max_right _ _))

/-- Theorem 2 assembled from the LEAF chain with the corrected middle reduction in place of
`middle_reduction_leaf`. Its axioms include `sorryAx` through the LEAFs. -/
theorem theorem2_from_leaves_large : Theorem2 :=
  theorem2_of_ranges_large
    (smallRange_of_wellKnown_eq31 wellKnown_leaf
      (eq31_of_eq38_leaf (eq38_of_eq311_eq312_leaf eq311_leaf eq312_leaf)))
    middleReductionLarge_of_leaves large_range_leaf

end

end LeanLab.Zhan1991
