/-
P0068 Zhan 1991, the mean value LEAF `mv_FJ_311_leaf_S9` of SPLIT_prop3_311_S9.lean, page 268,
lines 2 and 3 of the proof of Proposition 3, split into three cited LEAFs.
Burst 20261124, session S9, unit B-extra-2. Source: papers/P0068.pdf, journal pages 266 and 268,
pdf pages 8 and 10, read from the page images. AI-written Lean code, Claude. Checked only by the
Lean kernel. Binary Goldbach is OPEN.

Page 268: `F_i(s, χ) = Π_{j ∈ J_i} f_j(s, χ) = Σ_{n ≤ M_i} b_i(n) χ(n) n^{-s}`, `b_i(n) ≪ d₂₀(n)`;
"By Lemma 6 and (3.13)" `Σ_χ ∫ |F_i|² ≪ Σ_{n ≤ M_i} (qH + n) b_i²(n) n⁻¹ ≪ (qH + M_i) L^{c₀}`.
Page 266, (3.13): `Σ_{n≤x} d_k²(n) ≪ x (log x)^{c_k}`, `Σ_{n≤x} d_k²(n)/n ≪ (log x)^{c_k}`, `k ≥ 1`.
1. `eq313_sum_leaf_S9`, `eq313_recip_leaf_S9`: LEAFs, the two estimates (3.13).
2. `FJ_poly_leaf_S9`: LEAF, multiplying out `F_J` into one Dirichlet polynomial.
3. `mv_poly_lemma6_S9`: PROVED from `Lemma6`, the moment of a Dirichlet polynomial over `χ ≠ χ₀`.
4. `coeff_sum_bound_S9`: PROVED, the coefficient step.
5. `mv_FJ_of_leaves_S9`: PROVED from `Lemma6` and the LEAFs, the statement of `mv_FJ_311_leaf_S9`;
   `mv_FJ_split_S9` wires in `zhan_lemma6_split` of SPLIT_lemma6_1122d.lean.
-/
import LeanLab.Zhan1991.Cauchy311Proof_S9
import LeanLab.Zhan1991.SPLIT_lemma6_1122d
import LeanLab.Perelli1996.Divisor103

namespace LeanLab.Zhan1991
open Finset Real

noncomputable section

/-- `d_k(n)`, the number of ordered factorizations of `n` into `k` positive factors, of the
well-known estimates (3.13), page 266, written as the Dirichlet power `ζ^k`. -/
def dk313 (k : ℕ) : ArithmeticFunction ℕ := (ArithmeticFunction.zeta : ArithmeticFunction ℕ) ^ k

/-- LEAF: page 266, display (3.13), first estimate, cited as well known:
`Σ_{n≤x} d_k²(n) ≪ x (log x)^{c_k}` for `k ≥ 1`, here for `x ≥ 2`. Class MEDIUM. -/
theorem eq313_sum_leaf_S9 (k : ℕ) (hk : 1 ≤ k) : ∃ (c : ℕ) (K : ℝ), ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((dk313 k n : ℕ) : ℝ) ^ 2 ≤ K * x * Real.log x ^ c := by
  obtain ⟨C, hC, hB⟩ := LeanLab.Perelli1996.Divisor103.divisorSecondMoment k hk
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A : ℝ := 1 + 1 / Real.log 2 with hA
  refine ⟨k ^ 2 - 1, C * A ^ (k ^ 2 - 1), ?_⟩
  have hcast : ∀ n : ℕ, ((dk313 k n : ℕ) : ℝ) =
      ((LeanLab.Perelli1996.Section2.divisorCount k n : ℕ) : ℝ) := by
    intro n
    rfl
  intro x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlogex : Real.log (Real.exp 1 * x) = 1 + Real.log x := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (ne_of_gt hx0), Real.log_exp]
  have hkey : 1 + Real.log x ≤ A * Real.log x := by
    have h1 : (1 : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    have h2 : (1 + 1 / Real.log 2) * Real.log x = Real.log x + Real.log x / Real.log 2 := by
      field_simp
    rw [hA, h2]
    linarith
  have hmain : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((LeanLab.Perelli1996.Section2.divisorCount k n : ℕ) : ℝ) ^ 2)
      ≤ C * x * Real.log (Real.exp 1 * x) ^ (k ^ 2 - 1) := hB x hx
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((dk313 k n : ℕ) : ℝ) ^ 2
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((LeanLab.Perelli1996.Section2.divisorCount k n : ℕ) : ℝ) ^ 2 :=
        Finset.sum_congr rfl (fun n _ => by rw [hcast n])
    _ ≤ C * x * Real.log (Real.exp 1 * x) ^ (k ^ 2 - 1) := hmain
    _ = C * x * (1 + Real.log x) ^ (k ^ 2 - 1) := by rw [hlogex]
    _ ≤ C * x * (A * Real.log x) ^ (k ^ 2 - 1) := by
        have h0 : 0 ≤ C * x := le_of_lt (mul_pos hC hx0)
        have h1 : 0 ≤ 1 + Real.log x := by linarith
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1 hkey _) h0
    _ = C * A ^ (k ^ 2 - 1) * x * Real.log x ^ (k ^ 2 - 1) := by
        rw [mul_pow]
        ring

/-- LEAF: page 266, display (3.13), second estimate, cited as well known:
`Σ_{n≤x} d_k²(n) n⁻¹ ≪ (log x)^{c_k}` for `k ≥ 1`, here for `x ≥ 2`. Class MEDIUM. -/
theorem eq313_recip_leaf_S9 (k : ℕ) (hk : 1 ≤ k) : ∃ (c : ℕ) (K : ℝ), ∀ x : ℝ, 2 ≤ x →
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((dk313 k n : ℕ) : ℝ) ^ 2 / n ≤ K * Real.log x ^ c := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set A : ℝ := 1 + 1 / Real.log 2 with hA
  refine ⟨k ^ 2, A ^ (k ^ 2), ?_⟩
  intro x hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hkey : 1 + Real.log x ≤ A * Real.log x := by
    have h1 : (1 : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    have h2 : (1 + 1 / Real.log 2) * Real.log x = Real.log x + Real.log x / Real.log 2 := by
      field_simp
    rw [hA, h2]
    linarith
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hN2' : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by linarith
  have hlogN : Real.log 2 ≤ Real.log (⌊x⌋₊ : ℝ) := Real.log_le_log (by norm_num) hN2'
  have hNle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hcast : ∀ n : ℕ, ((dk313 k n : ℕ) : ℝ) =
      ((LeanLab.Perelli1996.Section2.divisorCount k n : ℕ) : ℝ) := by
    intro n
    rfl
  have hstep1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((dk313 k n : ℕ) : ℝ) ^ 2 / n)
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((LeanLab.Perelli1996.Section2.divisorCount (k ^ 2) n : ℕ) : ℝ) / n := by
    apply Finset.sum_le_sum
    intro n hn
    have hn0 : (0 : ℝ) < n := by
      have h1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      exact_mod_cast h1
    have hle : ((dk313 k n : ℕ) : ℝ) ^ 2 ≤
        ((LeanLab.Perelli1996.Section2.divisorCount (k ^ 2) n : ℕ) : ℝ) := by
      have h := LeanLab.Perelli1996.Divisor103.divisorCount_sq_le k n
      have h1 : ((LeanLab.Perelli1996.Section2.divisorCount k n : ℕ) : ℝ) ^ 2 ≤
          ((LeanLab.Perelli1996.Section2.divisorCount (k ^ 2) n : ℕ) : ℝ) := by
        exact_mod_cast h
      rw [hcast n]
      exact h1
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hwv : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
        ((LeanLab.Perelli1996.Section2.divisorCount (k ^ 2) n : ℕ) : ℝ) / n)
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (LeanLab.Perelli1996.Divisor103.weightedDivisor (k ^ 2)) n := by
    rw [show Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ from by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_Ioc]
      omega]
    apply Finset.sum_congr rfl
    intro n _
    rfl
  have hharm : (0 : ℝ) ≤ (harmonic ⌊x⌋₊ : ℝ) := by
    have hh : (0 : ℚ) < harmonic ⌊x⌋₊ := harmonic_pos (by omega)
    have h2 : (0 : ℝ) < ((harmonic ⌊x⌋₊ : ℚ) : ℝ) := by exact_mod_cast hh
    linarith
  calc ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ((dk313 k n : ℕ) : ℝ) ^ 2 / n
      ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          ((LeanLab.Perelli1996.Section2.divisorCount (k ^ 2) n : ℕ) : ℝ) / n := hstep1
    _ = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          (LeanLab.Perelli1996.Divisor103.weightedDivisor (k ^ 2)) n := hwv
    _ ≤ (harmonic ⌊x⌋₊ : ℝ) ^ (k ^ 2) :=
        LeanLab.Perelli1996.Divisor103.weightedDivisor_sum_le (k ^ 2) ⌊x⌋₊
    _ ≤ (1 + Real.log ⌊x⌋₊) ^ (k ^ 2) :=
        pow_le_pow_left₀ hharm (harmonic_le_one_add_log ⌊x⌋₊) _
    _ ≤ (1 + Real.log x) ^ (k ^ 2) := by
        apply pow_le_pow_left₀ (by linarith)
        have h : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x := Real.log_le_log hN0 hNle
        linarith
    _ ≤ (A * Real.log x) ^ (k ^ 2) := pow_le_pow_left₀ (by linarith) hkey _
    _ = A ^ (k ^ 2) * Real.log x ^ (k ^ 2) := mul_pow _ _ _

/-! ### Private helpers for `FJ_poly_leaf_S9`: the Dirichlet polynomial of `F_J` -/

/-- The members of the dyadic range `I_j = (N_j, 2N_j]` are positive. -/
private theorem mvFJ_mem_dyad {x : ℝ} {n : ℕ} (h : n ∈ dyad x) : 1 ≤ n ∧ n ≤ ⌊2 * x⌋₊ := by
  simp only [dyad, Finset.mem_filter, Finset.mem_Icc] at h
  exact h.1

/-- `(Π f_i)^z = Π f_i^z` for natural numbers `f_i`. -/
private theorem mvFJ_natCast_prod_cpow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, f i : ℕ) : ℂ) ^ z = ∏ i ∈ s, ((f i : ℕ) : ℂ) ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]

/-- A product over `univ.attach` is a product over the index type. -/
private theorem mvFJ_prod_attach_univ {k : ℕ} {M : Type*} [CommMonoid M]
    (p : ∀ x ∈ (Finset.univ : Finset (Fin k)), M) :
    ∏ x ∈ (Finset.univ : Finset (Fin k)).attach, p x x.2
      = ∏ i : Fin k, p i (Finset.mem_univ i) := by
  rw [Finset.prod_attach (f := fun x => p x (Finset.mem_univ x))]

/-- `Π_{i : Fin (k+1)} (if (i = 0 ∧ c) then L else 1) = (if c then L else 1)`. -/
private theorem mvFJ_prod_indicator (k : ℕ) (L : ℝ) (c : Prop) [Decidable c] :
    ∏ i : Fin (k + 1), (if (i.val = 0 ∧ c) then L else 1) = if c then L else 1 := by
  rw [Fin.prod_univ_succ]
  have h1 : ∀ i : Fin k, (if ((i.succ : Fin (k+1)).val = 0 ∧ c) then L else 1) = 1 := by
    intro i; simp
  simp [h1]

/-- A product of finite Dirichlet series with a character, over positive `n ≤ B i`, is the
Dirichlet series with the convolved coefficients, page 268 second line. -/
private theorem mvFJ_prod_dirpoly {ι : Type*} [DecidableEq ι] {q : ℕ} (s : Finset ι)
    (t : ι → Finset ℕ) (B : ι → ℕ) (ht : ∀ i, ∀ n ∈ t i, 1 ≤ n ∧ n ≤ B i)
    (c : ι → ℕ → ℂ) (χ : DirichletCharacter ℂ q) (z : ℂ) :
    ∏ i ∈ s, ∑ n ∈ t i, c i n * χ n * (n : ℂ) ^ (-z)
      = ∑ m ∈ Finset.Icc 1 (∏ i ∈ s, B i),
          (∑ p ∈ (s.pi t).filter (fun p => ∏ x ∈ s.attach, p x x.2 = m),
            ∏ x ∈ s.attach, c x (p x x.2)) * χ m * (m : ℂ) ^ (-z) := by
  rw [Finset.prod_sum]
  have hmap : ∀ p ∈ s.pi t, (∏ x ∈ s.attach, p x x.2) ∈ Finset.Icc 1 (∏ i ∈ s, B i) := by
    intro p hp
    rw [Finset.mem_pi] at hp
    rw [Finset.mem_Icc]
    constructor
    · exact Finset.one_le_prod' (fun x _ => (ht x (p x x.2) (hp x x.2)).1)
    · rw [← Finset.prod_attach s B]
      exact Finset.prod_le_prod' (fun x _ => (ht x (p x x.2) (hp x x.2)).2)
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hpm := (Finset.mem_filter.mp hp).2
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hpm, mvFJ_natCast_prod_cpow,
    Nat.cast_prod, map_prod]

/-- Products of nonnegative reals are monotone in each factor. -/
private theorem mvFJ_prod_le_real {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (h a (Finset.mem_insert_self a s))
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => h i (Finset.mem_insert_of_mem hi))) hfs hga

/-- `aj 1 n = log n`. -/
private theorem mvFJ_aj_one (n : ℕ) : aj 1 n = (Real.log n : ℂ) := by
  simp [aj]

/-- `aj j n = 1` for `1 < j ≤ 10`. -/
private theorem mvFJ_aj_mid {j : ℕ} (h1 : j ≠ 1) (h10 : j ≤ 10) (n : ℕ) : aj j n = 1 := by
  simp [aj, h1, h10]

/-- `aj j n = μ n` for `j > 10`. -/
private theorem mvFJ_aj_mu {j : ℕ} (h : ¬ j ≤ 10) (n : ℕ) :
    aj j n = ((ArithmeticFunction.moebius n : ℤ) : ℂ) := by
  have h1 : j ≠ 1 := by omega
  simp [aj, h1, h]

/-- Pointwise weight bound along a tuple: only the factor `j = 0` carries a logarithm. -/
private theorem mvFJ_norm_W_le (J : Finset (Fin 20)) (W : Fin 20 → ℕ → ℂ)
    (hW : ∀ j n, W j n = if j ∈ J then aj (j.val + 1) n else 1)
    (m : ℕ) (hm : 1 ≤ m) (p : ∀ i ∈ (Finset.univ : Finset (Fin 20)), ℕ)
    (hp1 : ∀ i, 1 ≤ p i (Finset.mem_univ i))
    (hpm : ∀ i, p i (Finset.mem_univ i) ≤ m) :
    ∀ i, ‖W i (p i (Finset.mem_univ i))‖ ≤ if (i.val = 0 ∧ i ∈ J) then Real.log m else 1 := by
  intro i
  by_cases hiJ : i ∈ J
  · rw [hW i, if_pos hiJ]
    by_cases hi0 : i.val = 0
    · rw [if_pos ⟨hi0, hiJ⟩]
      have hi1 : i.val + 1 = 1 := by omega
      have hn1 : 1 ≤ p i (Finset.mem_univ i) := hp1 i
      have hn1r : (1 : ℝ) ≤ (p i (Finset.mem_univ i) : ℝ) := by exact_mod_cast hn1
      have hn0 : (0 : ℝ) < (p i (Finset.mem_univ i) : ℝ) := by linarith
      have hle : (p i (Finset.mem_univ i) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpm i
      rw [hi1, mvFJ_aj_one]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hn1r)]
      exact Real.log_le_log hn0 hle
    · rw [if_neg (fun h => hi0 h.1)]
      by_cases hi10 : i.val + 1 ≤ 10
      · rw [mvFJ_aj_mid (by omega) hi10, norm_one]
      · rw [mvFJ_aj_mu (by omega), Complex.norm_intCast]
        have := ArithmeticFunction.abs_moebius_le_one (n := p i (Finset.mem_univ i))
        have h2 : ((|ArithmeticFunction.moebius (p i (Finset.mem_univ i))| : ℤ) : ℝ) ≤ 1 := by
          exact_mod_cast this
        simpa using h2
  · rw [hW i, if_neg hiJ, if_neg (fun h => hiJ h.2), norm_one]

/-- The norm of the coefficient of a tuple of product `m` is at most `1 + log m`. -/
private theorem mvFJ_norm_prod_W (J : Finset (Fin 20)) (W : Fin 20 → ℕ → ℂ)
    (hW : ∀ j n, W j n = if j ∈ J then aj (j.val + 1) n else 1)
    (m : ℕ) (hm : 1 ≤ m) (p : ∀ i ∈ (Finset.univ : Finset (Fin 20)), ℕ)
    (hp1 : ∀ i, 1 ≤ p i (Finset.mem_univ i))
    (hpm : ∀ i, p i (Finset.mem_univ i) ≤ m) :
    ‖∏ i : Fin 20, W i (p i (Finset.mem_univ i))‖ ≤ 1 + Real.log m := by
  have hpt := mvFJ_norm_W_le J W hW m hm p hp1 hpm
  have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  calc ‖∏ i : Fin 20, W i (p i (Finset.mem_univ i))‖
      = ∏ i : Fin 20, ‖W i (p i (Finset.mem_univ i))‖ := norm_prod _ _
    _ ≤ ∏ i : Fin 20, (if (i.val = 0 ∧ i ∈ J) then Real.log m else 1) :=
        mvFJ_prod_le_real _ (fun i _ => norm_nonneg _) (fun i _ => hpt i)
    _ = (if (0 : Fin 20) ∈ J then Real.log m else 1) := mvFJ_prod_indicator 19 (Real.log m) _
    _ ≤ 1 + Real.log m := by
        by_cases h0 : (0 : Fin 20) ∈ J
        · rw [if_pos h0]; linarith
        · rw [if_neg h0]; linarith

/-- `d_k(0) = 0` for `k ≥ 1`. -/
private theorem mvFJ_dk313_zero (k : ℕ) (hk : 1 ≤ k) : dk313 k 0 = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [dk313, pow_succ, ArithmeticFunction.mul_zeta_apply, Nat.divisors_zero,
      Finset.sum_empty]

/-- At most `d_k(m)` tuples of members of sets of positive integers have product `m`. -/
private theorem mvFJ_card_le_dk (k : ℕ) : ∀ (m : ℕ) (T : Fin k → Finset ℕ),
    (∀ j, ∀ n ∈ T j, 1 ≤ n) →
    (((Finset.univ : Finset (Fin k)).pi T).filter
      (fun p => ∏ i : Fin k, p i (Finset.mem_univ i) = m)).card ≤ dk313 k m := by
  induction k with
  | zero =>
    intro m T hT
    have hdk : dk313 0 m = if m = 1 then 1 else 0 := by
      simp [dk313, ArithmeticFunction.one_apply]
    have hprod1 : ∀ p : ∀ x ∈ (Finset.univ : Finset (Fin 0)), ℕ,
        ∏ i : Fin 0, p i (Finset.mem_univ i) = 1 := by intro p; simp
    by_cases hm : m = 1
    · rw [hdk, if_pos hm]
      refine le_trans (Finset.card_filter_le _ _) ?_
      rw [show (Finset.univ : Finset (Fin 0)) = ∅ from rfl, Finset.pi_empty]
      simp
    · rw [hdk, if_neg hm]
      have hempty : (((Finset.univ : Finset (Fin 0)).pi T).filter
          (fun p => ∏ i : Fin 0, p i (Finset.mem_univ i) = m)) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p _
        rw [hprod1 p]
        exact fun h => hm h.symm
      rw [hempty]
      simp
  | succ k ih =>
    intro m T hT
    set F : Finset (∀ x ∈ (Finset.univ : Finset (Fin (k+1))), ℕ) :=
      ((Finset.univ : Finset (Fin (k+1))).pi T).filter
        (fun p => ∏ i : Fin (k+1), p i (Finset.mem_univ i) = m) with hF
    have hmem : ∀ p ∈ F, (∀ i, p i (Finset.mem_univ i) ∈ T i) ∧
        ∏ i : Fin (k+1), p i (Finset.mem_univ i) = m ∧ p 0 (Finset.mem_univ 0) ≤ m := by
      intro p hp
      rw [hF, Finset.mem_filter, Finset.mem_pi] at hp
      obtain ⟨hpi, hprod⟩ := hp
      refine ⟨fun i => hpi i (Finset.mem_univ i), hprod, ?_⟩
      have h1 : p 0 (Finset.mem_univ 0) ≤ ∏ i : Fin (k+1), p i (Finset.mem_univ i) :=
        Finset.single_le_prod (fun i _ => hT i _ (hpi i (Finset.mem_univ i))) (Finset.mem_univ 0)
      rw [hprod] at h1
      exact h1
    have hmaps : Set.MapsTo (fun p : (∀ x ∈ (Finset.univ : Finset (Fin (k+1))), ℕ) =>
        p 0 (Finset.mem_univ 0)) (↑F) (↑(Finset.Icc 1 m) : Set ℕ) := by
      intro p hp
      rw [Finset.mem_coe, Finset.mem_Icc]
      obtain ⟨hpi, hprod, hle⟩ := hmem p hp
      exact ⟨hT 0 _ (hpi 0), hle⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hterm : ∀ b ∈ Finset.Icc 1 m,
        (F.filter (fun p => p 0 (Finset.mem_univ 0) = b)).card
          ≤ if b ∣ m then dk313 k (m / b) else 0 := by
      intro b hb
      rw [Finset.mem_Icc] at hb
      by_cases hdvd : b ∣ m
      · rw [if_pos hdvd]
        have hsplit : ∀ p ∈ F, p 0 (Finset.mem_univ 0) *
            (∏ i : Fin k, p i.succ (Finset.mem_univ i.succ)) = m := by
          intro p hp
          have h := (hmem p hp).2.1
          rw [Fin.prod_univ_succ] at h
          exact h
        set φ : (∀ x ∈ (Finset.univ : Finset (Fin (k+1))), ℕ) →
            (∀ x ∈ (Finset.univ : Finset (Fin k)), ℕ) :=
          fun p i _ => p i.succ (Finset.mem_univ i.succ) with hφ
        have hinj : Set.InjOn φ ↑(F.filter (fun p => p 0 (Finset.mem_univ 0) = b)) := by
          intro p hp q hq hpq
          simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
          have hp0 : p 0 (Finset.mem_univ 0) = b := hp.2
          have hq0 : q 0 (Finset.mem_univ 0) = b := hq.2
          have htail : ∀ i : Fin k,
              p i.succ (Finset.mem_univ i.succ) = q i.succ (Finset.mem_univ i.succ) := by
            intro i
            have h2 := congrFun (congrFun hpq i) (Finset.mem_univ i)
            simpa only [hφ] using h2
          funext x hx
          rcases Fin.eq_zero_or_eq_succ x with h | ⟨i, rfl⟩
          · subst h
            rw [hp0, hq0]
          · exact htail i
        have hmap2 : Set.MapsTo φ ↑(F.filter (fun p => p 0 (Finset.mem_univ 0) = b))
            ↑(((Finset.univ : Finset (Fin k)).pi (fun i => T i.succ)).filter
              (fun q => ∏ i : Fin k, q i (Finset.mem_univ i) = m / b)) := by
          intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, hφ] at hp ⊢
          obtain ⟨hpF, hp0⟩ := hp
          obtain ⟨hpi, hprod, hle⟩ := hmem p hpF
          refine ⟨?_, ?_⟩
          · rw [Finset.mem_pi]
            intro i _
            exact hpi i.succ
          · have hs := hsplit p hpF
            have h1 : b * (∏ i : Fin k, p i.succ (Finset.mem_univ i.succ)) = m := by
              rw [← hp0]; exact hs
            exact Nat.eq_div_of_mul_eq_right (by omega) h1
        calc (F.filter (fun p => p 0 (Finset.mem_univ 0) = b)).card
            = ((F.filter (fun p => p 0 (Finset.mem_univ 0) = b)).image φ).card := by
                rw [Finset.card_image_of_injOn hinj]
          _ ≤ _ := Finset.card_le_card (by
                intro q hq
                rw [Finset.mem_image] at hq
                obtain ⟨p, hp, rfl⟩ := hq
                exact hmap2 hp)
          _ ≤ dk313 k (m / b) := ih (m / b) (fun i => T i.succ) (fun i n hn => hT i.succ n hn)
      · rw [if_neg hdvd]
        have hsplit : ∀ p ∈ F, p 0 (Finset.mem_univ 0) *
            (∏ i : Fin k, p i.succ (Finset.mem_univ i.succ)) = m := by
          intro p hp
          have h := (hmem p hp).2.1
          rw [Fin.prod_univ_succ] at h
          exact h
        have hempty : F.filter (fun p => p 0 (Finset.mem_univ 0) = b) = ∅ := by
          apply Finset.filter_false_of_mem
          intro p hp hp0
          have hs := hsplit p hp
          rw [hp0] at hs
          exact hdvd ⟨∏ i : Fin k, p i.succ (Finset.mem_univ i.succ), by rw [hs]⟩
        rw [hempty]
        simp
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_filter]
    have hset : (Finset.Icc 1 m).filter (fun b => b ∣ m) = m.divisors := by
      ext b
      rw [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h1, h2⟩, hd⟩
        exact ⟨hd, by omega⟩
      · rintro ⟨hd, hm0⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm0),
          Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd⟩, hd⟩
    rw [hset]
    have hbij : (∑ b ∈ m.divisors, dk313 k (m / b)) = ∑ d ∈ m.divisors, dk313 k d := by
      refine Finset.sum_bij' (fun b _ => m / b) (fun d _ => m / d) ?_ ?_ ?_ ?_ ?_
      · intro b hb
        exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.1 hb).1,
          (Nat.mem_divisors.1 hb).2⟩
      · intro d hd
        exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.1 hd).1,
          (Nat.mem_divisors.1 hd).2⟩
      · intro b hb
        exact Nat.div_div_self (Nat.mem_divisors.1 hb).1 (Nat.mem_divisors.1 hb).2
      · intro d hd
        exact Nat.div_div_self (Nat.mem_divisors.1 hd).1 (Nat.mem_divisors.1 hd).2
      · intro b hb
        rfl
    rw [hbij]
    have hstep : dk313 (k+1) m = ∑ d ∈ m.divisors, dk313 k d := by
      simp only [dk313, pow_succ, ArithmeticFunction.mul_zeta_apply]
    rw [hstep]

/-- LEAF: page 268, the display `F_i(s, χ) = Π_{j ∈ J_i} f_j(s, χ) = Σ_{n ≤ M_i} b_i(n) χ(n) n^{-s}`
with `b_i(n) ≪ d₂₀(n)`: multiplying out the Dirichlet polynomials `f_j` of (3.6), `j ∈ J`, gives
one Dirichlet polynomial supported on `n ≤ 2^{|J|} Π_{j ∈ J} N_j`, with coefficients
independent of `χ` and `s` and at most `d₂₀(n) (1 + log n)`; the factor `1 + log n` comes from
`a₁(n) = log n` and is the `L` of the proof. Class MEDIUM. -/
theorem FJ_poly_leaf_S9_dup (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)) :
    ∃ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ (dk313 20 n : ℝ) * (1 + Real.log n)) ∧
      ∀ X : ℕ, (2 : ℝ) ^ J.card * ∏ j ∈ J, Nv j ≤ X →
        ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
          FJ311 Nv J χ s = ∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-s) := by
  classical
  set T : Fin 20 → Finset ℕ := fun j => if j ∈ J then dyad (Nv j) else {1} with hT
  set W : Fin 20 → ℕ → ℂ := fun j n => if j ∈ J then aj (j.val + 1) n else 1 with hW
  set Bc : Fin 20 → ℕ := fun j => if j ∈ J then ⌊2 * Nv j⌋₊ else 1 with hBc
  set bFJ : ℕ → ℂ := fun m =>
      ∑ p ∈ ((Finset.univ : Finset (Fin 20)).pi T).filter
        (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m),
        ∏ i : Fin 20, W i (p i (Finset.mem_univ i)) with hbFJ
  have hWdef : ∀ j n, W j n = if j ∈ J then aj (j.val + 1) n else 1 := by
    intro j n; rw [hW]
  have hT1 : ∀ j, ∀ n ∈ T j, 1 ≤ n := by
    intro j n hn
    by_cases hj : j ∈ J
    · rw [hT] at hn
      simp only [if_pos hj] at hn
      exact (mvFJ_mem_dyad hn).1
    · rw [hT] at hn
      simp only [if_neg hj, Finset.mem_singleton] at hn
      omega
  have hTle : ∀ j, ∀ n ∈ T j, n ≤ Bc j := by
    intro j n hn
    by_cases hj : j ∈ J
    · rw [hT] at hn
      simp only [if_pos hj] at hn
      rw [hBc]
      simp only [if_pos hj]
      exact (mvFJ_mem_dyad hn).2
    · rw [hT] at hn
      simp only [if_neg hj, Finset.mem_singleton] at hn
      rw [hBc]
      simp only [if_neg hj]
      omega
  refine ⟨bFJ, ?hbound, ?hid⟩
  · intro m
    by_cases hm0 : m = 0
    · rw [hm0]
      have hempty : ((Finset.univ : Finset (Fin 20)).pi T).filter
          (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = 0) = ∅ := by
        apply Finset.filter_false_of_mem
        intro p hp
        rw [Finset.mem_pi] at hp
        have h1 : 1 ≤ ∏ i : Fin 20, p i (Finset.mem_univ i) :=
          Finset.one_le_prod' (fun i _ => hT1 i _ (hp i (Finset.mem_univ i)))
        intro hcon
        rw [hcon] at h1
        omega
      have hb0 : bFJ 0 = 0 := by
        simp only [hbFJ, hempty, Finset.sum_empty]
      rw [hb0, mvFJ_dk313_zero 20 (by norm_num)]
      simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 hm0
      have hcard := mvFJ_card_le_dk 20 m T hT1
      have hlog0 : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm1)
      calc ‖bFJ m‖ ≤ ∑ p ∈ ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m),
              ‖∏ i : Fin 20, W i (p i (Finset.mem_univ i))‖ := by
            rw [hbFJ]
            exact norm_sum_le _ _
        _ ≤ ∑ p ∈ ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m), (1 + Real.log m) := by
            apply Finset.sum_le_sum
            intro p hp
            rw [Finset.mem_filter, Finset.mem_pi] at hp
            obtain ⟨hpi, hprod⟩ := hp
            refine mvFJ_norm_prod_W J W hWdef m hm1 p ?_ ?_
            · intro i
              exact hT1 i _ (hpi i (Finset.mem_univ i))
            · intro i
              have h1 : p i (Finset.mem_univ i) ≤ ∏ j : Fin 20, p j (Finset.mem_univ j) :=
                Finset.single_le_prod (fun j _ => hT1 j _ (hpi j (Finset.mem_univ j)))
                  (Finset.mem_univ i)
              rw [hprod] at h1
              exact h1
        _ = ((((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m)).card : ℝ) *
              (1 + Real.log m) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (dk313 20 m : ℝ) * (1 + Real.log m) := by
            have hc : ((((Finset.univ : Finset (Fin 20)).pi T).filter
                (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m)).card : ℝ)
                ≤ (dk313 20 m : ℝ) := by exact_mod_cast hcard
            have hpos : (0 : ℝ) ≤ 1 + Real.log m := by linarith
            exact mul_le_mul_of_nonneg_right hc hpos
  · intro X hX q χ s
    by_cases hneg : ∃ j ∈ J, Nv j < 0
    · obtain ⟨j0, hj0J, hj0⟩ := hneg
      have hfl : ⌊2 * Nv j0⌋₊ = 0 := by
        rw [Nat.floor_eq_zero]
        linarith
      have hdyad : dyad (Nv j0) = ∅ := by
        simp [dyad, hfl]
      have hTj0 : T j0 = ∅ := by
        rw [hT]
        simp only [if_pos hj0J]
        exact hdyad
      have hpi0 : ((Finset.univ : Finset (Fin 20)).pi T) = ∅ := by
        rw [Finset.pi_eq_empty]
        exact ⟨j0, Finset.mem_univ j0, hTj0⟩
      have hbzero : ∀ m, bFJ m = 0 := by
        intro m
        rw [hbFJ]
        simp only [hpi0, Finset.filter_empty, Finset.sum_empty]
      have hfj0 : FJ311 Nv J χ s = 0 := by
        unfold FJ311
        rw [Finset.prod_eq_zero_iff]
        exact ⟨j0, hj0J, by unfold fj; rw [hdyad, Finset.sum_empty]⟩
      rw [hfj0]
      have hsum0 : (∑ n ∈ Finset.Icc 1 X, bFJ n * χ n * (n : ℂ) ^ (-s)) = 0 := by
        apply Finset.sum_eq_zero
        intro n _
        rw [hbzero n, zero_mul, zero_mul]
      rw [hsum0]
    · push_neg at hneg
      have hLHS : (∏ j ∈ (Finset.univ : Finset (Fin 20)),
            ∑ n ∈ T j, W j n * χ n * (n : ℂ) ^ (-s)) = FJ311 Nv J χ s := by
        have h1 : (∏ j ∈ (Finset.univ : Finset (Fin 20)),
              ∑ n ∈ T j, W j n * χ n * (n : ℂ) ^ (-s))
            = ∏ j ∈ J, ∑ n ∈ T j, W j n * χ n * (n : ℂ) ^ (-s) :=
          (Finset.prod_subset (Finset.subset_univ J) (fun x _ hxJ => by
            rw [hT, hW]
            simp only [if_neg hxJ]
            simp)).symm
        rw [h1]
        unfold FJ311
        refine Finset.prod_congr rfl (fun j hj => ?_)
        rw [hT, hW]
        simp only [if_pos hj]
        rfl
      have hcoeff : ∀ m, (∑ p ∈ ((Finset.univ : Finset (Fin 20)).pi T).filter
            (fun p => ∏ x ∈ (Finset.univ : Finset (Fin 20)).attach, p x x.2 = m),
            ∏ x ∈ (Finset.univ : Finset (Fin 20)).attach, W x (p x x.2)) = bFJ m := by
        intro m
        rw [hbFJ]
        have hfilter : ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ x ∈ (Finset.univ : Finset (Fin 20)).attach, p x x.2 = m)
            = ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m) := by
          apply Finset.filter_congr
          intro p _
          rw [mvFJ_prod_attach_univ (p := p)]
        rw [hfilter]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        rw [← Finset.prod_attach (f := fun i : Fin 20 => W i (p i (Finset.mem_univ i)))]
      have hdirpoly := mvFJ_prod_dirpoly (s := (Finset.univ : Finset (Fin 20))) T Bc
        (fun i n hn => ⟨hT1 i n hn, hTle i n hn⟩) W χ s
      rw [← hLHS, hdirpoly]
      have hstep1 : (∑ m ∈ Finset.Icc 1 (∏ i ∈ (Finset.univ : Finset (Fin 20)), Bc i),
            (∑ p ∈ ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ x ∈ (Finset.univ : Finset (Fin 20)).attach, p x x.2 = m),
              ∏ x ∈ (Finset.univ : Finset (Fin 20)).attach, W x (p x x.2)) * χ m *
              (m : ℂ) ^ (-s))
          = ∑ m ∈ Finset.Icc 1 (∏ i ∈ (Finset.univ : Finset (Fin 20)), Bc i),
              bFJ m * χ m * (m : ℂ) ^ (-s) :=
        Finset.sum_congr rfl (fun m _ => by rw [hcoeff m])
      rw [hstep1]
      have hMle : (∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j) ≤ X := by
        have hcast : ((∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j : ℕ) : ℝ)
            = ∏ j ∈ (Finset.univ : Finset (Fin 20)), ((Bc j : ℕ) : ℝ) := by
          push_cast
          ring
        have h1 : (∏ j ∈ (Finset.univ : Finset (Fin 20)), ((Bc j : ℕ) : ℝ))
            = ∏ j ∈ J, ((Bc j : ℕ) : ℝ) :=
          (Finset.prod_subset (Finset.subset_univ J) (fun x _ hxJ => by
            rw [hBc]
            simp only [if_neg hxJ]
            norm_num)).symm
        have h2 : (∏ j ∈ J, ((Bc j : ℕ) : ℝ)) ≤ ∏ j ∈ J, (2 * Nv j) := by
          refine mvFJ_prod_le_real J (fun j _ => by positivity) (fun j hj => ?_)
          rw [hBc]
          simp only [if_pos hj]
          exact Nat.floor_le (by linarith [hneg j hj])
        have h3 : (∏ j ∈ J, (2 * Nv j)) = (2 : ℝ) ^ J.card * ∏ j ∈ J, Nv j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
        have h4 : ((∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j : ℕ) : ℝ) ≤ (X : ℝ) := by
          rw [hcast, h1]
          exact le_trans (le_trans h2 (le_of_eq h3)) hX
        exact_mod_cast h4
      have hsub : Finset.Icc 1 (∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j) ⊆
          Finset.Icc 1 X := by
        intro m hm
        rw [Finset.mem_Icc] at hm ⊢
        exact ⟨hm.1, le_trans hm.2 hMle⟩
      have hvan : ∀ m ∈ Finset.Icc 1 X,
          m ∉ Finset.Icc 1 (∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j) →
          bFJ m * χ m * (m : ℂ) ^ (-s) = 0 := by
        intro m hmX hmNot
        rw [Finset.mem_Icc] at hmX hmNot
        have hmM : (∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j) < m := by
          by_contra h
          exact hmNot ⟨hmX.1, not_lt.1 h⟩
        have hb0 : bFJ m = 0 := by
          simp only [hbFJ]
          have hempty : ((Finset.univ : Finset (Fin 20)).pi T).filter
              (fun p => ∏ i : Fin 20, p i (Finset.mem_univ i) = m) = ∅ := by
            apply Finset.filter_false_of_mem
            intro p hp
            rw [Finset.mem_pi] at hp
            have hle : ∏ i : Fin 20, p i (Finset.mem_univ i) ≤
                ∏ j ∈ (Finset.univ : Finset (Fin 20)), Bc j :=
              Finset.prod_le_prod' (fun i _ => hTle i _ (hp i (Finset.mem_univ i)))
            intro hcon
            rw [hcon] at hle
            omega
          rw [hempty, Finset.sum_empty]
        rw [hb0, zero_mul, zero_mul]
      rw [Finset.sum_subset hsub hvan]

/-- PROVED from Lemma 6 of page 262: for a Dirichlet polynomial `Σ_{n ≤ X} b(n) χ(n) n^{-s}`,
`Σ_{χ ≠ χ₀} ∫_{T₁}^{T₁+H} |·|² dt ≪ Σ_{n ≤ X} (qH + n) |b(n)|² n⁻¹` for `H ≥ 1`, the first step
of the display on page 268. -/
theorem mv_poly_lemma6_S9 (h6 : Lemma6) : ∃ K6 : ℝ, 0 ≤ K6 ∧
    ∀ (q : ℕ) [NeZero q] (X : ℕ) (b : ℕ → ℂ) (T1 H : ℝ), 1 ≤ H →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc T1 (T1 + H),
            ‖∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-(1 / 2 + t * Complex.I))‖ ^ 2
        ≤ K6 * ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * H + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹ := by
  obtain ⟨K, hK⟩ := h6
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro q _ X b T1 H hH
  have hcont : ∀ χ : DirichletCharacter ℂ q, Continuous (fun t : ℝ =>
      ‖∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-(1 / 2 + t * Complex.I))‖ ^ 2) := by
    intro χ
    refine Continuous.pow (Continuous.norm ?_) 2
    apply continuous_finsetSum
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hn0))
  have h := hK q 0 X b H T1 (1 / 2) hH
  simp only [zero_add] at h
  have e1 : ∀ t : ℝ, (((1 / 2 : ℝ) : ℂ) + t * Complex.I) = 1 / 2 + t * Complex.I := by
    intro t; push_cast; ring
  have e2 : (-2 * (1 / 2 : ℝ)) = -1 := by norm_num
  simp only [e1, e2, Real.rpow_neg_one] at h
  have hS0 : 0 ≤ ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * H + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹ := by
    apply Finset.sum_nonneg; intro n _; positivity
  calc _ ≤ ∑ χ : DirichletCharacter ℂ q, ∫ t in Set.Ioc T1 (T1 + H),
          ‖∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-(1 / 2 + t * Complex.I))‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => MeasureTheory.integral_nonneg (fun _ => by positivity))
    _ = ∫ t in Set.Ioc T1 (T1 + H), ∑ χ : DirichletCharacter ℂ q,
          ‖∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-(1 / 2 + t * Complex.I))‖ ^ 2 :=
        (MeasureTheory.integral_finsetSum _ (fun χ _ =>
          ((hcont χ).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self)).symm
    _ = ∫ t in T1..(T1 + H), ∑ χ : DirichletCharacter ℂ q,
          ‖∑ n ∈ Finset.Icc 1 X, b n * χ n * (n : ℂ) ^ (-(1 / 2 + t * Complex.I))‖ ^ 2 :=
        (intervalIntegral.integral_of_le (by linarith)).symm
    _ ≤ K * ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * H + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹ := h
    _ ≤ max K 0 * ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * H + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hS0

/-- PROVED, page 268, the coefficient step: if `|b(n)| ≤ d(n) (1 + log n)` then
`Σ_{n ≤ X} (Q + n) |b(n)|² n⁻¹ ≤ (1 + log X)² (Q Σ_{n ≤ X} d(n)² n⁻¹ + Σ_{n ≤ X} d(n)²)`. -/
theorem coeff_sum_bound_S9_dup (X : ℕ) (Q : ℝ) (hQ : 0 ≤ Q) (b : ℕ → ℂ) (d : ℕ → ℝ)
    (hb : ∀ n, ‖b n‖ ≤ d n * (1 + Real.log n)) :
    ∑ n ∈ Finset.Icc 1 X, (Q + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹
      ≤ (1 + Real.log X) ^ 2 * (Q * ∑ n ∈ Finset.Icc 1 X, d n ^ 2 / n +
          ∑ n ∈ Finset.Icc 1 X, d n ^ 2) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast (Finset.mem_Icc.mp hn).2
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlogX : Real.log n ≤ Real.log X := Real.log_le_log (by linarith) hnX
  have hb2 : ‖b n‖ ^ 2 ≤ d n ^ 2 * (1 + Real.log X) ^ 2 := by
    have h1 : ‖b n‖ ≤ |d n| * (1 + Real.log X) :=
      le_trans (hb n) (by
        calc d n * (1 + Real.log n) ≤ |d n| * (1 + Real.log n) :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
          _ ≤ |d n| * (1 + Real.log X) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _))
    calc ‖b n‖ ^ 2 ≤ (|d n| * (1 + Real.log X)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = d n ^ 2 * (1 + Real.log X) ^ 2 := by rw [mul_pow, sq_abs]
  have hn0 : (0 : ℝ) < n := by linarith
  have hinv : 0 ≤ (n : ℝ)⁻¹ := by positivity
  calc (Q + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹
      ≤ (Q + n) * (d n ^ 2 * (1 + Real.log X) ^ 2) * (n : ℝ)⁻¹ := by
        gcongr
    _ = (1 + Real.log X) ^ 2 * (Q * (d n ^ 2 / n) + d n ^ 2) := by
        field_simp

/-- PROVED from Lemma 6 and the three LEAFs: the mean value LEAF `mv_FJ_311_leaf_S9` of
SPLIT_prop3_311_S9.lean, page 268, lines 2 and 3, with `c₇ = c_a + c_b + 2`, where `c_a, c_b` are
the exponents of (3.13) for `k = 20`, and `N₀ = 3`. -/
theorem mv_FJ_of_leaves_S9 (h6 : Lemma6) : ∃ c7 : ℝ, 0 ≤ c7 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)) (T1 H : ℝ),
      N₀ ≤ N → Cond35 N Nv → 1 ≤ H →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc T1 (T1 + H), ‖FJ311 Nv J χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ K * ((q : ℝ) * H + ∏ j ∈ J, Nv j) * Real.log N ^ c7 := by
  obtain ⟨K6, hK6, hMV⟩ := mv_poly_lemma6_S9 h6
  obtain ⟨ca, Ka, hA⟩ := eq313_sum_leaf_S9 20 (by norm_num)
  obtain ⟨cb, Kb, hB⟩ := eq313_recip_leaf_S9 20 (by norm_num)
  set Ka' := max Ka 0 with hKa'
  set Kb' := max Kb 0 with hKb'
  have hKa0 : 0 ≤ Ka' := le_max_right _ _
  have hKb0 : 0 ≤ Kb' := le_max_right _ _
  set A1 : ℝ := Kb' * 31 ^ cb with hA1
  set A2 : ℝ := Ka' * 2 ^ 22 * 31 ^ ca with hA2
  have hA10 : 0 ≤ A1 := by positivity
  have hA20 : 0 ≤ A2 := by positivity
  refine ⟨((ca + cb + 2 : ℕ) : ℝ), by positivity, K6 * 32 ^ 2 * (A1 + A2), 3, ?_⟩
  intro N q _ Nv J T1 H hN hC hH
  have hN3 : (3 : ℝ) ≤ N := hN
  set L := Real.log N with hLdef
  have hL : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  set P := ∏ j ∈ J, Nv j with hPdef
  have hcard : J.card ≤ 20 := by simpa using Finset.card_le_univ J
  have hcardc : Jᶜ.card ≤ 20 := by simpa using Finset.card_le_univ Jᶜ
  have hlow : ∀ I : Finset (Fin 20), I.card ≤ 20 → (1 / 2 : ℝ) ^ 20 ≤ ∏ j ∈ I, Nv j := by
    intro I hI
    calc (1 / 2 : ℝ) ^ 20 ≤ (1 / 2 : ℝ) ^ I.card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hI
      _ = ∏ j ∈ I, (1 / 2 : ℝ) := by rw [Finset.prod_const]
      _ ≤ ∏ j ∈ I, Nv j := by gcongr with j hj; exact hC.1 j
  have hPlow : (1 / 2 : ℝ) ^ 20 ≤ P := hlow J hcard
  have hP0 : 0 < P := lt_of_lt_of_le (by norm_num) hPlow
  have hPN : P ≤ 2 ^ 20 * N := by
    have h1 : P * (1 / 2 : ℝ) ^ 20 ≤ P * ∏ j ∈ Jᶜ, Nv j :=
      mul_le_mul_of_nonneg_left (hlow Jᶜ hcardc) hP0.le
    rw [hPdef, Finset.prod_mul_prod_compl] at h1
    have h2 := le_trans h1 hC.2.2.1
    have : P = P * (1 / 2 : ℝ) ^ 20 * 2 ^ 20 := by ring
    rw [this]
    nlinarith
  have h2c : (2 : ℝ) ^ J.card * P ≤ 2 ^ 20 * P :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard) hP0.le
  set X : ℕ := max ⌈(2 : ℝ) ^ J.card * P⌉₊ 2 with hXdef
  have hXcast : (X : ℝ) = max (⌈(2 : ℝ) ^ J.card * P⌉₊ : ℝ) 2 := by
    rw [hXdef, Nat.cast_max]; norm_num
  have hX1 : (2 : ℝ) ^ J.card * P ≤ X := by
    rw [hXcast]; exact le_trans (Nat.le_ceil _) (le_max_left _ _)
  have hX2 : (2 : ℝ) ≤ X := by rw [hXcast]; exact le_max_right _ _
  have hX3 : (X : ℝ) ≤ 2 ^ 22 * P := by
    rw [hXcast]
    have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 ^ J.card * P by positivity)
    apply max_le
    · nlinarith
    · nlinarith
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogX : Real.log X ≤ 31 * L := by
    have h1 : (X : ℝ) ≤ 2 ^ 42 * N := by nlinarith
    have h2 : Real.log X ≤ Real.log (2 ^ 42 * N) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h2
    have := Real.log_two_lt_d9
    push_cast at h2
    linarith
  obtain ⟨b, hb, hF⟩ := FJ_poly_leaf_S9_dup Nv J
  simp only [hF X hX1 q]
  refine le_trans (hMV q X b T1 H hH) ?_
  have hQ : 0 ≤ (q : ℝ) * H := by positivity
  have hcs := coeff_sum_bound_S9_dup X ((q : ℝ) * H) hQ b (fun n => (dk313 20 n : ℝ)) hb
  have hAs := hA X hX2
  have hBs := hB X hX2
  rw [Nat.floor_natCast] at hAs hBs
  have hSa : ∑ n ∈ Finset.Icc 1 X, ((dk313 20 n : ℕ) : ℝ) ^ 2
      ≤ Ka' * 2 ^ 22 * P * (31 ^ ca * L ^ ca) := by
    refine le_trans hAs ?_
    calc Ka * X * Real.log X ^ ca ≤ Ka' * X * Real.log X ^ ca := by
          gcongr; exact le_max_left _ _
      _ ≤ Ka' * (2 ^ 22 * P) * (31 * L) ^ ca := by gcongr
      _ = Ka' * 2 ^ 22 * P * (31 ^ ca * L ^ ca) := by rw [mul_pow]; ring
  have hSb : ∑ n ∈ Finset.Icc 1 X, ((dk313 20 n : ℕ) : ℝ) ^ 2 / n ≤ Kb' * (31 ^ cb * L ^ cb) := by
    refine le_trans hBs ?_
    calc Kb * Real.log X ^ cb ≤ Kb' * Real.log X ^ cb := by
          gcongr; exact le_max_left _ _
      _ ≤ Kb' * (31 * L) ^ cb := by gcongr
      _ = Kb' * (31 ^ cb * L ^ cb) := by rw [mul_pow]
  set u := L ^ (ca + cb) with hu
  have hua : L ^ ca ≤ u := pow_le_pow_right₀ hL (by omega)
  have hub : L ^ cb ≤ u := pow_le_pow_right₀ hL (by omega)
  have hlog1 : (1 + Real.log X) ^ 2 ≤ 32 ^ 2 * L ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hLc : L ^ (((ca + cb + 2 : ℕ) : ℝ)) = L ^ 2 * u := by
    rw [Real.rpow_natCast, hu, ← pow_add]; ring_nf
  rw [hLc]
  have hinner : (q : ℝ) * H * ∑ n ∈ Finset.Icc 1 X, ((dk313 20 n : ℕ) : ℝ) ^ 2 / n +
      ∑ n ∈ Finset.Icc 1 X, ((dk313 20 n : ℕ) : ℝ) ^ 2 ≤ (A1 + A2) * ((q : ℝ) * H + P) * u := by
    have e1 : (q : ℝ) * H * ∑ n ∈ Finset.Icc 1 X, ((dk313 20 n : ℕ) : ℝ) ^ 2 / n
        ≤ (q : ℝ) * H * (A1 * u) := by
      refine mul_le_mul_of_nonneg_left (le_trans hSb ?_) hQ
      rw [hA1, mul_assoc]; gcongr
    have e2 : ∑ n ∈ Finset.Icc 1 X, ((dk313 20 n : ℕ) : ℝ) ^ 2 ≤ A2 * P * u := by
      refine le_trans hSa ?_
      rw [hA2]
      calc Ka' * 2 ^ 22 * P * (31 ^ ca * L ^ ca) = Ka' * 2 ^ 22 * 31 ^ ca * P * L ^ ca := by ring
        _ ≤ Ka' * 2 ^ 22 * 31 ^ ca * P * u := by gcongr
    have hu0 : 0 ≤ u := by positivity
    have e3 : 0 ≤ A1 * P * u := by positivity
    have e4 : 0 ≤ A2 * ((q : ℝ) * H) * u := by positivity
    nlinarith
  have hin0 : 0 ≤ (q : ℝ) * H * ∑ n ∈ Finset.Icc 1 X, ((dk313 20 n : ℕ) : ℝ) ^ 2 / n +
      ∑ n ∈ Finset.Icc 1 X, ((dk313 20 n : ℕ) : ℝ) ^ 2 := by
    apply add_nonneg
    · apply mul_nonneg hQ; apply Finset.sum_nonneg; intro n _; positivity
    · apply Finset.sum_nonneg; intro n _; positivity
  calc K6 * ∑ n ∈ Finset.Icc 1 X, ((q : ℝ) * H + n) * ‖b n‖ ^ 2 * (n : ℝ)⁻¹
      ≤ K6 * ((1 + Real.log X) ^ 2 *
          ((q : ℝ) * H * ∑ n ∈ Finset.Icc 1 X, ((dk313 20 n : ℕ) : ℝ) ^ 2 / n +
            ∑ n ∈ Finset.Icc 1 X, ((dk313 20 n : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hK6
    _ ≤ K6 * ((32 ^ 2 * L ^ 2) * ((A1 + A2) * ((q : ℝ) * H + P) * u)) := by
        gcongr
    _ = K6 * 32 ^ 2 * (A1 + A2) * ((q : ℝ) * H + P) * (L ^ 2 * u) := by ring

/-- PROVED from the three LEAFs above and the Lemma 6 split of SPLIT_lemma6_1122d.lean: the
statement of `mv_FJ_311_leaf_S9`. -/
theorem mv_FJ_split_S9 : ∃ c7 : ℝ, 0 ≤ c7 ∧ ∃ K N₀ : ℝ,
    ∀ (N : ℕ) (q : ℕ) [NeZero q] (Nv : Fin 20 → ℝ) (J : Finset (Fin 20)) (T1 H : ℝ),
      N₀ ≤ N → Cond35 N Nv → 1 ≤ H →
      ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
          ∫ t in Set.Ioc T1 (T1 + H), ‖FJ311 Nv J χ (1 / 2 + t * Complex.I)‖ ^ 2
        ≤ K * ((q : ℝ) * H + ∏ j ∈ J, Nv j) * Real.log N ^ c7 :=
  mv_FJ_of_leaves_S9 zhan_lemma6_split

end

end LeanLab.Zhan1991

#print axioms LeanLab.Zhan1991.mv_poly_lemma6_S9
#print axioms LeanLab.Zhan1991.coeff_sum_bound_S9_dup
#print axioms LeanLab.Zhan1991.mv_FJ_of_leaves_S9
#print axioms LeanLab.Zhan1991.mv_FJ_split_S9
