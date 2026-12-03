/-
Unconditional proof of `leaf_analytic_large` (`10 ^ 200 ≤ N → TwoAlmostPrimes 40 N`)
via:
1. Tightened Mertens first theorem lower bound `log n - 2 ≤ C n` and Abel summation block bound
   `Σ_{y < p ≤ w} 1/p ≤ log (log w / log y) + 2 / log y` for `1000 ≤ y ≤ w`.
2. Range A (`10 ^ 200 ≤ N`, `Real.log N ≤ 4500`): `Σ_{p ≤ N} 1/(p - 1) ≤ 10`, closing via the
   first-moment argument `twoAlmostPrimes_of_inv_pred_sum`.
3. Range B (`4500 ≤ Real.log N`): Brun's dyadic-block combinatorial sieve
   (`LeanLab.PNTSieve.Bonferroni.blocks_main_rel`) with CRT remainders (`DDNathanson`),
   giving `SiftedExists N (N ^ (1 / 20 : ℝ))` and hence `TwoAlmostPrimes 40 N`.

AI wrote this Lean code. Binary Goldbach is open.
-/
import LeanLab.AlmostPrimes.DDNathanson
import LeanLab.PNTSieve.BrunBlocksRel
import LeanLab.PNTSieve.MertensLower
import LeanLab.PNTSieve.MertensProduct

namespace LeanLab.AlmostPrimes.AnalyticLargeBrun

open Finset Real
open LeanLab.AlmostPrimes LeanLab.AlmostPrimes.Campbell2026
open LeanLab.PNTSieve LeanLab.PNTSieve.Bonferroni LeanLab.PNTSieve.Mertens

/-! ### Section 1: Tightened Mertens lower bound and block reciprocal-prime sum -/

private lemma log_two_lt : Real.log 2 ≤ 0.6932 := by
  linarith [Real.log_two_lt_d9]

private lemma log_le_pow2_add {p : ℕ} {k : ℕ} (hp : 0 < p) :
    Real.log (p : ℝ) ≤ (k : ℝ) * Real.log 2 + ((p : ℝ) / (2 : ℝ) ^ k - 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsplit : Real.log (p : ℝ) = Real.log ((2 : ℝ) ^ k) + Real.log ((p : ℝ) / (2 : ℝ) ^ k) := by
    rw [← Real.log_mul h2k.ne' (by positivity), mul_div_cancel₀ _ h2k.ne']
  rw [hsplit, Real.log_pow]
  linarith [Real.log_le_sub_one_of_pos (div_pos hp0 h2k)]

private lemma log_le_sqrt_nat {m : ℕ} (hm : 1 ≤ m) : Real.log (m : ℝ) ≤ Real.sqrt (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hs0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hss : Real.sqrt (Real.sqrt (m : ℝ)) ^ 2 = Real.sqrt (m : ℝ) := Real.sq_sqrt hs0.le
  have h1 : Real.log (m : ℝ) = 2 * Real.log (Real.sqrt (m : ℝ)) := by
    rw [Real.log_sqrt hm0.le]; ring
  have h2 : Real.log (Real.sqrt (m : ℝ)) = 2 * Real.log (Real.sqrt (Real.sqrt (m : ℝ))) := by
    rw [Real.log_sqrt hs0.le]; ring
  have h3 : Real.log (Real.sqrt (Real.sqrt (m : ℝ))) ≤ Real.sqrt (Real.sqrt (m : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs0)
  have h4 : 4 * (Real.sqrt (Real.sqrt (m : ℝ)) - 1) ≤ Real.sqrt (m : ℝ) := by
    nlinarith [sq_nonneg (Real.sqrt (Real.sqrt (m : ℝ)) - 2), hss]
  linarith

private lemma step_sqrt_nat {m : ℕ} (hm : 2 ≤ m) :
    (1 : ℝ) / ((m : ℝ) * Real.sqrt m)
      ≤ 2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt m) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]; norm_num
  set u := Real.sqrt (m : ℝ) with hu
  set v := Real.sqrt ((m - 1 : ℕ) : ℝ) with hv
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv0 : 0 < v := by rw [hv, hcast]; exact Real.sqrt_pos.mpr (by linarith)
  have hu2 : u ^ 2 = (m : ℝ) := Real.sq_sqrt (by linarith)
  have hv2 : v ^ 2 = (m : ℝ) - 1 := by rw [hv, hcast]; exact Real.sq_sqrt (by linarith)
  have hvle : v ≤ u := by rw [hu, hv, hcast]; exact Real.sqrt_le_sqrt (by linarith)
  have hkey : (u + v) * u * v ≤ 2 * u ^ 3 := by nlinarith
  have hdiff : 1 / v - 1 / u = 1 / ((u + v) * u * v) := by
    have h1 : u - v = 1 / (u + v) := by rw [eq_div_iff (by positivity)]; nlinarith
    have : 1 / v - 1 / u = (u - v) / (u * v) := by field_simp
    rw [this, h1]; field_simp
  have hmain : (1 : ℝ) / u ^ 3 ≤ 2 / ((u + v) * u * v) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hleft : (1 : ℝ) / ((m : ℝ) * Real.sqrt m) = 1 / u ^ 3 := by
    rw [← hu, ← hu2]; ring
  rw [hleft, hdiff, mul_one_div]
  exact hmain

private lemma log_div_pred_tail_step {m : ℕ} (hm : 100 ≤ m) :
    Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      (200 / 99 : ℝ) * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt m) := by
  have hmR : (100 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hs0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm0
  have hss : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = m := Real.mul_self_sqrt hm0.le
  have h1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      (100 / 99 : ℝ) * (1 / ((m : ℝ) * Real.sqrt m)) := by
    have hlog := log_le_sqrt_nat (by omega : 1 ≤ m)
    rw [div_le_iff₀ (by nlinarith)]
    have e : (100 / 99 : ℝ) * (1 / ((m : ℝ) * Real.sqrt m)) * ((m : ℝ) * ((m : ℝ) - 1)) =
        (100 / 99 : ℝ) * ((m : ℝ) - 1) / Real.sqrt m := by field_simp
    rw [e, le_div_iff₀ hs0]
    have hmul : Real.log (m : ℝ) * Real.sqrt m ≤ Real.sqrt m * Real.sqrt m :=
      mul_le_mul_of_nonneg_right hlog hs0.le
    rw [hss] at hmul
    nlinarith
  have h2 := step_sqrt_nat (by omega : 2 ≤ m)
  linarith

private lemma tele_Icc (g : ℕ → ℝ) (a n : ℕ) (_ha : 1 ≤ a) (han : a ≤ n) :
    ∑ m ∈ Icc a n, (g (m - 1) - g m) = g (a - 1) - g n := by
  induction n, han using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega), ih, show n + 1 - 1 = n by omega]
    ring

private lemma small_log_div_pred_le :
    ∑ p ∈ (Icc 2 99).filter Nat.Prime, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 0.79 := by
  have hset : (Icc 2 99).filter Nat.Prime =
      ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := by
    decide +kernel
  rw [hset]
  have h2 : Real.log (2 : ℕ) ≤ 0.6932 := by simpa using log_two_lt
  have h3 : Real.log (3 : ℕ) ≤ 1.1932 := by
    have := log_le_pow2_add (p := 3) (k := 1) (by norm_num)
    push_cast at this; linarith [log_two_lt]
  have h5 : Real.log (5 : ℕ) ≤ 1.6364 := by
    have := log_le_pow2_add (p := 5) (k := 2) (by norm_num)
    push_cast at this; linarith [log_two_lt]
  have h7 : Real.log (7 : ℕ) ≤ 1.9546 := by
    have := log_le_pow2_add (p := 7) (k := 3) (by norm_num)
    push_cast at this; linarith [log_two_lt]
  have h11 : Real.log (11 : ℕ) ≤ 2.4546 := by
    have := log_le_pow2_add (p := 11) (k := 3) (by norm_num)
    push_cast at this; linarith [log_two_lt]
  have h13 : Real.log (13 : ℕ) ≤ 2.5853 := by
    have := log_le_pow2_add (p := 13) (k := 4) (by norm_num)
    push_cast at this; linarith [log_two_lt]
  have h128 : Real.log (128 : ℝ) ≤ 4.86 := by
    have : (128 : ℝ) = 2 ^ 7 := by norm_num
    rw [this, Real.log_pow]; push_cast; linarith [log_two_lt]
  have hge17 : ∀ p : ℕ, 17 ≤ p → p ≤ 97 → Real.log (p : ℝ) ≤ 4.86 := by
    intro p hp1 hp2
    have : Real.log (p : ℝ) ≤ Real.log (128 : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast (by omega : p ≤ 128))
    linarith
  have hstep : ∀ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ),
      Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        (if p = 2 then 0.6932 else if p = 3 then 1.1932 else if p = 5 then 1.6364
         else if p = 7 then 1.9546 else if p = 11 then 2.4546 else if p = 13 then 2.5853
         else (4.86 : ℝ)) / ((p : ℝ) * ((p : ℝ) - 1)) := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · apply div_le_div_of_nonneg_right _ (by norm_num)
      first | simpa using h2 | simpa using h3 | simpa using h5 | simpa using h7
            | simpa using h11 | simpa using h13 | exact hge17 _ (by norm_num) (by norm_num)
  refine (sum_le_sum hstep).trans ?_
  norm_num

/-- Sharper prime-square sum: `Σ_{p ≤ n} log p / (p (p - 1)) ≤ 1`. -/
theorem sum_log_div_pred_le_one (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  have hsub : Nat.primesLE n ⊆ (Icc 2 99).filter Nat.Prime ∪ Icc 100 n := by
    intro p hp
    rw [Nat.primesLE_eq_filter_Icc_zero, mem_filter, mem_Icc] at hp
    rw [mem_union, mem_filter, mem_Icc, mem_Icc]
    have hp2 : 2 ≤ p := hp.2.two_le
    by_cases h : p ≤ 99
    · exact Or.inl ⟨⟨hp2, h⟩, hp.2⟩
    · exact Or.inr ⟨by omega, hp.1.2⟩
  have hdisj : Disjoint ((Icc 2 99).filter Nat.Prime) (Icc 100 n) := by
    rw [disjoint_left]; intro p h1 h2
    simp only [mem_filter, mem_Icc] at h1 h2; omega
  have hnn : ∀ m ∈ (Icc 2 99).filter Nat.Prime ∪ Icc 100 n,
      0 ≤ Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    have hm2 : 2 ≤ m := by
      simp only [mem_union, mem_filter, mem_Icc] at hm; omega
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    exact div_nonneg (Real.log_nonneg (by linarith)) (by nlinarith)
  calc ∑ p ∈ Nat.primesLE n, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ m ∈ (Icc 2 99).filter Nat.Prime ∪ Icc 100 n,
          Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnn m hm)
    _ = ∑ m ∈ (Icc 2 99).filter Nat.Prime, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) +
          ∑ m ∈ Icc 100 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1)) :=
        sum_union hdisj
    _ ≤ 0.79 + 0.21 := by
        apply add_le_add small_log_div_pred_le
        rcases lt_or_ge n 100 with hn | hn
        · rw [Icc_eq_empty (by omega), sum_empty]; norm_num
        · calc ∑ m ∈ Icc 100 n, Real.log m / ((m : ℝ) * ((m : ℝ) - 1))
              ≤ ∑ m ∈ Icc 100 n, (200 / 99 : ℝ) *
                  (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt m) :=
                sum_le_sum (fun m hm => log_div_pred_tail_step (mem_Icc.mp hm).1)
            _ = (200 / 99 : ℝ) * (1 / Real.sqrt (99 : ℝ) - 1 / Real.sqrt n) := by
                rw [← mul_sum, tele_Icc (fun k => 1 / Real.sqrt (k : ℝ)) 100 n (by norm_num) hn]
                norm_num
            _ ≤ 0.21 := by
                have hsq99 : (9.9 : ℝ) ≤ Real.sqrt (99 : ℝ) := by
                  rw [show (9.9 : ℝ) = Real.sqrt (9.9 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
                  exact Real.sqrt_le_sqrt (by norm_num)
                have hpos99 : (0 : ℝ) < Real.sqrt (99 : ℝ) := by linarith
                have hinv99 : 1 / Real.sqrt (99 : ℝ) ≤ 1 / 9.9 := by
                  rw [div_le_div_iff₀ hpos99 (by norm_num)]; linarith
                have hnn_n : 0 ≤ 1 / Real.sqrt (n : ℝ) := by positivity
                nlinarith
    _ = 1 := by norm_num

/-- Tightened Mertens first theorem lower bound: `log n - 2 ≤ C n`. -/
theorem C_ge_two (n : ℕ) : Real.log n - 2 ≤ Mertens.C n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [Mertens.C]
  have hn : (0 : ℝ) < n := by exact_mod_cast h
  rw [Mertens.C_eq]
  have hleg := LeanLab.AlmostPrimes.RSLogSum.log_factorial_eq n
  have hup : ∀ p ∈ Nat.primesLE n, ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p ≤
      (n : ℝ) * (Real.log p / p) + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    rw [Nat.primesLE_eq_filter_Icc_zero, mem_filter] at hp
    have hpp := hp.2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hv := Nat.factorization_factorial_le_div_pred hpp n
    have hv' : ((n.factorial.factorization p : ℕ) : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) := by
      have h1 : ((n.factorial.factorization p : ℕ) : ℝ) ≤ ((n / (p - 1) : ℕ) : ℝ) := by
        exact_mod_cast hv
      refine h1.trans ?_
      have := Nat.cast_div_le (α := ℝ) (m := n) (n := p - 1)
      rwa [Nat.cast_sub hpp.one_le, Nat.cast_one] at this
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    calc ((n.factorial.factorization p : ℕ) : ℝ) * Real.log p
        ≤ (n : ℝ) / ((p : ℝ) - 1) * Real.log p := mul_le_mul_of_nonneg_right hv' hl
      _ = (n : ℝ) * (Real.log p / p) + (n : ℝ) * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
          have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
          have hp0 : (p : ℝ) ≠ 0 := by linarith
          field_simp; ring
  have hsum := sum_le_sum hup
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← hleg] at hsum
  have h1 := sum_log_div_pred_le_one n
  have hlf := Mertens.log_factorial_ge n
  have : (n : ℝ) * (Real.log n - 2) ≤ (n : ℝ) * ∑ p ∈ Nat.primesLE n, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hn

/-- Sharp block reciprocal-prime sum via Abel summation:
for `1000 ≤ y ≤ w`, `Σ_{y < p ≤ w} 1/p ≤ log(log w / log y) + 2 / log y`. -/
theorem sum_inv_primes_Ioc_le {y w : ℕ} (hy : 1000 ≤ y) (hyw : y ≤ w) :
    ∑ p ∈ (Ioc y w).filter Nat.Prime, (1 : ℝ) / p ≤
      Real.log (Real.log w / Real.log y) + 2 / Real.log y := by
  have hyR : (1000 : ℝ) ≤ y := by exact_mod_cast hy
  have hwR : (y : ℝ) ≤ w := by exact_mod_cast hyw
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hEw : Mertens.E w = Mertens.E y + ∑ p ∈ (Ioc y w).filter Nat.Prime, (1 : ℝ) / p := by
    rw [Mertens.E_eq, Mertens.E_eq, ← sum_union]
    · congr 1; ext p; simp only [mem_union, mem_filter, mem_Icc, mem_Ioc]; constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hpy : p ≤ y
        · exact Or.inl ⟨⟨h1, hpy⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨h1, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    · rw [disjoint_left]; intro p h1 h2
      simp only [mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega
  have hsum_eq : ∑ p ∈ (Ioc y w).filter Nat.Prime, (1 : ℝ) / p =
      Mertens.C w / Real.log w - Mertens.C y / Real.log y +
        ∑ n ∈ Ico y w, Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
    have aw := Mertens.abel w (by omega)
    have ay := Mertens.abel y (by omega)
    have hIco : ∑ n ∈ Ico 2 w, Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
        ∑ n ∈ Ico 2 y, Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) +
        ∑ n ∈ Ico y w, Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by
      rw [← sum_Ico_consecutive _ (by omega : 2 ≤ y) hyw]
    linarith
  rw [hsum_eq]
  have hCw : Mertens.C w / Real.log w ≤ 1 := by
    rw [div_le_one hlw, Mertens.C_eq]
    exact (LeanLab.AlmostPrimes.RSLogSum.sum_log_div_lt_log w (by omega)).le
  have hCy : 1 - 2 / Real.log y ≤ Mertens.C y / Real.log y := by
    have hge := C_ge_two y
    rw [le_div_iff₀ hly, sub_mul, one_mul, div_mul_cancel₀ _ hly.ne']
    exact hge
  have hterm : ∀ n ∈ Ico y w,
      Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
        Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) := by
    intro n hn
    rw [mem_Ico] at hn
    have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast (by omega : 1000 ≤ n)
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have hl1 : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    have hd := Mertens.diff_nonneg (by omega : 2 ≤ n)
    have hCn : Mertens.C n ≤ Real.log n := by
      rw [Mertens.C_eq]
      exact (LeanLab.AlmostPrimes.RSLogSum.sum_log_div_lt_log n (by omega)).le
    have h1 : Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
        Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right hCn hd
    have h2 : Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
        Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n) := by
      rw [← Real.log_div hl1.ne' hl.ne']
      have := Real.one_sub_inv_le_log_of_pos (div_pos hl1 hl)
      rw [inv_div] at this
      have e : Real.log n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) =
          1 - Real.log n / Real.log ((n : ℝ) + 1) := by field_simp
      rw [e]; exact this
    linarith
  have htele : ∑ n ∈ Ico y w, (Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)) =
      Real.log (Real.log w) - Real.log (Real.log y) := by
    clear hwR hlw hEw hsum_eq hCw hterm
    induction w, hyw using Nat.le_induction with
    | base => simp
    | succ w hw ih =>
      rw [sum_Ico_succ_top hw, ih]; push_cast; ring
  have hsum_le : ∑ n ∈ Ico y w, Mertens.C n * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) ≤
      Real.log (Real.log w / Real.log y) := by
    rw [Real.log_div hlw.ne' hly.ne', ← htele]
    exact sum_le_sum hterm
  linarith

/-! ### Section 2: Range A (`1000 ≤ N`, `Real.log N ≤ 4500`) -/

private lemma log_1000_ge : (6.907 : ℝ) ≤ Real.log (1000 : ℝ) := by
  have h2 : (0.6931471 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsplit : (1000 : ℝ) = 2 ^ 10 * (125 / 128 : ℝ) := by norm_num
  rw [hsplit, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h125 := Real.one_sub_inv_le_log_of_pos (x := (125 / 128 : ℝ)) (by norm_num)
  norm_num at h125
  push_cast; linarith

/-- For `1000 ≤ N` and `Real.log N ≤ 4500`, `Σ_{p ≤ N} 1/(p - 1) ≤ 10`. -/
theorem sum_inv_pred_le_ten_of_log_le_4500 {N : ℕ} (h1000 : 1000 ≤ N) (hlog : Real.log N ≤ 4500)
    (hsmall : ∑ p ∈ Nat.primesBelow 1000, (1 : ℝ) / ((p : ℝ) - 1) ≤ 3.2) :
    ∑ p ∈ (N + 1).primesBelow, (1 : ℝ) / ((p : ℝ) - 1) ≤ 10 := by
  have hsplit : (N + 1).primesBelow = Nat.primesBelow 1000 ∪ (Ioc 1000 N).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primesBelow, mem_union, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨hlt, hp⟩
      by_cases h : p < 1000
      · exact Or.inl ⟨h, hp⟩
      · have hne : p ≠ 1000 := by
          rintro rfl; exact absurd hp (by norm_num)
        exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
    · rintro (⟨hlt, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨by omega, hp⟩
      · exact ⟨by omega, hp⟩
  have hdisj : Disjoint (Nat.primesBelow 1000) ((Ioc 1000 N).filter Nat.Prime) := by
    rw [disjoint_left]; intro p h1 h2
    rw [Nat.mem_primesBelow] at h1; simp only [mem_filter, mem_Ioc] at h2; omega
  rw [hsplit, sum_union hdisj]
  have htail1 : ∑ p ∈ (Ioc 1000 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
      (1000 / 999 : ℝ) * ∑ p ∈ (Ioc 1000 N).filter Nat.Prime, (1 : ℝ) / p := by
    rw [mul_sum]
    refine sum_le_sum (fun p hp => ?_)
    have hp1 : 1000 < p := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hpR : (1000 : ℝ) < p := by exact_mod_cast hp1
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
    nlinarith
  have htail2 := sum_inv_primes_Ioc_le (y := 1000) (w := N) le_rfl h1000
  rw [Nat.cast_ofNat] at htail2
  have hL1000 := log_1000_ge
  have hL1000pos : 0 < Real.log (1000 : ℝ) := by linarith
  have hLNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hrat : Real.log (N : ℝ) / Real.log (1000 : ℝ) ≤ 4500 / 6.907 := by
    rw [div_le_div_iff₀ hL1000pos (by norm_num)]
    nlinarith
  have hlograt : Real.log (Real.log (N : ℝ) / Real.log (1000 : ℝ)) ≤ 6.495 := by
    have h1 : Real.log (Real.log (N : ℝ) / Real.log (1000 : ℝ)) ≤ Real.log (4500 / 6.907) :=
      Real.log_le_log (div_pos hLNpos hL1000pos) hrat
    have h125 : Real.log (1.25 : ℝ) ≤ 0.2312 := by
      have : (1.25 : ℝ) ^ 3 < 2 := by norm_num
      have := Real.log_lt_log (by norm_num) this
      rw [Real.log_pow] at this; push_cast at this; linarith [Real.log_two_lt_d9]
    have h2 : Real.log (4500 / 6.907 : ℝ) ≤
        9 * Real.log 2 + Real.log 1.25 + ((4500 / 6.907 : ℝ) / 640 - 1) := by
      have hs : (4500 / 6.907 : ℝ) = (512 * 1.25) * ((4500 / 6.907 : ℝ) / 640) := by ring
      rw [hs, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num)]
      have h512 : Real.log (512 : ℝ) = 9 * Real.log 2 := by
        rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]; push_cast; ring
      rw [h512]
      linarith [Real.log_le_sub_one_of_pos (x := (4500 / 6.907 : ℝ) / 640) (by positivity)]
    linarith [Real.log_two_lt_d9]
  have h2div : 2 / Real.log (1000 : ℝ) ≤ 0.29 := by
    rw [div_le_iff₀ hL1000pos]; linarith
  have htail_le : ∑ p ∈ (Ioc 1000 N).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤ 6.8 := by
    nlinarith
  linarith

/-! ### Section 3: Range B (`4500 ≤ Real.log N`) via Brun's dyadic-block sieve -/

/-! #### 3.1 Injectivity of `aSeq` on `[1, (N - 1)/2]` and CRT remainders -/

private lemma aSeq_strictMonoOn (N : ℕ) {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m < n)
    (hn : n ≤ (N - 1) / 2) : aSeq N m < aSeq N n := by
  have hprod : m * (N - m) < n * (N - n) := by
    have h1 : m + n < N := by omega
    have h2 : n * (N - n) + m * m = n * N + m * m - n * n := by
      have : n * n ≤ n * N := Nat.mul_le_mul_left n (by omega)
      have : n * (N - n) = n * N - n * n := Nat.mul_sub n N n
      omega
    have h3 : m * (N - m) = m * N - m * m := Nat.mul_sub m N m
    have h4 : n * (N - n) = n * N - n * n := Nat.mul_sub n N n
    have h5 : n * N - m * N = (n - m) * N := (Nat.sub_mul n m N).symm
    have h6 : n * n - m * m = (n - m) * (n + m) := by
      have : (n - m) * (n + m) + m * m = n * n := by
        zify [show m ≤ n by omega]; ring
      omega
    have h7 : (n - m) * (n + m) < (n - m) * N := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have h8 : m * m ≤ m * N := Nat.mul_le_mul_left m (by omega)
    have h9 : n * n ≤ n * N := Nat.mul_le_mul_left n (by omega)
    omega
  unfold aSeq
  split_ifs with hE
  · exact hprod
  · have h2m : 2 ∣ m * (N - m) := by
      rcases Nat.even_or_odd m with hm | hm
      · exact Dvd.dvd.mul_right (even_iff_two_dvd.mp hm) _
      · apply Dvd.dvd.mul_left; apply even_iff_two_dvd.mp
        have hNo : Odd N := Nat.not_even_iff_odd.mp hE
        obtain ⟨k, hk⟩ := hm; obtain ⟨j, hj⟩ := hNo
        exact ⟨j - k, by omega⟩
    have h2n : 2 ∣ n * (N - n) := by
      rcases Nat.even_or_odd n with hn' | hn'
      · exact Dvd.dvd.mul_right (even_iff_two_dvd.mp hn') _
      · apply Dvd.dvd.mul_left; apply even_iff_two_dvd.mp
        have hNo : Odd N := Nat.not_even_iff_odd.mp hE
        obtain ⟨k, hk⟩ := hn'; obtain ⟨j, hj⟩ := hNo
        exact ⟨j - k, by omega⟩
    have em := Nat.mul_div_cancel' h2m
    have en := Nat.mul_div_cancel' h2n
    omega

private lemma aSeq_injOn (N : ℕ) : Set.InjOn (aSeq N) (Icc 1 ((N - 1) / 2) : Set ℕ) := by
  intro m hm n hn hEq
  simp only [mem_coe, mem_Icc] at hm hn
  rcases lt_trichotomy m n with h | rfl | h
  · exact absurd hEq (ne_of_lt (aSeq_strictMonoOn N hm.1 h hn.2))
  · rfl
  · exact absurd hEq.symm (ne_of_lt (aSeq_strictMonoOn N hn.1 h hm.2))

private lemma rem_aSeq_le (N : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    |Bonferroni.rem ((Icc 1 ((N - 1) / 2)).image (aSeq N)) (DDLemma21.g N)
        (((N - 1) / 2 : ℕ) : ℝ) S| ≤ (2 : ℝ) ^ S.card := by
  set X : ℕ := (N - 1) / 2
  have hM := DDNathanson.Ms_pos N S hS
  have hcnt : Bonferroni.cnt ((Icc 1 X).image (aSeq N)) (∏ p ∈ S, p) =
      ((#{n ∈ Icc 1 X | DDNathanson.Ps N S n} : ℕ) : ℝ) := by
    unfold Bonferroni.cnt
    congr 1
    rw [Finset.filter_image]
    rw [Finset.card_image_of_injOn ((aSeq_injOn N).mono (by
      intro x hx; exact (Finset.mem_filter.mp hx).1))]
    congr 1
    refine Finset.filter_congr (fun n hn => ?_)
    rw [mem_Icc] at hn
    rw [DDNathanson.prod_dvd_iff hS]
    exact forall_congr' fun p => imp_congr_right fun hp =>
      DDNathanson.dvd_aSeq_iff (hS p hp) (by omega)
  have hb := DDNathanson.periodic_Icc (DDNathanson.Ps N S) (DDNathanson.Ms N S) hM
    (DDNathanson.Ps_period N S) X
  have hc := DDNathanson.count_Ps N S hS
  have hg : ∏ p ∈ S, DDLemma21.g N p =
      ((#{r ∈ range (DDNathanson.Ms N S) | DDNathanson.Ps N S r} : ℕ) : ℝ) /
        (DDNathanson.Ms N S : ℝ) := by
    rw [hc]
    unfold DDNathanson.Ms
    push_cast
    rw [← prod_div_distrib]
    exact prod_congr rfl (fun p hp => (DDNathanson.cp_div N p (hS p hp)).symm)
  have hle : #{r ∈ range (DDNathanson.Ms N S) | DDNathanson.Ps N S r} ≤ 2 ^ S.card := by
    rw [hc]
    refine Finset.prod_le_pow_card S _ 2 (fun p hp => ?_)
    rw [DDNathanson.card_Q N p (hS p hp)]
    split_ifs <;> norm_num
  have hle' : ((#{r ∈ range (DDNathanson.Ms N S) | DDNathanson.Ps N S r} : ℕ) : ℝ) ≤
      (2 : ℝ) ^ S.card := by exact_mod_cast hle
  unfold Bonferroni.rem
  rw [hcnt, hg]
  have e : (X : ℝ) * (((#{r ∈ range (DDNathanson.Ms N S) | DDNathanson.Ps N S r} : ℕ) : ℝ) /
      (DDNathanson.Ms N S : ℝ)) =
      (X : ℝ) * ((#{r ∈ range (DDNathanson.Ms N S) | DDNathanson.Ps N S r} : ℕ) : ℝ) /
      (DDNathanson.Ms N S : ℝ) := by ring
  rw [e]
  exact le_trans hb hle'

/-! #### 3.2 Divisor sum bound and remainder sum bound -/

private lemma harmonic_le_one_add_log (D : ℕ) (hD : 1 ≤ D) :
    ∑ a ∈ Icc 1 D, (1 : ℝ) / (a : ℝ) ≤ 1 + Real.log D := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log n := by
      have h := Real.one_sub_inv_le_log_of_pos (x := ((n + 1 : ℕ) : ℝ) / (n : ℝ)) (by positivity)
      rw [inv_div, Real.log_div (by positivity) hn0.ne'] at h
      have e : (1 : ℝ) - (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma sum_divisors_card_le (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Icc 1 D, (d.divisors.card : ℝ) ≤ (D : ℝ) * (1 + Real.log D) := by
  have hnat : ∑ d ∈ Icc 1 D, d.divisors.card = ∑ a ∈ Icc 1 D, D / a := by
    have h1 : ∀ d ∈ Icc 1 D, d.divisors.card = ∑ a ∈ Icc 1 D, (if a ∣ d then 1 else 0) := by
      intro d hd
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      have hdD : d ≤ D := (mem_Icc.mp hd).2
      have hset : (Icc 1 D).filter (fun a => a ∣ d) = d.divisors := by
        ext a
        simp only [mem_filter, mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨⟨_, _⟩, had⟩; exact ⟨had, by omega⟩
        · rintro ⟨had, _⟩
          have ha1 : 1 ≤ a := Nat.pos_of_dvd_of_pos had (by omega)
          have had' : a ≤ d := Nat.le_of_dvd (by omega) had
          exact ⟨⟨ha1, had'.trans hdD⟩, had⟩
      rw [Finset.sum_boole, hset]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hset : (Icc 1 D).filter (fun d => a ∣ d) = (Ioc 0 D).filter (fun d => a ∣ d) := by
      ext d; simp only [mem_filter, mem_Icc, mem_Ioc]; omega
    rw [Finset.sum_boole, hset, Nat.Ioc_filter_dvd_card_eq_div]; simp
  have hcast : ∑ d ∈ Icc 1 D, (d.divisors.card : ℝ) = ((∑ d ∈ Icc 1 D, d.divisors.card : ℕ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hnat, Nat.cast_sum]
  calc ∑ a ∈ Icc 1 D, ((D / a : ℕ) : ℝ)
      ≤ ∑ a ∈ Icc 1 D, (D : ℝ) / (a : ℝ) := sum_le_sum (fun a _ => Nat.cast_div_le)
    _ = (D : ℝ) * ∑ a ∈ Icc 1 D, (1 : ℝ) / (a : ℝ) := by
        rw [mul_sum]; exact sum_congr rfl (fun a _ => by ring)
    _ ≤ (D : ℝ) * (1 + Real.log D) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log D hD) (by positivity)

private lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hprod_ne : ∏ q ∈ S, q ≠ 0 := by
      intro h0
      obtain ⟨q, hq, hq0⟩ := Finset.prod_eq_zero_iff.mp h0
      exact (hS' q hq).ne_zero hq0
    rw [Finset.prod_insert hpS, Nat.primeFactors_mul hp.ne_zero hprod_ne,
      hp.primeFactors, ih hS']
    ext x; simp

private lemma pow_card_le_divisors_card (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    2 ^ S.card ≤ (∏ p ∈ S, p).divisors.card := by
  rw [← Finset.card_powerset]
  have hprod_ne : ∏ p ∈ S, p ≠ 0 := by
    intro h0
    obtain ⟨p, hp, hp0⟩ := Finset.prod_eq_zero_iff.mp h0
    exact (hS p hp).ne_zero hp0
  have hinj : Set.InjOn (fun T : Finset ℕ => ∏ p ∈ T, p) (S.powerset : Set (Finset ℕ)) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    simp only [mem_coe, mem_powerset] at hT₁ hT₂
    have h1 := primeFactors_prod_primes T₁ (fun p hp => hS p (hT₁ hp))
    have h2 := primeFactors_prod_primes T₂ (fun p hp => hS p (hT₂ hp))
    dsimp only at hEq
    rw [← h1, ← h2, hEq]
  have hsub : S.powerset.image (fun T => ∏ p ∈ T, p) ⊆ (∏ p ∈ S, p).divisors := by
    intro d hd
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hd
    rw [mem_powerset] at hT
    rw [Nat.mem_divisors]
    exact ⟨Finset.prod_dvd_prod_of_subset T S id hT, hprod_ne⟩
  calc S.powerset.card
      = (S.powerset.image (fun T => ∏ p ∈ T, p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (∏ p ∈ S, p).divisors.card := Finset.card_le_card hsub

private lemma lev_pos : ∀ Bs : List Block, 1 ≤ lev Bs
  | [] => le_rfl
  | b :: Bs => by
    unfold lev
    have h1 : 1 ≤ max (b.1.sup id) 1 := le_max_right _ _
    have h2 : 1 ≤ (max (b.1.sup id) 1) ^ (max b.2.1 b.2.2) := Nat.one_le_pow _ _ h1
    exact Nat.mul_pos h2 (lev_pos Bs)

private lemma univB_primes : ∀ Bs : List Block, Good Bs → ∀ p ∈ univB Bs, p.Prime
  | [], _, p, hp => by simp [univB] at hp
  | b :: Bs, hG, p, hp => by
    obtain ⟨hP, -, -, -, hG'⟩ := hG
    simp only [univB, mem_union] at hp
    rcases hp with h | h
    · exact hP p h
    · exact univB_primes Bs hG' p h

private lemma rem_sum_bound (N : ℕ) (Bs : List Block) (hG : Good Bs) :
    ∑ S ∈ (univB Bs).powerset.filter (fun S => cL Bs S ≠ 0),
      |Bonferroni.rem ((Icc 1 ((N - 1) / 2)).image (aSeq N)) (DDLemma21.g N)
        (((N - 1) / 2 : ℕ) : ℝ) S| ≤
      (lev Bs : ℝ) * (1 + Real.log (lev Bs)) := by
  set F := (univB Bs).powerset.filter (fun S => cL Bs S ≠ 0)
  have hP := univB_primes Bs hG
  have h1 : ∑ S ∈ F,
      |Bonferroni.rem ((Icc 1 ((N - 1) / 2)).image (aSeq N)) (DDLemma21.g N)
        (((N - 1) / 2 : ℕ) : ℝ) S| ≤
      ∑ S ∈ F, (((∏ p ∈ S, p).divisors.card : ℕ) : ℝ) := by
    refine sum_le_sum (fun S hS => ?_)
    have hSsub : S ⊆ univB Bs := mem_powerset.mp (mem_filter.mp hS).1
    have hSp : ∀ p ∈ S, p.Prime := fun p hp => hP p (hSsub hp)
    exact (rem_aSeq_le N S hSp).trans (by exact_mod_cast pow_card_le_divisors_card S hSp)
  have hinj : ∀ S₁ ∈ F, ∀ S₂ ∈ F, (∏ p ∈ S₁, p) = (∏ p ∈ S₂, p) → S₁ = S₂ := by
    intro S₁ h1 S₂ h2 hEq
    have hs1 : ∀ p ∈ S₁, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_filter.mp h1).1 hp)
    have hs2 : ∀ p ∈ S₂, p.Prime := fun p hp => hP p (mem_powerset.mp (mem_filter.mp h2).1 hp)
    rw [← primeFactors_prod_primes S₁ hs1, ← primeFactors_prod_primes S₂ hs2, hEq]
  have hsub : F.image (fun S => ∏ p ∈ S, p) ⊆ Icc 1 (lev Bs) := by
    intro d hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    have hSsub : S ⊆ univB Bs := mem_powerset.mp (mem_filter.mp hS).1
    have hSne : cL Bs S ≠ 0 := (mem_filter.mp hS).2
    have hpos : 1 ≤ ∏ p ∈ S, p := Finset.one_le_prod (fun p hp => (hP p (hSsub hp)).one_lt.le)
    have hle : ∏ p ∈ S, p ≤ lev Bs := support_prod Bs hG S hSsub (Or.inl hSne)
    exact mem_Icc.mpr ⟨hpos, hle⟩
  calc ∑ S ∈ F,
        |Bonferroni.rem ((Icc 1 ((N - 1) / 2)).image (aSeq N)) (DDLemma21.g N)
          (((N - 1) / 2 : ℕ) : ℝ) S|
      ≤ ∑ S ∈ F, (((∏ p ∈ S, p).divisors.card : ℕ) : ℝ) := h1
    _ = ∑ d ∈ F.image (fun S => ∏ p ∈ S, p), (d.divisors.card : ℝ) :=
        (Finset.sum_image (f := fun d : ℕ => (d.divisors.card : ℝ)) hinj).symm
    _ ≤ ∑ d ∈ Icc 1 (lev Bs), (d.divisors.card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (lev Bs : ℝ) * (1 + Real.log (lev Bs)) := sum_divisors_card_le (lev Bs) (lev_pos Bs)

/-! #### 3.3 Dyadic block construction and structural properties -/

/-- Dyadic blocks of primes from `w` down to `10000`, using `Nat.sqrt`, plus the small block
of primes `≤ 10000`. -/
def dyadicBlocks (w k : ℕ) : List Block :=
  if hw : 10000 < w then
    let w' := max 10000 (Nat.sqrt w)
    ((Ioc w' w).filter Nat.Prime, (6 + 2 * k, 7 + 2 * k)) :: dyadicBlocks w' (k + 1)
  else
    [((Icc 1 10000).filter Nat.Prime, (34, 35))]
termination_by w
decreasing_by
  have hlt : Nat.sqrt w < w := Nat.sqrt_lt_self (by omega)
  omega

private lemma univB_dyadicBlocks (w k : ℕ) :
    univB (dyadicBlocks w k) = (Icc 1 (max 10000 w)).filter Nat.Prime := by
  induction w using Nat.strong_induction_on generalizing k with
  | h w ih =>
    unfold dyadicBlocks
    split_ifs with hw
    · set w' := max 10000 (Nat.sqrt w)
      have hw'_lt : w' < w := by
        have : Nat.sqrt w < w := Nat.sqrt_lt_self (by omega)
        omega
      simp only [univB, ih w' hw'_lt (k + 1)]
      have hmax1 : max 10000 w' = w' := by omega
      have hmax2 : max 10000 w = w := by omega
      rw [hmax1, hmax2]
      ext p
      simp only [mem_union, mem_filter, mem_Ioc, mem_Icc]
      constructor
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨by omega, h2⟩, hp⟩
        · exact ⟨⟨h1, by omega⟩, hp⟩
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases h : p ≤ w'
        · exact Or.inr ⟨⟨h1, h⟩, hp⟩
        · exact Or.inl ⟨⟨by omega, h2⟩, hp⟩
    · simp only [univB, union_empty]
      have hmax : max 10000 w = 10000 := by omega
      rw [hmax]

private lemma good_dyadicBlocks (w k : ℕ) : Good (dyadicBlocks w k) := by
  induction w using Nat.strong_induction_on generalizing k with
  | h w ih =>
    unfold dyadicBlocks
    split_ifs with hw
    · set w' := max 10000 (Nat.sqrt w)
      have hw'_lt : w' < w := by
        have : Nat.sqrt w < w := Nat.sqrt_lt_self (by omega)
        omega
      refine ⟨fun p hp => (mem_filter.mp hp).2, ?_, ⟨3 + k, by dsimp; omega⟩, ⟨3 + k, by dsimp; omega⟩,
        ih w' hw'_lt (k + 1)⟩
      rw [univB_dyadicBlocks, disjoint_left]
      intro p h1 h2
      simp only [mem_filter, mem_Ioc, mem_Icc] at h1 h2
      omega
    · refine ⟨fun p hp => (mem_filter.mp hp).2, by simp [univB], ⟨17, by norm_num⟩,
        ⟨17, by norm_num⟩, trivial⟩

private lemma dyadicBlocks_length_pos (w k : ℕ) : 1 ≤ (dyadicBlocks w k).length := by
  unfold dyadicBlocks
  split_ifs <;> simp

private lemma log_10000_ge : (9.11 : ℝ) ≤ Real.log (10000 : ℝ) := by
  have h2 : (0.6931471 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h125 : (0.2 : ℝ) ≤ Real.log 1.25 := by
    have h := Real.one_sub_inv_le_log_of_pos (x := (1.25 : ℝ)) (by norm_num)
    norm_num at h; linarith
  have h10 : (2.2794 : ℝ) ≤ Real.log 10 := by
    have : (10 : ℝ) = 2 ^ 3 * 1.25 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; linarith
  have : (10000 : ℝ) = 10 ^ 4 := by norm_num
  rw [this, Real.log_pow]; push_cast; linarith

private lemma log_10000_le' : Real.log (10000 : ℝ) ≤ 9.25 := by
  have h2 : Real.log 2 ≤ 0.6931472 := by linarith [Real.log_two_lt_d9]
  have hnat : (10000 : ℕ) ^ 3 < 2 ^ 40 := by norm_num
  have h40 : (10000 : ℝ) ^ 3 < (2 : ℝ) ^ 40 := by exact_mod_cast hnat
  have h40l := Real.log_lt_log (by positivity) h40
  rw [Real.log_pow, Real.log_pow] at h40l; push_cast at h40l
  linarith

private lemma dyadicBlocks_length_bound (w k : ℕ) (hw : 10000 ≤ w) :
    (2 : ℝ) ^ ((dyadicBlocks w k).length - 1) ≤ 2 * (Real.log w / Real.log (10000 : ℝ)) := by
  induction w using Nat.strong_induction_on generalizing k with
  | h w ih =>
    have hL10pos : 0 < Real.log (10000 : ℝ) := by linarith [log_10000_ge]
    unfold dyadicBlocks
    split_ifs with hgt
    · set w' := max 10000 (Nat.sqrt w)
      have hw'_lt : w' < w := by
        have : Nat.sqrt w < w := Nat.sqrt_lt_self (by omega)
        omega
      have hlen_pos : 1 ≤ (dyadicBlocks w' (k + 1)).length := dyadicBlocks_length_pos w' (k + 1)
      have hlen : (((((Ioc w' w).filter Nat.Prime, (6 + 2 * k, 7 + 2 * k)) ::
          dyadicBlocks w' (k + 1)).length) - 1) = (dyadicBlocks w' (k + 1)).length - 1 + 1 := by
        simp only [List.length_cons]; omega
      rw [hlen, pow_succ]
      by_cases hsq : 10000 < Nat.sqrt w
      · have hw'_eq : w' = Nat.sqrt w := by omega
        have hih := ih w' hw'_lt (k + 1) (by omega)
        have hsq_le : (w' : ℝ) ^ 2 ≤ (w : ℝ) := by
          rw [hw'_eq, sq]; exact_mod_cast Nat.sqrt_le w
        have hlog_sq : 2 * Real.log (w' : ℝ) ≤ Real.log (w : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hsq_le
          rw [Real.log_pow] at h1; push_cast at h1; exact h1
        have hdiv : 2 * (Real.log (w' : ℝ) / Real.log (10000 : ℝ)) ≤
            Real.log (w : ℝ) / Real.log (10000 : ℝ) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hlog_sq hL10pos.le
        linarith
      · have hw'_eq : w' = 10000 := by omega
        have hbase : (dyadicBlocks w' (k + 1)).length = 1 := by
          rw [hw'_eq]; unfold dyadicBlocks; simp
        rw [hbase]
        simp only [Nat.sub_self, pow_zero, one_mul]
        have hlw : Real.log (10000 : ℝ) ≤ Real.log (w : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hw)
        have hge1 : 1 ≤ Real.log (w : ℝ) / Real.log (10000 : ℝ) := (one_le_div hL10pos).mpr hlw
        linarith
    · simp only [List.length_singleton, Nat.sub_self, pow_zero]
      have hlw : Real.log (10000 : ℝ) ≤ Real.log (w : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hw)
      have hge1 : 1 ≤ Real.log (w : ℝ) / Real.log (10000 : ℝ) := (one_le_div hL10pos).mpr hlw
      linarith

private lemma dyadicBlocks_lev_bound (w k : ℕ) (hw : 10000 ≤ w) :
    Real.log (lev (dyadicBlocks w k) : ℝ) ≤
      35 * Real.log (10000 : ℝ) + (4 * (k : ℝ) + 18) * Real.log w := by
  induction w using Nat.strong_induction_on generalizing k with
  | h w ih =>
    have hL10pos : 0 < Real.log (10000 : ℝ) := by linarith [log_10000_ge]
    have hlw_pos : 0 < Real.log (w : ℝ) :=
      lt_of_lt_of_le hL10pos (Real.log_le_log (by norm_num) (by exact_mod_cast hw))
    unfold dyadicBlocks
    split_ifs with hgt
    · set w' := max 10000 (Nat.sqrt w)
      have hw'_lt : w' < w := by
        have : Nat.sqrt w < w := Nat.sqrt_lt_self (by omega)
        omega
      simp only [lev]
      have hsup_le : max (((Ioc w' w).filter Nat.Prime).sup id) 1 ≤ w := by
        apply max_le _ (by omega)
        refine Finset.sup_le (fun p hp => ?_)
        exact (mem_Ioc.mp (mem_filter.mp hp).1).2
      have hmaxr : max (6 + 2 * k) (7 + 2 * k) = 7 + 2 * k := by omega
      have hlev_ne : (lev (dyadicBlocks w' (k + 1)) : ℝ) ≠ 0 := by
        have := lev_pos (dyadicBlocks w' (k + 1)); positivity
      rw [hmaxr, Nat.cast_mul, Real.log_mul (by positivity) hlev_ne]
      have hhead : Real.log (((max (((Ioc w' w).filter Nat.Prime).sup id) 1) ^ (7 + 2 * k) : ℕ) : ℝ) ≤
          (7 + 2 * (k : ℝ)) * Real.log w := by
        rw [Nat.cast_pow, Real.log_pow]
        have h1 : Real.log ((max (((Ioc w' w).filter Nat.Prime).sup id) 1 : ℕ) : ℝ) ≤ Real.log w :=
          Real.log_le_log (by positivity) (by exact_mod_cast hsup_le)
        have h7k : (0 : ℝ) ≤ ((7 + 2 * k : ℕ) : ℝ) := by positivity
        have hmul := mul_le_mul_of_nonneg_left h1 h7k
        push_cast at hmul ⊢
        exact hmul
      by_cases hsq : 10000 < Nat.sqrt w
      · have hw'_eq : w' = Nat.sqrt w := by omega
        have hih := ih w' hw'_lt (k + 1) (by omega)
        have hsq_le : (w' : ℝ) ^ 2 ≤ (w : ℝ) := by
          rw [hw'_eq, sq]; exact_mod_cast Nat.sqrt_le w
        have hlog_sq : 2 * Real.log (w' : ℝ) ≤ Real.log (w : ℝ) := by
          have h1 := Real.log_le_log (by positivity) hsq_le
          rw [Real.log_pow] at h1; push_cast at h1; exact h1
        have hih' : (4 * ((k + 1 : ℕ) : ℝ) + 18) * Real.log (w' : ℝ) ≤
            (2 * (k : ℝ) + 11) * Real.log (w : ℝ) := by
          push_cast; nlinarith
        linarith
      · have hw'_eq : w' = 10000 := by omega
        have htail : Real.log (lev (dyadicBlocks w' (k + 1)) : ℝ) ≤ 35 * Real.log (10000 : ℝ) := by
          rw [hw'_eq]; unfold dyadicBlocks
          simp only [lt_self_iff_false, ↓reduceDIte, lev, mul_one]
          have hsup10 : max (((Icc 1 10000).filter Nat.Prime).sup id) 1 ≤ 10000 := by
            apply max_le _ (by norm_num)
            refine Finset.sup_le (fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).2)
          have hmax35 : max 34 35 = 35 := by norm_num
          rw [hmax35, Nat.cast_pow, Real.log_pow]
          have h1 := Real.log_le_log (by positivity) (show ((max (((Icc 1 10000).filter Nat.Prime).sup id) 1 : ℕ) : ℝ) ≤ (10000 : ℝ) by exact_mod_cast hsup10)
          have hmul : (35 : ℝ) * Real.log ((max (((Icc 1 10000).filter Nat.Prime).sup id) 1 : ℕ) : ℝ) ≤ 35 * Real.log (10000 : ℝ) := by linarith
          rw [Nat.cast_ofNat]; exact hmul
        nlinarith
    · simp only [lev, mul_one]
      have hsup10 : max (((Icc 1 10000).filter Nat.Prime).sup id) 1 ≤ 10000 := by
        apply max_le _ (by norm_num)
        refine Finset.sup_le (fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).2)
      have hmax35 : max 34 35 = 35 := by norm_num
      rw [hmax35, Nat.cast_pow, Real.log_pow]
      have h1 := Real.log_le_log (by positivity) (show ((max (((Icc 1 10000).filter Nat.Prime).sup id) 1 : ℕ) : ℝ) ≤ (10000 : ℝ) by exact_mod_cast hsup10)
      have hmul : (35 : ℝ) * Real.log ((max (((Icc 1 10000).filter Nat.Prime).sup id) 1 : ℕ) : ℝ) ≤ 35 * Real.log (10000 : ℝ) := by linarith
      have hnn : 0 ≤ (4 * (k : ℝ) + 18) * Real.log (w : ℝ) := by positivity
      rw [Nat.cast_ofNat]; linarith

/-! #### 3.4 Numeric `exp` bounds and `rhoSum ≤ 1 / 10` -/

private lemma exp_184_le : Real.exp 1.84 ≤ 6.3 := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h084 : Real.exp 0.84 ≤ 2.317 := by
    have hb := Real.exp_bound (x := (0.84 : ℝ)) (by norm_num) (n := 6) (by norm_num)
    rw [abs_le] at hb
    have hsum : ∑ m ∈ range 6, (0.84 : ℝ) ^ m / (m.factorial : ℝ) ≤ 2.3163 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have herr : |(0.84 : ℝ)| ^ 6 * (((6 : ℕ).succ : ℝ) / ((6 : ℕ).factorial * 6)) ≤ 0.0006 := by
      norm_num [Nat.factorial]
    linarith [hb.2]
  have hsplit : Real.exp 1.84 = Real.exp 1 * Real.exp 0.84 := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  nlinarith

private lemma exp_116_le : Real.exp 11.6 ≤ 120000 := by
  have he1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have h06 : Real.exp 0.6 ≤ 1.85 := by
    have hb := Real.exp_bound (x := (0.6 : ℝ)) (by norm_num) (n := 4) (by norm_num)
    rw [abs_le] at hb
    have hsum : ∑ m ∈ range 4, (0.6 : ℝ) ^ m / (m.factorial : ℝ) ≤ 1.82 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have herr : |(0.6 : ℝ)| ^ 4 * (((4 : ℕ).succ : ℝ) / ((4 : ℕ).factorial * 4)) ≤ 0.01 := by
      norm_num [Nat.factorial]
    linarith [hb.2]
  have hsplit : Real.exp 11.6 = Real.exp 1 ^ 11 * Real.exp 0.6 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  have hpow : Real.exp 1 ^ 11 ≤ (2.7182818286 : ℝ) ^ 11 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 11
  rw [hsplit]
  have hp0 : 0 ≤ Real.exp 1 ^ 11 := by positivity
  nlinarith [show (2.7182818286 : ℝ) ^ 11 * 1.85 ≤ 120000 by norm_num]

private lemma g_nonneg (N p : ℕ) : 0 ≤ DDLemma21.g N p := by
  unfold DDLemma21.g; split_ifs <;> positivity

private lemma g_lt_one (N p : ℕ) (hp : p.Prime) : DDLemma21.g N p < 1 := by
  unfold DDLemma21.g
  split_ifs with h2 hd
  · norm_num
  · have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [div_lt_one (by linarith)]; linarith
  · have : (3 : ℝ) ≤ p := by
      have := hp.two_le; exact_mod_cast (show 3 ≤ p by omega)
    rw [div_lt_one (by linarith)]; linarith

private lemma g_le_two_div (N p : ℕ) (hp : p.Prime) : DDLemma21.g N p ≤ 2 / (p : ℝ) := by
  unfold DDLemma21.g
  split_ifs with h2 hd
  · subst h2; norm_num
  · have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact div_le_div_of_nonneg_right (by norm_num) this.le
  · exact le_rfl

private lemma sum_inv_sq_ge5 (M : ℕ) :
    ∑ p ∈ (Icc 5 M).filter Nat.Prime, ((2 : ℝ) / (p : ℝ)) ^ 2 ≤ 1 := by
  rcases lt_or_ge M 5 with h | h
  · rw [Icc_eq_empty (by omega)]; simp
  · calc ∑ p ∈ (Icc 5 M).filter Nat.Prime, ((2 : ℝ) / (p : ℝ)) ^ 2
        ≤ ∑ n ∈ Icc 5 M, (4 : ℝ) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
          refine sum_le_sum (fun n hn => ?_)
          have hn5 : 5 ≤ n := (mem_Icc.mp hn).1
          have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn5
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
          rw [hcast]
          have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith
          have hn0 : (n : ℝ) ≠ 0 := by linarith
          have e : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
            field_simp; ring
          rw [e, div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by nlinarith)]
          nlinarith
      _ = 4 * (1 / (4 : ℝ) - 1 / (M : ℝ)) := by
          rw [← mul_sum, tele_Icc (fun k => 1 / (k : ℝ)) 5 M (by norm_num) h]; norm_num
      _ ≤ 1 := by
          have : 0 ≤ (1 : ℝ) / (M : ℝ) := by positivity
          linarith

private lemma sum_inv_sq_gt10000 (y w : ℕ) (hy : 10000 ≤ y) :
    ∑ p ∈ (Ioc y w).filter Nat.Prime, ((2 : ℝ) / (p : ℝ)) ^ 2 ≤ 0.0005 := by
  rcases le_or_gt w y with h | h
  · rw [Ioc_eq_empty (by omega)]; simp; norm_num
  · have hsub : (Ioc y w).filter Nat.Prime ⊆ Icc (y + 1) w := by
      intro p hp; simp only [mem_filter, mem_Ioc] at hp; rw [mem_Icc]; omega
    calc ∑ p ∈ (Ioc y w).filter Nat.Prime, ((2 : ℝ) / (p : ℝ)) ^ 2
        ≤ ∑ n ∈ Icc (y + 1) w, (4 : ℝ) * (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
          refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
          refine sum_le_sum (fun n hn => ?_)
          have hn1 : 10001 ≤ n := by have := (mem_Icc.mp hn).1; omega
          have hnR : (10001 : ℝ) ≤ n := by exact_mod_cast hn1
          have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
          rw [hcast]
          have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith
          have hn0 : (n : ℝ) ≠ 0 := by linarith
          have e : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
            field_simp; ring
          rw [e, div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by nlinarith)]
          nlinarith
      _ = 4 * (1 / (y : ℝ) - 1 / (w : ℝ)) := by
          rw [← mul_sum, tele_Icc (fun k => 1 / (k : ℝ)) (y + 1) w (by omega) h]
          simp only [Nat.add_sub_cancel]
      _ ≤ 0.0005 := by
          have hyR : (10000 : ℝ) ≤ y := by exact_mod_cast hy
          have hinv : 1 / (y : ℝ) ≤ 1 / 10000 := one_div_le_one_div_of_le (by norm_num) hyR
          have hw0 : 0 ≤ 1 / (w : ℝ) := by positivity
          linarith

private lemma rho_small_le (N : ℕ)
    (hsmall : ∑ p ∈ Nat.primesBelow 1000, (1 : ℝ) / ((p : ℝ) - 1) ≤ 3.2) :
    rho (DDLemma21.g N) ((Icc 1 10000).filter Nat.Prime, (34, 35)) ≤ 0.0002 := by
  set B := (Icc 1 10000).filter Nat.Prime
  have hS : ∑ p ∈ B, DDLemma21.g N p ≤ 7.7 := by
    have hsplit : B = Nat.primesBelow 1000 ∪ (Ioc 1000 10000).filter Nat.Prime := by
      ext p; simp only [B, Nat.mem_primesBelow, mem_union, mem_filter, mem_Icc, mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases h : p < 1000
        · exact Or.inl ⟨h, hp⟩
        · have hne : p ≠ 1000 := by rintro rfl; exact absurd hp (by norm_num)
          exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨h1, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    have hdisj : Disjoint (Nat.primesBelow 1000) ((Ioc 1000 10000).filter Nat.Prime) := by
      rw [disjoint_left]; intro p h1 h2
      rw [Nat.mem_primesBelow] at h1; simp only [mem_filter, mem_Ioc] at h2; omega
    have h1 : ∑ p ∈ B, DDLemma21.g N p ≤ 2 * ∑ p ∈ B, (1 : ℝ) / p := by
      rw [mul_sum]
      refine sum_le_sum (fun p hp => ?_)
      have := g_le_two_div N p (mem_filter.mp hp).2
      linarith [show (2 : ℝ) * (1 / (p : ℝ)) = 2 / (p : ℝ) by ring]
    rw [hsplit, sum_union hdisj, sum_union hdisj] at h1
    have hA : ∑ p ∈ Nat.primesBelow 1000, (1 : ℝ) / p ≤ 3.2 := by
      refine le_trans (sum_le_sum (fun p hp => ?_)) hsmall
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    have hB := sum_inv_primes_Ioc_le (y := 1000) (w := 10000) le_rfl (by norm_num)
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at hB
    have hrat : Real.log (10000 : ℝ) / Real.log (1000 : ℝ) = 4 / 3 := by
      have h1000 : (1000 : ℝ) = 10 ^ 3 := by norm_num
      have h10000 : (10000 : ℝ) = 10 ^ 4 := by norm_num
      have hl10 : Real.log 10 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      rw [h1000, h10000, Real.log_pow, Real.log_pow]; push_cast; field_simp
    have hlog43 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
      linarith [Real.log_le_sub_one_of_pos (x := (4 / 3 : ℝ)) (by norm_num)]
    have h2div : 2 / Real.log (1000 : ℝ) ≤ 0.29 := by
      have hL := log_1000_ge
      rw [div_le_iff₀ (by linarith)]; linarith
    rw [hrat] at hB
    rw [hsplit, sum_union hdisj]
    linarith
  have hV : Real.exp (-11.6) ≤ ∏ p ∈ B, (1 - DDLemma21.g N p) := by
    have h2mem : 2 ∈ B := by simp [B]; norm_num
    have h3mem : 3 ∈ B := by simp [B]; norm_num
    have hsplitB : B = insert 2 (insert 3 ((Icc 5 10000).filter Nat.Prime)) := by
      ext p; simp only [B, mem_insert, mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases h2' : p = 2
        · exact Or.inl h2'
        · by_cases h3' : p = 3
          · exact Or.inr (Or.inl h3')
          · have h4' : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
            have := hp.two_le
            exact Or.inr (Or.inr ⟨⟨by omega, h2⟩, hp⟩)
      · rintro (rfl | rfl | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨by norm_num, by norm_num⟩, Nat.prime_two⟩
        · exact ⟨⟨by norm_num, by norm_num⟩, Nat.prime_three⟩
        · exact ⟨⟨by omega, h2⟩, hp⟩
    rw [hsplitB, prod_insert (by simp), prod_insert (by simp)]
    have h12 : (1 / 2 : ℝ) ≤ 1 - DDLemma21.g N 2 := by unfold DDLemma21.g; norm_num
    have h13 : (1 / 3 : ℝ) ≤ 1 - DDLemma21.g N 3 := by
      have := g_le_two_div N 3 Nat.prime_three; norm_num at this; linarith
    have hB5 : Real.exp (-9.7) ≤ ∏ p ∈ (Icc 5 10000).filter Nat.Prime, (1 - DDLemma21.g N p) := by
      have h0 : ∀ p ∈ (Icc 5 10000).filter Nat.Prime, 0 ≤ DDLemma21.g N p := fun p _ => g_nonneg N p
      have h1 : ∀ p ∈ (Icc 5 10000).filter Nat.Prime, DDLemma21.g N p ≤ 1 / 2 := by
        intro p hp
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
        have := g_le_two_div N p (mem_filter.mp hp).2
        have : (2 : ℝ) / p ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5
        linarith
      refine le_trans ?_ (Mertens.prod_one_sub_ge_exp _ _ h0 h1)
      rw [Real.exp_le_exp]
      have hlin : ∑ p ∈ (Icc 5 10000).filter Nat.Prime, DDLemma21.g N p ≤ 7.7 := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ => g_nonneg N p)) hS
        intro p hp; simp only [B, mem_filter, mem_Icc] at hp ⊢; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
      have hsq : ∑ p ∈ (Icc 5 10000).filter Nat.Prime, DDLemma21.g N p ^ 2 ≤ 1 := by
        refine le_trans (sum_le_sum (fun p hp => ?_)) (sum_inv_sq_ge5 10000)
        exact pow_le_pow_left₀ (g_nonneg N p) (g_le_two_div N p (mem_filter.mp hp).2) 2
      linarith
    have h16 : Real.exp (-1.9) ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have h19 : (6 : ℝ) ≤ Real.exp 1.9 := by
        have h1 := Real.exp_one_gt_d9
        have h09 : (2.4 : ℝ) ≤ Real.exp 0.9 := by
          have := Real.sum_le_exp_of_nonneg (x := (0.9 : ℝ)) (by norm_num) 4
          norm_num [Finset.sum_range_succ, Nat.factorial] at this
          linarith
        have : Real.exp 1.9 = Real.exp 1 * Real.exp 0.9 := by rw [← Real.exp_add]; norm_num
        rw [this]; nlinarith
      norm_num; linarith
    calc Real.exp (-11.6) = Real.exp (-1.9) * Real.exp (-9.7) := by rw [← Real.exp_add]; norm_num
      _ ≤ ((1 / 2 : ℝ) * (1 / 3 : ℝ)) * ∏ p ∈ (Icc 5 10000).filter Nat.Prime, (1 - DDLemma21.g N p) :=
          mul_le_mul h16 hB5 (Real.exp_pos _).le (by norm_num)
      _ ≤ (1 - DDLemma21.g N 2) * ((1 - DDLemma21.g N 3) *
            ∏ p ∈ (Icc 5 10000).filter Nat.Prime, (1 - DDLemma21.g N p)) := by
          have hnn : 0 ≤ ∏ p ∈ (Icc 5 10000).filter Nat.Prime, (1 - DDLemma21.g N p) :=
            le_trans (Real.exp_pos _).le hB5
          have hmul : (1 / 2 : ℝ) * (1 / 3 : ℝ) ≤ (1 - DDLemma21.g N 2) * (1 - DDLemma21.g N 3) :=
            mul_le_mul h12 h13 (by norm_num) (by linarith)
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hmul hnn
  unfold rho
  have hSnn : 0 ≤ ∑ p ∈ B, DDLemma21.g N p := sum_nonneg (fun p _ => g_nonneg N p)
  have hVpos : 0 < ∏ p ∈ B, (1 - DDLemma21.g N p) := lt_of_lt_of_le (Real.exp_pos _) hV
  have herr34 : truncErr B (DDLemma21.g N) 34 ≤ (7.7 : ℝ) ^ 35 / ((35 : ℕ).factorial : ℝ) := by
    unfold truncErr
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hSnn hS 35) (by positivity)
  have herr35 : truncErr B (DDLemma21.g N) 35 ≤ (7.7 : ℝ) ^ 35 / ((35 : ℕ).factorial : ℝ) := by
    unfold truncErr
    have h1 : (∑ p ∈ B, DDLemma21.g N p) ^ 36 / ((36 : ℕ).factorial : ℝ) ≤
        (7.7 : ℝ) ^ 36 / ((36 : ℕ).factorial : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hSnn hS 36) (by positivity)
    have h2 : (7.7 : ℝ) ^ 36 / ((36 : ℕ).factorial : ℝ) ≤ (7.7 : ℝ) ^ 35 / ((35 : ℕ).factorial : ℝ) := by
      rw [pow_succ, Nat.factorial_succ]; push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) < (7.7 : ℝ) ^ 35 * ((35 : ℕ).factorial : ℝ) := by positivity
      nlinarith
    exact h1.trans h2
  have hmax : max (truncErr B (DDLemma21.g N) 34) (truncErr B (DDLemma21.g N) 35) ≤
      (7.7 : ℝ) ^ 35 / ((35 : ℕ).factorial : ℝ) := max_le herr34 herr35
  rw [div_le_iff₀ hVpos]
  calc max (truncErr B (DDLemma21.g N) 34) (truncErr B (DDLemma21.g N) 35)
      ≤ (7.7 : ℝ) ^ 35 / ((35 : ℕ).factorial : ℝ) := hmax
    _ ≤ 0.0002 * (1 / 120000) := by
        have hfac35 : (10 ^ 40 : ℝ) ≤ ((35 : ℕ).factorial : ℝ) := by
          have hnat : 10 ^ 40 ≤ Nat.factorial 35 := by
            simp only [Nat.factorial_succ, Nat.factorial_zero]
            norm_num
          exact_mod_cast hnat
        have hpow35 : (7.7 : ℝ) ^ 35 ≤ 1.1e31 := by
          have h5 : (7.7 : ℝ) ^ 5 ≤ 27068 := by norm_num
          calc (7.7 : ℝ) ^ 35 = ((7.7 : ℝ) ^ 5) ^ 7 := by ring
            _ ≤ (27068 : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) h5 7
            _ ≤ 1.1e31 := by norm_num
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((35 : ℕ).factorial : ℝ))]
        nlinarith
    _ ≤ 0.0002 * Real.exp (-11.6) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) exp_116_le
    _ ≤ 0.0002 * ∏ p ∈ B, (1 - DDLemma21.g N p) := mul_le_mul_of_nonneg_left hV (by norm_num)

private lemma pow_div_fac_step (k : ℕ) :
    (1.83 : ℝ) ^ (2 * k + 7) / ((2 * k + 7).factorial : ℝ) ≤
      ((1.83 : ℝ) ^ 7 / ((7 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : (1.83 : ℝ) ^ (2 * (k + 1) + 7) / ((2 * (k + 1) + 7).factorial : ℝ) ≤
        ((1.83 : ℝ) ^ (2 * k + 7) / ((2 * k + 7).factorial : ℝ)) * (1 / 20 : ℝ) := by
      have hpow : (1.83 : ℝ) ^ (2 * (k + 1) + 7) = (1.83 : ℝ) ^ (2 * k + 7) * 1.83 ^ 2 := by
        rw [← pow_add, show 2 * (k + 1) + 7 = 2 * k + 7 + 2 by omega]
      have hfac : ((2 * (k + 1) + 7).factorial : ℝ) =
          ((2 * k + 7).factorial : ℝ) * ((2 * k + 8 : ℕ) : ℝ) * ((2 * k + 9 : ℕ) : ℝ) := by
        rw [show 2 * (k + 1) + 7 = (2 * k + 8) + 1 by omega, Nat.factorial_succ,
            show 2 * k + 8 = (2 * k + 7) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      rw [hpow, hfac]
      have hden : (72 : ℝ) ≤ ((2 * k + 8 : ℕ) : ℝ) * ((2 * k + 9 : ℕ) : ℝ) := by
        push_cast; nlinarith
      have hpos1 : (0 : ℝ) < ((2 * k + 7).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hpos2 : (0 : ℝ) < ((2 * k + 8 : ℕ) : ℝ) * ((2 * k + 9 : ℕ) : ℝ) := by linarith
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hnn : (0 : ℝ) ≤ (1.83 : ℝ) ^ (2 * k + 7) * ((2 * k + 7).factorial : ℝ) := by positivity
      nlinarith
    calc _ ≤ _ := hstep
      _ ≤ (((1.83 : ℝ) ^ 7 / ((7 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ k) * (1 / 20 : ℝ) :=
          mul_le_mul_of_nonneg_right ih (by norm_num)
      _ = ((1.83 : ℝ) ^ 7 / ((7 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; ring

private lemma rho_dyadic_step (N w k : ℕ) (hw : 10000 < w) :
    rho (DDLemma21.g N)
      (((Ioc (max 10000 (Nat.sqrt w)) w).filter Nat.Prime), (6 + 2 * k, 7 + 2 * k)) ≤
      0.086 * (1 / 20 : ℝ) ^ k := by
  set w' := max 10000 (Nat.sqrt w)
  set B := (Ioc w' w).filter Nat.Prime
  have hw'10 : 10000 ≤ w' := le_max_left _ _
  have hw'w : w' ≤ w := by
    have : Nat.sqrt w ≤ w := Nat.sqrt_le_self w
    omega
  have hS : ∑ p ∈ B, DDLemma21.g N p ≤ 1.83 := by
    have h1 : ∑ p ∈ B, DDLemma21.g N p ≤ 2 * ∑ p ∈ B, (1 : ℝ) / p := by
      rw [mul_sum]
      refine sum_le_sum (fun p hp => ?_)
      have := g_le_two_div N p (mem_filter.mp hp).2
      linarith [show (2 : ℝ) * (1 / (p : ℝ)) = 2 / (p : ℝ) by ring]
    have h2 := sum_inv_primes_Ioc_le (y := w') (w := w) (by omega) hw'w
    -- w < (Nat.sqrt w + 1)^2 ≤ (w' + 1)^2
    have hlt_sq : (w : ℝ) ≤ ((w' : ℝ) + 1) ^ 2 := by
      have h1' : w < (Nat.sqrt w + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt w
      have h2' : Nat.sqrt w + 1 ≤ w' + 1 := by omega
      have h3' : w ≤ (w' + 1) ^ 2 := le_trans h1'.le (Nat.pow_le_pow_left h2' 2)
      exact_mod_cast h3'
    have hw'R : (10000 : ℝ) ≤ w' := by exact_mod_cast hw'10
    have hLw' : (9.11 : ℝ) ≤ Real.log (w' : ℝ) :=
      le_trans log_10000_ge (Real.log_le_log (by norm_num) hw'R)
    have hLw'pos : 0 < Real.log (w' : ℝ) := by linarith
    have hLwpos : 0 < Real.log (w : ℝ) :=
      lt_of_lt_of_le hLw'pos (Real.log_le_log (by linarith) (by exact_mod_cast hw'w))
    have hlog_w : Real.log (w : ℝ) ≤ 2 * Real.log (w' : ℝ) + 0.0002 := by
      have h1' : Real.log (w : ℝ) ≤ Real.log (((w' : ℝ) + 1) ^ 2) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < w)) hlt_sq
      rw [Real.log_pow] at h1'; push_cast at h1'
      have h2' : Real.log ((w' : ℝ) + 1) - Real.log (w' : ℝ) ≤ 0.0001 := by
        rw [← Real.log_div (by linarith) (by linarith)]
        have h3' := Real.log_le_sub_one_of_pos (x := ((w' : ℝ) + 1) / (w' : ℝ)) (by positivity)
        have e : ((w' : ℝ) + 1) / (w' : ℝ) - 1 = 1 / (w' : ℝ) := by field_simp; ring
        have h4' : 1 / (w' : ℝ) ≤ 1 / 10000 := one_div_le_one_div_of_le (by norm_num) hw'R
        linarith
      linarith
    have hrat : Real.log (w : ℝ) / Real.log (w' : ℝ) ≤ 2.00003 := by
      rw [div_le_iff₀ hLw'pos]; linarith
    have hlograt : Real.log (Real.log (w : ℝ) / Real.log (w' : ℝ)) ≤ 0.69325 := by
      have h1' : Real.log (Real.log (w : ℝ) / Real.log (w' : ℝ)) ≤ Real.log 2.00003 :=
        Real.log_le_log (div_pos hLwpos hLw'pos) hrat
      have h2' : Real.log (2.00003 : ℝ) ≤ Real.log 2 + (2.00003 / 2 - 1) := by
        have hs : (2.00003 : ℝ) = 2 * (2.00003 / 2) := by ring
        rw [hs, Real.log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_le_sub_one_of_pos (x := (2.00003 : ℝ) / 2) (by norm_num)]
      linarith [Real.log_two_lt_d9]
    have h2div : 2 / Real.log (w' : ℝ) ≤ 0.2196 := by
      rw [div_le_iff₀ hLw'pos]; linarith
    linarith
  have hV : Real.exp (-1.84) ≤ ∏ p ∈ B, (1 - DDLemma21.g N p) := by
    have h0 : ∀ p ∈ B, 0 ≤ DDLemma21.g N p := fun p _ => g_nonneg N p
    have h1 : ∀ p ∈ B, DDLemma21.g N p ≤ 1 / 2 := by
      intro p hp
      have hp10 : (10000 : ℝ) < p := by
        have := (mem_Ioc.mp (mem_filter.mp hp).1).1
        exact_mod_cast (show 10000 < p by omega)
      have := g_le_two_div N p (mem_filter.mp hp).2
      have : (2 : ℝ) / p ≤ 2 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp10.le
      linarith
    refine le_trans ?_ (Mertens.prod_one_sub_ge_exp _ _ h0 h1)
    rw [Real.exp_le_exp]
    have hsq : ∑ p ∈ B, DDLemma21.g N p ^ 2 ≤ 0.0005 := by
      refine le_trans (sum_le_sum (fun p hp => ?_)) (sum_inv_sq_gt10000 w' w hw'10)
      exact pow_le_pow_left₀ (g_nonneg N p) (g_le_two_div N p (mem_filter.mp hp).2) 2
    linarith
  unfold rho
  have hSnn : 0 ≤ ∑ p ∈ B, DDLemma21.g N p := sum_nonneg (fun p _ => g_nonneg N p)
  have hVpos : 0 < ∏ p ∈ B, (1 - DDLemma21.g N p) := lt_of_lt_of_le (Real.exp_pos _) hV
  have herr_e : truncErr B (DDLemma21.g N) (6 + 2 * k) ≤
      (1.83 : ℝ) ^ (2 * k + 7) / ((2 * k + 7).factorial : ℝ) := by
    unfold truncErr
    rw [show 6 + 2 * k + 1 = 2 * k + 7 by omega]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hSnn hS _) (by positivity)
  have herr_o : truncErr B (DDLemma21.g N) (7 + 2 * k) ≤
      (1.83 : ℝ) ^ (2 * k + 7) / ((2 * k + 7).factorial : ℝ) := by
    unfold truncErr
    rw [show 7 + 2 * k + 1 = (2 * k + 7) + 1 by omega]
    have h1 : (∑ p ∈ B, DDLemma21.g N p) ^ (2 * k + 7 + 1) / (((2 * k + 7 + 1).factorial : ℕ) : ℝ) ≤
        (1.83 : ℝ) ^ (2 * k + 7 + 1) / (((2 * k + 7 + 1).factorial : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hSnn hS _) (by positivity)
    have h2 : (1.83 : ℝ) ^ (2 * k + 7 + 1) / (((2 * k + 7 + 1).factorial : ℕ) : ℝ) ≤
        (1.83 : ℝ) ^ (2 * k + 7) / (((2 * k + 7).factorial : ℕ) : ℝ) := by
      rw [pow_succ, Nat.factorial_succ]; push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : (0 : ℝ) < (1.83 : ℝ) ^ (2 * k + 7) * ((2 * k + 7).factorial : ℝ) := by positivity
      have hge8 : (8 : ℝ) ≤ (2 * (k : ℝ) + 7 + 1) := by linarith
      nlinarith
    exact h1.trans h2
  have hmax : max (truncErr B (DDLemma21.g N) (6 + 2 * k)) (truncErr B (DDLemma21.g N) (7 + 2 * k)) ≤
      ((1.83 : ℝ) ^ 7 / ((7 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ k :=
    (max_le herr_e herr_o).trans (pow_div_fac_step k)
  rw [div_le_iff₀ hVpos]
  calc max (truncErr B (DDLemma21.g N) (6 + 2 * k)) (truncErr B (DDLemma21.g N) (7 + 2 * k))
      ≤ ((1.83 : ℝ) ^ 7 / ((7 : ℕ).factorial : ℝ)) * (1 / 20 : ℝ) ^ k := hmax
    _ ≤ (0.086 * (1 / 6.3)) * (1 / 20 : ℝ) ^ k := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        norm_num [Nat.factorial]
    _ = 0.086 * (1 / 20 : ℝ) ^ k * (1 / 6.3) := by ring
    _ ≤ 0.086 * (1 / 20 : ℝ) ^ k * Real.exp (-1.84) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) exp_184_le
    _ ≤ 0.086 * (1 / 20 : ℝ) ^ k * ∏ p ∈ B, (1 - DDLemma21.g N p) :=
        mul_le_mul_of_nonneg_left hV (by positivity)

private lemma rhoSum_dyadicBlocks_le (N w k : ℕ)
    (hsmall : ∑ p ∈ Nat.primesBelow 1000, (1 : ℝ) / ((p : ℝ) - 1) ≤ 3.2) :
    rhoSum (DDLemma21.g N) (dyadicBlocks w k) ≤ 0.0002 + 0.091 * (1 / 20 : ℝ) ^ k := by
  induction w using Nat.strong_induction_on generalizing k with
  | h w ih =>
    unfold dyadicBlocks
    split_ifs with hw
    · set w' := max 10000 (Nat.sqrt w)
      have hw'_lt : w' < w := by
        have : Nat.sqrt w < w := Nat.sqrt_lt_self (by omega)
        omega
      simp only [rhoSum]
      have hhead := rho_dyadic_step N w k hw
      have htail := ih w' hw'_lt (k + 1)
      rw [pow_succ] at htail
      have hpnn : (0 : ℝ) ≤ (1 / 20 : ℝ) ^ k := by positivity
      nlinarith
    · simp only [rhoSum, add_zero]
      have hsm := rho_small_le N hsmall
      have hpnn : (0 : ℝ) ≤ (1 / 20 : ℝ) ^ k := by positivity
      nlinarith

/-! #### 3.5 Lower bound on `V = ∏_{p ≤ Z} (1 - g N p)` and assembly of Range B -/

private lemma prod_V_ge (N Z : ℕ) (hZ : 5 ≤ Z) :
    Real.exp (-28) / (Real.log Z) ^ 2 ≤
      ∏ p ∈ (Icc 1 Z).filter Nat.Prime, (1 - DDLemma21.g N p) := by
  set P := (Icc 1 Z).filter Nat.Prime
  have hsplit : P = insert 2 (insert 3 ((Icc 5 Z).filter Nat.Prime)) := by
    ext p; simp only [P, mem_insert, mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hp⟩
      by_cases h2' : p = 2
      · exact Or.inl h2'
      · by_cases h3' : p = 3
        · exact Or.inr (Or.inl h3')
        · have h4' : p ≠ 4 := by rintro rfl; exact absurd hp (by norm_num)
          have := hp.two_le
          exact Or.inr (Or.inr ⟨⟨by omega, h2⟩, hp⟩)
    · rintro (rfl | rfl | ⟨⟨h1, h2⟩, hp⟩)
      · exact ⟨⟨by norm_num, by omega⟩, Nat.prime_two⟩
      · exact ⟨⟨by norm_num, by omega⟩, Nat.prime_three⟩
      · exact ⟨⟨by omega, h2⟩, hp⟩
  rw [hsplit, prod_insert (by simp), prod_insert (by simp)]
  have h12 : (1 / 2 : ℝ) ≤ 1 - DDLemma21.g N 2 := by unfold DDLemma21.g; norm_num
  have h13 : (1 / 3 : ℝ) ≤ 1 - DDLemma21.g N 3 := by
    have := g_le_two_div N 3 Nat.prime_three; norm_num at this; linarith
  have hLZ : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Z))
  have h5 : Real.exp (-26) / (Real.log Z) ^ 2 ≤
      ∏ p ∈ (Icc 5 Z).filter Nat.Prime, (1 - DDLemma21.g N p) := by
    have h0 : ∀ p ∈ (Icc 5 Z).filter Nat.Prime, 0 ≤ DDLemma21.g N p := fun p _ => g_nonneg N p
    have h1 : ∀ p ∈ (Icc 5 Z).filter Nat.Prime, DDLemma21.g N p ≤ 1 / 2 := by
      intro p hp
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
      have := g_le_two_div N p (mem_filter.mp hp).2
      have : (2 : ℝ) / p ≤ 2 / 5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp5
      linarith
    refine le_trans ?_ (Mertens.prod_one_sub_ge_exp _ _ h0 h1)
    have hexp : Real.exp (-26) / (Real.log Z) ^ 2 =
        Real.exp (-(2 * Real.log (Real.log Z) + 26)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        show (2 : ℝ) * Real.log (Real.log Z) = Real.log (Real.log Z) * (2 : ℕ) by push_cast; ring,
        Real.exp_mul, Real.exp_log hLZ, Real.rpow_natCast]
      ring
    rw [hexp, Real.exp_le_exp]
    have hlin : ∑ p ∈ (Icc 5 Z).filter Nat.Prime, DDLemma21.g N p ≤ 2 * (Real.log (Real.log Z) + 12) := by
      have hA : ∑ p ∈ (Icc 5 Z).filter Nat.Prime, DDLemma21.g N p ≤
          2 * ∑ p ∈ (Icc 1 Z).filter Nat.Prime, (1 : ℝ) / p := by
        calc ∑ p ∈ (Icc 5 Z).filter Nat.Prime, DDLemma21.g N p
            ≤ ∑ p ∈ (Icc 5 Z).filter Nat.Prime, 2 * ((1 : ℝ) / p) := by
              refine sum_le_sum (fun p hp => ?_)
              have := g_le_two_div N p (mem_filter.mp hp).2
              linarith [show (2 : ℝ) * (1 / (p : ℝ)) = 2 / (p : ℝ) by ring]
          _ = 2 * ∑ p ∈ (Icc 5 Z).filter Nat.Prime, (1 : ℝ) / p := by rw [← mul_sum]
          _ ≤ 2 * ∑ p ∈ (Icc 1 Z).filter Nat.Prime, (1 : ℝ) / p := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro p hp; simp only [mem_filter, mem_Icc] at hp ⊢; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
      have hB := Mertens.sum_inv_primes_le Z (by omega)
      linarith
    have hsq : ∑ p ∈ (Icc 5 Z).filter Nat.Prime, DDLemma21.g N p ^ 2 ≤ 1 := by
      refine le_trans (sum_le_sum (fun p hp => ?_)) (sum_inv_sq_ge5 Z)
      exact pow_le_pow_left₀ (g_nonneg N p) (g_le_two_div N p (mem_filter.mp hp).2) 2
    linarith
  have h16 : Real.exp (-2) ≤ (1 / 2 : ℝ) * (1 / 3 : ℝ) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h1 := Real.exp_one_gt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; norm_num; nlinarith
  calc Real.exp (-28) / (Real.log Z) ^ 2
      = Real.exp (-2) * (Real.exp (-26) / (Real.log Z) ^ 2) := by
        rw [← mul_div_assoc, ← Real.exp_add]; norm_num
    _ ≤ ((1 / 2 : ℝ) * (1 / 3 : ℝ)) * ∏ p ∈ (Icc 5 Z).filter Nat.Prime, (1 - DDLemma21.g N p) :=
        mul_le_mul h16 h5 (by positivity) (by norm_num)
    _ ≤ (1 - DDLemma21.g N 2) * ((1 - DDLemma21.g N 3) *
          ∏ p ∈ (Icc 5 Z).filter Nat.Prime, (1 - DDLemma21.g N p)) := by
        have hnn : 0 ≤ ∏ p ∈ (Icc 5 Z).filter Nat.Prime, (1 - DDLemma21.g N p) :=
          le_trans (by positivity) h5
        have hmul : (1 / 2 : ℝ) * (1 / 3 : ℝ) ≤ (1 - DDLemma21.g N 2) * (1 - DDLemma21.g N 3) :=
          mul_le_mul h12 h13 (by norm_num) (by linarith)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hmul hnn

/-- Prime-restricted version of `DDLemma21.g`, equal to `DDLemma21.g N p` on primes and `0` elsewhere,
so `0 ≤ gp N p < 1` holds for every `p : ℕ`. -/
private noncomputable def gp (N p : ℕ) : ℝ := if p.Prime then DDLemma21.g N p else 0

private lemma gp_of_prime {N p : ℕ} (hp : p.Prime) : gp N p = DDLemma21.g N p := ite_eq_left.mpr (fun h => absurd hp h)

private lemma gp_nonneg (N p : ℕ) : 0 ≤ gp N p := by
  unfold gp; split_ifs; exact g_nonneg N p; exact le_rfl

private lemma gp_lt_one (N p : ℕ) : gp N p < 1 := by
  unfold gp; split_ifs with hp; exact g_lt_one N p hp; norm_num

private lemma rhoSum_gp_eq (N : ℕ) : ∀ Bs : List Block, Good Bs →
    rhoSum (gp N) Bs = rhoSum (DDLemma21.g N) Bs
  | [], _ => rfl
  | b :: Bs, hG => by
    obtain ⟨hP, -, -, -, hG'⟩ := hG
    simp only [rhoSum, rho, truncErr]
    have hsum : ∑ p ∈ b.1, gp N p = ∑ p ∈ b.1, DDLemma21.g N p :=
      sum_congr rfl (fun p hp => gp_of_prime (hP p hp))
    have hprod : ∏ p ∈ b.1, (1 - gp N p) = ∏ p ∈ b.1, (1 - DDLemma21.g N p) :=
      prod_congr rfl (fun p hp => by rw [gp_of_prime (hP p hp)])
    rw [hsum, hprod, rhoSum_gp_eq N Bs hG']

private lemma rem_gp_eq (A : Finset ℕ) (N : ℕ) (X : ℝ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Bonferroni.rem A (gp N) X S = Bonferroni.rem A (DDLemma21.g N) X S := by
  unfold Bonferroni.rem
  congr 2
  exact prod_congr rfl (fun p hp => gp_of_prime (hS p hp))

private lemma main_gt_rem {N : ℕ} (hN : 2 ≤ N) (hlog : 4500 ≤ Real.log N) :
    2 * (Real.log N) ^ 3 * Real.exp (323.75 + 0.9 * Real.log N) <
      (N : ℝ) * Real.exp (-30) / (Real.log N) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set t := Real.log (N : ℝ)
  have ht : 4500 ≤ t := hlog
  have ht0 : 0 < t := by linarith
  have hlogt : Real.log t ≤ 8.42 + (t / 4500 - 1) := by
    have h4500 : Real.log (4500 : ℝ) ≤ 8.42 := by
      have h1 : (4500 : ℝ) = 4096 * (4500 / 4096) := by ring
      rw [h1, Real.log_mul (by norm_num) (by norm_num)]
      have h4096 : Real.log (4096 : ℝ) = 12 * Real.log 2 := by
        rw [show (4096 : ℝ) = 2 ^ 12 by norm_num, Real.log_pow]; push_cast; ring
      rw [h4096]
      have hsub := Real.log_le_sub_one_of_pos (x := (4500 : ℝ) / 4096) (by norm_num)
      linarith [Real.log_two_lt_d9]
    have hsplit : Real.log t = Real.log 4500 + Real.log (t / 4500) := by
      rw [← Real.log_mul (by norm_num) (by positivity), mul_div_cancel₀ _ (by norm_num)]
    have hsub := Real.log_le_sub_one_of_pos (x := t / 4500) (by positivity)
    linarith
  have hlog_lhs : Real.log (2 * t ^ 5) < 0.1 * t - 353.75 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hexp_lt : 2 * t ^ 5 < Real.exp (0.1 * t - 353.75) := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * t ^ 5)]
    exact Real.exp_lt_exp.mpr hlog_lhs
  rw [lt_div_iff₀ (by positivity)]
  have hN_eq : (N : ℝ) = Real.exp t := (Real.exp_log hNpos).symm
  rw [hN_eq]
  have hmul : 2 * t ^ 5 * Real.exp (353.75 + 0.9 * t) < Real.exp t := by
    have h1 := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos (353.75 + 0.9 * t))
    rw [← Real.exp_add] at h1
    have heq : 0.1 * t - 353.75 + (353.75 + 0.9 * t) = t := by ring
    rwa [heq] at h1
  have hmul2 : 2 * t ^ 3 * Real.exp (323.75 + 0.9 * t) * t ^ 2 < Real.exp t * Real.exp (-30) := by
    have h1 := mul_lt_mul_of_pos_right hmul (Real.exp_pos (-30))
    have heq : 2 * t ^ 5 * Real.exp (353.75 + 0.9 * t) * Real.exp (-30) =
        2 * t ^ 3 * Real.exp (323.75 + 0.9 * t) * t ^ 2 := by
      rw [mul_assoc (2 * t ^ 5), ← Real.exp_add]
      have : (353.75 : ℝ) + 0.9 * t + (-30) = 323.75 + 0.9 * t := by ring
      rw [this]; ring
    rwa [heq] at h1
  exact hmul2

/-- For `N ≥ 2` with `4500 ≤ Real.log N`, Brun's dyadic-block sieve produces a sifted element
at `z = N ^ (1 / 20)`. -/
theorem siftedExists_of_log_ge_4500 {N : ℕ} (hN : 2 ≤ N) (hlog : 4500 ≤ Real.log N)
    (hsmall : ∑ p ∈ Nat.primesBelow 1000, (1 : ℝ) / ((p : ℝ) - 1) ≤ 3.2) :
    SiftedExists N ((N : ℝ) ^ (1 / (20 : ℝ))) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN5 : 5 ≤ N := by
    by_contra h
    have hNle : (N : ℝ) ≤ 4 := by exact_mod_cast (show N ≤ 4 by omega)
    have h4 : Real.log (N : ℝ) ≤ Real.log 4 := Real.log_le_log hNpos hNle
    have h4' : Real.log (4 : ℝ) ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
    linarith
  set z : ℝ := (N : ℝ) ^ (1 / (20 : ℝ))
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hNpos _
  have hlogz : Real.log z = Real.log N / 20 := by
    simp only [z, Real.log_rpow hNpos]; ring
  have hlogz_ge : (225 : ℝ) ≤ Real.log z := by linarith
  set Z : ℕ := ⌊z⌋₊
  have hz_ge_10001 : (10001 : ℝ) ≤ z := by
    have h1 : Real.log 10001 < Real.log z := by
      have h10001 : Real.log (10001 : ℝ) < 10 := by
        have : (10001 : ℝ) < (2 : ℝ) ^ 14 := by norm_num
        have := Real.log_lt_log (by norm_num) this
        rw [Real.log_pow] at this; push_cast at this; linarith [Real.log_two_lt_d9]
      linarith
    exact (Real.log_lt_log_iff (by norm_num) hz_pos).mp h1 |>.le
  have hZ_ge : 10000 ≤ Z := by
    have h1 : 10001 ≤ Z := Nat.le_floor hz_ge_10001
    omega
  have hZ_le_z : (Z : ℝ) ≤ z := Nat.floor_le hz_pos.le
  have hlogZ_le : Real.log (Z : ℝ) ≤ Real.log N / 20 := by
    rw [← hlogz]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < Z)) hZ_le_z
  have hlogZ_pos : 0 < Real.log (Z : ℝ) :=
    lt_of_lt_of_le (b := Real.log (10000 : ℝ)) (by linarith [log_10000_ge])
      (Real.log_le_log (by norm_num) (by exact_mod_cast hZ_ge))
  set Bs := dyadicBlocks Z 0
  have hG : Good Bs := good_dyadicBlocks Z 0
  have huniv : univB Bs = (Icc 1 Z).filter Nat.Prime := by
    simp only [Bs, univB_dyadicBlocks, show max 10000 Z = Z by omega]
  set X : ℕ := (N - 1) / 2
  set A : Finset ℕ := (Icc 1 X).image (aSeq N)
  have hrho_g : rhoSum (DDLemma21.g N) Bs ≤ 1 / 10 := by
    have h := rhoSum_dyadicBlocks_le N Z 0 hsmall
    simp only [pow_zero, mul_one] at h
    linarith
  have hrho : rhoSum (gp N) Bs ≤ 1 / 10 := by
    rw [rhoSum_gp_eq N Bs hG]; exact hrho_g
  have hbm := blocks_main_rel A Bs hG (gp N) (gp_nonneg N) (gp_lt_one N) (X : ℝ) (by positivity) hrho
  have hV_eq : ∏ p ∈ univB Bs, (1 - gp N p) = ∏ p ∈ (Icc 1 Z).filter Nat.Prime, (1 - DDLemma21.g N p) := by
    rw [huniv]
    exact prod_congr rfl (fun p hp => by rw [gp_of_prime (mem_filter.mp hp).2])
  have hV_ge : Real.exp (-28) / (Real.log N) ^ 2 ≤ ∏ p ∈ univB Bs, (1 - gp N p) := by
    rw [hV_eq]
    have h1 := prod_V_ge N Z (by omega)
    have h2 : Real.exp (-28) / (Real.log N) ^ 2 ≤ Real.exp (-28) / (Real.log Z) ^ 2 := by
      apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity)
      exact pow_le_pow_left₀ hlogZ_pos.le (by linarith) 2
    exact h2.trans h1
  have hX_ge : (N : ℝ) / 3 ≤ (X : ℝ) := by
    have hnat : N ≤ 3 * X := by omega
    have hR : (N : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hnat
    linarith
  have hmain_ge : (N : ℝ) * Real.exp (-30) / (Real.log N) ^ 2 ≤
      (X : ℝ) * (∏ p ∈ univB Bs, (1 - gp N p)) * (1 - 5 * rhoSum (gp N) Bs) := by
    have hfac : (1 / 2 : ℝ) ≤ 1 - 5 * rhoSum (gp N) Bs := by linarith [hrho]
    have hVnn : 0 ≤ ∏ p ∈ univB Bs, (1 - gp N p) := le_trans (by positivity) hV_ge
    have h1 : ((N : ℝ) / 3) * (Real.exp (-28) / (Real.log N) ^ 2) * (1 / 2) ≤
        (X : ℝ) * (∏ p ∈ univB Bs, (1 - gp N p)) * (1 - 5 * rhoSum (gp N) Bs) := by
      have hXV : ((N : ℝ) / 3) * (Real.exp (-28) / (Real.log N) ^ 2) ≤
          (X : ℝ) * (∏ p ∈ univB Bs, (1 - gp N p)) :=
        mul_le_mul hX_ge hV_ge (by positivity) (by positivity)
      exact mul_le_mul hXV hfac (by norm_num) (mul_nonneg (by positivity) hVnn)
    have hexp2 : (6 : ℝ) ≤ Real.exp 2 := by
      have h1' := Real.exp_one_gt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [h1']
    have h6 : Real.exp (-30) ≤ Real.exp (-28) / 6 := by
      rw [le_div_iff₀ (by norm_num)]
      calc Real.exp (-30) * 6 ≤ Real.exp (-30) * Real.exp 2 :=
            mul_le_mul_of_nonneg_left hexp2 (Real.exp_pos _).le
        _ = Real.exp (-28) := by rw [← Real.exp_add]; norm_num
    have h2 : (N : ℝ) * Real.exp (-30) / (Real.log N) ^ 2 ≤
        ((N : ℝ) / 3) * (Real.exp (-28) / (Real.log N) ^ 2) * (1 / 2) := by
      have e : ((N : ℝ) / 3) * (Real.exp (-28) / (Real.log N) ^ 2) * (1 / 2) =
          (N : ℝ) * (Real.exp (-28) / 6) / (Real.log N) ^ 2 := by ring
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h6 hNpos.le) (by positivity)
    exact h2.trans h1
  have hrem_eq : ∑ S ∈ (univB Bs).powerset.filter (fun S => cL Bs S ≠ 0), |Bonferroni.rem A (gp N) (X : ℝ) S| =
      ∑ S ∈ (univB Bs).powerset.filter (fun S => cL Bs S ≠ 0), |Bonferroni.rem A (DDLemma21.g N) (X : ℝ) S| := by
    refine sum_congr rfl (fun S hS => ?_)
    have hSp : ∀ p ∈ S, p.Prime := fun p hp =>
      univB_primes Bs hG p (mem_powerset.mp (mem_filter.mp hS).1 hp)
    rw [rem_gp_eq A N (X : ℝ) S hSp]
  have hrem_sum := rem_sum_bound N Bs hG
  have h3pow : (3 : ℝ) ^ Bs.length ≤ (Real.log N) ^ 2 := by
    have hlen_pos : 1 ≤ Bs.length := dyadicBlocks_length_pos Z 0
    have h2pow := dyadicBlocks_length_bound Z 0 hZ_ge
    have hL10 := log_10000_ge
    have h2le : (2 : ℝ) ^ (Bs.length - 1) ≤ Real.log N / 20 := by
      have h1 : 2 * (Real.log Z / Real.log (10000 : ℝ)) ≤ Real.log Z := by
        have hdiv : Real.log Z / Real.log (10000 : ℝ) ≤ Real.log Z / 2 :=
          div_le_div_of_nonneg_left hlogZ_pos.le (by norm_num) (by linarith [hL10])
        linarith [hdiv]
      linarith [h2pow, h1, hlogZ_le]
    have h34 : (3 : ℝ) ^ (Bs.length - 1) ≤ (4 : ℝ) ^ (Bs.length - 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h42 : (4 : ℝ) ^ (Bs.length - 1) = ((2 : ℝ) ^ (Bs.length - 1)) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    have hsplit : (3 : ℝ) ^ Bs.length = 3 * (3 : ℝ) ^ (Bs.length - 1) := by
      conv_lhs => rw [show Bs.length = Bs.length - 1 + 1 by omega]
      rw [pow_succ']
    rw [hsplit]
    have hsq : ((2 : ℝ) ^ (Bs.length - 1)) ^ 2 ≤ (Real.log N / 20) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2le 2
    have h3sq : 3 * (Real.log N / 20) ^ 2 ≤ (Real.log N) ^ 2 := by
      have : (0 : ℝ) ≤ (Real.log N) ^ 2 := sq_nonneg _
      linarith [show 3 * (Real.log N / 20) ^ 2 = (3 / 400 : ℝ) * (Real.log N) ^ 2 by ring]
    linarith [h34, h42, hsq, h3sq]
  have hlev_log : Real.log (lev Bs : ℝ) ≤ 323.75 + 0.9 * Real.log N := by
    have h1 := dyadicBlocks_lev_bound Z 0 hZ_ge
    simp only [Nat.cast_zero, mul_zero, zero_add] at h1
    have h2 := log_10000_le'
    linarith [h1, h2, hlogZ_le]
  have hlev_le : (lev Bs : ℝ) ≤ Real.exp (323.75 + 0.9 * Real.log N) := by
    have hpos : (0 : ℝ) < (lev Bs : ℝ) := by exact_mod_cast lev_pos Bs
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlev_log
  have h1log_le : 1 + Real.log (lev Bs : ℝ) ≤ 2 * Real.log N := by linarith [hlev_log, hlog]
  have hrem_le : (3 : ℝ) ^ Bs.length *
      ∑ S ∈ (univB Bs).powerset.filter (fun S => cL Bs S ≠ 0), |Bonferroni.rem A (gp N) (X : ℝ) S| ≤
      2 * (Real.log N) ^ 3 * Real.exp (323.75 + 0.9 * Real.log N) := by
    rw [hrem_eq]
    have h1 : (lev Bs : ℝ) * (1 + Real.log (lev Bs : ℝ)) ≤
        Real.exp (323.75 + 0.9 * Real.log N) * (2 * Real.log N) :=
      mul_le_mul hlev_le h1log_le (by
        have h1' : (1 : ℝ) ≤ (lev Bs : ℝ) := by exact_mod_cast lev_pos Bs
        have : 0 ≤ Real.log (lev Bs : ℝ) := Real.log_nonneg h1'
        linarith [this]) (Real.exp_pos _).le
    have h2 : (3 : ℝ) ^ Bs.length *
        ∑ S ∈ (univB Bs).powerset.filter (fun S => cL Bs S ≠ 0), |Bonferroni.rem A (DDLemma21.g N) (X : ℝ) S| ≤
        (Real.log N) ^ 2 * (Real.exp (323.75 + 0.9 * Real.log N) * (2 * Real.log N)) :=
      mul_le_mul h3pow (hrem_sum.trans h1)
        (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)
    have heq : (Real.log N) ^ 2 * (Real.exp (323.75 + 0.9 * Real.log N) * (2 * Real.log N)) =
        2 * (Real.log N) ^ 3 * Real.exp (323.75 + 0.9 * Real.log N) := by ring
    linarith [h2, heq]
  have hstrict := main_gt_rem hN hlog
  have hsift_pos : (0 : ℝ) < (sifted A (univB Bs) : ℝ) := by linarith [hbm, hmain_ge, hrem_le, hstrict]
  have hsift_nat : 0 < sifted A (univB Bs) := by exact_mod_cast hsift_pos
  unfold sifted at hsift_nat
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hsift_nat
  rw [mem_filter] at ha
  obtain ⟨haA, hndvd⟩ := ha
  obtain ⟨n, hn, rfl⟩ := mem_image.mp haA
  rw [mem_Icc] at hn
  refine ⟨n, hn.1, by omega, ?_⟩
  intro p hp hpa
  by_contra hlt
  push Not at hlt
  have hpZ : p ≤ Z := Nat.le_floor hlt.le
  have hp_mem : p ∈ univB Bs := by
    rw [huniv, mem_filter, mem_Icc]
    exact ⟨⟨hp.one_lt.le, hpZ⟩, hp⟩
  exact hndvd p hp_mem hpa

/-- For `N ≥ 2` with `4500 ≤ Real.log N`, `TwoAlmostPrimes 40 N` holds unconditionally. -/
theorem twoAlmostPrimes_of_log_ge_4500 {N : ℕ} (hN : 2 ≤ N) (hlog : 4500 ≤ Real.log N)
    (hsmall : ∑ p ∈ Nat.primesBelow 1000, (1 : ℝ) / ((p : ℝ) - 1) ≤ 3.2) :
    TwoAlmostPrimes 40 N := by
  have hS := siftedExists_of_log_ge_4500 hN hlog hsmall
  obtain ⟨a, b, ha, hb, hab, he, ho⟩ := Campbell2026.lemma5_2 hN (by norm_num) hS
  refine ⟨a, b, ha, hb, hab, ?_⟩
  by_cases hE : Even N
  · have := he hE
    have : (bigOmega (a * b) : ℝ) < 41 := by linarith
    have : bigOmega (a * b) < 41 := by exact_mod_cast this
    omega
  · have := ho hE
    have : (bigOmega (a * b) : ℝ) < 41 := by linarith
    have : bigOmega (a * b) < 41 := by exact_mod_cast this
    omega

end LeanLab.AlmostPrimes.AnalyticLargeBrun

