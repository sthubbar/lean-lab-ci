import LeanLab.ChirreHagen2025.Decomp391b
import LeanLab.ChirreHagen2025.Decomp272c

/-!
P0075 page 3 first bound after equation 2.1.
Johnston, Ramare and Trudgian 2023 Lemma 10 pages 3 to 4.
https://arxiv.org/abs/2303.13785
AI wrote this Lean code. Goldbach is open.
-/
namespace LeanLab.ChirreHagen2025.Decomp358d
open ArithmeticFunction

namespace Cert

/- Copied from RamareSaouter2003/Decomp537a to avoid its heavy import closure. -/
theorem log_five_bounds : (1.6094378 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1.6094380 := by
  have h := Real.sum_range_sub_log_div_le (x := (1 / 9 : ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  have hl : Real.log (5 : ℝ) = Real.log ((5 : ℝ) / 4) + 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num : (5 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
    have hh : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [hh]
    ring
  obtain ⟨ha, hb⟩ := abs_le.mp h
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

theorem euler_constant_upper : Real.eulerMascheroniConstant < (0.578 : ℝ) := by
  have hq : harmonic 1000 ≤ (7.485471 : ℚ) := by decide +kernel
  have hr : (harmonic 1000 : ℝ) ≤ 7.485471 := by
    calc
      _ ≤ ((7.485471 : ℚ) : ℝ) := Rat.cast_le.mpr hq
      _ = _ := by norm_num
  have hl : Real.log (1000 : ℝ) = 3 * (Real.log 2 + Real.log 5) := by
    rw [show (1000 : ℝ) = (2 * 5) ^ 3 by norm_num, Real.log_pow,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (5 : ℝ) ≠ 0)]
    norm_num
  have he := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1000
  change Real.eulerMascheroniConstant < (harmonic 1000 : ℝ) - Real.log 1000 at he
  linarith [Real.log_two_gt_d9, log_five_bounds.1]

/-! ### Real-analytic inputs (all from Mathlib) -/
/-- Copy of the lab's `log_enclosure`
(ChenDoubleSieve/Feed1122_Burst9Matrix_entry_5_0_p2_kit.lean, line 671). -/
theorem log_encl {y x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy : y = (1 + x) / (1 - x)) (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) ≤ Real.log y ∧
      Real.log y ≤ 2 * (∑ i ∈ Finset.range n, x ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) +
        2 * (x ^ (2 * n + 1) / (1 - x ^ 2)) := by
  have hxabs : |x| < 1 := by rw [abs_of_nonneg hx0]; exact hx1
  have hlo := Real.sum_range_le_log_div hx0 hx1 n
  have hhi := (abs_le.mp (Real.sum_range_sub_log_div_le hxabs n)).2
  rw [abs_of_nonneg hx0] at hhi
  have hlog : (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x)) = 1 / 2 * Real.log y := by rw [hy]
  constructor
  · linarith
  · linarith
/-- Floor division plus one is an upper bound. -/
theorem div_le_cast_div_succ (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have h : a < a / b * b + b := Nat.lt_div_mul_add hb   -- RISK: NAME UNSURE (a < a/b*b + b)
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h' : (a : ℝ) < ((a / b : ℕ) : ℝ) * b + b := by exact_mod_cast h
  rw [div_le_iff₀ hb']
  calc (a : ℝ) ≤ ((a / b : ℕ) : ℝ) * b + b := h'.le
    _ = (((a / b : ℕ) : ℝ) + 1) * b := by ring

/-! ### Rounded atanh increments -/
def D : ℕ := 1000000000000000000
def termL (N i : ℕ) : ℕ := 2 * D / ((2 * i + 1) * N ^ (2 * i + 1))
def sumL (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumL N k + termL N k
def sumU (N : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sumU N k + (termL N k + 1)
def tailU (N : ℕ) : ℕ := 2 * D / (N ^ 11 * (N * N - 1)) + 1
def upNat (n : ℕ) : ℕ := sumU (2 * n + 1) 6 + tailU (2 * n + 1)
def loNat (n : ℕ) : ℕ := sumL (2 * n + 1) 6
theorem D_pos : (0 : ℝ) < D := by unfold D; norm_num
theorem term_eq (N i : ℕ) (hN : 0 < N) :
    (D : ℝ) * (2 * ((1 / (N : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1))) =
      ((2 * D : ℕ) : ℝ) / (((2 * i + 1) * N ^ (2 * i + 1) : ℕ) : ℝ) := by
  have h1 : (N : ℝ) ≠ 0 := by positivity
  have h2 : (2 * (i : ℝ) + 1) ≠ 0 := by positivity
  rw [div_pow, one_pow]
  push_cast
  field_simp
theorem sumL_le (N : ℕ) (hN : 0 < N) (k : ℕ) :
    (sumL N k : ℝ) ≤ (D : ℝ) *
      (2 * ∑ i ∈ Finset.range k, (1 / (N : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1)) := by
  induction k with
  | zero => simp [sumL]
  | succ k ih =>
    have h1 := term_eq N k hN
    have h2 : ((termL N k : ℕ) : ℝ) ≤
        ((2 * D : ℕ) : ℝ) / (((2 * k + 1) * N ^ (2 * k + 1) : ℕ) : ℝ) := by
      unfold termL; exact Nat.cast_div_le
    rw [Finset.sum_range_succ, mul_add, mul_add]
    simp only [sumL, Nat.cast_add]
    linarith
theorem sumU_ge (N : ℕ) (hN : 0 < N) (k : ℕ) :
    (D : ℝ) * (2 * ∑ i ∈ Finset.range k, (1 / (N : ℝ)) ^ (2 * i + 1) / (2 * (i : ℝ) + 1))
      ≤ (sumU N k : ℝ) := by
  induction k with
  | zero => simp [sumU]
  | succ k ih =>
    have h1 := term_eq N k hN
    have h2 := div_le_cast_div_succ (2 * D) ((2 * k + 1) * N ^ (2 * k + 1))
      (Nat.mul_pos (by omega) (Nat.pow_pos hN))   -- RISK: Nat.pow_pos implicit args
    rw [Finset.sum_range_succ, mul_add, mul_add]
    simp only [sumU, termL, Nat.cast_add, Nat.cast_one]
    linarith
theorem tail_le (N : ℕ) (hN : 2 ≤ N) :
    (D : ℝ) * (2 * ((1 / (N : ℝ)) ^ (2 * 6 + 1) / (1 - (1 / (N : ℝ)) ^ 2)))
      ≤ (tailU N : ℝ) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h4 : 4 ≤ N * N := by nlinarith
  have hcast : ((N ^ 11 * (N * N - 1) : ℕ) : ℝ) = (N : ℝ) ^ 11 * ((N : ℝ) * N - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N * N)]; push_cast; ring
  have hden : 0 < N ^ 11 * (N * N - 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have h := div_le_cast_div_succ (2 * D) (N ^ 11 * (N * N - 1)) hden
  have hx2 : (1 / (N : ℝ)) ^ 2 < 1 := by
    rw [div_pow, one_pow, div_lt_one (by positivity)]; nlinarith
  have hne : (1 : ℝ) - (1 / (N : ℝ)) ^ 2 ≠ 0 := by linarith
  have hne2 : (N : ℝ) * N - 1 ≠ 0 := by nlinarith
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have key : (1 / (N : ℝ)) ^ (2 * 6 + 1) / (1 - (1 / (N : ℝ)) ^ 2) =
      1 / ((N : ℝ) ^ 11 * ((N : ℝ) * N - 1)) := by
    rw [div_eq_div_iff hne (mul_ne_zero (pow_ne_zero _ hN0) hne2)]
    rw [one_div, inv_pow, inv_pow]
    field_simp
    try ring
  have heq : (D : ℝ) * (2 * ((1 / (N : ℝ)) ^ (2 * 6 + 1) / (1 - (1 / (N : ℝ)) ^ 2))) =
      ((2 * D : ℕ) : ℝ) / ((N ^ 11 * (N * N - 1) : ℕ) : ℝ) := by
    rw [key, hcast]; push_cast; ring
  unfold tailU
  rw [heq, Nat.cast_add, Nat.cast_one]; exact h
/-- Increment enclosure: `lo(n)/D ≤ log(n+1) - log n ≤ up(n)/D`. -/
theorem incr_bounds (n : ℕ) (hn : 1 ≤ n) :
    (loNat n : ℝ) / D ≤ Real.log ((n : ℝ) + 1) - Real.log n ∧
      Real.log ((n : ℝ) + 1) - Real.log n ≤ (upNat n : ℝ) / D := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : ((2 * n + 1 : ℕ) : ℝ) = 2 * n + 1 := by push_cast; ring
  have hx0 : (0 : ℝ) ≤ 1 / ((2 * n + 1 : ℕ) : ℝ) := by positivity
  have hx1 : 1 / ((2 * n + 1 : ℕ) : ℝ) < 1 := by
    rw [hNr, div_lt_one (by linarith)]; linarith
  have hy : ((n : ℝ) + 1) / n =
      (1 + 1 / ((2 * n + 1 : ℕ) : ℝ)) / (1 - 1 / ((2 * n + 1 : ℕ) : ℝ)) := by
    rw [hNr]
    have h1 : (2 * (n : ℝ) + 1) ≠ 0 := by linarith
    have h2 : (n : ℝ) ≠ 0 := by linarith
    field_simp <;> ring   -- RISK: fallback `rw [div_eq_div_iff ..]; ring`
  have hlog : Real.log (((n : ℝ) + 1) / n) = Real.log ((n : ℝ) + 1) - Real.log n :=
    Real.log_div (by linarith) (by linarith)
  obtain ⟨hlo, hhi⟩ := log_encl hx0 hx1 hy 6
  rw [hlog] at hlo hhi
  have hL := sumL_le (2 * n + 1) (by omega) 6
  have hU := sumU_ge (2 * n + 1) (by omega) 6
  have hT := tail_le (2 * n + 1) (by omega)
  have hlo' := mul_le_mul_of_nonneg_left hlo D_pos.le
  have hhi' := mul_le_mul_of_nonneg_left hhi D_pos.le
  rw [mul_add] at hhi'
  constructor
  · rw [div_le_iff₀ D_pos]; unfold loNat; linarith
  · rw [le_div_iff₀ D_pos]; unfold upNat; rw [Nat.cast_add]; linarith

/-! ### Log tables -/
def Aseq : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => Aseq (n + 1) + upNat (n + 1)
def Bseq : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => Bseq (n + 1) + loNat (n + 1)
theorem Aseq_succ (n : ℕ) (hn : 1 ≤ n) : Aseq (n + 1) = Aseq n + upNat n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rfl   -- RISK: fallback `simp [Aseq]`
theorem Bseq_succ (n : ℕ) (hn : 1 ≤ n) : Bseq (n + 1) = Bseq n + loNat n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rfl
theorem log_bounds (n : ℕ) (hn : 1 ≤ n) :
    (Bseq n : ℝ) / D ≤ Real.log n ∧ Real.log n ≤ (Aseq n : ℝ) / D := by
  induction n, hn using Nat.le_induction with
  | base => simp [Aseq, Bseq]
  | succ k hk ih =>
    obtain ⟨hlo, hhi⟩ := incr_bounds k hk
    rw [Aseq_succ k hk, Bseq_succ k hk]
    push_cast
    rw [add_div, add_div]
    constructor <;> linarith [ih.1, ih.2]

/-! ### Von Mangoldt facts (Mathlib) -/
theorem vm_pow_le (d k : ℕ) (hk : k ≠ 0) :
    vonMangoldt (d ^ k) ≤ Real.log ((d ^ k : ℕ) : ℝ) / k := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [vonMangoldt_apply_pow hk, Nat.cast_pow, Real.log_pow,   -- RISK: NAME UNSURE vonMangoldt_apply_pow
    mul_div_cancel_left₀ _ hk']
  exact vonMangoldt_le_log
theorem vm_coprime_mul (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Nat.Coprime a b) :
    vonMangoldt (a * b) = 0 := by
  rw [vonMangoldt_eq_zero_iff]
  intro hpp
  rcases (hab.isPrimePow_dvd_mul hpp).mp dvd_rfl with h | h
  · have := Nat.le_of_dvd (by omega) h; nlinarith
  · have := Nat.le_of_dvd (by omega) h; nlinarith

/-! ### Computable per-n contribution -/
def plist : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
  67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
  167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263,
  269, 271, 277, 281, 283, 293, 307, 311, 313]
def firstDiv (n : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => if n % d = 0 then d else firstDiv n ds
/-- Tail-recursive stripping: `strip d f k m` with invariant `d^k * m` preserved. -/
def strip (d : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, k, m => (k, m)
  | f + 1, k, m => if m % d = 0 then strip d f (k + 1) (m / d) else (k, m)
theorem strip_spec (d : ℕ) : ∀ (f k m : ℕ),
    d ^ (strip d f k m).1 * (strip d f k m).2 = d ^ k * m
  | 0, k, m => rfl
  | f + 1, k, m => by
    simp only [strip]   -- RISK: fallback `unfold strip`
    split_ifs with h
    · rw [strip_spec d f (k + 1) (m / d), pow_succ, mul_assoc,
        Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)]
    · rfl
def cvalCore (n A d : ℕ) (p : ℕ × ℕ) : ℕ :=
  if p.2 = 1 ∧ p.1 ≠ 0 then A / (p.1 * n) + 1
  else if p.1 ≠ 0 ∧ 2 ≤ d ∧ p.2 ≠ 1 ∧ Nat.gcd (d ^ p.1) p.2 = 1 then 0
  else A / n + 1
def cval (n A : ℕ) : ℕ := cvalCore n A (firstDiv n plist) (strip (firstDiv n plist) 17 0 n)
theorem cvalCore_sound (n A d : ℕ) (p : ℕ × ℕ) (hs : d ^ p.1 * p.2 = n) (hn : 2 ≤ n)
    (hA : Real.log n ≤ (A : ℝ) / D) :
    vonMangoldt n / (n : ℝ) ≤ (cvalCore n A d p : ℝ) / D := by
  have hD := D_pos
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hdef : vonMangoldt n / (n : ℝ) ≤ ((A / n + 1 : ℕ) : ℝ) / D := by
    have h1 : vonMangoldt n ≤ (A : ℝ) / D := vonMangoldt_le_log.trans hA
    have h2 := div_le_cast_div_succ A n (by omega)
    calc vonMangoldt n / (n : ℝ) ≤ ((A : ℝ) / D) / n := by gcongr
      _ = ((A : ℝ) / n) / D := by ring
      _ ≤ (((A / n : ℕ) : ℝ) + 1) / D := by gcongr
      _ = ((A / n + 1 : ℕ) : ℝ) / D := by push_cast; ring
  unfold cvalCore
  split_ifs with h1 h2
  · obtain ⟨hs1, hk⟩ := h1
    rw [hs1, mul_one] at hs
    have h0 := vm_pow_le d p.1 hk
    rw [hs] at h0
    have h3 : vonMangoldt n ≤ ((A : ℝ) / D) / p.1 := h0.trans (by gcongr)
    have h4 := div_le_cast_div_succ A (p.1 * n) (Nat.mul_pos (Nat.pos_of_ne_zero hk) (by omega))
    calc vonMangoldt n / (n : ℝ) ≤ (((A : ℝ) / D) / p.1) / n := by gcongr
      _ = ((A : ℝ) / ((p.1 * n : ℕ) : ℝ)) / D := by push_cast; ring
      _ ≤ (((A / (p.1 * n) : ℕ) : ℝ) + 1) / D := by gcongr
      _ = ((A / (p.1 * n) + 1 : ℕ) : ℝ) / D := by push_cast; ring
  · obtain ⟨hk, hd2, hs1, hg⟩ := h2
    have hs0 : p.2 ≠ 0 := by
      rintro h0; rw [h0, mul_zero] at hs; omega
    have ha : 2 ≤ d ^ p.1 := le_trans hd2 (Nat.le_self_pow hk d)   -- RISK: NAME UNSURE
    have hz : vonMangoldt n = 0 := by
      rw [← hs]; exact vm_coprime_mul (d ^ p.1) p.2 ha (by omega) hg
    rw [hz]; simp
  · exact hdef
theorem cval_sound (n A : ℕ) (hn : 2 ≤ n) (hA : Real.log n ≤ (A : ℝ) / D) :
    vonMangoldt n / (n : ℝ) ≤ (cval n A : ℝ) / D := by
  unfold cval
  exact cvalCore_sound n A _ _ (by rw [strip_spec, pow_zero, one_mul]) hn hA

/-! ### Partial-sum table -/
def Tseq : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => Tseq (n + 1) + cval (n + 2) (Aseq (n + 2))
theorem Tseq_succ (n : ℕ) (hn : 1 ≤ n) : Tseq (n + 1) = Tseq n + cval (n + 1) (Aseq (n + 1)) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rfl
theorem sum_le_Tseq (m : ℕ) (hm : 1 ≤ m) :
    (∑ n ∈ Finset.Icc 1 m, vonMangoldt n / (n : ℝ)) ≤ (Tseq m : ℝ) / D := by
  induction m, hm using Nat.le_induction with
  | base => simp [Tseq]   -- RISK: needs simp lemma Λ 1 = 0 (`vonMangoldt_apply_one`)
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Tseq_succ k hk,   -- RISK: NAME UNSURE
      Nat.cast_add (Tseq k), add_div]
    have hc := cval_sound (k + 1) (Aseq (k + 1)) (by omega) (log_bounds (k + 1) (by omega)).2
    linarith

/-! ### Kernel checker -/
def okNat (m A B T : ℕ) : Bool :=
  decide (73 ≤ m → T + 578000000000000000 ≤ B + 13 * 10 ^ 54 / (10 * A * A))
def go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, n, A, B, T, n1, A1, B1, T1 => decide (n = n1 ∧ A = A1 ∧ B = B1 ∧ T = T1)
  | f + 1, n, A, B, T, n1, A1, B1, T1 =>
    okNat (n + 1) (A + upNat n) (B + loNat n) (T + cval (n + 1) (A + upNat n)) &&
      go f (n + 1) (A + upNat n) (B + loNat n) (T + cval (n + 1) (A + upNat n)) n1 A1 B1 T1
theorem go_sound : ∀ (f n n1 A1 B1 T1 : ℕ), 1 ≤ n →
    go f n (Aseq n) (Bseq n) (Tseq n) n1 A1 B1 T1 = true →
    (n1 = n + f ∧ A1 = Aseq (n + f) ∧ B1 = Bseq (n + f) ∧ T1 = Tseq (n + f)) ∧
      ∀ j, n < j → j ≤ n + f → okNat j (Aseq j) (Bseq j) (Tseq j) = true
  | 0, n, n1, A1, B1, T1, _, h => by
    simp only [go, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h1 h2 h3 h4
    exact ⟨⟨rfl, rfl, rfl, rfl⟩, fun j hj1 hj2 => by omega⟩
  | f + 1, n, n1, A1, B1, T1, hn, h => by
    simp only [go, Bool.and_eq_true] at h
    rw [← Aseq_succ n hn, ← Bseq_succ n hn, ← Tseq_succ n hn] at h
    obtain ⟨hok, hrest⟩ := h
    obtain ⟨⟨e1, e2, e3, e4⟩, hall⟩ := go_sound f (n + 1) n1 A1 B1 T1 (by omega) hrest
    have hidx : n + 1 + f = n + (f + 1) := by omega
    rw [hidx] at e1 e2 e3 e4 hall
    refine ⟨⟨e1, e2, e3, e4⟩, fun j hj1 hj2 => ?_⟩
    rcases Nat.lt_or_ge (n + 1) j with hj | hj
    · exact hall j hj hj2
    · obtain rfl : j = n + 1 := by omega
      exact hok
/-- Window boundary states (n, A_n, B_n, T_n), from the exact Python emulation
(plan J013292). -/
def bd : ℕ → ℕ × ℕ × ℕ × ℕ
  | 0 => (1, 0, 0, 0)
  | 1 => (5000, 8517194497469782825, 8517193084483828564, 7939929084714602326)
  | 2 => (10000, 9210341678029758121, 9210340265043768860, 8634642961075030146)
  | 3 => (15000, 9615806786137952509, 9615805373151928248, 9038039686854784195)
  | 4 => (20000, 9903488858589763441, 9903487445603704180, 9325177870188374889)
  | 5 => (25000, 10126632409904003194, 10126630996917908933, 9549706715502804958)
  | 6 => (30000, 10308953966697987828, 10308952553711858567, 9730559173276991742)
  | 7 => (35000, 10463104646525276092, 10463103233539111831, 9886819479629764802)
  | 8 => (40000, 10596636039149828707, 10596634626163629446, 10019805228704406039)
  | 9 => (45000, 10714419074806242161, 10714417661820007900, 10138383930007220506)
  | 10 => (50000, 10819779590464098472, 10819778177477829211, 10242297628905474552)
  | 11 => (55000, 10915089770268453340, 10915088357282149079, 10337354079953228535)
  | 12 => (60000, 11002101147258113104, 11002099734271773843, 10426644260172163231)
  | 13 => (65000, 11082143854931679569, 11082142441945305308, 10503822048745207591)
  | 14 => (70000, 11156251827085431480, 11156250414099022219, 10576973421509266493)
  | 15 => (75000, 11225244698572412916, 11225243285585968655, 10647891509791081267)
  | 16 => (80000, 11289783219710014079, 11289781806723534818, 10712614442024714758)
  | 17 => (85000, 11350407841526478920, 11350406428539964659, 10773135098213100812)
  | 18 => (90000, 11407566255366457485, 11407564842379908224, 10829910071707662191)
  | 19 => (95000, 11461633476636763238, 11461632063650178977, 10884876415312828941)
  | 20 => (100000, 11512926771024343752, 11512925358037724491, 10936266099379331517)
  | _ => (0, 0, 0, 0)
def fuel (i : ℕ) : ℕ := if i = 0 then 4999 else 5000
def winOK (i : ℕ) : Bool :=
  go (fuel i) (bd i).1 (bd i).2.1 (bd i).2.2.1 (bd i).2.2.2
    (bd (i + 1)).1 (bd (i + 1)).2.1 (bd (i + 1)).2.2.1 (bd (i + 1)).2.2.2
-- RISK: kernel time, 5000 steps per window; see Section 4.
theorem w00 : winOK 0 = true := by decide +kernel
theorem w01 : winOK 1 = true := by decide +kernel
theorem w02 : winOK 2 = true := by decide +kernel
theorem w03 : winOK 3 = true := by decide +kernel
theorem w04 : winOK 4 = true := by decide +kernel
theorem w05 : winOK 5 = true := by decide +kernel
theorem w06 : winOK 6 = true := by decide +kernel
theorem w07 : winOK 7 = true := by decide +kernel
theorem w08 : winOK 8 = true := by decide +kernel
theorem w09 : winOK 9 = true := by decide +kernel
theorem w10 : winOK 10 = true := by decide +kernel
theorem w11 : winOK 11 = true := by decide +kernel
theorem w12 : winOK 12 = true := by decide +kernel
theorem w13 : winOK 13 = true := by decide +kernel
theorem w14 : winOK 14 = true := by decide +kernel
theorem w15 : winOK 15 = true := by decide +kernel
theorem w16 : winOK 16 = true := by decide +kernel
theorem w17 : winOK 17 = true := by decide +kernel
theorem w18 : winOK 18 = true := by decide +kernel
theorem w19 : winOK 19 = true := by decide +kernel
theorem allWin : ∀ i, i < 20 → winOK i = true := by
  intro i hi
  interval_cases i
  exacts [w00, w01, w02, w03, w04, w05, w06, w07, w08, w09, w10, w11, w12, w13, w14, w15,
    w16, w17, w18, w19]
theorem chain : ∀ i, i ≤ 20 →
    (1 ≤ (bd i).1 ∧ (bd i).2.1 = Aseq (bd i).1 ∧ (bd i).2.2.1 = Bseq (bd i).1 ∧
      (bd i).2.2.2 = Tseq (bd i).1) ∧
      ∀ j, 1 < j → j ≤ (bd i).1 → okNat j (Aseq j) (Bseq j) (Tseq j) = true
  | 0, _ => ⟨⟨by decide, rfl, rfl, rfl⟩, fun j h1 h2 => by
      have : (bd 0).1 = 1 := rfl
      omega⟩
  | i + 1, hi => by
    obtain ⟨⟨hn, hA, hB, hT⟩, hok⟩ := chain i (by omega)
    have hw := allWin i (by omega)
    unfold winOK at hw
    rw [hA, hB, hT] at hw   -- RISK: motive; fallback `simp only [hA, hB, hT] at hw`
    obtain ⟨⟨e1, e2, e3, e4⟩, hall⟩ := go_sound (fuel i) (bd i).1 _ _ _ _ hn hw
    refine ⟨⟨by omega, by rw [e1]; exact e2, by rw [e1]; exact e3, by rw [e1]; exact e4⟩, ?_⟩
    intro j hj1 hj2
    rcases Nat.lt_or_ge (bd i).1 j with h | h
    · exact hall j h (by omega)
    · exact hok j hj1 h
theorem ok_all (m : ℕ) (hm : 73 ≤ m) (hmtop : m < 100000) :
    okNat m (Aseq m) (Bseq m) (Tseq m) = true :=
  (chain 20 le_rfl).2 m (by omega) (by show m ≤ 100000; omega)

end Cert

/-- LEAF. Johnston, Ramare and Trudgian 2023 page 4 proof of Lemma 10.
The extension below ten to the fifth is a finite computation. P0075 page 3
needs only integer endpoints at least 73. No complex estimate occurs here. -/
theorem mangoldt_small_range (m : ℕ) (hm : 73 ≤ m) (hmtop : m < 100000) :
    (∑ n ∈ Finset.Icc 1 m, vonMangoldt n / (n : ℝ)) ≤
      Real.log (m : ℝ) - Real.eulerMascheroniConstant +
        1.3 / Real.log (m : ℝ) ^ 2 := by
  have hok := Cert.ok_all m hm hmtop
  simp only [Cert.okNat, decide_eq_true_eq] at hok
  have hnat := hok hm
  have hS := Cert.sum_le_Tseq m (by omega)
  obtain ⟨hlB, hlA⟩ := Cert.log_bounds m (by omega)
  have hγ := Cert.euler_constant_upper   -- γ < 0.578, sorry-free in lab
  have hDv : (Cert.D : ℝ) = 1000000000000000000 := by unfold Cert.D; norm_num
  have hDpos := Cert.D_pos
  have hpos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hApos : (0 : ℝ) < (Cert.Aseq m : ℝ) := by
    by_contra h
    push_neg at h
    have h1 : (Cert.Aseq m : ℝ) / Cert.D ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hDpos.le
    linarith
  have hsq : Real.log (m : ℝ) ^ 2 ≤ ((Cert.Aseq m : ℝ) / Cert.D) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul hlA hlA hpos.le (hpos.le.trans hlA)
  have h13 : (1.3 : ℝ) / ((Cert.Aseq m : ℝ) / Cert.D) ^ 2 ≤ 1.3 / Real.log (m : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos hpos 2) hsq
  have hQ : ((13 * 10 ^ 54 / (10 * Cert.Aseq m * Cert.Aseq m) : ℕ) : ℝ) / Cert.D ≤
      (1.3 : ℝ) / ((Cert.Aseq m : ℝ) / Cert.D) ^ 2 := by
    have h0 : ((13 * 10 ^ 54 / (10 * Cert.Aseq m * Cert.Aseq m) : ℕ) : ℝ) ≤
        ((13 * 10 ^ 54 : ℕ) : ℝ) / ((10 * Cert.Aseq m * Cert.Aseq m : ℕ) : ℝ) := Nat.cast_div_le
    calc ((13 * 10 ^ 54 / (10 * Cert.Aseq m * Cert.Aseq m) : ℕ) : ℝ) / Cert.D
        ≤ (((13 * 10 ^ 54 : ℕ) : ℝ) / ((10 * Cert.Aseq m * Cert.Aseq m : ℕ) : ℝ)) / Cert.D := by gcongr
      _ = (1.3 : ℝ) / ((Cert.Aseq m : ℝ) / Cert.D) ^ 2 := by
        rw [hDv]; push_cast; rw [show (1.3 : ℝ) = 13 / 10 by norm_num]; ring
  have hcast : (Cert.Tseq m : ℝ) + 578000000000000000 ≤
      (Cert.Bseq m : ℝ) + ((13 * 10 ^ 54 / (10 * Cert.Aseq m * Cert.Aseq m) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hdiv : (Cert.Tseq m : ℝ) / Cert.D + 0.578 ≤
      (Cert.Bseq m : ℝ) / Cert.D + ((13 * 10 ^ 54 / (10 * Cert.Aseq m * Cert.Aseq m) : ℕ) : ℝ) / Cert.D := by
    rw [hDv]; linarith
  linarith

/-- LEAF. Johnston, Ramare and Trudgian 2023 page 4 proof of Lemma 10,
first display. Lemma 9 with Lemmas 6 and 7 gives 0.67 above ten to the fifth.
Only the upper half of the source's absolute error estimate is needed. -/
theorem mangoldt_large_range (m : ℕ) (hm : 100000 ≤ m) :
    (∑ n ∈ Finset.Icc 1 m, vonMangoldt n / (n : ℝ)) ≤
      Real.log (m : ℝ) - Real.eulerMascheroniConstant +
        0.67 / Real.log (m : ℝ) ^ 2 := by
  exact Decomp391b.mangoldt_large_range m hm

/-- P0075 page 3 first bound after equation 2.1, the triangle inequality.
This elementary part does not use the cited real Mangoldt estimate. -/
theorem mangoldt_complex_sum_le (s : ℂ) (hs : 1 ≤ s.re) (m : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 m, (vonMangoldt n : ℂ) / (n : ℂ) ^ s‖ ≤
      ∑ n ∈ Finset.Icc 1 m, vonMangoldt n / (n : ℝ) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hn0 : (0 : ℝ) < n := by linarith
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (vonMangoldt_nonneg), ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hn0]
  apply div_le_div_of_nonneg_left vonMangoldt_nonneg hn0
  simpa using Real.rpow_le_rpow_of_exponent_le hn1 hs

/-- P0075 page 3. Exact target statement from Decomp272c.
CONDITIONAL ON the separate finite and analytic parts of the cited Lemma 10. -/
theorem finite_mangoldt_bound (σ t : ℝ) (hσ : 1 < σ) (hσtop : σ < 2)
    (ht : 100 ≤ |t|) (N : ℕ) (hN : 74 ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 (N - 1),
      (vonMangoldt n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + t * Complex.I)‖ ≤
      Real.log ((N : ℝ) - 1) - Real.eulerMascheroniConstant +
        1.3 / Real.log ((N : ℝ) - 1) ^ 2 := by
  have heq : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    exact_mod_cast (Nat.cast_sub (show 1 ≤ N by omega) : ((N - 1 : ℕ) : ℝ) = _)
  apply (mangoldt_complex_sum_le ((σ : ℂ) + t * Complex.I)
    (by simpa using hσ.le) (N - 1)).trans
  rw [← heq]
  by_cases hsmall : N - 1 < 100000
  · exact mangoldt_small_range (N - 1) (by omega) hsmall
  · apply (mangoldt_large_range (N - 1) (by omega)).trans
    gcongr
    norm_num

end LeanLab.ChirreHagen2025.Decomp358d
