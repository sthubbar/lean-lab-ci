import LeanLab.ExceptionalSet.SPLIT_leaf_high_j0_large_phase_strip
import LeanLab.ExceptionalSet.ParityDetector3382
import LeanLab.ExceptionalSet.TwistedPhase745
import LeanLab.PNTPort.LargeSieve.Basic

/-!
Burst burst-20261122 feed1122, session S89. Split of `Decomp553b.leaf_high_j0_off_lattice_block_small`
of `SPLIT_leaf_high_j0_large_phase_strip.lean`, P0082 Brüdern and Perelli 1998, page 370, the
proof of Lemma 9: displays 40 and 41 detect the parity of `[F(n)]` by the shifted sums
`Φ(α - h/2)`, and the last paragraph of page 370 bounds every shifted sum by Theorem 2,
page 354.

Leaves:
* `leaf_high_j0_parity_expansion`, HARD: the parity filtered block sum over the upper block
  `(3N/4, N]` is at most a constant times `N/H` plus the shifted plain sums `S(t - h/2)`,
  `|h| ≤ H`, plus the plain sums `S(k)`, `1 ≤ k ≤ H`, at the integer frequencies that carry
  the truncation error near the jumps of the parity indicator. This is the truncated Fourier
  expansion of displays 40 and 41 in majorant form.
* `leaf_high_j0_block_theorem2`, HARD: Theorem 2 of page 354 for the plain sum over the block
  `(3N/4, N]` on the range `F^(-c) ≤ |α| ≤ F^C`.
* `leaf_high_j0_off_lattice_bookkeeping`, the eventual size comparisons of `E`, `⌈E⌉` and
  `F^C` and the final absorption into `N E^(-5/6)`, pure real analysis.

The assembly `leaf_high_j0_off_lattice_block_small_split` uses these and the proved
`leaf_high_j0_strip_index_bounded`, which shows that every half integer with index above
`E^(3/4)` is automatically off the strips. No existing file is edited.
AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Decomp553b

open Real Finset MeasureTheory Set
open LeanLab.ExceptionalSet.U1539 (nu calE majorArcs eC)
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.UpJ200.Decomp539a
open LeanLab.ExceptionalSet.Decomp553a

namespace Feed1122p2S133base

/-- `e(a + b) = e(a) e(b)`. -/
theorem eC_add (a b : ℝ) : eC (a + b) = eC a * eC b := by
  simp only [eC]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `‖e(x)‖ = 1`. -/
theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  simp only [eC]
  rw [show (2 * (π : ℂ) * Complex.I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The detector inserted into a block sum, proved, P0082 page 370 displays 40 and 41: for the
even parity of `[x n]` on any finite block `B` with at most `N` elements. -/
theorem parity_even_of_detector
    (hdet : ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 1 ≤ H →
      ∃ (a : ℤ → ℂ) (q₀ : ℝ) (b : ℕ → ℂ),
        (∀ h, ‖a h‖ ≤ C) ∧ 0 ≤ q₀ ∧ q₀ ≤ C / H ∧ (∀ k, ‖b k‖ ≤ C) ∧
        ∀ x : ℝ,
          ‖(if Even ⌊x⌋ then (1 : ℂ) else 0) -
              ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x)‖ ≤
            q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x)).re) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Finset ℕ) (x : ℕ → ℝ) (N H : ℕ), B.card ≤ N → 1 ≤ H → ∀ t : ℝ,
      ‖∑ n ∈ B.filter (fun n => Even ⌊x n⌋), eC (t * x n)‖ ≤
        C * ((N : ℝ) / H +
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ +
          ∑ k ∈ Finset.Icc (1 : ℕ) H, ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖) := by
  obtain ⟨C, hC, hD⟩ := hdet
  refine ⟨C, hC, fun B x N H hcard hH t => ?_⟩
  obtain ⟨a, q₀, b, ha, hq0, hq, hb, hx⟩ := hD H hH
  set ind : ℕ → ℂ := fun n => if Even ⌊x n⌋ then (1 : ℂ) else 0 with hinddef
  set P : ℕ → ℂ := fun n =>
    ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * eC (-((h : ℝ) / 2) * x n) with hPdef
  have hphase : ∑ n ∈ B.filter (fun n => Even ⌊x n⌋), eC (t * x n) =
      ∑ n ∈ B, ind n * eC (t * x n) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [hinddef]
    split_ifs <;> simp
  have hsplit : ∑ n ∈ B, ind n * eC (t * x n) =
      ∑ n ∈ B, (ind n - P n) * eC (t * x n) + ∑ n ∈ B, P n * eC (t * x n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    ring
  have hmain : ∑ n ∈ B, P n * eC (t * x n) =
      ∑ h ∈ Finset.Icc (-(H : ℤ)) H, a h * ∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n) := by
    simp only [hPdef, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [mul_assoc, ← eC_add]
    congr 2
    ring
  have hmain_le : ‖∑ n ∈ B, P n * eC (t * x n)‖ ≤
      C * ∑ h ∈ Finset.Icc (-(H : ℤ)) H, ‖∑ n ∈ B, eC ((t - (h : ℝ) / 2) * x n)‖ := by
    rw [hmain, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha h) (norm_nonneg _)
  have herr_pt : ∀ n ∈ B, ‖(ind n - P n) * eC (t * x n)‖ ≤
      q₀ + (∑ k ∈ Finset.Icc (1 : ℕ) H, b k * eC ((k : ℝ) * x n)).re := by
    intro n _
    rw [norm_mul, norm_eC, mul_one]
    exact hx (x n)
  have herr : ‖∑ n ∈ B, (ind n - P n) * eC (t * x n)‖ ≤
      B.card * q₀ + ∑ k ∈ Finset.Icc (1 : ℕ) H, C * ‖∑ n ∈ B, eC ((k : ℝ) * x n)‖ := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum herr_pt).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    rw [← Complex.re_sum, Finset.sum_comm]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
      (Finset.sum_le_sum (fun k _ => ?_)))
    rw [← Finset.mul_sum, norm_mul]
    exact mul_le_mul_of_nonneg_right (hb k) (norm_nonneg _)
  have hcard' : (B.card : ℝ) ≤ N := by exact_mod_cast hcard
  have hq' : (B.card : ℝ) * q₀ ≤ C * ((N : ℝ) / H) := by
    calc (B.card : ℝ) * q₀ ≤ N * (C / H) :=
          mul_le_mul hcard' hq hq0 (Nat.cast_nonneg _)
      _ = C * ((N : ℝ) / H) := by ring
  rw [hphase, hsplit]
  refine (norm_add_le _ _).trans ?_
  have e1 := herr
  rw [← Finset.mul_sum] at e1
  have e2 := hmain_le
  nlinarith [e1, e2, hq']

end Feed1122p2S133base

/-- LEAF: P0082 page 370, displays 40 and 41, the truncated Fourier detection of the parity
of `[F(n)]` on the upper block, in majorant form. HARD. For a constant `C`, every `N`, every
`H ≥ 1` and every `t`, the parity filtered block sum is at most `C` times `N/H` plus the
shifted plain sums `S(t - h/2)` with `|h| ≤ H` plus the plain sums `S(k)` with `1 ≤ k ≤ H`,
where `S(α) = Σ_{3N/4 < n ≤ N} e(α F(n))`.
The printed displays have no `S(k)` terms; this form comes from the majorant and minorant of
Vaaler, Bull. Amer. Math. Soc. 12, 1985. -/
theorem leaf_high_j0_parity_expansion (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N H : ℕ, 1 ≤ H → ∀ t : ℝ,
      ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) t‖ ≤
        C * ((N : ℝ) / H +
          ∑ h ∈ Finset.Icc (-(H : ℤ)) H,
            ‖∑ n ∈ Finset.Ioc (3 * N / 4) N, eC ((t - (h : ℝ) / 2) * F γ n)‖ +
          ∑ k ∈ Finset.Icc (1 : ℕ) H,
            ‖∑ n ∈ Finset.Ioc (3 * N / 4) N, eC ((k : ℝ) * F γ n)‖) := by
  obtain ⟨C, hC, hP⟩ := Feed1122p2S133base.parity_even_of_detector
    (by simpa only [eC] using ParityDetector3382.detector)
  refine ⟨C, hC, fun N H hH t => ?_⟩
  have hindices : indices_high_j0 γ N =
      (Finset.Ioc (3 * N / 4) N).filter (fun n : ℕ => Even ⌊F γ n⌋) := by
    ext n
    simp only [indices_high_j0, Finset.mem_filter, Finset.mem_Ioc, add_zero]
    have hnu : nu γ n = ⌊F γ n⌋ := rfl
    rw [hnu]
    constructor
    · rintro ⟨⟨⟨_, hnN⟩, hEven⟩, hupper⟩
      exact ⟨⟨by omega, hnN⟩, hEven⟩
    · rintro ⟨⟨hupper, hnN⟩, hEven⟩
      exact ⟨⟨⟨by omega, hnN⟩, hEven⟩, by omega⟩
  have hcard : (Finset.Ioc (3 * N / 4) N).card ≤ N := by rw [Nat.card_Ioc]; omega
  rw [hindices, blockPhase]
  simpa only [Int.cast_zero, sub_zero] using
    hP (Finset.Ioc (3 * N / 4) N) (fun n => F γ n) N H hcard hH t

/-- LEAF: P0082 Theorem 2 on page 354 with a linear twist, from Karacuba's Lemma 10 on page 370
applied to `α F(x) + β x` as in section 8 page 377. Class HARD, cited. For `1 < γ < 3/2`,
`0 < c < 1` and `0 < C' < γ - 1` there are `κ' > 0` and `A ≥ 0` such that for every `N ≥ 1`,
every `α` with `F(N)^(-c) ≤ |α| ≤ F(N)^C'` and every real `β`, the sum
`Σ_{N/2 < n ≤ N} e(α F(n) + β n)` is at most `A N exp(-κ' (log N)^(3 - 2γ))`. -/
theorem leaf_theorem2_twisted_S133base (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
        F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' → ∀ β : ℝ,
          ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (α * F γ n + β * n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  exact TwistedPhase745.twisted_half_block γ h1 h2

namespace CompletionS133S133base

open LeanLab.PNTPort.LargeSieve (e e_add e_zero norm_e e_int e_nat_mul dist0 dist0_nonneg
  four_dist0_le norm_geom_le dist0_neg)

theorem eC_eq_e (x : ℝ) : eC x = e x := by
  simp only [eC, e]; congr 1; push_cast; ring

/-- Orthogonality of the additive characters modulo `N` on `[1, N]`. -/
theorem ortho (N : ℕ) (hN : 1 ≤ N) (n m : ℕ) (hn1 : 1 ≤ n) (hnN : n ≤ N) (hm1 : 1 ≤ m)
    (hmN : m ≤ N) :
    ∑ r ∈ range N, e (r * (((n : ℝ) - m) / N)) = if n = m then (N : ℂ) else 0 := by
  split_ifs with h
  · subst h; simp [e_zero]
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    set θ : ℝ := ((n : ℝ) - m) / N with hθ
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
    have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hmN' : (m : ℝ) ≤ N := by exact_mod_cast hmN
    have hθ1 : |θ| < 1 := by
      rw [hθ, abs_div, abs_of_pos hNpos, div_lt_one hNpos, abs_lt]
      constructor <;> linarith
    have hθ0 : θ ≠ 0 := by
      intro h0
      rw [hθ, div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · apply h; exact_mod_cast (sub_eq_zero.mp h0)
      · linarith
    have hd : 0 < dist0 θ := by
      rcases (dist0_nonneg θ).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have h0 : θ - round θ = 0 := abs_eq_zero.mp heq.symm
        have hz : |((round θ : ℤ) : ℝ)| < 1 := by rw [← sub_eq_zero.mp h0]; exact hθ1
        have hz' : |round θ| < 1 := by exact_mod_cast hz
        have hz0 : round θ = 0 := by rw [abs_lt] at hz'; omega
        apply hθ0
        have := sub_eq_zero.mp h0
        rw [this, hz0]; simp
    have hne : e θ ≠ 1 := by
      intro h1
      have := four_dist0_le θ
      rw [h1, sub_self, norm_zero] at this
      linarith
    simp_rw [e_nat_mul]
    rw [geom_sum_eq hne]
    have hpow : e θ ^ N = 1 := by
      rw [← e_nat_mul]
      have : (N : ℝ) * θ = (((n : ℤ) - m : ℤ) : ℝ) := by
        rw [hθ]; push_cast; field_simp
      rw [this, e_int]
    rw [hpow, sub_self, zero_div]

/-- `min(x, 1 - x) ≤ ‖x‖` for `0 ≤ x ≤ 1`. -/
theorem min_le_dist0 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : min x (1 - x) ≤ dist0 x := by
  unfold dist0
  rcases le_or_gt (round x) 0 with hz | hz
  · have : ((round x : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hz
    calc min x (1 - x) ≤ x := min_le_left _ _
      _ ≤ x - round x := by linarith
      _ ≤ |x - round x| := le_abs_self _
  · have : (1 : ℝ) ≤ ((round x : ℤ) : ℝ) := by exact_mod_cast hz
    calc min x (1 - x) ≤ 1 - x := min_le_right _ _
      _ ≤ round x - x := by linarith
      _ ≤ |x - round x| := by rw [abs_sub_comm]; exact le_abs_self _

/-- The coefficient bound for `r` in `[1, N - 1]`. -/
theorem coef_bound (N : ℕ) (u v r : ℕ) (hr0 : 1 ≤ r) (hrN : r < N) :
    ‖∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))‖ ≤ N / (2 * r) + N / (2 * (N - r)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr0
  have hrN' : (r : ℝ) + 1 ≤ N := by exact_mod_cast hrN
  set x : ℝ := (r : ℝ) / N with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one hNpos]; linarith
  have hd : min x (1 - x) ≤ dist0 (-x) := by rw [dist0_neg]; exact min_le_dist0 x hx0.le hx1.le
  have hmin : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  have hsum : ∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N)) =
      e (-((r : ℝ) * (u + 1) / N)) * ∑ k ∈ range (v - u), e (k * (-x)) := by
    have hI : Finset.Ioc u v = Finset.Ico (u + 1) (v + 1) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
    rw [hI, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    have : v + 1 - (u + 1) = v - u := by omega
    rw [this]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [← e_add]; congr 1; rw [hx]; push_cast; field_simp; ring
  rw [hsum, norm_mul, norm_e, one_mul]
  refine (norm_geom_le _ (lt_of_lt_of_le hmin hd)).trans ?_
  have h1 : 1 / (2 * dist0 (-x)) ≤ 1 / (2 * min x (1 - x)) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  refine h1.trans ?_
  have h2 : 1 / (2 * min x (1 - x)) ≤ 1 / (2 * x) + 1 / (2 * (1 - x)) := by
    rcases min_choice x (1 - x) with h | h <;> rw [h]
    · have : 0 ≤ 1 / (2 * (1 - x)) := by
        have : 0 < 1 - x := by linarith
        positivity
      linarith
    · have : 0 ≤ 1 / (2 * x) := by positivity
      linarith
  refine h2.trans (le_of_eq ?_)
  rw [hx]
  have hNr : (0 : ℝ) < N - r := by linarith
  field_simp


/-- The `L¹` norm of the coefficients. -/
theorem coef_sum (N : ℕ) (hN : 1 ≤ N) (u v : ℕ) (hv : v ≤ N) :
    ∑ r ∈ range N, ‖∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))‖ ≤ N * (2 + Real.log N) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Finset.sum_range_succ']
  have hc0 : ‖∑ m ∈ Finset.Ioc u v, e (-(((0 : ℕ) : ℝ) * m / ((M + 1 : ℕ) : ℝ)))‖ ≤ (M + 1 : ℕ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_e, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_Ioc]
    exact_mod_cast (by omega : v - u ≤ M + 1)
  have hcr : ∀ r ∈ range M, ‖∑ m ∈ Finset.Ioc u v, e (-(((r + 1 : ℕ) : ℝ) * m / ((M + 1 : ℕ) : ℝ)))‖ ≤
      ((M + 1 : ℕ) : ℝ) / 2 * (1 / ((r : ℝ) + 1) + 1 / ((M : ℝ) - r)) := by
    intro r hr
    rw [Finset.mem_range] at hr
    refine (coef_bound (M + 1) u v (r + 1) (by omega) (by omega)).trans (le_of_eq ?_)
    have hr' : (r : ℝ) + 1 ≤ M := by exact_mod_cast hr
    have h1 : (0 : ℝ) < (M : ℝ) - r := by linarith
    push_cast
    rw [show (M : ℝ) + 1 - ((r : ℝ) + 1) = (M : ℝ) - r by ring]
    field_simp
  have hrefl : ∑ r ∈ range M, 1 / ((M : ℝ) - r) = ∑ r ∈ range M, 1 / ((r : ℝ) + 1) := by
    rw [← Finset.sum_range_reflect (fun j => 1 / ((j : ℝ) + 1)) M]
    refine Finset.sum_congr rfl (fun r hr => ?_)
    rw [Finset.mem_range] at hr
    congr 1
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  have hharm : ∑ r ∈ range M, 1 / ((r : ℝ) + 1) ≤ 1 + Real.log ((M + 1 : ℕ) : ℝ) := by
    have h := harmonic_le_one_add_log M
    have hcast : ((harmonic M : ℚ) : ℝ) = ∑ r ∈ range M, 1 / ((r : ℝ) + 1) := by
      simp [harmonic, Rat.cast_sum, one_div]
    have hlog : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; simp
      · exact Real.log_le_log (by exact_mod_cast h0) (by push_cast; linarith)
    rw [← hcast]; linarith
  have hsum := Finset.sum_le_sum hcr
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hrefl] at hsum
  have hN0 : (0 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc _ ≤ ((M + 1 : ℕ) : ℝ) / 2 *
        (∑ r ∈ range M, 1 / ((r : ℝ) + 1) + ∑ r ∈ range M, 1 / ((r : ℝ) + 1)) +
        ((M + 1 : ℕ) : ℝ) := add_le_add hsum hc0
    _ ≤ ((M + 1 : ℕ) : ℝ) / 2 * (2 * (1 + Real.log ((M + 1 : ℕ) : ℝ))) +
        ((M + 1 : ℕ) : ℝ) := by
        gcongr
        linarith
    _ = _ := by ring

/-- Completion: a sum over a sub-interval `(u, v]` of `(N/2, N]` is at most `2 + log N` times
the largest twisted sum `Σ_{N/2 < n ≤ N} e(f(n) + β n)`. Proved. -/
theorem complete (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℝ) (u v : ℕ) (hu : N / 2 ≤ u) (hv : v ≤ N)
    (B : ℝ) (hB : ∀ β : ℝ, ‖∑ n ∈ Finset.Ioc (N / 2) N, eC (f n + β * n)‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc u v, eC (f n)‖ ≤ (2 + Real.log N) * B := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hsub : Finset.Ioc u v ⊆ Finset.Ioc (N / 2) N := by
    intro m; simp only [Finset.mem_Ioc]; omega
  have hexp : (N : ℂ) * ∑ n ∈ Finset.Ioc u v, e (f n) =
      ∑ r ∈ range N, (∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))) *
        (∑ n ∈ Finset.Ioc (N / 2) N, e (f n) * e ((r : ℝ) * n / N)) := by
    have step1 : ∀ r : ℕ, (∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))) *
        (∑ n ∈ Finset.Ioc (N / 2) N, e (f n) * e ((r : ℝ) * n / N)) =
        ∑ n ∈ Finset.Ioc (N / 2) N, ∑ m ∈ Finset.Ioc u v,
          e (f n) * e (r * (((n : ℝ) - m) / N)) := by
      intro r
      rw [Finset.sum_mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => ?_))
      rw [mul_comm (e _) (e (f n) * _), mul_assoc, ← e_add]
      congr 2; field_simp; ring
    rw [Finset.sum_congr rfl (fun r _ => step1 r), Finset.sum_comm]
    have step2 : ∀ n ∈ Finset.Ioc (N / 2) N, ∑ r ∈ range N, ∑ m ∈ Finset.Ioc u v,
        e (f n) * e (r * (((n : ℝ) - m) / N)) =
        if n ∈ Finset.Ioc u v then (N : ℂ) * e (f n) else 0 := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      rw [Finset.sum_comm]
      have h3 : ∀ m ∈ Finset.Ioc u v, ∑ r ∈ range N, e (f n) * e (r * (((n : ℝ) - m) / N)) =
          if n = m then (N : ℂ) * e (f n) else 0 := by
        intro m hm
        rw [Finset.mem_Ioc] at hm
        rw [← Finset.mul_sum, ortho N hN n m (by omega) hn.2 (by omega) (by omega)]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl step2, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hsub,
      Finset.mul_sum]
  have hT : ∀ r : ℕ, ‖∑ n ∈ Finset.Ioc (N / 2) N, e (f n) * e ((r : ℝ) * n / N)‖ ≤ B := by
    intro r
    have := hB ((r : ℝ) / N)
    refine le_of_eq_of_le ?_ this
    congr 1
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [eC_eq_e, ← e_add]; congr 1; ring
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hS : ∑ n ∈ Finset.Ioc u v, eC (f n) = ∑ n ∈ Finset.Ioc u v, e (f n) :=
    Finset.sum_congr rfl (fun n _ => eC_eq_e _)
  rw [hS]
  have key : (N : ℝ) * ‖∑ n ∈ Finset.Ioc u v, e (f n)‖ ≤ N * (2 + Real.log N) * B := by
    have h1 : (N : ℝ) * ‖∑ n ∈ Finset.Ioc u v, e (f n)‖ =
        ‖(N : ℂ) * ∑ n ∈ Finset.Ioc u v, e (f n)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    rw [h1, hexp]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ r ∈ range N, ‖∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))‖ * B := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hT r) (norm_nonneg _)
      _ = (∑ r ∈ range N, ‖∑ m ∈ Finset.Ioc u v, e (-((r : ℝ) * m / N))‖) * B := by
          rw [Finset.sum_mul]
      _ ≤ (N * (2 + Real.log N)) * B := mul_le_mul_of_nonneg_right (coef_sum N hN u v hv) hB0
  have : (N : ℝ) * ‖∑ n ∈ Finset.Ioc u v, e (f n)‖ ≤ N * ((2 + Real.log N) * B) := by
    linarith
  exact le_of_mul_le_mul_left this hNpos

/-- `2 + log N ≤ K exp(μ (log N)^p)` for all `N ≥ 1`, when `p, μ > 0`. Proved. -/
theorem log_absorb (p μ : ℝ) (hp : 0 < p) (hμ : 0 < μ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
      2 + Real.log N ≤ K * Real.exp (μ * Real.log N ^ p) := by
  have ho := (isLittleO_log_rpow_atTop hp).bound (show 0 < μ / 2 by linarith)
  have tL : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tP : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ p) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp).comp tL
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tL.eventually ho)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (tL.eventually_ge_atTop 2)
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.mp
    (tP.eventually_ge_atTop (2 * Real.log 2 / μ))
  set N₀ := max (max N₁ N₂) (max N₃ 1)
  refine ⟨2 + Real.log N₀, ?_, fun N hN => ?_⟩
  · have : (1 : ℝ) ≤ N₀ := by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
    have := Real.log_nonneg this; linarith
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hE1 : 1 ≤ Real.exp (μ * Real.log N ^ p) :=
    Real.one_le_exp (mul_nonneg hμ.le (Real.rpow_nonneg hlogN _))
  rcases lt_or_ge N N₀ with hlt | hge
  · have : Real.log N ≤ Real.log N₀ :=
      Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hlt.le)
    have h0 : 0 ≤ 2 + Real.log N₀ := by
      have : (1 : ℝ) ≤ N₀ := by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
      have := Real.log_nonneg this; linarith
    nlinarith
  · have g1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hge
    have g2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hge
    have g3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hge
    set t := Real.log (N : ℝ) with ht
    have ht2 : 2 ≤ t := hN₂ N g2
    have hb := hN₁ N g1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hb
    have hlogt : Real.log t ≤ μ / 2 * t ^ p := le_trans (le_abs_self _) hb
    have h3 := hN₃ N g3
    rw [div_le_iff₀ hμ] at h3
    have hl2t : Real.log (2 + t) ≤ Real.log 2 + Real.log t := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hK1 : 1 ≤ 2 + Real.log N₀ := by
      have : (1 : ℝ) ≤ N₀ := by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right _ _))
      have := Real.log_nonneg this; linarith
    calc 2 + t = Real.exp (Real.log (2 + t)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (μ * t ^ p) := Real.exp_le_exp.mpr (by nlinarith)
      _ ≤ (2 + Real.log N₀) * Real.exp (μ * t ^ p) := by
          have := Real.exp_pos (μ * t ^ p); nlinarith

end CompletionS133S133base

/-- `leaf_high_j0_block_theorem2` of `SPLIT_feed1122_leaf_high_j0_off_lattice_block_small.lean`,
statement verbatim, from the twisted block leaf `leaf_theorem2_twisted_S133base` by the proved
completion `CompletionS133S133base.complete` on the block `(3N/4, N]`. -/
theorem leaf_high_j0_block_theorem2_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
        F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc (3 * N / 4) N, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  intro c C' hc hc1 hC' hC'γ
  obtain ⟨κ', A, hκ', hA, hTw⟩ := leaf_theorem2_twisted_S133base γ h1 h2 c C' hc hc1 hC' hC'γ
  obtain ⟨K, hK1, hK⟩ := CompletionS133S133base.log_absorb (3 - 2 * γ) (κ' / 2) (by linarith)
    (by linarith)
  refine ⟨κ' / 2, K * A, by linarith, by positivity, fun N hN α hlo hhi => ?_⟩
  have hc := CompletionS133S133base.complete N hN (fun n => α * F γ n) (3 * N / 4) N
    (by omega) le_rfl
    (A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ))) (fun β => hTw N hN α hlo hhi β)
  refine hc.trans ?_
  have hk := hK N hN
  have hAN : 0 ≤ A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by positivity
  have hexp : Real.exp ((κ' / 2) * Real.log N ^ (3 - 2 * γ)) *
      Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) =
      Real.exp (-(κ' / 2) * Real.log N ^ (3 - 2 * γ)) := by
    rw [← Real.exp_add]; ring_nf
  calc (2 + Real.log N) * (A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)))
      ≤ (K * Real.exp ((κ' / 2) * Real.log N ^ (3 - 2 * γ))) *
          (A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ))) :=
        mul_le_mul_of_nonneg_right hk hAN
    _ = K * A * N * (Real.exp ((κ' / 2) * Real.log N ^ (3 - 2 * γ)) *
          Real.exp (-κ' * Real.log N ^ (3 - 2 * γ))) := by ring
    _ = K * A * N * Real.exp (-(κ' / 2) * Real.log N ^ (3 - 2 * γ)) := by rw [hexp]

/-- LEAF: P0082 page 354, Theorem 2, for the plain sum over the block `(3N/4, N]`, as used
in the last paragraph of page 370. HARD. For `0 < c < 1` and `0 < C' < γ - 1` there are
`κ' > 0` and `A ≥ 0` with `|S(α)| ≤ A N exp(-κ' (log N)^(3-2γ))` whenever
`F(N)^(-c) ≤ |α| ≤ F(N)^C'` and `N ≥ 1`. -/
theorem leaf_high_j0_block_theorem2 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∀ c C' : ℝ, 0 < c → c < 1 → 0 < C' → C' < γ - 1 →
      ∃ κ' A : ℝ, 0 < κ' ∧ 0 ≤ A ∧ ∀ N : ℕ, 1 ≤ N → ∀ α : ℝ,
        F γ N ^ (-c) ≤ |α| → |α| ≤ F γ N ^ C' →
          ‖∑ n ∈ Finset.Ioc (3 * N / 4) N, eC (α * F γ n)‖ ≤
            A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) := by
  exact leaf_high_j0_block_theorem2_split γ h1 h2

/-- The eventual size comparisons and the final absorption for the assembly: once `N` is
large, `E ≥ 1`, `3E ≤ F^C'`, and `C (N/⌈E⌉ + (3⌈E⌉ + 1) A N exp(-κ' (log N)^(3-2γ)))` is at
most `N E^(-5/6)` when `κ ≤ κ'/4`. Proved. -/
theorem leaf_high_j0_off_lattice_bookkeeping (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (C' κ' C A : ℝ) (hC' : 0 < C') (hκ' : 0 < κ') (hC : 0 < C) (hA : 0 ≤ A) :
    ∀ κ : ℝ, 0 < κ → κ ≤ κ' / 4 → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      1 ≤ calE γ κ N ∧ 3 * calE γ κ N ≤ F γ N ^ C' ∧
      C * ((N : ℝ) / (⌈calE γ κ N⌉₊ : ℝ) +
        (3 * (⌈calE γ κ N⌉₊ : ℝ) + 1) * (A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ))))
        ≤ (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  intro κ hκ hκle
  have hp : 0 < 3 - 2 * γ := by linarith
  have tL : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (3 - 2 * γ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hp).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have tM : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ) ^ (3 * γ - 3))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 3 * γ - 3)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  set K : ℝ := C * (1 + 7 * A) with hKdef
  obtain ⟨Na, hNa⟩ := Filter.eventually_atTop.mp
    (tL.eventually_ge_atTop (6 * Real.log K / κ))
  obtain ⟨Nb, hNb⟩ := Filter.eventually_atTop.mp
    (tL.eventually_ge_atTop (Real.log 3 / κ))
  obtain ⟨Nc, hNc⟩ := Filter.eventually_atTop.mp
    (tM.eventually_ge_atTop (2 * κ / C'))
  refine ⟨max (max (max Na Nb) Nc) 2, fun N hN => ?_⟩
  have hNa' : Na ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hN)
  have hNb' : Nb ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_trans (le_max_left _ _) hN)
  have hNc' : Nc ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN)
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  set Lp : ℝ := Real.log (N : ℝ) ^ (3 - 2 * γ) with hLpdef
  have hLp0 : 0 ≤ Lp := Real.rpow_nonneg hL.le _
  set u : ℝ := κ * Lp with hudef
  have hu0 : 0 ≤ u := mul_nonneg hκ.le hLp0
  have hE : calE γ κ N = Real.exp u := rfl
  have hEr : ∀ r : ℝ, calE γ κ N ^ r = Real.exp (u * r) := by
    intro r
    rw [hE, ← Real.exp_mul]
  have hua : 6 * Real.log K ≤ u := by
    have := hNa N hNa'
    rw [div_le_iff₀ hκ] at this
    rw [hudef]; linarith
  have hub : Real.log 3 ≤ u := by
    have := hNb N hNb'
    rw [div_le_iff₀ hκ] at this
    rw [hudef]; linarith
  have huc : 2 * κ ≤ C' * Real.log (N : ℝ) ^ (3 * γ - 3) := by
    have := hNc N hNc'
    rw [div_le_iff₀ hC'] at this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hE]; exact Real.one_le_exp hu0
  · have hFC : F γ N ^ C' = Real.exp (Real.log (N : ℝ) ^ γ * C') := by
      rw [F, ← Real.exp_mul]
    have hsplit : Real.log (N : ℝ) ^ γ = Lp * Real.log (N : ℝ) ^ (3 * γ - 3) := by
      rw [hLpdef, ← Real.rpow_add hL]
      ring_nf
    rw [hFC, hE]
    have h3 : (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
    rw [h3, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    rw [hsplit]
    have : Lp * (2 * κ) ≤ Lp * (C' * Real.log (N : ℝ) ^ (3 * γ - 3)) :=
      mul_le_mul_of_nonneg_left huc hLp0
    nlinarith
  · rw [hEr, hE]
    set e : ℝ := Real.exp u with hedef
    have he1 : 1 ≤ e := Real.one_le_exp hu0
    have hepos : 0 < e := Real.exp_pos u
    set H : ℕ := ⌈e⌉₊ with hHdef
    have hHge : e ≤ (H : ℝ) := Nat.le_ceil _
    have hHle : (H : ℝ) ≤ e + 1 := (Nat.ceil_lt_add_one hepos.le).le
    have hHpos : 0 < (H : ℝ) := lt_of_lt_of_le hepos hHge
    have hX : Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) ≤ Real.exp (-u) ^ 4 := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      rw [hudef]
      push_cast
      nlinarith
    have hem : Real.exp (-u) * e = 1 := by rw [hedef, ← Real.exp_add]; simp
    set m : ℝ := Real.exp (-u) with hmdef
    have hm0 : 0 < m := Real.exp_pos _
    have hm1 : m ≤ 1 := by rw [hmdef]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hK : K ≤ Real.exp (u / 6) := by
      rcases le_or_gt K 0 with hK0 | hK0
      · exact hK0.trans (Real.exp_pos _).le
      · calc K = Real.exp (Real.log K) := (Real.exp_log hK0).symm
          _ ≤ Real.exp (u / 6) := Real.exp_le_exp.mpr (by linarith)
    have hrhs : Real.exp (u * (-(5 / 6 : ℝ))) = Real.exp (u / 6) * m := by
      rw [hmdef, ← Real.exp_add]; ring_nf
    rw [hrhs]
    -- bound the two terms
    have ht1 : (N : ℝ) / H ≤ N * m := by
      rw [div_le_iff₀ hHpos]
      have : (N : ℝ) * m * e ≤ N * m * H := by
        apply mul_le_mul_of_nonneg_left hHge; positivity
      have h' : (N : ℝ) * m * e = N := by rw [mul_assoc, hem, mul_one]
      linarith
    have hm4 : m ^ 4 * e ≤ m := by
      have : m ^ 4 * e = m ^ 3 * (m * e) := by ring
      rw [this, hem, mul_one]
      have : m ^ 3 ≤ m ^ 1 := pow_le_pow_of_le_one hm0.le hm1 (by norm_num)
      simpa using this
    have h3H : 3 * (H : ℝ) + 1 ≤ 7 * e := by linarith
    have ht2 : (3 * (H : ℝ) + 1) * (A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)))
        ≤ 7 * A * N * m := by
      have hAN : 0 ≤ A * N := by positivity
      calc (3 * (H : ℝ) + 1) * (A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)))
          ≤ (7 * e) * (A * N * m ^ 4) := by
            apply mul_le_mul h3H (mul_le_mul_of_nonneg_left hX hAN) (by positivity)
              (by positivity)
        _ = 7 * (A * N) * (m ^ 4 * e) := by ring
        _ ≤ 7 * (A * N) * m := by
            apply mul_le_mul_of_nonneg_left hm4; positivity
        _ = 7 * A * N * m := by ring
    calc C * ((N : ℝ) / H + (3 * (H : ℝ) + 1) *
          (A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ))))
        ≤ C * (N * m + 7 * A * N * m) := by
          apply mul_le_mul_of_nonneg_left _ hC.le; linarith
      _ = K * (N * m) := by rw [hKdef]; ring
      _ ≤ Real.exp (u / 6) * (N * m) := by
          apply mul_le_mul_of_nonneg_right hK; positivity
      _ = N * (Real.exp (u / 6) * m) := by ring

/-- `leaf_high_j0_off_lattice_block_small`, statement verbatim, from the two HARD leaves, the
bookkeeping and the proved `leaf_high_j0_strip_index_bounded`. -/
theorem leaf_high_j0_off_lattice_block_small_split (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ a ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
            ∀ b ∈ oddDomain (F γ N ^ (6 * δ)) (F γ N) (calE γ κ N),
              (∀ h : ℤ, (|h| : ℝ) ≤ calE γ κ N ^ (3 / 4 : ℝ) →
                F γ N ^ (δ - 1) < |(b - a) - (h : ℝ) / 2|) →
              ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖ ≤
                (N : ℝ) * calE γ κ N ^ (-(5 / 6 : ℝ)) := by
  obtain ⟨C, hC, hP⟩ := leaf_high_j0_parity_expansion γ h1 h2
  obtain ⟨δb, hδb, hidx⟩ := leaf_high_j0_strip_index_bounded γ h1 h2
  refine ⟨min δb 1, lt_min hδb one_pos, fun δ hδ hδs => ?_⟩
  have hδb' : δ < δb := hδs.trans_le (min_le_left _ _)
  have hδ1 : δ < 1 := hδs.trans_le (min_le_right _ _)
  set C' : ℝ := (γ - 1) / 2 with hC'def
  have hC' : 0 < C' := by rw [hC'def]; linarith
  have hC'γ : C' < γ - 1 := by rw [hC'def]; linarith
  obtain ⟨κ', A, hκ', hA, hT⟩ :=
    leaf_high_j0_block_theorem2 γ h1 h2 (1 - δ) C' (by linarith) (by linarith) hC' hC'γ
  obtain ⟨κb, hκb, hidx⟩ := hidx δ hδ hδb'
  refine ⟨min κb (κ' / 4), lt_min hκb (by linarith), fun κ hκ hκs => ?_⟩
  have hκb' : κ ≤ κb := hκs.trans (min_le_left _ _)
  have hκle : κ ≤ κ' / 4 := hκs.trans (min_le_right _ _)
  obtain ⟨N₁, hN₁⟩ := hidx κ hκ hκb'
  obtain ⟨N₂, hN₂⟩ :=
    leaf_high_j0_off_lattice_bookkeeping γ h1 h2 C' κ' C A hC' hκ' hC hA κ hκ hκle
  refine ⟨max (max N₁ N₂) 1, fun N hN a ha b hb hoff => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNone : 1 ≤ N := le_trans (le_max_right _ _) hN
  obtain ⟨hE1, hEF, habs⟩ := hN₂ N hN2
  set E := calE γ κ N with hEdef
  set H : ℕ := ⌈E⌉₊ with hHdef
  set X : ℝ := A * N * Real.exp (-κ' * Real.log N ^ (3 - 2 * γ)) with hXdef
  have hX0 : 0 ≤ X := by rw [hXdef]; positivity
  have hHge : E ≤ (H : ℝ) := Nat.le_ceil _
  have hHle : (H : ℝ) ≤ 2 * E := by
    have := Nat.ceil_lt_add_one (le_trans zero_le_one hE1)
    rw [← hHdef] at this
    linarith
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ (H : ℝ) := le_trans hE1 hHge
    exact_mod_cast this
  have hFone : 1 ≤ F γ N := by
    rw [F]
    exact Real.one_le_exp (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hNone)) _)
  have hlow : F γ N ^ (-(1 - δ)) = F γ N ^ (δ - 1) := by ring_nf
  -- every half integer is off the strips
  have hall : ∀ h : ℤ, F γ N ^ (δ - 1) < |(b - a) - (h : ℝ) / 2| := by
    intro h
    by_cases hh : (|h| : ℝ) ≤ E ^ (3 / 4 : ℝ)
    · exact hoff h hh
    · by_contra hle
      exact hh (hN₁ N hN1 a ha b hb h (le_of_not_gt hle))
  -- the window bound on `b - a`
  have hE23 : E ^ (2 / 3 : ℝ) ≤ E := by
    have := Real.rpow_le_rpow_of_exponent_le hE1 (show (2 / 3 : ℝ) ≤ 1 by norm_num)
    simpa using this
  have hba : |b - a| ≤ 2 * E := by
    simp only [oddDomain, Set.mem_inter_iff, Set.mem_Icc] at ha hb
    rw [abs_le]
    constructor <;> linarith [ha.2.1, ha.2.2, hb.2.1, hb.2.2]
  -- shifted sums
  have hshift : ∀ h ∈ Finset.Icc (-(H : ℤ)) H,
      ‖∑ n ∈ Finset.Ioc (3 * N / 4) N, eC (((b - a) - (h : ℝ) / 2) * F γ n)‖ ≤ X := by
    intro h hmem
    rw [Finset.mem_Icc] at hmem
    have habsh : (|h| : ℝ) ≤ H := by
      have : |h| ≤ (H : ℤ) := abs_le.mpr hmem
      exact_mod_cast this
    have hup : |(b - a) - (h : ℝ) / 2| ≤ F γ N ^ C' := by
      have htri : |(b - a) - (h : ℝ) / 2| ≤ |b - a| + |(h : ℝ) / 2| := abs_sub _ _
      have hh2 : |(h : ℝ) / 2| = (|h| : ℝ) / 2 := by
        rw [abs_div, abs_two]
      rw [hh2] at htri
      linarith
    refine hT N hNone _ ?_ hup
    rw [hlow]
    exact (hall h).le
  -- integer frequency sums
  have hint : ∀ k ∈ Finset.Icc (1 : ℕ) H,
      ‖∑ n ∈ Finset.Ioc (3 * N / 4) N, eC ((k : ℝ) * F γ n)‖ ≤ X := by
    intro k hmem
    rw [Finset.mem_Icc] at hmem
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hmem.1
    have hkH : (k : ℝ) ≤ H := by exact_mod_cast hmem.2
    have hkabs : |(k : ℝ)| = k := abs_of_nonneg (by positivity)
    refine hT N hNone _ ?_ ?_
    · rw [hkabs, hlow]
      have : F γ N ^ (δ - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hFone (by linarith)
      linarith
    · rw [hkabs]
      linarith
  have hsum1 : ∑ h ∈ Finset.Icc (-(H : ℤ)) H,
      ‖∑ n ∈ Finset.Ioc (3 * N / 4) N, eC (((b - a) - (h : ℝ) / 2) * F γ n)‖ ≤
        (2 * (H : ℝ) + 1) * X := by
    refine (Finset.sum_le_card_nsmul _ _ X hshift).trans ?_
    rw [nsmul_eq_mul, Int.card_Icc]
    have : ((((H : ℤ) + 1 - -(H : ℤ)).toNat : ℕ) : ℝ) = 2 * (H : ℝ) + 1 := by
      have h' : ((H : ℤ) + 1 - -(H : ℤ)).toNat = 2 * H + 1 := by omega
      rw [h']
      push_cast
      ring
    rw [this]
  have hsum2 : ∑ k ∈ Finset.Icc (1 : ℕ) H,
      ‖∑ n ∈ Finset.Ioc (3 * N / 4) N, eC ((k : ℝ) * F γ n)‖ ≤ (H : ℝ) * X := by
    refine (Finset.sum_le_card_nsmul _ _ X hint).trans ?_
    rw [nsmul_eq_mul, Nat.card_Icc]
    simp
  have hmain := hP N H hH1 (b - a)
  calc ‖blockPhase (indices_high_j0 γ N) (fun n => F γ n - (0 : ℤ)) (b - a)‖
      ≤ C * ((N : ℝ) / H + (2 * (H : ℝ) + 1) * X + (H : ℝ) * X) := by
        refine hmain.trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hC.le
        linarith
    _ = C * ((N : ℝ) / H + (3 * (H : ℝ) + 1) * X) := by ring
    _ ≤ (N : ℝ) * E ^ (-(5 / 6 : ℝ)) := habs

#print axioms leaf_high_j0_off_lattice_bookkeeping
#print axioms leaf_high_j0_off_lattice_block_small_split

/-- The split matches the parent statement exactly. -/
example : type_of% @leaf_high_j0_off_lattice_block_small_split =
    type_of% @leaf_high_j0_off_lattice_block_small := rfl

end LeanLab.ExceptionalSet.Decomp553b
