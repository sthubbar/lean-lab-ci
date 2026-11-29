/-
CLOUD S5, burst fable-20261129, BHP1997, unit em0-kernelcut, layer 4, stacked on em0-cut layer 3.
PROOF of `Fable1129EM0Cut.leaf_kernel_cut`, the cost of a sharp cut on the physical side under
display 5.1 of page 43 of P0069 Baker Harman Pintz 1997. The cut is a lab step; the paper has
no cut.

Route, elementary, no integrals. Write s as the prefix P and the suffix Q. The double sum over s
is the sum over P x P, the two cross sums and the sum over Q x Q.
* `kernel_psd`: the kernel `exp(-T |log m - log n|)` on positive integers is positive
  semidefinite, since it is `min(m, n)^(2T) / (m^T n^T)` and
  `min(m, n)^(2T) = Σ_{j < min(m, n)} ((j+1)^(2T) - j^(2T))`, a sum of nonnegative weights times
  the product of the indicators `j < m` and `j < n`. So the Q x Q sum is not negative.
* each cross term with `m ≤ i < n` in `(N, 2N]` is at most `(B^2 / N) r^(n - m)` in absolute
  value, `r = exp(-T / (2N))`, by `log n - log m ≥ 1 - m / n ≥ (n - m) / (2N)`; the sum over
  the pairs factors into two geometric sums and is at most `(B^2 / N) r / (1 - r)^2`, and
  `r / (1 - r)^2 ≤ (1 + x) / x^2` with `x = T / (2N)` by `exp x ≥ 1 + x`.

No new definition. AI wrote the Lean code. Binary Goldbach is open; nothing here changes that.
-/
import LeanLab.BHP1997.Fable1129EM0Cut

namespace LeanLab.BHP1997.Fable1129EM0KernelCut
open Classical Complex
open scoped BigOperators

/-- The kernel of the Cauchy weight on positive integers in closed form:
`exp(-T |log m - log n|) = min(m, n)^(2T) / (m^T n^T)`. Standard. PROVED. -/
theorem kernel_eq (T : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    Real.exp (-T * |Real.log m - Real.log n|) =
      ((min m n : ℕ) : ℝ) ^ (2 * T) /
        (Real.exp (T * Real.log m) * Real.exp (T * Real.log n)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [eq_div_iff (by positivity), ← Real.exp_add, ← Real.exp_add]
  rcases le_total m n with h | h
  · have hl : Real.log m ≤ Real.log n := Real.log_le_log hm0 (by exact_mod_cast h)
    rw [min_eq_left h, Real.rpow_def_of_pos hm0, abs_of_nonpos (by linarith)]
    congr 1
    ring
  · have hl : Real.log n ≤ Real.log m := Real.log_le_log hn0 (by exact_mod_cast h)
    rw [min_eq_right h, Real.rpow_def_of_pos hn0, abs_of_nonneg (by linarith)]
    congr 1
    ring

/-- The kernel `exp(-T |log m - log n|)` on positive integers is positive semidefinite. Standard,
the Fourier transform of the Cauchy density; proved here by the elementary decomposition
`min(m, n)^(2T) = Σ_{j < min(m, n)} ((j+1)^(2T) - j^(2T))`. PROVED. -/
theorem kernel_psd (A : Finset ℕ) (hA : ∀ m ∈ A, m ≠ 0) (b : ℕ → ℝ) {T : ℝ} (hT : 0 < T) :
    0 ≤ ∑ m ∈ A, ∑ n ∈ A, b m * b n * Real.exp (-T * |Real.log m - Real.log n|) := by
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℝ, ∀ j, w j = ((j + 1 : ℕ) : ℝ) ^ (2 * T) - (j : ℝ) ^ (2 * T) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℕ → ℝ, ∀ j m, g j m =
      if j < m then b m / Real.exp (T * Real.log m) else 0 := ⟨_, fun _ _ => rfl⟩
  have hw0 : ∀ j, 0 ≤ w j := fun j => by
    rw [hw]
    exact sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast Nat.le_succ j) (by positivity))
  have hM : ∀ m ∈ A, m ≤ A.sup id := fun m hm => Finset.le_sup (f := id) hm
  have key : ∀ m ∈ A, ∀ n ∈ A, ∑ j ∈ Finset.range (A.sup id), w j * (g j m * g j n) =
      b m * b n * Real.exp (-T * |Real.log m - Real.log n|) := by
    intro m hm n hn
    have hsub : Finset.range (min m n) ⊆ Finset.range (A.sup id) :=
      Finset.range_subset_range.mpr ((min_le_left m n).trans (hM m hm))
    rw [← Finset.sum_subset hsub (fun j _ hj => by
      have hj' : ¬ j < min m n := by simpa using hj
      rw [hg, hg]
      by_cases h1 : j < m
      · have h2 : ¬ j < n := fun h2 => hj' (lt_min h1 h2)
        simp [h2]
      · simp [h1])]
    have e1 : ∀ j ∈ Finset.range (min m n), w j * (g j m * g j n) =
        w j * (b m / Real.exp (T * Real.log m) * (b n / Real.exp (T * Real.log n))) := by
      intro j hj
      have hj' : j < min m n := Finset.mem_range.mp hj
      have ha := lt_of_lt_of_le hj' (min_le_left m n)
      have hb := lt_of_lt_of_le hj' (min_le_right m n)
      rw [hg, hg]
      simp [ha, hb]
    rw [Finset.sum_congr rfl e1, ← Finset.sum_mul]
    have e2 : ∑ j ∈ Finset.range (min m n), w j = ((min m n : ℕ) : ℝ) ^ (2 * T) := by
      have := Finset.sum_range_sub (fun j : ℕ => (j : ℝ) ^ (2 * T)) (min m n)
      simp only [Nat.cast_zero] at this
      rw [Real.zero_rpow (by positivity), sub_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl (fun j _ => hw j)
    rw [e2, kernel_eq T (hA m hm) (hA n hn)]
    field_simp
  calc (0 : ℝ) ≤ ∑ j ∈ Finset.range (A.sup id), w j * (∑ m ∈ A, g j m) ^ 2 :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (hw0 j) (sq_nonneg _))
    _ = ∑ m ∈ A, ∑ n ∈ A, b m * b n * Real.exp (-T * |Real.log m - Real.log n|) := by
        simp_rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun n hn => key m hm n hn

/-- A sum of powers of `r` in `[0, 1)` over distinct exponents is at most `1 / (1 - r)`.
The geometric series. PROVED. -/
theorem geo_inj (A : Finset ℕ) (φ : ℕ → ℕ) (hφ : ∀ a ∈ A, ∀ b ∈ A, φ a = φ b → a = b)
    {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : ∑ a ∈ A, r ^ φ a ≤ (1 - r)⁻¹ := by
  rw [← Finset.sum_image (f := fun k => r ^ k) hφ, ← tsum_geometric_of_lt_one h0 h1]
  exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun k _ => pow_nonneg h0 k)

/-- For integers `m < n` in `(N, 2N]` the kernel is at most `exp(-T / (2N))^(n - m)`, by
`log n - log m ≥ 1 - m / n ≥ (n - m) / (2N)`. PROVED. -/
theorem kernel_le_pow {N T : ℝ} (hN : 0 < N) (hT : 0 < T) {m n : ℕ} (hmn : m < n)
    (hm : N < (m : ℝ)) (hn : (n : ℝ) ≤ 2 * N) :
    Real.exp (-T * |Real.log m - Real.log n|) ≤ Real.exp (-(T / (2 * N))) ^ (n - m) := by
  have hm0 : (0 : ℝ) < m := hN.trans hm
  have hmn' : (m : ℝ) < n := by exact_mod_cast hmn
  have hn0 : (0 : ℝ) < n := hm0.trans hmn'
  have hl : Real.log m ≤ Real.log n := Real.log_le_log hm0 hmn'.le
  have h1 : Real.log m - Real.log n ≤ (m : ℝ) / n - 1 := by
    rw [← Real.log_div hm0.ne' hn0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hm0 hn0)
  have h2 : ((n : ℝ) - m) / (2 * N) ≤ 1 - (m : ℝ) / n := by
    have : 1 - (m : ℝ) / n = ((n : ℝ) - m) / n := by field_simp
    rw [this]
    exact div_le_div_of_nonneg_left (by linarith) hn0 hn
  have h3 : ((n : ℝ) - m) / (2 * N) ≤ Real.log n - Real.log m := by linarith
  rw [← Real.exp_nat_mul, abs_of_nonpos (by linarith), Nat.cast_sub hmn.le]
  apply Real.exp_le_exp.mpr
  have h4 := mul_le_mul_of_nonneg_left h3 hT.le
  have e : T * (((n : ℝ) - m) / (2 * N)) = ((n : ℝ) - m) * (T / (2 * N)) := by ring
  rw [e] at h4
  linarith

/-- `Fable1129EM0Cut.leaf_kernel_cut`, the cost of a sharp cut on the physical side, a lab step
under display 5.1 of page 43 of P0069 Baker Harman Pintz 1997. PROVED. -/
theorem leaf_kernel_cut_closed (q : ℕ) (χ : DirichletCharacter ℂ q) (c : ℕ → ℝ) (s : Finset ℕ)
    {N B T : ℝ} (hN : 0 < N) (hB : 0 ≤ B) (hT : 0 < T)
    (hs : ∀ m ∈ s, N < (m : ℝ) ∧ (m : ℝ) ≤ 2 * N) (hc : ∀ m ∈ s, |c m| ≤ B) (i : ℕ) :
    (∑ m ∈ s.filter (fun m => m ≤ i), ∑ n ∈ s.filter (fun m => m ≤ i),
        c m * c n * (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))).re /
          (Real.sqrt m * Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|)) ≤
      (∑ m ∈ s, ∑ n ∈ s,
        c m * c n * (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))).re /
          (Real.sqrt m * Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|)) +
      T * (B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T))) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℕ → ℝ, ∀ m n, f m n =
      c m * c n * (χ (m : ZMod q) * (starRingEnd ℂ) (χ (n : ZMod q))).re /
          (Real.sqrt m * Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|) := ⟨_, fun _ _ => rfl⟩
  simp only [← hf]
  obtain ⟨P, hP⟩ : ∃ P : Finset ℕ, P = s.filter (fun m => m ≤ i) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ℕ, Q = s.filter (fun m => ¬ m ≤ i) := ⟨_, rfl⟩
  rw [← hP]
  have hPm : ∀ m ∈ P, m ∈ s ∧ m ≤ i := fun m hm => by
    rw [hP] at hm; exact Finset.mem_filter.mp hm
  have hQm : ∀ m ∈ Q, m ∈ s ∧ i < m := fun m hm => by
    rw [hQ] at hm; exact ⟨(Finset.mem_filter.mp hm).1, not_le.mp (Finset.mem_filter.mp hm).2⟩
  have split : ∀ G : ℕ → ℝ, ∑ m ∈ s, G m = ∑ m ∈ P, G m + ∑ m ∈ Q, G m := fun G => by
    rw [hP, hQ]; exact (Finset.sum_filter_add_sum_filter_not s _ G).symm
  have h1 : ∀ A : Finset ℕ, ∑ m ∈ A, ∑ n ∈ s, f m n =
      ∑ m ∈ A, ∑ n ∈ P, f m n + ∑ m ∈ A, ∑ n ∈ Q, f m n := fun A => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => split (f m)
  rw [split (fun m => ∑ n ∈ s, f m n), h1 P, h1 Q]
  have hpos : ∀ m ∈ s, (0 : ℝ) < m := fun m hm => hN.trans (hs m hm).1
  have hQ0 : ∀ m ∈ Q, m ≠ 0 := fun m hm h => by
    have := hpos m (hQm m hm).1
    rw [h] at this
    simp at this
  -- the suffix form is not negative
  have hQQ : 0 ≤ ∑ m ∈ Q, ∑ n ∈ Q, f m n := by
    have e : ∀ m n, f m n =
        (c m * (χ (m : ZMod q)).re / Real.sqrt m) * (c n * (χ (n : ZMod q)).re / Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|) +
        (c m * (χ (m : ZMod q)).im / Real.sqrt m) * (c n * (χ (n : ZMod q)).im / Real.sqrt n) *
          Real.exp (-T * |Real.log m - Real.log n|) := by
      intro m n
      rw [hf]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [e, Finset.sum_add_distrib]
    exact add_nonneg (kernel_psd Q hQ0 _ hT) (kernel_psd Q hQ0 _ hT)
  -- pointwise bound of a term
  have hterm : ∀ a ∈ s, ∀ b ∈ s,
      |f a b| ≤ B * B * 1 / N * Real.exp (-T * |Real.log a - Real.log b|) := by
    intro a ha b hb
    have hsa : Real.sqrt N ≤ Real.sqrt a := Real.sqrt_le_sqrt (hs a ha).1.le
    have hsb : Real.sqrt N ≤ Real.sqrt b := Real.sqrt_le_sqrt (hs b hb).1.le
    have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    have hNab : N ≤ Real.sqrt a * Real.sqrt b := by
      calc N = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN.le).symm
        _ ≤ Real.sqrt a * Real.sqrt b := mul_le_mul hsa hsb hsN.le (hsN.le.trans hsa)
    have hR : |(χ (a : ZMod q) * (starRingEnd ℂ) (χ (b : ZMod q))).re| ≤ 1 := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      have ha1 := DirichletCharacter.norm_le_one χ (a : ZMod q)
      have hb1 := DirichletCharacter.norm_le_one χ (b : ZMod q)
      nlinarith [norm_nonneg (χ (a : ZMod q)), norm_nonneg (χ (b : ZMod q))]
    rw [hf, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos (hN.trans_le hNab),
      abs_of_pos (Real.exp_pos _)]
    have hnum : |c a| * |c b| * |(χ (a : ZMod q) * (starRingEnd ℂ) (χ (b : ZMod q))).re| ≤
        B * B * 1 := by
      have := hc a ha
      have := hc b hb
      gcongr
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) hnum hN hNab) (Real.exp_pos _).le
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Real.exp (-(T / (2 * N))) := ⟨_, rfl⟩
  have hx : 0 < T / (2 * N) := by positivity
  have hr0 : 0 < r := hr ▸ Real.exp_pos _
  have hr1 : r < 1 := by
    have := Real.exp_lt_exp.mpr (show -(T / (2 * N)) < 0 by linarith)
    rwa [Real.exp_zero, ← hr] at this
  have hK : 0 ≤ B * B * 1 / N := by positivity
  have hcross : ∀ a ∈ P, ∀ b ∈ Q,
      |f a b| ≤ B * B * 1 / N * (r ^ (i - a) * (r * r ^ (b - i - 1))) ∧
      |f b a| ≤ B * B * 1 / N * (r ^ (i - a) * (r * r ^ (b - i - 1))) := by
    intro a ha b hb
    obtain ⟨has, hai⟩ := hPm a ha
    obtain ⟨hbs, hbi⟩ := hQm b hb
    have hk := kernel_le_pow hN hT (lt_of_le_of_lt hai hbi) (hs a has).1 (hs b hbs).2
    rw [← hr] at hk
    have hpow : r ^ (i - a) * (r * r ^ (b - i - 1)) = r ^ (b - a) := by
      rw [← pow_succ', ← pow_add]
      congr 1
      omega
    rw [hpow]
    refine ⟨(hterm a has b hbs).trans (mul_le_mul_of_nonneg_left hk hK), ?_⟩
    rw [abs_sub_comm] at hk
    exact (hterm b hbs a has).trans (mul_le_mul_of_nonneg_left hk hK)
  have hsum : ∑ a ∈ P, ∑ b ∈ Q, B * B * 1 / N * (r ^ (i - a) * (r * r ^ (b - i - 1))) =
      B * B * 1 / N * ((∑ a ∈ P, r ^ (i - a)) * (r * ∑ b ∈ Q, r ^ (b - i - 1))) := by
    rw [Finset.mul_sum (s := Q), Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
  have hgP : ∑ a ∈ P, r ^ (i - a) ≤ (1 - r)⁻¹ :=
    geo_inj P (fun a => i - a) (fun a ha b hb h => by
      have := (hPm a ha).2
      have := (hPm b hb).2
      have h' : i - a = i - b := h
      omega) hr0.le hr1
  have hgQ : ∑ b ∈ Q, r ^ (b - i - 1) ≤ (1 - r)⁻¹ :=
    geo_inj Q (fun b => b - i - 1) (fun a ha b hb h => by
      have := (hQm a ha).2
      have := (hQm b hb).2
      have h' : a - i - 1 = b - i - 1 := h
      omega) hr0.le hr1
  have hgP0 : 0 ≤ ∑ a ∈ P, r ^ (i - a) := Finset.sum_nonneg fun _ _ => pow_nonneg hr0.le _
  have hgQ0 : 0 ≤ ∑ b ∈ Q, r ^ (b - i - 1) := Finset.sum_nonneg fun _ _ => pow_nonneg hr0.le _
  -- the two cross sums
  have hc1 : -(B * B * 1 / N * ((∑ a ∈ P, r ^ (i - a)) * (r * ∑ b ∈ Q, r ^ (b - i - 1)))) ≤
      ∑ m ∈ P, ∑ n ∈ Q, f m n := by
    rw [← hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun b hb => ?_
    exact (neg_le_neg (hcross a ha b hb).1).trans (neg_abs_le _)
  have hc2 : -(B * B * 1 / N * ((∑ a ∈ P, r ^ (i - a)) * (r * ∑ b ∈ Q, r ^ (b - i - 1)))) ≤
      ∑ m ∈ Q, ∑ n ∈ P, f m n := by
    rw [Finset.sum_comm, ← hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun b hb => ?_
    exact (neg_le_neg (hcross a ha b hb).2).trans (neg_abs_le _)
  -- the geometric bound
  have hrx : r ≤ 1 / (1 + T / (2 * N)) := by
    rw [hr, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp (T / (2 * N))])
  have hy : (1 - r)⁻¹ ≤ (1 + T / (2 * N)) / (T / (2 * N)) := by
    have h : T / (2 * N) / (1 + T / (2 * N)) ≤ 1 - r := by
      have : T / (2 * N) / (1 + T / (2 * N)) = 1 - 1 / (1 + T / (2 * N)) := by
        field_simp
        ring
      linarith
    have := inv_anti₀ (by positivity) h
    rwa [inv_div] at this
  have hprod : (∑ a ∈ P, r ^ (i - a)) * (r * ∑ b ∈ Q, r ^ (b - i - 1)) ≤
      (1 + T / (2 * N)) / (T / (2 * N)) *
        (1 / (1 + T / (2 * N)) * ((1 + T / (2 * N)) / (T / (2 * N)))) := by
    have hy0 : 0 ≤ (1 + T / (2 * N)) / (T / (2 * N)) := by positivity
    exact mul_le_mul (hgP.trans hy)
      (mul_le_mul hrx (hgQ.trans hy) hgQ0 (by positivity))
      (mul_nonneg hr0.le hgQ0) hy0
  have hKb := mul_le_mul_of_nonneg_left hprod hK
  have hfin : 2 * (B * B * 1 / N * ((1 + T / (2 * N)) / (T / (2 * N)) *
        (1 / (1 + T / (2 * N)) * ((1 + T / (2 * N)) / (T / (2 * N)))))) ≤
      T * (B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T))) := by
    have e : T * (B ^ 2 * (48 * N / T ^ 3 + 2 / (N * T))) -
        2 * (B * B * 1 / N * ((1 + T / (2 * N)) / (T / (2 * N)) *
        (1 / (1 + T / (2 * N)) * ((1 + T / (2 * N)) / (T / (2 * N)))))) =
        B ^ 2 * (2 * (T - N) ^ 2 + 38 * N ^ 2) / (N * T ^ 2) := by
      have : (1 + T / (2 * N)) ≠ 0 := by positivity
      field_simp
      ring
    have : 0 ≤ B ^ 2 * (2 * (T - N) ^ 2 + 38 * N ^ 2) / (N * T ^ 2) := by positivity
    linarith
  linarith

example : type_of% @leaf_kernel_cut_closed =
    type_of% @LeanLab.BHP1997.Fable1129EM0Cut.leaf_kernel_cut := rfl

end LeanLab.BHP1997.Fable1129EM0KernelCut
