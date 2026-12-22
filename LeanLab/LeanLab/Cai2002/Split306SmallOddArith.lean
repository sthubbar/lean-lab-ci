/-
Split306SmallOddArith: the arithmetic of the case n odd, 1 ≤ s < 3 of BJS Lemma 11, page 12,
after display 39. ROUTE BURST S6 burst-20261209, unit S6-01, split of leaf306_stieltjes_small_tp.
Bordignon, Johnston and Starichkova, arXiv 2207.09452v6, papers/P0009.pdf, pages 12 and 13;
Lemma 2.7 of the journal version, papers/P0009-journal.pdf. No prime and no sieve occur.
With V(D^(1/3)) at most (3K/s) V(z) by display 29 the sum is bounded by the bracket
  (K - 1) (f_(n-1)(2) + h_(n-1)(2)) + (K/3) times the integral over t > 3 of (f_(n-1) + h_(n-1))(t - 1),
and the paper shows (3K/s) times the bracket is at most f_n(s) + h_n(s), using display 18, display 23,
Lemma 10 display 26 and s f_n(s) = the integral over t > 3 of f_(n-1)(t - 1) for odd n, s ≤ 3.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306TwoParamC
import LeanLab.Cai2002.Split1122bLemma7

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- h(2) ≤ s h(s) for 1 ≤ s ≤ 3, display 23 of BJS: for s ≤ 2 both sides compare exp (-2) with
s exp (-2), and for 2 ≤ s ≤ 3 it is exp (s - 2) ≤ s, from the chord bound of exp on [0, 1]. -/
theorem leaf306_hSieve_two_le (s : ℝ) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    LeanLab.ChenExplicit.hSieve 2 ≤ s * LeanLab.ChenExplicit.hSieve s := by
  have h2 : LeanLab.ChenExplicit.hSieve 2 = exp (-2) := by
    unfold LeanLab.ChenExplicit.hSieve; simp
  rw [h2]
  unfold LeanLab.ChenExplicit.hSieve
  by_cases hs2 : s ≤ 2
  · rw [if_pos hs2]
    nlinarith [exp_pos (-2)]
  · rw [if_neg hs2, if_pos hs3]
    have hy0 : 0 ≤ s - 2 := by linarith
    have hy1 : s - 2 ≤ 1 := by linarith
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by linarith : (0 : ℝ) ≤ 1 - (s - 2)) hy0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, exp_zero] at hconv
    have he := Real.exp_one_lt_d9
    have hchord : exp (s - 2) ≤ s := by nlinarith
    have : exp (-2) = exp (-s) * exp (s - 2) := by rw [← exp_add]; ring_nf
    rw [this]
    nlinarith [exp_pos (-s), mul_le_mul_of_nonneg_left hchord (exp_pos (-s)).le]

/-- Pure real algebra of the case n odd, 1 ≤ s ≤ 3 of BJS Lemma 11, all quantities as variables:
the bracket of display 39 times 3K/s is at most f_n(s) plus ε τ e ^ 2 h(s) once τ is at least
τ_(n-1) ξ tilde. The hypotheses are displays 18 and 23, Lemma 10 display 26 and s f_n(s) = I3. -/
theorem leaf306_small_odd_alg (ε K s a hb hs fn H3 e2 cp cc t τ : ℝ) (hε : 0 < ε) (hK1 : 1 < K)
    (hKε : K < 1 + ε) (hs0 : 0 < s) (ha0 : 0 ≤ a) (ha : a ≤ 2 * e2 * cp * hb)
    (hbs : hb ≤ s * hs) (hb0 : 0 ≤ hb) (hhs0 : 0 ≤ hs) (hfn0 : 0 ≤ fn)
    (hfn : fn ≤ 2 * e2 * cc * hs) (hH0 : 0 ≤ H3) (hH : H3 ≤ 0.9214 * s * hs)
    (he2 : 0 < e2) (hcp : 0 ≤ cp) (_hcc : 0 ≤ cc) (ht : 0 < t)
    (hτ : t * (0.9214 + (5 + 4 * ε) * ε) + 6 * (1 + ε) * cp + 2 * (2 + ε) * cc ≤ τ) :
    3 * K / s * ((K - 1) * (a + (ε * t * e2) * hb) + K / 3 * ((s * fn) + (ε * t * e2) * H3)) ≤
      fn + ε * τ * e2 * hs := by
  set B := ε * t * e2 with hB
  have hB0 : 0 ≤ B := by positivity
  have heq : 3 * K / s * ((K - 1) * (a + B * hb) + K / 3 * ((s * fn) + B * H3)) =
      3 * (K * (K - 1)) * (a / s) + 3 * (K * (K - 1)) * B * (hb / s) + K ^ 2 * fn
        + K ^ 2 * B * (H3 / s) := by
    field_simp
    ring
  rw [heq]
  have hu : a / s ≤ 2 * e2 * cp * hs := by
    rw [div_le_iff₀ hs0]; nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he2.le) hcp]
  have hv : hb / s ≤ hs := by rw [div_le_iff₀ hs0]; linarith
  have hw : H3 / s ≤ 0.9214 * hs := by rw [div_le_iff₀ hs0]; linarith
  have hu0 : 0 ≤ a / s := div_nonneg ha0 hs0.le
  have hv0 : 0 ≤ hb / s := div_nonneg hb0 hs0.le
  have hw0 : 0 ≤ H3 / s := div_nonneg hH0 hs0.le
  have hP0 : 0 ≤ K * (K - 1) := mul_nonneg (by linarith) (by linarith)
  have hP : K * (K - 1) ≤ (1 + ε) * ε := mul_le_mul hKε.le (by linarith) (by linarith) (by linarith)
  have hK2 : K ^ 2 ≤ (1 + ε) ^ 2 := by nlinarith
  have hK2' : K ^ 2 - 1 ≤ (2 + ε) * ε := by nlinarith
  have hK20 : 0 ≤ K ^ 2 := by positivity
  have T1 : 3 * (K * (K - 1)) * (a / s) ≤ 3 * ((1 + ε) * ε) * (2 * e2 * cp * hs) :=
    mul_le_mul (by linarith) hu hu0 (by positivity)
  have T2 : 3 * (K * (K - 1)) * B * (hb / s) ≤ 3 * ((1 + ε) * ε) * B * hs :=
    mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hB0) hv hv0 (by positivity)
  have T3 : (K ^ 2 - 1) * fn ≤ ((2 + ε) * ε) * (2 * e2 * cc * hs) :=
    mul_le_mul hK2' hfn hfn0 (by positivity)
  have T4 : K ^ 2 * B * (H3 / s) ≤ (0.9214 + (2 + ε) * ε) * B * hs := by
    have h1 : K ^ 2 * B * (H3 / s) ≤ (1 + ε) ^ 2 * B * (0.9214 * hs) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hK2 hB0) hw hw0 (by positivity)
    have h2 : (1 + ε) ^ 2 * B * (0.9214 * hs) ≤ (0.9214 + (2 + ε) * ε) * B * hs := by
      have h0 : 0 ≤ B * hs := mul_nonneg hB0 hhs0
      have h3 : (1 + ε) ^ 2 * 0.9214 ≤ 0.9214 + (2 + ε) * ε := by nlinarith [mul_nonneg hε.le hε.le]
      have h4 : (1 + ε) ^ 2 * B * (0.9214 * hs) = ((1 + ε) ^ 2 * 0.9214) * (B * hs) := by ring
      have h5 : (0.9214 + (2 + ε) * ε) * B * hs = (0.9214 + (2 + ε) * ε) * (B * hs) := by ring
      rw [h4, h5]
      exact mul_le_mul_of_nonneg_right h3 h0
    linarith
  have hτ' : ε * (t * (0.9214 + (5 + 4 * ε) * ε) + 6 * (1 + ε) * cp + 2 * (2 + ε) * cc) * e2 * hs
      ≤ ε * τ * e2 * hs := by
    have : 0 ≤ e2 * hs := mul_nonneg he2.le hhs0
    have h := mul_le_mul_of_nonneg_left hτ (mul_nonneg hε.le this)
    calc _ = ε * (e2 * hs) * (t * (0.9214 + (5 + 4 * ε) * ε) + 6 * (1 + ε) * cp + 2 * (2 + ε) * cc) := by ring
      _ ≤ ε * (e2 * hs) * τ := h
      _ = _ := by ring
  have hexp : ε * (t * (0.9214 + (5 + 4 * ε) * ε) + 6 * (1 + ε) * cp + 2 * (2 + ε) * cc) * e2 * hs
      = 3 * ((1 + ε) * ε) * (2 * e2 * cp * hs) + 3 * ((1 + ε) * ε) * B * hs
        + ((2 + ε) * ε) * (2 * e2 * cc * hs) + (0.9214 + (2 + ε) * ε) * B * hs := by
    rw [hB]; ring
  have hsplit : K ^ 2 * fn = fn + (K ^ 2 - 1) * fn := by ring
  linarith [T1, T2, T3, T4, hτ', hexp, hsplit]

/-- PROVED, burst-20261209 S6-01: BJS page 12, n odd, 1 ≤ s ≤ 3: (3K/s) times the display 39 bracket, with
h_(n-1) = ε τ_(n-1) e ^ 2 h, is at most f_n(s) + ε τ_n e ^ 2 h(s). Uses display 18 for f_(n-1)(2)
and f_n(s), display 23 h(2) ≤ s h(s), Lemma 10 display 26, K < 1 + ε and τ_n ≥ τ_(n-1) ξ tilde.
Class MEDIUM: real analysis from proved Lemma 10 display 26 (leaf306_lemma10_26). -/
theorem leaf306_small_odd_arith_tp (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K)
    (hKε : K < 1 + ε) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (hodd : Odd n) (s : ℝ) (hs1 : 1 ≤ s) (hs3 : s ≤ 3) :
    3 * K / s * ((K - 1) * (bjsF306 (n - 1) 2 +
          (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve 2) +
        K / 3 * ∫ t in Set.Ioi (3 : ℝ), (bjsF306 (n - 1) (t - 1) +
          (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (t - 1))) ≤
      bjsF306 n s + ε * bjsTau306 c ε n * exp 2 * LeanLab.ChenExplicit.hSieve s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  rw [e1]
  have hev : Even (m + 1) := by
    obtain ⟨j, hj⟩ := hodd
    exact ⟨j, by omega⟩
  have hne : ¬ Even (m + 2) := by
    rw [Nat.not_even_iff_odd]; exact hodd
  have hs0 : 0 < s := by linarith
  have hdom : ∀ t : ℝ, 3 < t → (Odd (m + 1) ∧ 1 ≤ t - 1) ∨ (Even (m + 1) ∧ 2 ≤ t - 1) :=
    fun t ht => Or.inr ⟨hev, by linarith⟩
  have hfi := integrableOn_shift1122 (m + 1) (by omega) 3 (by norm_num) hdom
    (fun a b ha hab => fn_antitone1122 (m + 1) (by omega) a b ha hab)
  have hhi := leaf306_hshift_integrable 3 (by norm_num)
  have hτpos := tau_pos_tp306 c hc ε hε.le m
  set t := bjsTau306 c ε (m + 1) with ht
  set I3 := ∫ u in Set.Ioi (3 : ℝ), bjsF306 (m + 1) (u - 1) with hI3
  have hint : (∫ u in Set.Ioi (3 : ℝ), (bjsF306 (m + 1) (u - 1) +
      (ε * t * exp 2) * LeanLab.ChenExplicit.hSieve (u - 1))) = I3 + (ε * t * exp 2) * bjsH306 3 := by
    rw [MeasureTheory.integral_add hfi (hhi.const_mul _), MeasureTheory.integral_const_mul]
    rfl
  rw [hint]
  have hfn_def : bjsF306 (m + 2) s = I3 / s := by
    show (if Odd (m + 2) ∧ s ≤ 3 then _ else _) = _
    rw [if_pos ⟨hodd, hs3⟩]
  have hI : I3 = s * bjsF306 (m + 2) s := by
    rw [hfn_def]; field_simp
  rw [hI]
  have hτ : bjsTau306 c ε (m + 2) = t * max (bjsXi306 (4 * exp 1 / 3) 0.8349 ε
      (c (m + 1) ^ m) (c (m + 2) ^ (m + 1)) t)
      (0.9214 + (5 + 4 * ε) * ε + 6 * (1 + ε) * c (m + 1) ^ m / t +
        2 * (2 + ε) * c (m + 2) ^ (m + 1) / t) := by
    rw [bjsTau306, if_neg hne]
  have hτge : t * (0.9214 + (5 + 4 * ε) * ε) + 6 * (1 + ε) * c (m + 1) ^ m +
      2 * (2 + ε) * c (m + 2) ^ (m + 1) ≤ bjsTau306 c ε (m + 2) := by
    have h1 : t * (0.9214 + (5 + 4 * ε) * ε + 6 * (1 + ε) * c (m + 1) ^ m / t +
        2 * (2 + ε) * c (m + 2) ^ (m + 1) / t) ≤ bjsTau306 c ε (m + 2) := by
      rw [hτ]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hτpos.le
    have h2 : t * (0.9214 + (5 + 4 * ε) * ε + 6 * (1 + ε) * c (m + 1) ^ m / t +
        2 * (2 + ε) * c (m + 2) ^ (m + 1) / t) = t * (0.9214 + (5 + 4 * ε) * ε) +
        6 * (1 + ε) * c (m + 1) ^ m + 2 * (2 + ε) * c (m + 2) ^ (m + 1) := by
      field_simp
    linarith
  have h18a := h18 (m + 1) (by omega) 2 (Or.inr ⟨hev, le_refl _⟩)
  have h18b := h18 (m + 2) (by omega) s (Or.inl ⟨hodd, hs1⟩)
  have e2' : m + 1 - 1 = m := by omega
  have e3' : m + 2 - 1 = m + 1 := by omega
  rw [e2'] at h18a
  rw [e3'] at h18b
  have hH0 : 0 ≤ bjsH306 3 := by
    unfold bjsH306
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u hu =>
      hSieve_nonneg306 _ (by have : (3 : ℝ) < u := hu; linarith)
  exact leaf306_small_odd_alg ε K s _ _ _ _ _ _ _ _ _ _ hε hK1 hKε hs0
    (leaf306_fn_nonneg (m + 1) 2 (Or.inr ⟨hev, le_refl _⟩)) h18a
    (leaf306_hSieve_two_le s hs1 hs3) (hSieve_nonneg306 2 (by norm_num))
    (hSieve_nonneg306 s hs0.le)
    (leaf306_fn_nonneg (m + 2) s (Or.inl ⟨hodd, hs1⟩)) h18b hH0
    (leaf306_lemma10_26 s hs1 hs3) (exp_pos 2) (pow_nonneg (hc _).le _) (pow_nonneg (hc _).le _)
    hτpos hτge

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.leaf306_small_odd_arith_tp
