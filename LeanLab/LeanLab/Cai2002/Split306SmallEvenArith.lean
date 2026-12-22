/-
Split306SmallEvenArith: the arithmetic of the case n even, 2 ≤ s < 3 of BJS Lemma 11, page 12,
"the case for n ≥ 2 even and 2 ≤ s ≤ 3 is similar", ROUTE BURST S6 burst-20261209, unit S6-01.
Bordignon, Johnston and Starichkova, arXiv 2207.09452v6, papers/P0009.pdf, pages 11 and 12.
For s0 in 2, 2.2, 2.4, 2.6, 2.8 and s0 ≤ s ≤ s0 + 0.2 the bound after display 34 is
f_n(s) + ξ_(s0) h_(n-1)(s), with ξ_(s0) = κ + (γ + κ) ε + 2 γ c_(n-1)^(n-2) / τ_(n-1) + 2 c_n^(n-1) / τ_(n-1).
Lemma 9 display 22 needs h(s - 1) ≤ γ h(s) for s ≤ s0 + 0.2, so γ = e ^ (s0 - 1.8); the printed
e ^ (s0 - 2) fails at s0 = 2, s = 2.2, see lemma9_printed_false_tp306 in Split306SmallD.lean.
The γ here is therefore the corrected one, and bjsTau306 carries the printed one.
No new definition. AI wrote the Lean code. Binary Goldbach is open.
-/
import LeanLab.Cai2002.Split306TwoParamC
import LeanLab.Cai2002.Split1122bLemma7
import LeanLab.Cai2002.Split306SmallKappa

open Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Lemma 9 display 22 corrected, on the window used by the even case: for 2 ≤ s ≤ 3 and
s ≤ s0 + 0.2 with 2 ≤ s0, h(s - 1) = e ^ (-2) is at most e ^ (s0 - 1.8) h(s). -/
theorem lemma9_corrected_even306 (s0 s : ℝ) (hs0 : 2 ≤ s0) (hs : s0 ≤ s) (hs' : s ≤ s0 + 0.2)
    (hs3 : s ≤ 3) :
    LeanLab.ChenExplicit.hSieve (s - 1) ≤ exp (s0 - 1.8) * LeanLab.ChenExplicit.hSieve s := by
  have h1 : LeanLab.ChenExplicit.hSieve (s - 1) = exp (-2) := by
    unfold LeanLab.ChenExplicit.hSieve
    rw [if_pos (by linarith)]
  have h2 : LeanLab.ChenExplicit.hSieve s = exp (-s) := by
    unfold LeanLab.ChenExplicit.hSieve
    by_cases h : s ≤ 2
    · rw [if_pos h]
      have : s = 2 := by linarith
      rw [this]
    · rw [if_neg h, if_pos hs3]
  rw [h1, h2, ← exp_add]
  exact exp_le_exp.mpr (by linarith)

/-- Pure real algebra of the even case of BJS Lemma 11, page 12. Here a = f_(n-1)(s - 1),
F = f_n(s), h1 = h(s - 1), h0 = h(s), Hh = H(s), I = s F, B = ε t e2 with t = τ_(n-1),
cp = c_(n-1) ^ (n-2), cc = c_n ^ (n-1). -/
theorem even_arith_alg306 (ε K t e2 s a F h1 h0 Hh I γ κ cp cc : ℝ) (hε : 0 < ε)
    (hK1 : 1 < K) (hKε : K < 1 + ε) (ht : 0 < t) (he2 : 0 < e2) (hs : 0 < s)
    (ha0 : 0 ≤ a) (ha : a ≤ 2 * e2 * cp * h1) (hh1 : 0 ≤ h1) (hh1' : h1 ≤ γ * h0)
    (hh0 : 0 ≤ h0) (hF0 : 0 ≤ F) (hF : F ≤ 2 * e2 * cc * h0) (hI : I = s * F)
    (hH : Hh ≤ κ * s * h0) (hγ : 0 ≤ γ) (hκ : 0 ≤ κ) (hcp : 0 ≤ cp) (hcc : 0 ≤ cc) :
    (K - 1) * (a + (ε * t * e2) * h1) + K / s * (I + (ε * t * e2) * Hh) ≤
      F + ε * (t * (κ + (γ + κ) * ε + 2 * γ * cp / t + 2 * cc / t)) * e2 * h0 := by
  have hK0 : 0 < K := by linarith
  have hB : 0 ≤ ε * t * e2 := by positivity
  have hKm : 0 ≤ K - 1 := by linarith
  have hKmε : K - 1 ≤ ε := by linarith
  -- (K - 1) a
  have s1 : (K - 1) * a ≤ ε * (2 * e2 * cp * (γ * h0)) := by
    have : a ≤ 2 * e2 * cp * (γ * h0) :=
      ha.trans (mul_le_mul_of_nonneg_left hh1' (by positivity))
    exact mul_le_mul hKmε this ha0 hε.le
  -- (K - 1) B h1
  have s2 : (K - 1) * ((ε * t * e2) * h1) ≤ ε * ((ε * t * e2) * (γ * h0)) := by
    have : (ε * t * e2) * h1 ≤ (ε * t * e2) * (γ * h0) := mul_le_mul_of_nonneg_left hh1' hB
    exact mul_le_mul hKmε this (mul_nonneg hB hh1) hε.le
  -- K F
  have s3 : K * F ≤ F + ε * (2 * e2 * cc * h0) := by
    have : (K - 1) * F ≤ ε * (2 * e2 * cc * h0) := mul_le_mul hKmε hF hF0 hε.le
    nlinarith
  -- K B Hh / s
  have s4 : K / s * ((ε * t * e2) * Hh) ≤ (1 + ε) * ((ε * t * e2) * (κ * h0)) := by
    have hHs : Hh / s ≤ κ * h0 := by
      rw [div_le_iff₀ hs]; nlinarith
    have : K / s * ((ε * t * e2) * Hh) = K * (ε * t * e2) * (Hh / s) := by
      field_simp
    rw [this]
    have h5 : K * (ε * t * e2) * (Hh / s) ≤ K * (ε * t * e2) * (κ * h0) :=
      mul_le_mul_of_nonneg_left hHs (by positivity)
    have h6 : K * (ε * t * e2) * (κ * h0) ≤ (1 + ε) * ((ε * t * e2) * (κ * h0)) := by
      have : 0 ≤ (ε * t * e2) * (κ * h0) := by positivity
      nlinarith
    exact h5.trans h6
  have hI' : K / s * I = K * F := by
    rw [hI]; field_simp
  have hxi : t * (κ + (γ + κ) * ε + 2 * γ * cp / t + 2 * cc / t) =
      t * κ + t * (γ + κ) * ε + 2 * γ * cp + 2 * cc := by
    field_simp
  rw [hxi]
  have hsplit : (K - 1) * (a + (ε * t * e2) * h1) + K / s * (I + (ε * t * e2) * Hh) =
      (K - 1) * a + (K - 1) * ((ε * t * e2) * h1) + K / s * I +
        K / s * ((ε * t * e2) * Hh) := by ring
  rw [hsplit, hI']
  nlinarith [s1, s2, s3, s4]

/-- PROVED, burst-20261209 S6-01: BJS page 12, n even, s0 ≤ s ≤ s0 + 0.2 with (s0, κ) one of the five pairs of Lemma 10:
the right side of display 34, with h_(n-1) = ε τ_(n-1) e ^ 2 h, is at most
f_n(s) + ε τ_(n-1) ξ_(s0) e ^ 2 h(s) with the corrected γ = e ^ (s0 - 1.8). Uses display 18 for
f_(n-1)(s - 1) and f_n(s), Lemma 9 display 22 corrected, Lemma 10 display 25 and K < 1 + ε.
The input H(s) ≤ κ s h(s) is leaf306_kappa_grid_tp of Split306SmallKappa.lean, PROVED. -/
theorem leaf306_small_even_arith_tp (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK1 : 1 < K)
    (hKε : K < 1 + ε) (c : ℕ → ℝ) (hc : ∀ n, 0 < c n)
    (h18 : ∀ n : ℕ, 1 ≤ n → ∀ s : ℝ, (Odd n ∧ 1 ≤ s) ∨ (Even n ∧ 2 ≤ s) →
      bjsF306 n s ≤ 2 * exp 2 * c n ^ (n - 1) * LeanLab.ChenExplicit.hSieve s)
    (n : ℕ) (hn : 2 ≤ n) (hev : Even n) (s0 κ s : ℝ)
    (hk : (s0 = 2 ∧ κ = 0.9607) ∨ (s0 = 2.2 ∧ κ = 0.9557) ∨ (s0 = 2.4 ∧ κ = 0.9457) ∨
      (s0 = 2.6 ∧ κ = 0.9261) ∨ (s0 = 2.8 ∧ κ = 0.8914))
    (hs : s0 ≤ s) (hs' : s ≤ s0 + 0.2) :
    (K - 1) * (bjsF306 (n - 1) (s - 1) +
          (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (s - 1)) +
        K / s * ∫ t in Set.Ioi s, (bjsF306 (n - 1) (t - 1) +
          (ε * bjsTau306 c ε (n - 1) * exp 2) * LeanLab.ChenExplicit.hSieve (t - 1)) ≤
      bjsF306 n s + ε * (bjsTau306 c ε (n - 1) *
          bjsXi306 (exp (s0 - 1.8)) κ ε (c (n - 1) ^ (n - 2)) (c n ^ (n - 1))
            (bjsTau306 c ε (n - 1))) * exp 2 * LeanLab.ChenExplicit.hSieve s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e1 : m + 2 - 1 = m + 1 := by omega
  have e2' : m + 2 - 2 = m := by omega
  have e3 : m + 1 - 1 = m := by omega
  rw [e1, e2']
  have hs0 : 2 ≤ s0 := by rcases hk with h | h | h | h | h <;> linarith [h.1]
  have hs0' : s0 ≤ 2.8 := by rcases hk with h | h | h | h | h <;> linarith [h.1]
  have hκ : 0 < κ := by rcases hk with h | h | h | h | h <;> rw [h.2] <;> norm_num
  have hs2 : 2 ≤ s := by linarith
  have hs3 : s ≤ 3 := by linarith
  have hodd : Odd (m + 1) := by
    have : ¬ Even (m + 1) := by
      have := (Nat.even_add_one (n := m + 1)).mp hev
      exact this
    exact Nat.not_even_iff_odd.mp this
  have htpos : 0 < bjsTau306 c ε (m + 1) := tau_pos_tp306 c hc ε hε.le m
  -- the integral
  have hdom : ∀ t : ℝ, s < t → (Odd (m + 1) ∧ 1 ≤ t - 1) ∨ (Even (m + 1) ∧ 2 ≤ t - 1) :=
    fun t ht => Or.inl ⟨hodd, by linarith⟩
  have hint1 := integrableOn_shift1122 (m + 1) (by omega) s (by linarith) hdom
    (fun a b ha hab => fn_antitone1122 (m + 1) (by omega) a b ha hab)
  have hint2 := (leaf306_hshift_integrable s (by linarith)).const_mul
    (ε * bjsTau306 c ε (m + 1) * exp 2)
  have hsplit : ∫ t in Set.Ioi s, (bjsF306 (m + 1) (t - 1) +
        (ε * bjsTau306 c ε (m + 1) * exp 2) * LeanLab.ChenExplicit.hSieve (t - 1)) =
      (∫ t in Set.Ioi s, bjsF306 (m + 1) (t - 1)) +
        (ε * bjsTau306 c ε (m + 1) * exp 2) * bjsH306 s := by
    rw [MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_const_mul]
    rfl
  have hfn : bjsF306 (m + 2) s = (∫ t in Set.Ioi s, bjsF306 (m + 1) (t - 1)) / s := by
    simp only [bjsF306]
    rw [if_neg (fun h => (Nat.not_odd_iff_even.mpr hev) h.1)]
  have hI : (∫ t in Set.Ioi s, bjsF306 (m + 1) (t - 1)) = s * bjsF306 (m + 2) s := by
    rw [hfn]; field_simp
  rw [hsplit]
  have hl9 := lemma9_corrected_even306 s0 s hs0 hs hs' hs3
  have ha := h18 (m + 1) (by omega) (s - 1) (Or.inl ⟨hodd, by linarith⟩)
  rw [e3] at ha
  have hF := h18 (m + 2) (by omega) s (Or.inr ⟨hev, hs2⟩)
  have hF' : bjsF306 (m + 2) s ≤
      2 * exp 2 * c (m + 2) ^ (m + 1) * LeanLab.ChenExplicit.hSieve s := by
    simpa using hF
  have ha0 := leaf306_fn_nonneg (m + 1) (s - 1) (Or.inl ⟨hodd, by linarith⟩)
  have hF0 := leaf306_fn_nonneg (m + 2) s (Or.inr ⟨hev, hs2⟩)
  have hkap := leaf306_kappa_grid_tp s0 κ s hk hs hs'
  exact even_arith_alg306 ε K (bjsTau306 c ε (m + 1)) (exp 2) s (bjsF306 (m + 1) (s - 1))
    (bjsF306 (m + 2) s) (LeanLab.ChenExplicit.hSieve (s - 1)) (LeanLab.ChenExplicit.hSieve s)
    (bjsH306 s) (∫ t in Set.Ioi s, bjsF306 (m + 1) (t - 1)) (exp (s0 - 1.8)) κ
    (c (m + 1) ^ m) (c (m + 2) ^ (m + 1)) hε hK1 hKε htpos (exp_pos 2) (by linarith) ha0 ha
    (hSieve_nonneg306 (s - 1) (by linarith)) hl9 (hSieve_nonneg306 s (by linarith)) hF0 hF' hI
    hkap (exp_pos _).le hκ.le (pow_nonneg (hc _).le _) (pow_nonneg (hc _).le _)

#print axioms leaf306_small_even_arith_tp

end LeanLab.Cai2002
