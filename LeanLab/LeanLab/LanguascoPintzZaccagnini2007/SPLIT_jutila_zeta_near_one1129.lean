import LeanLab.LanguascoPintzZaccagnini2007.SPLIT_jutila_theorem18_1129
import LeanLab.PNTPort.StrongPNT.ZetaBounds

/-!
Split of `leaf_jutila_zeta_near_one1129`, Jutila 1977, Math. Scand. 41, page 51, section 3,
second sentence: "in view of known results about the zeros of zeta". Jutila names no source.

The sources chosen here are in `papers/Montgomery1971-LNM227.pdf`, Montgomery, Topics in
Multiplicative Number Theory, Lecture Notes in Mathematics 227:
* Corollary 12.5, printed page 102, display 12.21: for `σ ≥ 1/2`, `T ≥ 2`,
  `N(σ, T) ≪ T^(167 (1 - σ)^(3/2)) (log T)^17`.
* Corollary 11.4, printed page 87, display 11.7: a zero `β + iγ` of zeta has
  `β ≤ 1 - c (log τ)^(-2/3) (log log τ)^(-1/3)`, `τ = |γ| + 2`.

Deduction, with no open step beyond the two Montgomery leaves and the existing far range leaf
`leaf_jutila_far_range1129`. Put `ε' = min ε (1/10000)`.
* `α < 1 - ε'`: the far range leaf at `ε'`, which covers every modulus; its exponent
  `(2 + ε')(1 - α)` is at most `(2 + ε)(1 - α)` and the base `Q^2 T` is at least one because a
  non empty family of modulus one forces `Q ≥ 1`.
* `α ≥ 1 - ε'`: then `167 (1 - α)^(3/2) ≤ 2 (1 - α)`. A zero in the family of height below one
  is excluded near the line one by the lab result `ZetaNoZerosInBox 1`; a zero of height at least
  one obeys display 11.7. Either way `1 - α ≥ c₂ (log (T + 2))^(-5/6)`, using
  `log log τ ≤ 2 (log τ)^(1/2)`. Hence `ε (1 - α) log T ≥ b (log (T + 2))^(1/6)` for `T ≥ 2`
  and `(log T)^17 ≤ K T^(ε (1 - α))`. For `1 ≤ T < 2` display 12.21 at `T = 2` gives a constant.

The classical region `c / log T`, which the lab proves as `ZetaZeroFree1`, would NOT suffice:
it only bounds `(1 - α) log T` below by a constant and cannot absorb `(log T)^17`.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: Montgomery, Topics in Multiplicative Number Theory, LNM 227, printed page 102,
Corollary 12.5, display 12.21: if `σ ≥ 1/2` and `T ≥ 2` then
`N(σ, T) ≪ T^(167 (1 - σ)^(3/2)) (log T)^17`, for the Riemann zeta function. The count is the
sum of analytic multiplicities over an arbitrary finite set of zeros with real part at least `σ`
and height at most `T` in absolute value. Class HARD. CITED: Montgomery 1971 chapter 12,
deduced there from his Theorem 12.3 with Richert's bound 11.6. -/
theorem leaf_montgomery_cor12_5_zeta1129 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ T : ℝ, 1 / 2 ≤ σ → 2 ≤ T →
      ∀ S : Finset ℂ, (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ |ρ.im| ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (167 * (1 - σ) ^ ((3 : ℝ) / 2)) * Real.log T ^ (17 : ℕ) := by
  sorry

/-- LEAF: Montgomery, Topics in Multiplicative Number Theory, LNM 227, printed page 87,
Corollary 11.4, display 11.7: there is an absolute constant `c > 0` such that a zero
`ρ = β + iγ` of zeta has `β ≤ 1 - c (log τ)^(-2/3) (log log τ)^(-1/3)` with `τ = |γ| + 2`.
Stated for `|γ| ≥ 1`, where `log log τ > 0` and the real powers are the usual ones; this is the
printed display on a subrange. Class HARD. CITED: Montgomery 1971 chapter 11, the Vinogradov
and Korobov region, deduced there from his Theorem 11.2 with Richert's bound 11.6. -/
theorem leaf_montgomery_cor11_4_zeta1129 :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 ≤ |ρ.im| →
      ρ.re ≤ 1 - c * Real.log (|ρ.im| + 2) ^ (-(2 : ℝ) / 3) *
        Real.log (Real.log (|ρ.im| + 2)) ^ (-(1 : ℝ) / 3) := by
  sorry

/-- The L function of a triple of modulus one is the Riemann zeta function, by Mathlib's
`DirichletCharacter.LFunction_modOne_eq`. -/
theorem Lfun481_modOne1129 (z : Σ r : ℕ, DirichletCharacter ℂ r × ℂ) (h : z.1 = 1) :
    Lfun481 z.2.1 = riemannZeta := by
  obtain ⟨r, χ, s⟩ := z
  dsimp only at h ⊢
  subst h
  funext w
  simp [Lfun481, DirichletCharacter.LFunction_modOne_eq]

/-- Two triples of modulus one with the same point are equal: there is one character modulo one. -/
theorem modOne_ext1129 {z z' : Σ r : ℕ, DirichletCharacter ℂ r × ℂ} (h : z.1 = 1)
    (h' : z'.1 = 1) (e : z.2.2 = z'.2.2) : z = z' := by
  obtain ⟨r, χ, s⟩ := z
  obtain ⟨r', χ', s'⟩ := z'
  dsimp only at h h' e
  subst h
  subst h'
  subst e
  rw [Subsingleton.elim χ χ']

/-- The multiplicity sum over a finite family of triples of modulus one is the multiplicity sum
of zeta over the finite set of their points. -/
theorem sum_modOne_eq1129 (F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ))
    (h : ∀ z ∈ F, z.1 = 1) :
    ∃ S : Finset ℂ, (∀ ρ ∈ S, ∃ z ∈ F, z.2.2 = ρ) ∧
      (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) =
        ∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
  classical
  refine ⟨F.image (fun z => z.2.2), ?_, ?_⟩
  · intro ρ hρ
    rw [Finset.mem_image] at hρ
    exact hρ
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [Lfun481_modOne1129 z (h z hz)]
    · intro z hz z' hz' e
      exact modOne_ext1129 (h z (by simpa using hz)) (h z' (by simpa using hz')) e

/-- A fixed power of `L` is absorbed by `exp (b L^(1/6))`: from `x^102 / 102! ≤ exp x`. -/
theorem logpow_absorb1129 (b : ℝ) (hb : 0 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
      L ^ (17 : ℕ) ≤ K * Real.exp (b * L ^ ((1 : ℝ) / 6)) := by
  have hf : (0 : ℝ) < (Nat.factorial 102 : ℝ) := by positivity
  have hb' : 0 < b ^ (102 : ℕ) := by positivity
  refine ⟨(Nat.factorial 102 : ℝ) / b ^ (102 : ℕ), by positivity, fun L hL => ?_⟩
  have hL0 : 0 ≤ L := by linarith
  have hx : 0 ≤ b * L ^ ((1 : ℝ) / 6) := by positivity
  have h := Real.pow_div_factorial_le_exp _ hx 102
  have e17 : ((1 : ℝ) / 6) * ((102 : ℕ) : ℝ) = ((17 : ℕ) : ℝ) := by norm_num
  have e : (b * L ^ ((1 : ℝ) / 6)) ^ (102 : ℕ) = b ^ (102 : ℕ) * L ^ (17 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast (L ^ ((1 : ℝ) / 6)) 102, ← Real.rpow_mul hL0, e17,
      Real.rpow_natCast]
  rw [e, div_le_iff₀ hf] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hb']
  linarith

/-- Display 11.7 at a height `g` with `1 ≤ g ≤ T` gives a width of at least
`c 2^(-1/3) (log (T + 2))^(-5/6)`, because `log log τ ≤ 2 (log τ)^(1/2)`. -/
theorem zf_lower1129 (c : ℝ) (hc : 0 < c) (g T : ℝ) (hg : 1 ≤ g) (hgT : g ≤ T) :
    c * 2 ^ (-(1 : ℝ) / 3) * Real.log (T + 2) ^ (-(5 : ℝ) / 6) ≤
      c * Real.log (g + 2) ^ (-(2 : ℝ) / 3) * Real.log (Real.log (g + 2)) ^ (-(1 : ℝ) / 3) := by
  have hl1 : 1 < Real.log (g + 2) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hl0 : 0 < Real.log (g + 2) := by linarith
  have hlL : Real.log (g + 2) ≤ Real.log (T + 2) := Real.log_le_log (by linarith) (by linarith)
  have hll : 0 < Real.log (Real.log (g + 2)) := Real.log_pos hl1
  have h1 : Real.log (Real.log (g + 2)) ≤ 2 * Real.log (g + 2) ^ ((1 : ℝ) / 2) := by
    have := Real.log_le_rpow_div hl0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    have e : Real.log (g + 2) ^ ((1 : ℝ) / 2) / (1 / 2) = 2 * Real.log (g + 2) ^ ((1 : ℝ) / 2) := by
      ring
    linarith
  have h2 : (2 * Real.log (g + 2) ^ ((1 : ℝ) / 2)) ^ (-(1 : ℝ) / 3) ≤
      Real.log (Real.log (g + 2)) ^ (-(1 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_nonpos hll h1 (by norm_num)
  have e1 : ((1 : ℝ) / 2) * (-(1 : ℝ) / 3) = -(1 : ℝ) / 6 := by norm_num
  have h3 : (2 * Real.log (g + 2) ^ ((1 : ℝ) / 2)) ^ (-(1 : ℝ) / 3) =
      2 ^ (-(1 : ℝ) / 3) * Real.log (g + 2) ^ (-(1 : ℝ) / 6) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hl0.le _), ← Real.rpow_mul hl0.le, e1]
  have e2 : -(2 : ℝ) / 3 + -(1 : ℝ) / 6 = -(5 : ℝ) / 6 := by norm_num
  have h4 : Real.log (g + 2) ^ (-(2 : ℝ) / 3) * Real.log (g + 2) ^ (-(1 : ℝ) / 6) =
      Real.log (g + 2) ^ (-(5 : ℝ) / 6) := by
    rw [← Real.rpow_add hl0, e2]
  have h5 : Real.log (T + 2) ^ (-(5 : ℝ) / 6) ≤ Real.log (g + 2) ^ (-(5 : ℝ) / 6) :=
    Real.rpow_le_rpow_of_nonpos hl0 hlL (by norm_num)
  have p2 : (0 : ℝ) < 2 ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have p3 : 0 < Real.log (g + 2) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hl0 _
  calc c * 2 ^ (-(1 : ℝ) / 3) * Real.log (T + 2) ^ (-(5 : ℝ) / 6)
      ≤ c * 2 ^ (-(1 : ℝ) / 3) * Real.log (g + 2) ^ (-(5 : ℝ) / 6) :=
        mul_le_mul_of_nonneg_left h5 (mul_nonneg hc.le p2.le)
    _ = c * Real.log (g + 2) ^ (-(2 : ℝ) / 3) *
          (2 ^ (-(1 : ℝ) / 3) * Real.log (g + 2) ^ (-(1 : ℝ) / 6)) := by
        rw [← h4]; ring
    _ = c * Real.log (g + 2) ^ (-(2 : ℝ) / 3) *
          (2 * Real.log (g + 2) ^ ((1 : ℝ) / 2)) ^ (-(1 : ℝ) / 3) := by rw [h3]
    _ ≤ c * Real.log (g + 2) ^ (-(2 : ℝ) / 3) *
          Real.log (Real.log (g + 2)) ^ (-(1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg hc.le p3.le)

/-- Jutila 1977 page 51, section 3, second sentence, the modulus one part of display 1.8 near
the line one, deduced from Montgomery's Corollary 12.5 and Corollary 11.4, the far range leaf
and the lab's `ZetaNoZerosInBox`. Same statement as `leaf_jutila_zeta_near_one1129`.
CONDITIONAL ON the three leaves named. No `sorry` in this proof. -/
theorem leaf_jutila_zeta_near_one1129_split :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 = 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  intro ε hε
  have hε'0 : 0 < min ε (1 / 10000) := lt_min hε (by norm_num)
  have hε'1 : min ε (1 / 10000) ≤ ε := min_le_left _ _
  have hε'2 : min ε (1 / 10000) ≤ 1 / 10000 := min_le_right _ _
  obtain ⟨C0, hC0, h0⟩ := leaf_jutila_far_range1129 (min ε (1 / 10000)) hε'0
  generalize min ε (1 / 10000) = ε' at hε'0 hε'1 hε'2 h0
  obtain ⟨C1, hC1, h1⟩ := leaf_montgomery_cor12_5_zeta1129
  obtain ⟨c, hc, hzf⟩ := leaf_montgomery_cor11_4_zeta1129
  obtain ⟨σ₁, hσ₁, hbox⟩ := ZetaNoZerosInBox 1
  have p2 : (0 : ℝ) < 2 ^ (-(1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hc2 : 0 < min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) :=
    lt_min (by linarith) (mul_pos hc p2)
  have hc2a : min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) ≤ 1 - σ₁ := min_le_left _ _
  have hc2b : min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) ≤ c * 2 ^ (-(1 : ℝ) / 3) := min_le_right _ _
  generalize min (1 - σ₁) (c * 2 ^ (-(1 : ℝ) / 3)) = c2 at hc2 hc2a hc2b
  obtain ⟨K, hK, hKb⟩ := logpow_absorb1129 (ε * c2 / 2) (by positivity)
  have p167 : (0 : ℝ) < 2 ^ (167 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hCa : 0 ≤ C1 * 2 ^ (167 : ℝ) := mul_nonneg hC1 p167.le
  have hCb : 0 ≤ C1 * K := mul_nonneg hC1 hK
  refine ⟨C0 + (C1 * 2 ^ (167 : ℝ) + C1 * K), by linarith, ?_⟩
  intro α T Q hα hαε hα1 hT F hF
  have hu0 : 0 ≤ 1 - α := by linarith
  have hT0 : 0 < T := by linarith
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := Real.rpow_nonneg (by positivity) _
  rcases F.eq_empty_or_nonempty with hFe | ⟨z0, hz0⟩
  · subst hFe
    rw [Finset.sum_empty]
    exact mul_nonneg (by linarith) hB
  obtain ⟨⟨hz1, hzQ, -, hzero0, hre0, hre0', him0⟩, hmod0⟩ := hF z0 hz0
  have hQ1 : (1 : ℝ) ≤ Q := by
    rw [hmod0, Nat.cast_one] at hzQ
    exact hzQ
  have hQ2 : 1 ≤ Q ^ 2 := by nlinarith
  have hTB : T ≤ Q ^ 2 * T := by nlinarith
  have hB1 : 1 ≤ Q ^ 2 * T := by linarith
  have hexp0 : 0 ≤ (2 + ε) * (1 - α) := mul_nonneg (by linarith) hu0
  have hBge : 1 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := Real.one_le_rpow hB1 hexp0
  by_cases hfar : α < 1 - ε'
  · have a := h0 α T Q hα hfar hT F (fun z hz => (hF z hz).1)
    have m : (Q ^ 2 * T) ^ ((2 + ε') * (1 - α)) ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
      Real.rpow_le_rpow_of_exponent_le hB1 (mul_le_mul_of_nonneg_right (by linarith) hu0)
    calc (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ))
        ≤ C0 * (Q ^ 2 * T) ^ ((2 + ε') * (1 - α)) := a
      _ ≤ C0 * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := mul_le_mul_of_nonneg_left m hC0
      _ ≤ (C0 + (C1 * 2 ^ (167 : ℝ) + C1 * K)) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
          mul_le_mul_of_nonneg_right (by linarith) hB
  · rw [not_lt] at hfar
    have hu1 : 1 - α ≤ 1 / 10000 := by linarith
    have hz0zeta : riemannZeta z0.2.2 = 0 := by
      rw [← Lfun481_modOne1129 z0 hmod0]; exact hzero0
    obtain ⟨S, hS, hsum⟩ := sum_modOne_eq1129 F (fun z hz => (hF z hz).2)
    have hSprop : ∀ ρ ∈ S, riemannZeta ρ = 0 ∧ α ≤ ρ.re ∧ |ρ.im| ≤ T := by
      intro ρ hρ
      obtain ⟨z, hz, rfl⟩ := hS ρ hρ
      obtain ⟨⟨-, -, -, hzz, hr, -, hi⟩, hm⟩ := hF z hz
      exact ⟨by rw [← Lfun481_modOne1129 z hm]; exact hzz, hr, hi⟩
    rw [hsum]
    have hL1 : 1 ≤ Real.log (T + 2) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith
    generalize hLdef : Real.log (T + 2) = L at hL1
    have hL0 : 0 < L := by linarith
    have hLpow : L ^ (-(5 : ℝ) / 6) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
    have hLpos : 0 < L ^ (-(5 : ℝ) / 6) := Real.rpow_pos_of_pos hL0 _
    have hulow : c2 * L ^ (-(5 : ℝ) / 6) ≤ 1 - α := by
      by_cases hsmall : |z0.2.2.im| ≤ 1
      · have hlt : z0.2.2.re < σ₁ := by
          by_contra hcon
          rw [not_lt] at hcon
          apply hbox z0.2.2.im hsmall z0.2.2.re hcon
          rw [Complex.re_add_im]
          exact hz0zeta
        have := mul_le_mul_of_nonneg_left hLpow hc2.le
        linarith
      · rw [not_le] at hsmall
        have a := hzf z0.2.2 hz0zeta hsmall.le
        have b := zf_lower1129 c hc |z0.2.2.im| T hsmall.le him0
        rw [hLdef] at b
        have := mul_le_mul_of_nonneg_right hc2b hLpos.le
        linarith
    have hupos : 0 < 1 - α := lt_of_lt_of_le (mul_pos hc2 hLpos) hulow
    by_cases hT2 : T < 2
    · have a := h1 α 2 (by linarith) le_rfl S
        (fun ρ hρ => ⟨(hSprop ρ hρ).1, (hSprop ρ hρ).2.1, (hSprop ρ hρ).2.2.trans hT2.le⟩)
      have e1 : (1 - α) ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one hu0 (by linarith) (by norm_num)
      have e2 : (2 : ℝ) ^ (167 * (1 - α) ^ ((3 : ℝ) / 2)) ≤ 2 ^ (167 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have e3 : Real.log 2 ^ (17 : ℕ) ≤ 1 :=
        pow_le_one₀ (Real.log_nonneg (by norm_num))
          (by have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith)
      have e5 : (0 : ℝ) < 2 ^ (167 * (1 - α) ^ ((3 : ℝ) / 2)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have e6 : C1 * 2 ^ (167 * (1 - α) ^ ((3 : ℝ) / 2)) * Real.log 2 ^ (17 : ℕ) ≤
          C1 * 2 ^ (167 : ℝ) := by
        calc C1 * 2 ^ (167 * (1 - α) ^ ((3 : ℝ) / 2)) * Real.log 2 ^ (17 : ℕ)
            ≤ C1 * 2 ^ (167 * (1 - α) ^ ((3 : ℝ) / 2)) * 1 :=
              mul_le_mul_of_nonneg_left e3 (mul_nonneg hC1 e5.le)
          _ ≤ C1 * 2 ^ (167 : ℝ) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left e2 hC1
      calc (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ))
          ≤ C1 * 2 ^ (167 : ℝ) := a.trans e6
        _ ≤ C1 * 2 ^ (167 : ℝ) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
            le_mul_of_one_le_right hCa hBge
        _ ≤ (C0 + (C1 * 2 ^ (167 : ℝ) + C1 * K)) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
            mul_le_mul_of_nonneg_right (by linarith) hB
    · rw [not_lt] at hT2
      have a := h1 α T (by linarith) hT2 S hSprop
      have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
      have hs : Real.sqrt (1 - α) ≤ 1 / 100 := by
        rw [Real.sqrt_le_iff]
        exact ⟨by norm_num, by norm_num; linarith⟩
      have e1 : (1 - α) ^ ((3 : ℝ) / 2) = (1 - α) * Real.sqrt (1 - α) := by
        rw [Real.sqrt_eq_rpow, show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hupos,
          Real.rpow_one]
      have e2 : 167 * (1 - α) ^ ((3 : ℝ) / 2) ≤ 2 * (1 - α) := by
        rw [e1]
        have := mul_le_mul_of_nonneg_left hs hu0
        linarith
      have e3 : T ^ (167 * (1 - α) ^ ((3 : ℝ) / 2)) ≤ T ^ (2 * (1 - α)) :=
        Real.rpow_le_rpow_of_exponent_le hT e2
      have hlT : Real.log T ≤ L := by
        rw [← hLdef]; exact Real.log_le_log hT0 (by linarith)
      have e4 : Real.log T ^ (17 : ℕ) ≤ L ^ (17 : ℕ) := pow_le_pow_left₀ hlogT hlT 17
      have e5 := hKb L hL1
      have hL2 : L ≤ 2 * Real.log T := by
        have : Real.log (T + 2) ≤ Real.log (T * T) :=
          Real.log_le_log (by linarith) (by nlinarith)
        rw [Real.log_mul hT0.ne' hT0.ne', hLdef] at this
        linarith
      have e6 : L ^ ((1 : ℝ) / 6) = L ^ (-(5 : ℝ) / 6) * L := by
        have := Real.rpow_add hL0 (-(5 : ℝ) / 6) 1
        rw [Real.rpow_one] at this
        rw [← this]
        congr 1
        norm_num
      have e7 : ε * c2 / 2 * L ^ ((1 : ℝ) / 6) ≤ Real.log T * (ε * (1 - α)) := by
        rw [e6]
        have h1' : c2 * L ^ (-(5 : ℝ) / 6) * L ≤ (1 - α) * (2 * Real.log T) :=
          mul_le_mul hulow hL2 hL0.le hu0
        have := mul_le_mul_of_nonneg_left h1' (half_pos hε).le
        linarith
      have e8 : Real.exp (ε * c2 / 2 * L ^ ((1 : ℝ) / 6)) ≤ T ^ (ε * (1 - α)) := by
        rw [Real.rpow_def_of_pos hT0]
        exact Real.exp_le_exp.mpr e7
      have e9 : Real.log T ^ (17 : ℕ) ≤ K * T ^ (ε * (1 - α)) :=
        e4.trans (e5.trans (mul_le_mul_of_nonneg_left e8 hK))
      have e10 : T ^ (2 * (1 - α)) * T ^ (ε * (1 - α)) = T ^ ((2 + ε) * (1 - α)) := by
        rw [← Real.rpow_add hT0]
        congr 1
        ring
      have e11 : T ^ ((2 + ε) * (1 - α)) ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
        Real.rpow_le_rpow hT0.le hTB hexp0
      have pT2 : 0 ≤ T ^ (2 * (1 - α)) := Real.rpow_nonneg hT0.le _
      have pT3 : 0 ≤ Real.log T ^ (17 : ℕ) := pow_nonneg hlogT 17
      calc (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ))
          ≤ C1 * T ^ (167 * (1 - α) ^ ((3 : ℝ) / 2)) * Real.log T ^ (17 : ℕ) := a
        _ ≤ C1 * T ^ (2 * (1 - α)) * (K * T ^ (ε * (1 - α))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left e3 hC1) e9 pT3 (mul_nonneg hC1 pT2)
        _ = C1 * K * T ^ ((2 + ε) * (1 - α)) := by rw [← e10]; ring
        _ ≤ C1 * K * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := mul_le_mul_of_nonneg_left e11 hCb
        _ ≤ (C0 + (C1 * 2 ^ (167 : ℝ) + C1 * K)) * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
            mul_le_mul_of_nonneg_right (by linarith) hB

/-- Jutila 1977 page 46, display 1.8, assembled as in `jutilaTheorem18_split1129` with the
modulus one leaf replaced by its split. CONDITIONAL ON the far range leaf, the non principal
leaf and the two Montgomery leaves. No `sorry` in this proof. -/
theorem jutilaTheorem18_split_zeta1129 : JutilaTheorem18_481 := by
  intro ε hε
  obtain ⟨C1, hC1, h1⟩ := leaf_jutila_far_range1129 ε hε
  obtain ⟨C2, hC2, h2⟩ := leaf_jutila_zeta_near_one1129_split ε hε
  obtain ⟨C3, hC3, h3⟩ := leaf_jutila_nonprincipal_near_one1129 ε hε
  refine ⟨C1 + (C2 + C3), by positivity, ?_⟩
  intro α T Q hα hα1 hT F hF
  have hB : 0 ≤ (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) :=
    Real.rpow_nonneg (by positivity) _
  by_cases hfar : α < 1 - ε
  · have a := h1 α T Q hα hfar hT F hF
    nlinarith
  · rw [not_lt] at hfar
    rw [← Finset.sum_filter_add_sum_filter_not F (fun z => z.1 = 1)]
    have a := h2 α T Q hα hfar hα1 hT (F.filter (fun z => z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    have b := h3 α T Q hα hfar hα1 hT (F.filter (fun z => ¬ z.1 = 1))
      (by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact ⟨hF z hz.1, hz.2⟩)
    nlinarith

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.leaf_jutila_zeta_near_one1129_split
#print axioms LeanLab.LPZ2007.jutilaTheorem18_split_zeta1129
#print axioms LeanLab.LPZ2007.zf_lower1129
#print axioms LeanLab.LPZ2007.logpow_absorb1129
#print axioms LeanLab.LPZ2007.sum_modOne_eq1129
