/-
Split of the MEDIUM LEAF `leaf_wuE0_large_full`, Split118WuR1Point.lean:
J. Wu, Theoremes generalises de Bombieri-Vinogradov dans les petits intervalles,
Quart. J. Math. Oxford 44 (1993), 109 to 128, display 3.3, page 117, the short interval prime
number theorem step at the moduli with h at least y / log^(A+3) x, y = x^theta. ROUTE BURST
burst-20261210, session S3, KEEP GOING on target Cai2002, part p4 of claude/Cai2002-S3-b1210.

With X1 = z/l, H = h/(2l) and X2 = X1 + H, the window sum is psi(X2 + H) - psi(X1), by
`wuE0_psi_identity_proved`, so it differs from h/l = 2 H by at most the two Huxley errors
|psi(X1 + H) - psi(X1) - H| and |psi(X2 + H) - psi(X2) - H|. The size conditions are real
inequalities in x:

* PROVED `wuR1_window_left_end_proved`: X1 = z/l is at least any fixed M, and log X1 is at least
  epsilon log x / 2, for x large, since X1 >= x^epsilon / 2.
* PROVED `wuR1_window_huxley_range_proved`: ((z + h)/l)^(7/12 + epsilon/30) <= h/(2l) <= z/l for
  x large, the exponent gap (1 - theta)/24 + 5 epsilon/12 - (epsilon/30) ((5 - 5 theta)/2 +
  epsilon) at l = L being at least epsilon / 3.
* PROVED `wuE0_large_full_of_split`: the exact statement of `leaf_wuE0_large_full`, CONDITIONAL
  ON the cited LEAF `leaf_wu_huxley_psi_short` with eta = epsilon/30 and C = A + 2 only.

The two size lemmas were written by workflow subagents and checked by the Lean kernel here.
No new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR1Point

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Wu 1993 display 3.3, page 117, the left end X1 = z/l of the window is large: for z > x/2
and 1 <= l <= x^((5 theta - 3)/2 - epsilon), z/l >= x^epsilon / 2 since theta <= 1, so for x
large z/l >= M and log (z/l) >= epsilon log x / 2. -/
theorem wuR1_window_left_end_proved :
    ∀ θ ε M : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 →
      ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (z : ℝ) (l : ℕ), x / 2 < z → 1 ≤ l →
        (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) →
        M ≤ z / l ∧ ε / 2 * Real.log x ≤ Real.log (z / l) := by
  intro θ ε M hε hθ1 hθ2
  have h1 : ∀ᶠ x : ℝ in atTop, 2 * M ≤ x ^ ε :=
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2 * M)
  have h2 : ∀ᶠ x : ℝ in atTop, 2 * Real.log 2 / ε ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in atTop, (1:ℝ) ≤ x := eventually_ge_atTop 1
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨x0, fun x hx z l hz hl hlx => ?_⟩
  obtain ⟨hA, hB, hC⟩ := hx0 x hx
  have hxpos : 0 < x := by linarith
  have hlpos : (0:ℝ) < l := by exact_mod_cast hl
  have hexp : (5 * θ - 3) / 2 - ε ≤ 1 - ε := by linarith
  have hl2 : (l:ℝ) ≤ x ^ (1 - ε) :=
    hlx.trans (Real.rpow_le_rpow_of_exponent_le hC hexp)
  have hpow : x / x ^ (1 - ε) = x ^ ε := by
    rw [Real.rpow_sub hxpos, Real.rpow_one]
    have : 0 < x ^ ε := Real.rpow_pos_of_pos hxpos ε
    field_simp
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hxpos ε
  have hp1 : 0 < x ^ (1 - ε) := Real.rpow_pos_of_pos hxpos _
  have hzpos : 0 < z := by linarith
  have key : x ^ ε / 2 ≤ z / l := by
    rw [← hpow]
    rw [div_div, le_div_iff₀ hlpos]
    have : x / (x ^ (1 - ε) * 2) * (l:ℝ) ≤ x / (x ^ (1 - ε) * 2) * x ^ (1 - ε) :=
      mul_le_mul_of_nonneg_left hl2 (by positivity)
    have e : x / (x ^ (1 - ε) * 2) * x ^ (1 - ε) = x / 2 := by
      field_simp
    linarith
  refine ⟨by linarith, ?_⟩
  have hlog : Real.log (x ^ ε / 2) ≤ Real.log (z / l) :=
    Real.log_le_log (by positivity) key
  rw [Real.log_div hxe.ne' (by norm_num), Real.log_rpow hxpos] at hlog
  have : 2 * Real.log 2 ≤ ε * Real.log x := by
    rw [div_le_iff₀ hε] at hB; linarith
  linarith

/-- Wu 1993 display 3.3, page 117, the window halves are in the range of Huxley's theorem: the
half length h/(2l) is at least ((z + h)/l)^(7/12 + epsilon/30) and at most z/l, the exponent gap
(1 - theta)/24 + 5 epsilon/12 - (epsilon/30) ((5 - 5 theta)/2 + epsilon) at l = L being at least
epsilon / 3. -/
theorem wuR1_window_huxley_range_proved :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ (z h : ℝ) (l : ℕ), x / 2 < z → z ≤ x →
        x ^ θ / Real.log x ^ (A + 3) ≤ h → h ≤ x ^ θ → 1 ≤ l →
        (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) →
        ((z + h) / l) ^ (7 / 12 + ε / 30) ≤ h / (2 * l) ∧ h / (2 * l) ≤ z / l := by
  intro θ ε A hε hθ1 hθ2 hA
  have hε25 : ε ≤ 2/5 := by linarith
  have he0 : 0 ≤ (5*θ-3)/2 - ε := by linarith
  have ha0 : 0 < 7/12 + ε/30 := by linarith
  have h1a : 0 < 1 - (7/12 + ε/30) := by linarith
  have hexp : ε/3 + (7/12 + ε/30) + ((5*θ-3)/2 - ε)*(1-(7/12 + ε/30)) ≤ θ := by
    nlinarith [mul_nonneg hε.le (sub_nonneg.2 hθ2), mul_nonneg hε.le (sub_nonneg.2 hε25)]
  have hlo := isLittleO_log_rpow_rpow_atTop (A+3) (show (0:ℝ) < ε/3 by linarith)
  have hb := hlo.bound (show (0:ℝ) < 1 / 2^((7/12 + ε/30)+1) by positivity)
  have hev := hb.and (eventually_ge_atTop (2:ℝ))
  obtain ⟨x0, hx0⟩ := eventually_atTop.1 hev
  refine ⟨x0, fun x hx z h l hz1 hz2 hh1 hh2 hl1 hl2 => ?_⟩
  obtain ⟨hB, hx2⟩ := hx0 x hx
  have hx0' : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hL : 0 < Real.log x ^ (A+3) := Real.rpow_pos_of_pos hlog _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL,
    abs_of_pos (Real.rpow_pos_of_pos hx0' _)] at hB
  have hxθ : 0 < x^θ := Real.rpow_pos_of_pos hx0' _
  have hh0 : 0 < h := lt_of_lt_of_le (div_pos hxθ hL) hh1
  have hl1' : (1:ℝ) ≤ l := by exact_mod_cast hl1
  have hl0 : (0:ℝ) < l := by linarith
  have hz0 : 0 < z := by linarith
  have hxθx : x^θ ≤ x := by
    calc x^θ ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ2
      _ = x := Real.rpow_one x
  constructor
  · set a : ℝ := 7/12 + ε/30 with ha
    set e : ℝ := (5*θ-3)/2 - ε with he
    have h2a : (0:ℝ) < 2^(a+1) := by positivity
    have hB' : 2^(a+1) * Real.log x ^ (A+3) ≤ x^(ε/3) := by
      have h3 : 2^(a+1) * (1 / 2^(a+1) * x^(ε/3)) = x^(ε/3) := by
        field_simp
      calc 2^(a+1) * Real.log x ^ (A+3) ≤ 2^(a+1) * (1 / 2^(a+1) * x^(ε/3)) :=
            mul_le_mul_of_nonneg_left hB h2a.le
        _ = x^(ε/3) := h3
    have step1 : ((z+h)/l)^a ≤ (2*x/l)^a :=
      Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right (by linarith) hl0.le) ha0.le
    have step2 : (2*x/l)^a = 2^a * x^a / l^a := by
      rw [Real.div_rpow (by positivity) hl0.le, Real.mul_rpow (by norm_num) hx0'.le]
    have hlsplit : (l:ℝ) = l^a * l^(1-a) := by
      rw [← Real.rpow_add hl0, add_sub_cancel, Real.rpow_one]
    have hl1a : (l:ℝ)^(1-a) ≤ x^(e*(1-a)) := by
      rw [Real.rpow_mul hx0'.le]
      exact Real.rpow_le_rpow hl0.le hl2 h1a.le
    have h2 : (2:ℝ)^(a+1) = 2^a * 2 := Real.rpow_add_one two_ne_zero a
    have hxa : 0 < x^a := Real.rpow_pos_of_pos hx0' _
    have hla : 0 < (l:ℝ)^a := Real.rpow_pos_of_pos hl0 _
    have hla' : 0 < (l:ℝ)^(1-a) := Real.rpow_pos_of_pos hl0 _
    have hsum : x^(ε/3) * x^a * x^(e*(1-a)) = x^(ε/3 + a + e*(1-a)) := by
      rw [← Real.rpow_add hx0', ← Real.rpow_add hx0']
    have hmono : x^(ε/3 + a + e*(1-a)) ≤ x^θ :=
      Real.rpow_le_rpow_of_exponent_le hx1 hexp
    have hP : 2^a * x^a * 2 * l^(1-a) * Real.log x ^ (A+3) ≤ x^θ := by
      calc 2^a * x^a * 2 * l^(1-a) * Real.log x ^ (A+3)
          = (2^(a+1) * Real.log x ^ (A+3)) * x^a * l^(1-a) := by rw [h2]; ring
        _ ≤ x^(ε/3) * x^a * x^(e*(1-a)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hB' hxa.le) hl1a hla'.le (by positivity)
        _ = x^(ε/3 + a + e*(1-a)) := hsum
        _ ≤ x^θ := hmono
    have hhL : x^θ ≤ h * Real.log x ^ (A+3) := (div_le_iff₀ hL).1 hh1
    have hP' : 2^a * x^a * 2 * l^(1-a) ≤ h := by
      by_contra hc
      push Not at hc
      have := mul_lt_mul_of_pos_right hc hL
      linarith
    rw [step2] at step1
    refine le_trans step1 ?_
    rw [div_le_div_iff₀ hla (by positivity)]
    calc 2^a * x^a * (2 * (l:ℝ)) = (2^a * x^a * 2 * l^(1-a)) * l^a := by
          rw [hlsplit]; ring_nf; rw [← hlsplit]; ring
      _ ≤ h * l^a := mul_le_mul_of_nonneg_right hP' hla.le
  · rw [div_le_div_iff₀ (by positivity) hl0]
    nlinarith

/-- The exact statement of `leaf_wuE0_large_full`, Wu 1993 display 3.3, from the two size lemmas of
this file and `leaf_wu_huxley_psi_short` with eta = epsilon/30 and C = A + 2, applied on the two
halves (z/l, z/l + h/(2l)] and (z/l + h/(2l), (z + h)/l] of the window; K (2/epsilon)^(A+2). -/
theorem wuE0_large_full_of_split : type_of% leaf_wuE0_large_full := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨K, hK, X0, Hux⟩ := leaf_wu_huxley_psi_short (ε / 30) (A + 2) (by positivity) (by linarith)
  obtain ⟨x1, HL⟩ := wuR1_window_left_end_proved θ ε (max X0 2) hε hθ hθ1
  obtain ⟨x2, HR⟩ := wuR1_window_huxley_range_proved θ ε A hε hθ hθ1 hA
  refine ⟨K * (2 / ε) ^ (A + 2), by positivity, max (max x1 x2) 3,
    fun x hx z h l hz1 hz2 hh1 hh2 hl1 hlL => ?_⟩
  have hx1 : x1 ≤ x := (le_max_left _ _).trans ((le_max_left _ _).trans hx)
  have hx2 : x2 ≤ x := (le_max_right _ _).trans ((le_max_left _ _).trans hx)
  have hx3 : (3 : ℝ) ≤ x := (le_max_right _ _).trans hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  obtain ⟨hM, hlog⟩ := HL x hx1 z l hz1 hl1 hlL
  obtain ⟨hr1, hr2⟩ := HR x hx2 z h l hz1 hz2 hh1 hh2 hl1 hlL
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl1
  have hz0 : 0 ≤ z := by linarith
  have hh0 : 0 ≤ h := le_trans (div_nonneg (Real.rpow_nonneg hx0.le _)
    (Real.rpow_nonneg hlx.le _)) hh1
  rw [wuE0_psi_identity_proved z h l hz0 hh0 hl1]
  set X1 := z / l with hX1
  set H := h / (2 * l) with hH
  have hX0 : X0 ≤ X1 := (le_max_left _ _).trans hM
  have hX1pos : 0 < X1 := lt_of_lt_of_le (by norm_num) ((le_max_right _ _).trans hM)
  have hH0 : 0 ≤ H := by positivity
  have hend : (z + h) / l = (X1 + H) + H := by rw [hX1, hH]; field_simp; ring
  have hhl : h / l = H + H := by rw [hH]; field_simp; ring
  have ha : (0 : ℝ) ≤ 7 / 12 + ε / 30 := by positivity
  have hX1e : X1 ≤ (z + h) / l := by rw [hend]; linarith
  have hX2e : X1 + H ≤ (z + h) / l := by rw [hend]; linarith
  have E1 := Hux X1 hX0 H
    ((Real.rpow_le_rpow hX1pos.le hX1e ha).trans hr1) hr2
  have E2 := Hux (X1 + H) (by linarith) H
    ((Real.rpow_le_rpow (by linarith) hX2e ha).trans hr1) (by linarith)
  -- logarithms of the two left ends
  have hL1 : ε / 2 * Real.log x ≤ Real.log X1 := hlog
  have hL2 : Real.log X1 ≤ Real.log (X1 + H) := Real.log_le_log hX1pos (by linarith)
  have hc0 : 0 < ε / 2 * Real.log x := by positivity
  have hpow1 : (ε / 2 * Real.log x) ^ (A + 2) ≤ Real.log X1 ^ (A + 2) :=
    Real.rpow_le_rpow hc0.le hL1 (by linarith)
  have hpow2 : (ε / 2 * Real.log x) ^ (A + 2) ≤ Real.log (X1 + H) ^ (A + 2) :=
    hpow1.trans (Real.rpow_le_rpow (hc0.le.trans hL1) hL2 (by linarith))
  have hcpos : 0 < (ε / 2 * Real.log x) ^ (A + 2) := Real.rpow_pos_of_pos hc0 _
  have hb1 : K * H / Real.log X1 ^ (A + 2) ≤ K * H / (ε / 2 * Real.log x) ^ (A + 2) :=
    div_le_div_of_nonneg_left (by positivity) hcpos hpow1
  have hb2 : K * H / Real.log (X1 + H) ^ (A + 2) ≤ K * H / (ε / 2 * Real.log x) ^ (A + 2) :=
    div_le_div_of_nonneg_left (by positivity) hcpos hpow2
  have hsplit : Chebyshev.psi ((z + h) / l) - Chebyshev.psi X1 - h / l =
      (Chebyshev.psi (X1 + H) - Chebyshev.psi X1 - H) +
      (Chebyshev.psi (X1 + H + H) - Chebyshev.psi (X1 + H) - H) := by
    rw [hend, hhl]; ring
  have hfin : 2 * (K * H / (ε / 2 * Real.log x) ^ (A + 2)) =
      K * (2 / ε) ^ (A + 2) * (h / l) / Real.log x ^ (A + 2) := by
    rw [Real.mul_rpow (by positivity) hlx.le, show (2 : ℝ) / ε = (ε / 2)⁻¹ by rw [inv_div],
      Real.inv_rpow (by positivity), hhl]
    have : 0 < (ε / 2) ^ (A + 2) := Real.rpow_pos_of_pos (by positivity) _
    have : 0 < Real.log x ^ (A + 2) := Real.rpow_pos_of_pos hlx _
    field_simp
    ring
  rw [hsplit, ← hfin]
  calc _ ≤ |Chebyshev.psi (X1 + H) - Chebyshev.psi X1 - H| +
        |Chebyshev.psi (X1 + H + H) - Chebyshev.psi (X1 + H) - H| := abs_add_le _ _
    _ ≤ K * H / Real.log X1 ^ (A + 2) + K * H / Real.log (X1 + H) ^ (A + 2) := add_le_add E1 E2
    _ ≤ _ := by linarith

#print axioms wuR1_window_left_end_proved
#print axioms wuR1_window_huxley_range_proved
#print axioms wuE0_large_full_of_split

end LeanLab.Cai2002
