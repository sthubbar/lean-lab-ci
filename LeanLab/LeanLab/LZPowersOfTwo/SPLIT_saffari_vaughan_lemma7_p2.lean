/-
Split of `saffari_vaughan_lemma7_p2` into five leaves: the algebraic square
comparison, the theta-to-psi prime-power error estimate, and the psi mean-square
bound on the three ranges `h ≤ X ^ (1 / 3)`, `X ^ (1 / 3) ≤ h ≤ X ^ (1 / 2)` and
`X ^ (1 / 2) ≤ h ≤ X`, together with the assembly theorem
`saffari_vaughan_lemma7_p2_split`.
-/
import LeanLab.LZPowersOfTwo.Burst8Major

open Real Finset MeasureTheory Filter Asymptotics
noncomputable section
namespace LeanLab.LZPowersOfTwo.Burst8P2

open LeanLab.LZPowersOfTwo

/-- LEAF: the pointwise square comparison, an algebraic step: the Selberg
integrand is the square of a sum of the psi discrepancy and the theta-minus-psi
difference, so its integral is at most twice the two squared integrals. -/
theorem saffari_vaughan_lemma7_p2_split_square_bound
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (X h : ℝ) (hX : 0 ≤ X) :
    selbergJ ε X h ≤
      2 * (∫ x in (ε * X)..X, (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) +
      2 * (∫ x in (ε * X)..X,
        ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
          (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2) := by
  sorry

/-- LEAF: the theta-to-psi comparison, a prime-power error estimate: uniformly
for `0 ≤ h ≤ X`, the integral over `(ε * X, X)` of the squared difference
between `θ(x + h) - θ(x)` and `ψ(x + h) - ψ(x)` is at most
`C * (h ^ 2 + X) * (log X) ^ 4`. -/
theorem saffari_vaughan_lemma7_p2_split_theta_psi
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ, 0 ≤ h → h ≤ X →
      (∫ x in (ε * X)..X,
        ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
          (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2) ≤
        C * (h ^ 2 + X) * (log X) ^ 4 := by
  sorry

/-- LEAF: the short-range psi mean-square bound: for
`X ^ (1 / 6) * (log X) ^ B ≤ h ≤ X ^ (1 / 3)`, the integral over `(ε * X, X)`
of `(ψ(x + h) - ψ(x) - h) ^ 2` is at most `C * h ^ 2 * X / (log X) ^ A`. -/
theorem saffari_vaughan_lemma7_p2_split_psi_short
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ,
      X ^ ((1 : ℝ) / 6) * (log X) ^ B ≤ h → h ≤ X ^ ((1 : ℝ) / 3) →
        (∫ x in (ε * X)..X,
          (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) ≤
          C * h ^ 2 * X / (log X) ^ A := by
  sorry

/-- LEAF: the middle-range psi mean-square bound: for
`X ^ (1 / 3) ≤ h ≤ X ^ (1 / 2)`, the integral over `(ε * X, X)` of
`(ψ(x + h) - ψ(x) - h) ^ 2` is at most `C * h ^ 2 * X / (log X) ^ A`. -/
theorem saffari_vaughan_lemma7_p2_split_psi_middle
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ,
      X ^ ((1 : ℝ) / 6) * (log X) ^ B ≤ h → X ^ ((1 : ℝ) / 3) ≤ h →
        h ≤ X ^ ((1 : ℝ) / 2) →
        (∫ x in (ε * X)..X,
          (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) ≤
          C * h ^ 2 * X / (log X) ^ A := by
  sorry

/-- LEAF: the long-range psi mean-square bound: for
`X ^ (1 / 2) ≤ h ≤ X`, the integral over `(ε * X, X)` of
`(ψ(x + h) - ψ(x) - h) ^ 2` is at most `C * h ^ 2 * X / (log X) ^ A`. -/
theorem saffari_vaughan_lemma7_p2_split_psi_long
    (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ,
      X ^ ((1 : ℝ) / 6) * (log X) ^ B ≤ h → X ^ ((1 : ℝ) / 2) ≤ h →
        h ≤ X →
        (∫ x in (ε * X)..X,
          (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) ≤
          C * h ^ 2 * X / (log X) ^ A := by
  sorry

/-- Assembly of `saffari_vaughan_lemma7_p2` from the five leaves. -/
theorem saffari_vaughan_lemma7_p2_split (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ,
      X ^ ((1 : ℝ) / 6) * (log X) ^ B ≤ h → h ≤ X →
        selbergJ ε X h ≤ C * h ^ 2 * X / (log X) ^ A := by
  obtain ⟨C0, hC0, H0⟩ := saffari_vaughan_lemma7_p2_split_theta_psi ε hε hε'
  obtain ⟨B1, hB1, C1, hC1, H1⟩ := saffari_vaughan_lemma7_p2_split_psi_short ε hε hε' A hA
  obtain ⟨B2, hB2, C2, hC2, H2⟩ := saffari_vaughan_lemma7_p2_split_psi_middle ε hε hε' A hA
  obtain ⟨B3, hB3, C3, hC3, H3⟩ := saffari_vaughan_lemma7_p2_split_psi_long ε hε hε' A hA
  have hA0 : 0 < A / 2 + 2 := by linarith
  have hBmax : 0 < max (max (max B1 B2) B3) (A / 2 + 2) := by
    apply lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le hB1 (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)
  refine ⟨max (max (max B1 B2) B3) (A / 2 + 2), hBmax, ?_⟩
  refine ⟨2 * (C1 + C2 + C3) + 8 * C0, by linarith, ?_⟩
  have hlogpow : ∀ᶠ X : ℝ in atTop, (log X) ^ (A + 4) ≤ X := by
    have h := (isLittleO_log_rpow_rpow_atTop (A + 4) (by norm_num : (0 : ℝ) < 1)).bound
      (c := (1 : ℝ)) (by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with X hX hX1
    have hlog : 0 ≤ log X := Real.log_nonneg hX1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ X) _)] at hX
    simpa using hX
  filter_upwards [H0, H1, H2, H3, hlogpow, eventually_ge_atTop (4 : ℝ)] with X h0 h1 h2 h3 hlp hX2
  intro h hlow hup
  have hX0 : 0 < X := by linarith
  have hLpos : 0 < log X := Real.log_pos (by linarith)
  have hL0 : 0 ≤ log X := hLpos.le
  have hL1 : 1 ≤ log X := by
    have h4 : (1 : ℝ) ≤ log 4 := by
      have h2 : log 4 = 2 * log 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      linarith [Real.log_two_gt_d9]
    exact le_trans h4 (Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ X))
  have hBge1 : B1 ≤ max (max (max B1 B2) B3) (A / 2 + 2) :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBge2 : B2 ≤ max (max (max B1 B2) B3) (A / 2 + 2) :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBge3 : B3 ≤ max (max (max B1 B2) B3) (A / 2 + 2) :=
    le_trans (le_max_right _ _) (le_max_left _ _)
  have hBgeA : A + 4 ≤ 2 * (max (max (max B1 B2) B3) (A / 2 + 2)) := by
    have hle : A / 2 + 2 ≤ max (max (max B1 B2) B3) (A / 2 + 2) := le_max_right _ _
    linarith
  have hsq : X ^ ((1 : ℝ) / 3) * (log X) ^ (A + 4) ≤ h ^ 2 := by
    have hlow0 : 0 ≤ X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2)) :=
      mul_nonneg (Real.rpow_nonneg hX0.le _) (Real.rpow_nonneg hL0 _)
    have hp2 : (X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2))) ^ 2 ≤ h ^ 2 :=
      pow_le_pow_left₀ hlow0 hlow 2
    have heq : (X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2))) ^ 2 =
        X ^ ((1 : ℝ) / 3) * (log X) ^ (2 * (max (max (max B1 B2) B3) (A / 2 + 2))) := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ ((1 : ℝ) / 6)) 2,
        ← Real.rpow_natCast ((log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2))) 2]
      rw [← Real.rpow_mul hX0.le (1 / 6) ((2 : ℕ) : ℝ), ← Real.rpow_mul hL0 _ ((2 : ℕ) : ℝ)]
      congr 1
      · congr 1; norm_num
      · congr 1; push_cast; ring
    have hmono : (log X) ^ (A + 4) ≤ (log X) ^ (2 * (max (max (max B1 B2) B3) (A / 2 + 2))) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hBgeA
    calc X ^ ((1 : ℝ) / 3) * (log X) ^ (A + 4)
        ≤ X ^ ((1 : ℝ) / 3) * (log X) ^ (2 * (max (max (max B1 B2) B3) (A / 2 + 2))) :=
          mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hX0.le _)
      _ = (X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2))) ^ 2 := heq.symm
      _ ≤ h ^ 2 := hp2
  have hLge : (log X) ^ (A + 4) ≤ h ^ 2 := by
    have hx : (1 : ℝ) ≤ X ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
    have hp : 0 ≤ (log X) ^ (A + 4) := Real.rpow_nonneg hL0 _
    have := mul_le_mul_of_nonneg_right hx hp
    rw [one_mul] at this
    linarith
  have hterm1 : h ^ 2 * (log X) ^ 4 ≤ h ^ 2 * X / (log X) ^ A := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)]
    have e : h ^ 2 * (log X) ^ 4 * (log X) ^ A = h ^ 2 * (log X) ^ (A + 4) := by
      rw [mul_assoc, ← Real.rpow_natCast (log X) 4, ← Real.rpow_add hLpos]
      congr 2; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hlp (sq_nonneg h)
  have hterm2 : X * (log X) ^ 4 ≤ h ^ 2 * X / (log X) ^ A := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hLpos A)]
    have e : X * (log X) ^ 4 * (log X) ^ A = X * (log X) ^ (A + 4) := by
      rw [mul_assoc, ← Real.rpow_natCast (log X) 4, ← Real.rpow_add hLpos]
      congr 2; ring
    rw [e, mul_comm (h ^ 2) X]
    exact mul_le_mul_of_nonneg_left hLge hX0.le
  have hS0 : 0 ≤ h ^ 2 * X / (log X) ^ A := by positivity
  have hbound : (h ^ 2 + X) * (log X) ^ 4 ≤ 2 * (h ^ 2 * X / (log X) ^ A) := by
    have hsum : (h ^ 2 + X) * (log X) ^ 4 = h ^ 2 * (log X) ^ 4 + X * (log X) ^ 4 := by ring
    rw [hsum]
    linarith
  have herr0 : C0 * (h ^ 2 + X) * (log X) ^ 4 ≤ 2 * C0 * (h ^ 2 * X / (log X) ^ A) := by
    have := mul_le_mul_of_nonneg_left hbound hC0.le
    linarith
  have hhpos : 0 < h := lt_of_lt_of_le (mul_pos (Real.rpow_pos_of_pos hX0 _) (Real.rpow_pos_of_pos hLpos _)) hlow
  have herr_int := h0 h hhpos.le hup
  have herr : (∫ x in (ε * X)..X,
      ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
        (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2) ≤
      2 * C0 * (h ^ 2 * X / (log X) ^ A) := le_trans herr_int herr0
  have hlow1 : X ^ ((1 : ℝ) / 6) * (log X) ^ B1 ≤
      X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hBge1) (Real.rpow_nonneg hX0.le _)
  have hlow2 : X ^ ((1 : ℝ) / 6) * (log X) ^ B2 ≤
      X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hBge2) (Real.rpow_nonneg hX0.le _)
  have hlow3 : X ^ ((1 : ℝ) / 6) * (log X) ^ B3 ≤
      X ^ ((1 : ℝ) / 6) * (log X) ^ (max (max (max B1 B2) B3) (A / 2 + 2)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL1 hBge3) (Real.rpow_nonneg hX0.le _)
  have hK0 : 0 ≤ C1 + C2 + C3 := by linarith
  have hpsi : (∫ x in (ε * X)..X,
      (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) ≤
      (C1 + C2 + C3) * (h ^ 2 * X / (log X) ^ A) := by
    by_cases hc1 : h ≤ X ^ ((1 : ℝ) / 3)
    · have hle := h1 h (le_trans hlow1 hlow) hc1
      have hC1le : C1 ≤ C1 + C2 + C3 := by linarith
      calc _ ≤ C1 * h ^ 2 * X / (log X) ^ A := hle
        _ = C1 * (h ^ 2 * X / (log X) ^ A) := by ring
        _ ≤ (C1 + C2 + C3) * (h ^ 2 * X / (log X) ^ A) :=
            mul_le_mul_of_nonneg_right hC1le hS0
    · have hc1' : X ^ ((1 : ℝ) / 3) ≤ h := le_of_not_ge hc1
      by_cases hc2 : h ≤ X ^ ((1 : ℝ) / 2)
      · have hle := h2 h (le_trans hlow2 hlow) hc1' hc2
        have hC2le : C2 ≤ C1 + C2 + C3 := by linarith
        calc _ ≤ C2 * h ^ 2 * X / (log X) ^ A := hle
          _ = C2 * (h ^ 2 * X / (log X) ^ A) := by ring
          _ ≤ (C1 + C2 + C3) * (h ^ 2 * X / (log X) ^ A) :=
              mul_le_mul_of_nonneg_right hC2le hS0
      · have hc2' : X ^ ((1 : ℝ) / 2) ≤ h := le_of_not_ge hc2
        have hle := h3 h (le_trans hlow3 hlow) hc2' hup
        have hC3le : C3 ≤ C1 + C2 + C3 := by linarith
        calc _ ≤ C3 * h ^ 2 * X / (log X) ^ A := hle
          _ = C3 * (h ^ 2 * X / (log X) ^ A) := by ring
          _ ≤ (C1 + C2 + C3) * (h ^ 2 * X / (log X) ^ A) :=
              mul_le_mul_of_nonneg_right hC3le hS0
  have hsqb := saffari_vaughan_lemma7_p2_split_square_bound ε hε hε' X h hX0.le
  calc selbergJ ε X h
      ≤ 2 * (∫ x in (ε * X)..X, (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2) +
        2 * (∫ x in (ε * X)..X,
          ((Chebyshev.theta (x + h) - Chebyshev.theta x) -
            (Chebyshev.psi (x + h) - Chebyshev.psi x)) ^ 2) := hsqb
    _ ≤ 2 * ((C1 + C2 + C3) * (h ^ 2 * X / (log X) ^ A)) +
        2 * (2 * C0 * (h ^ 2 * X / (log X) ^ A)) :=
        add_le_add (mul_le_mul_of_nonneg_left hpsi (by norm_num))
          (mul_le_mul_of_nonneg_left herr (by norm_num))
    _ = (2 * (C1 + C2 + C3) + 4 * C0) * (h ^ 2 * X / (log X) ^ A) := by ring
    _ ≤ (2 * (C1 + C2 + C3) + 8 * C0) * h ^ 2 * X / (log X) ^ A := by
        have h1 : 2 * (C1 + C2 + C3) + 4 * C0 ≤ 2 * (C1 + C2 + C3) + 8 * C0 := by linarith
        calc (2 * (C1 + C2 + C3) + 4 * C0) * (h ^ 2 * X / (log X) ^ A)
            ≤ (2 * (C1 + C2 + C3) + 8 * C0) * (h ^ 2 * X / (log X) ^ A) :=
              mul_le_mul_of_nonneg_right h1 hS0
          _ = (2 * (C1 + C2 + C3) + 8 * C0) * (h ^ 2 * X) / (log X) ^ A :=
              mul_div_assoc' _ _ _
          _ = (2 * (C1 + C2 + C3) + 8 * C0) * h ^ 2 * X / (log X) ^ A := by
              rw [← mul_assoc]

end LeanLab.LZPowersOfTwo.Burst8P2
