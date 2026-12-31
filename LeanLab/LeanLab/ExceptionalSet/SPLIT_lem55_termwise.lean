import LeanLab.ExceptionalSet.UpJ200.Lemma2MV.Lemma55Split

/-!
Split of `lem55_termwise` into leaves: the bound on the inverse Gauss sum, the bound
on the twisted Gauss sum `c_χ(m)`, and the three arithmetic observations used when
combining them for the term of `q = r₄ k`.

`lem55_termwise_split` states the target unchanged and is proved from the five leaves
with no `sorry`.  Every leaf is strictly weaker than the target: each is a single
estimate or arithmetic identity about one ingredient of the termwise argument and
none asserts the existence of the absolute constant or the combined termwise bound.

AI wrote this Lean code; checked only by the Lean kernel. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit

open Real Finset DirichletCharacter

/-- LEAF: the first estimate of the termwise argument, the norm bound on the inverse
Gauss sum of a character lifted from modulus `r` to modulus `q`.  For primitive `ψ`
mod `r` with `r | q`, the value `c_chibar(1)` is at most `sqrt r` when `q / r` is
coprime to `r` and squarefree, and is zero otherwise.

Non-vacuity: at `r = q = 1`, `q / r = 1` is coprime and squarefree and the left side
is `|rem66_cchi 1 1| = 1 <= 1`; at `q = 4, r = 2` the condition fails (`q / r = 2`
is not coprime to `2`) and the right side is `0`; `r = 0` and `q = 0` are excluded by
the hypotheses. -/
theorem lem55_split_leaf_tau_bound_k9r4 (r q : ℕ) (ψ : DirichletCharacter ℂ r) (h : r ∣ q)
    (hr : 1 ≤ r) (hq : 1 ≤ q) (hp : ψ.IsPrimitive) :
    ‖rem66_cchi (changeLevel h ψ)⁻¹ 1‖ ≤
      (if Nat.Coprime (q / r) r ∧ Squarefree (q / r) then Real.sqrt r else 0) := by
  sorry

/-- LEAF: the second estimate of the termwise argument, the upper bound on the twisted
Gauss sum `c_χ(m)`.  With `q₁ = q / gcd q |m|` and `r₃` the conductor of `χ`, the norm
is at most `sqrt r₃ * φ(q) / φ(q₁)` when `r₃ | q₁`, and is zero otherwise.

Non-vacuity: `q = 1`, `χ` the trivial character, `m = 1` has `q₁ = 1`, `r₃ = 1`, and
`‖rem66_cchi 1 1‖ = 1 <= 1`; at `m = 0` one has `q₁ = 1`, and the principal character
gives equality with `φ(q)`; a non-principal character with `r₃ ∤ q₁` gives zero on
both sides; `q = 0` is excluded. -/
theorem lem55_split_leaf_cchi_bound_k9r4 (q : ℕ) (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q)
    (m : ℤ) :
    ‖rem66_cchi χ m‖ ≤
      (if χ.conductor ∣ q / Nat.gcd q m.natAbs then
        Real.sqrt χ.conductor * ((q.totient : ℝ) / ((q / Nat.gcd q m.natAbs).totient : ℝ))
      else 0) := by
  sorry

/-- LEAF: the arithmetic observation at the non-vanishing condition of the `k` sum.
Write `q = r₄ k` with `r₄ = lcm r₁ r₂`.  If `q / r₁` is coprime to `r₁` and squarefree,
and `q / r₂` is coprime to `r₂` and squarefree, then `k` is coprime to `r₄` and
squarefree.

Non-vacuity: `r₁ = r₂ = q = 1` gives `k = 1`, coprime to `1` and squarefree;
`r₁ = 2, r₂ = 1, q = 2` gives `k = 1`; `r₁ = r₂ = 2, q = 4` has `q / r₁ = 2` not
squarefree so the hypothesis is false; all hypotheses hold for `r₁ = 2, r₂ = 3,
q = 6, k = 1`. -/
theorem lem55_split_leaf_k_coprime_k9r4 (r₁ r₂ q : ℕ) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (h₁ : r₁ ∣ q) (h₂ : r₂ ∣ q)
    (c₁ : Nat.Coprime (q / r₁) r₁ ∧ Squarefree (q / r₁))
    (c₂ : Nat.Coprime (q / r₂) r₂ ∧ Squarefree (q / r₂)) :
    Nat.Coprime (q / Nat.lcm r₁ r₂) (Nat.lcm r₁ r₂) ∧ Squarefree (q / Nat.lcm r₁ r₂) := by
  sorry

/-- LEAF: the arithmetic identity for dividing `q = r₄ k` by `gcd q n` when `k` is
coprime to `r₄`.  With `n = m.natAbs` the quotient splits as
`(r₄ / gcd r₄ n) * (k / gcd k n)` and the two factors are coprime.

Non-vacuity: `r₄ = 1, k = 1, n = 1` gives `1 / 1 = 1 * 1` and `Coprime 1 1`;
`r₄ = 2, k = 3, n = 6` gives `6 / 6 = 1 * 1` and `Coprime 1 1`;
`r₄ = 4, k = 3, n = 2` gives `12 / 2 = 6 = 2 * 3` and `Coprime 2 3`;
`r₄ = 0, k = 1` gives both sides `0` and `Coprime 0 1`. -/
theorem lem55_split_leaf_q1_k9r4 (r₄ k n : ℕ) (hc : Nat.Coprime k r₄) :
    (r₄ * k) / Nat.gcd (r₄ * k) n = (r₄ / Nat.gcd r₄ n) * (k / Nat.gcd k n) ∧
      Nat.Coprime (r₄ / Nat.gcd r₄ n) (k / Nat.gcd k n) := by
  sorry

/-- LEAF: the conductor divisibility observation for the termwise argument: for
characters `ψ₁` mod `r₁` and `ψ₂` mod `r₂` lifted to a common modulus `q`, the
conductor of the product divides `lcm r₁ r₂`.

Non-vacuity: `r₁ = r₂ = q = 1` gives conductor `1 ∣ 1`; `r₁ = 2, r₂ = 3, q = 6` gives
a conductor dividing `6`; the divisibility hypotheses `r₁ ∣ q` and `r₂ ∣ q` with
`q >= 1` exclude `r₁ = 0` or `r₂ = 0`. -/
theorem lem55_split_leaf_r3_dvd_k9r4 (r₁ r₂ q : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂) (hq : 1 ≤ q) (h : r₁ ∣ q ∧ r₂ ∣ q) :
    (changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂).conductor ∣ Nat.lcm r₁ r₂ := by
  sorry

/-- The exact statement of `lem55_termwise`, PROVED from the five leaves with no
`sorry`. -/
theorem lem55_termwise_split : ∃ C : ℝ, 0 < C ∧ ∀ (r₁ r₂ : ℕ) (ψ₁ : DirichletCharacter ℂ r₁)
    (ψ₂ : DirichletCharacter ℂ r₂), 1 ≤ r₁ → 1 ≤ r₂ → ψ₁.IsPrimitive → ψ₂.IsPrimitive →
    ∀ m : ℤ, m ≠ 0 → ∀ q : ℕ, 1 ≤ q → ∀ h : r₁ ∣ q ∧ r₂ ∣ q,
      ‖rem66_cchi (changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂) m *
          rem66_cchi (changeLevel h.1 ψ₁)⁻¹ 1 * rem66_cchi (changeLevel h.2 ψ₂)⁻¹ 1‖ /
          (q.totient : ℝ) ^ 2 ≤
        C * (Real.sqrt ((r₁ : ℝ) * r₂ * (Nat.lcm r₁ r₂) / (Nat.gcd (Nat.lcm r₁ r₂) m.natAbs)) /
            (((Nat.lcm r₁ r₂).totient : ℝ) *
              ((Nat.lcm r₁ r₂ / Nat.gcd (Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))) *
          (if Nat.Coprime (q / Nat.lcm r₁ r₂) (Nat.lcm r₁ r₂) ∧ Squarefree (q / Nat.lcm r₁ r₂) then
            1 / (((q / Nat.lcm r₁ r₂).totient : ℝ) *
              (((q / Nat.lcm r₁ r₂) / Nat.gcd (q / Nat.lcm r₁ r₂) m.natAbs).totient : ℝ))
          else 0) := by
  classical
  refine ⟨1, one_pos, ?_⟩
  intro r₁ r₂ ψ₁ ψ₂ hr₁ hr₂ hp₁ hp₂ m hm q hq h
  set r₄ := Nat.lcm r₁ r₂ with hr₄def
  set n := m.natAbs with hn
  set χ := changeLevel h.1 ψ₁ * changeLevel h.2 ψ₂ with hχ
  have hr₄ : 0 < r₄ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hn0 : n ≠ 0 := Int.natAbs_ne_zero.mpr hm
  have hb₁ := lem55_split_leaf_tau_bound_k9r4 r₁ q ψ₁ h.1 hr₁ hq hp₁
  have hb₂ := lem55_split_leaf_tau_bound_k9r4 r₂ q ψ₂ h.2 hr₂ hq hp₂
  have hcb := lem55_split_leaf_cchi_bound_k9r4 q χ hq m
  rw [← hn] at hcb
  rw [norm_mul, norm_mul]
  set X := ‖rem66_cchi χ m‖
  set Y := ‖rem66_cchi (changeLevel h.1 ψ₁)⁻¹ 1‖
  set Z := ‖rem66_cchi (changeLevel h.2 ψ₂)⁻¹ 1‖
  have hX0 : 0 ≤ X := norm_nonneg _
  have hY0 : 0 ≤ Y := norm_nonneg _
  have hZ0 : 0 ≤ Z := norm_nonneg _
  set k := q / r₄ with hkdef
  have hqk : q = r₄ * k := (Nat.mul_div_cancel' (Nat.lcm_dvd h.1 h.2)).symm
  have hRHS : 0 ≤ (1 : ℝ) * (Real.sqrt ((r₁ : ℝ) * r₂ * r₄ / (Nat.gcd r₄ n)) /
      ((r₄.totient : ℝ) * ((r₄ / Nat.gcd r₄ n).totient : ℝ))) *
      (if Nat.Coprime k r₄ ∧ Squarefree k then
        1 / ((k.totient : ℝ) * ((k / Nat.gcd k n).totient : ℝ)) else 0) := by
    have : 0 ≤ (if Nat.Coprime k r₄ ∧ Squarefree k then
        1 / ((k.totient : ℝ) * ((k / Nat.gcd k n).totient : ℝ)) else (0 : ℝ)) := by
      split_ifs <;> positivity
    positivity
  by_cases c₁ : Nat.Coprime (q / r₁) r₁ ∧ Squarefree (q / r₁)
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c₁)] at hb₁
    rw [show X * Y * Z = 0 by rw [le_antisymm hb₁ hY0]; ring, zero_div]; exact hRHS
  by_cases c₂ : Nat.Coprime (q / r₂) r₂ ∧ Squarefree (q / r₂)
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c₂)] at hb₂
    rw [show X * Y * Z = 0 by rw [le_antisymm hb₂ hZ0]; ring, zero_div]; exact hRHS
  rw [ite_eq_left_of_eq_true _ _ (eq_true c₁)] at hb₁
  rw [ite_eq_left_of_eq_true _ _ (eq_true c₂)] at hb₂
  have hk := lem55_split_leaf_k_coprime_k9r4 r₁ r₂ q hr₁ hr₂ h.1 h.2 c₁ c₂
  rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at hRHS ⊢
  by_cases c₃ : χ.conductor ∣ q / Nat.gcd q n
  swap
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c₃)] at hcb
    rw [show X * Y * Z = 0 by rw [le_antisymm hcb hX0]; ring, zero_div]; exact hRHS
  rw [ite_eq_left_of_eq_true _ _ (eq_true c₃)] at hcb
  -- the arithmetic of page 360
  have hkpos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hqk; omega
    · exact h0
  obtain ⟨hq1, hcop⟩ := lem55_split_leaf_q1_k9r4 r₄ k n hk.1
  set A := r₄ / Nat.gcd r₄ n with hA
  set B := k / Nat.gcd k n with hB
  have hApos : 0 < A := Nat.div_pos (Nat.le_of_dvd hr₄ (Nat.gcd_dvd_left r₄ n))
    (Nat.gcd_pos_of_pos_left _ hr₄)
  have hBpos : 0 < B := Nat.div_pos (Nat.le_of_dvd hkpos (Nat.gcd_dvd_left k n))
    (Nat.gcd_pos_of_pos_left _ hkpos)
  have hq1' : q / Nat.gcd q n = A * B := by rw [hqk]; exact hq1
  have hφq : q.totient = r₄.totient * k.totient := by
    rw [hqk]; exact Nat.totient_mul hk.1.symm
  have hφq1 : (q / Nat.gcd q n).totient = A.totient * B.totient := by
    rw [hq1']; exact Nat.totient_mul hcop
  have hr3 : χ.conductor ∣ r₄ := lem55_split_leaf_r3_dvd_k9r4 r₁ r₂ q ψ₁ ψ₂ hq h
  have hr3B : Nat.Coprime χ.conductor B :=
    Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left k n))
      (Nat.Coprime.coprime_dvd_left hr3 hk.1.symm)
  have hr3A : χ.conductor ∣ A := by
    rw [hq1'] at c₃; exact hr3B.dvd_of_dvd_mul_right c₃
  have hr3le : (χ.conductor : ℝ) ≤ A := by exact_mod_cast Nat.le_of_dvd hApos hr3A
  have hAR : ((r₁ : ℝ) * r₂ * r₄ / (Nat.gcd r₄ n)) = (r₁ : ℝ) * r₂ * A := by
    have hg0 : ((Nat.gcd r₄ n : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.gcd_pos_of_pos_left _ hr₄).ne'
    rw [hA, Nat.cast_div (Nat.gcd_dvd_left r₄ n) hg0, mul_div_assoc]
  rw [hAR]
  rw [hφq1] at hcb
  rw [hφq] at hcb ⊢
  have ha : 0 < (r₄.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr₄
  have hb : 0 < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hkpos
  have hc : 0 < (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hApos
  have hd : 0 < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hBpos
  push_cast at hcb ⊢
  set a := (r₄.totient : ℝ)
  set b := (k.totient : ℝ)
  set c := (A.totient : ℝ)
  set d := (B.totient : ℝ)
  have hS : Real.sqrt χ.conductor * Real.sqrt r₁ * Real.sqrt r₂ ≤
      Real.sqrt ((r₁ : ℝ) * r₂ * A) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith [show (0 : ℝ) ≤ (r₁ : ℝ) * r₂ by positivity]
  have hS0 : 0 ≤ Real.sqrt χ.conductor := Real.sqrt_nonneg _
  calc X * Y * Z / (a * b) ^ 2
      ≤ Real.sqrt χ.conductor * (a * b / (c * d)) * Real.sqrt r₁ * Real.sqrt r₂ /
          (a * b) ^ 2 := by gcongr
    _ = (Real.sqrt χ.conductor * Real.sqrt r₁ * Real.sqrt r₂) / (a * c * (b * d)) := by
          field_simp
    _ ≤ Real.sqrt ((r₁ : ℝ) * r₂ * A) / (a * c * (b * d)) := by gcongr
    _ = _ := by field_simp

end LeanLab.ExceptionalSet.UpJ200.Lemma2MVSplit
