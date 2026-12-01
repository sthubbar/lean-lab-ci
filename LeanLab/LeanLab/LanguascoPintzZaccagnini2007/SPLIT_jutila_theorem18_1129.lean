import LeanLab.LanguascoPintzZaccagnini2007.JutilaSrc481

/-!
Split of `JutilaTheorem18_481`, Jutila 1977, Math. Scand. 41, page 46, Theorem 1, display 1.8,
along the structure of Jutila's own proof, section 3, pages 51 to 54.

Jutila page 51, first lines of section 3: for `4/5 ≤ α < 1 - ε` the assertions follow from his
earlier paper, reference 6; hence he may suppose `α ≥ 1 - ε`. In view of known results on the zeros
of the Riemann zeta function he restricts to non principal characters; for primitive characters the
principal one occurs only for modulus one, whose L function is zeta. The remaining case is the
Selberg pseudocharacter and Halasz inequality argument of pages 51 to 54, with Huxley's
modification for display 1.8.

So the cited display is cut into three leaves: the far range `4/5 ≤ α < 1 - ε`, the modulus one
part near one, and the moduli at least two near one. Each leaf has the same constant shape and the
same uniformity as display 1.8 on a subfamily of its index sets, so each is implied by the printed
display. `jutilaTheorem18_split1129` assembles the identical statement `JutilaTheorem18_481`
with no open step, adding the three constants.

AI wrote the Lean code. Goldbach is open.
-/

namespace LeanLab.LPZ2007

open Finset Real

noncomputable section

/-- LEAF: Jutila 1977 page 51, section 3, first sentence: the range `4/5 ≤ α < 1 - ε` of
Theorem 1, display 1.8, follows from Jutila's reference 6. Class HARD. CITED: a zero density
theorem of Montgomery type from an earlier paper, not proved in Jutila 1977. -/
theorem leaf_jutila_far_range1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  sorry

/-- LEAF: Jutila 1977 page 51, section 3, second sentence: the zeros of the Riemann zeta function,
the L function of the only primitive character of modulus one, in the range `1 - ε ≤ α ≤ 1`, by
known results about the zeros of zeta. Class HARD. CITED: a zeta zero density estimate near the
line one, which Jutila quotes without proof. -/
theorem leaf_jutila_zeta_near_one1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 = 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  sorry

/-!
Proof attempt record for `leaf_jutila_nonprincipal_near_one1129`, added 2026-11-30 by
FREE-nv-minimax3 task4968. The reduction below is complete: the target follows from three
inputs, and everything except the inputs is proved here with no `sorry`. Two inputs are
CITED external results, Linnik's density lemma and the well spaced Halasz Huxley count.
AI wrote the Lean code. Goldbach is open.
-/

/-- Bookkeeping for the parity cut of Jutila page 51: two ordinates in boxes of height `Δ`
whose indices differ and have the same parity are at distance at least `Δ`. This is a copy
of `jutila_parity_spacing1129` from `SPLIT_jutila_nonprincipal1129.lean`, a file that
imports this one, so it cannot be imported here. -/
theorem jutila_parity_spacing_infile1129 (Δ a b : ℝ) (hΔ : 0 < Δ)
    (hpar : ⌊a / Δ⌋ % 2 = ⌊b / Δ⌋ % 2) (hne : ⌊a / Δ⌋ ≠ ⌊b / Δ⌋) : Δ ≤ |a - b| := by
  have ha1 := Int.floor_le (a / Δ)
  have ha2 := Int.lt_floor_add_one (a / Δ)
  have hb1 := Int.floor_le (b / Δ)
  have hb2 := Int.lt_floor_add_one (b / Δ)
  rcases (show 2 ≤ ⌊b / Δ⌋ - ⌊a / Δ⌋ ∨ 2 ≤ ⌊a / Δ⌋ - ⌊b / Δ⌋ by omega) with h | h
  · have h' : (⌊a / Δ⌋ : ℝ) + 2 ≤ ⌊b / Δ⌋ := by exact_mod_cast (by omega : ⌊a / Δ⌋ + 2 ≤ ⌊b / Δ⌋)
    have : 1 < b / Δ - a / Δ := by linarith
    rw [← sub_div, lt_div_iff₀ hΔ] at this
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)
  · have h' : (⌊b / Δ⌋ : ℝ) + 2 ≤ ⌊a / Δ⌋ := by exact_mod_cast (by omega : ⌊b / Δ⌋ + 2 ≤ ⌊a / Δ⌋)
    have : 1 < a / Δ - b / Δ := by linarith
    rw [← sub_div, lt_div_iff₀ hΔ] at this
    exact le_trans (by linarith) (le_abs_self _)

/-- Bookkeeping for the logarithm in Lemma 8 of Jutila page 51: for a modulus `c ≤ Q` and a
centre `|t₀| ≤ T + 1` the argument `c (|t₀| + 1)` is at most `(Q^2 T)^2`. This is a copy of
`jutila_lemma8_arg_le1129` from `SPLIT_jutila_nonprincipal1129.lean`. -/
theorem jutila_lemma8_arg_infile1129 (Q T c u : ℝ) (hQ : 2 ≤ Q) (hT : 1 ≤ T) (hc : c ≤ Q)
    (_hc0 : 0 ≤ c) (hu0 : 0 ≤ u) (hu : u ≤ T + 1) : c * (u + 1) ≤ (Q ^ 2 * T) ^ 2 := by
  have h3 : c * (u + 1) ≤ Q * (T + 2) :=
    mul_le_mul hc (by linarith) (by linarith) (by linarith)
  have hQ3 : 8 ≤ Q ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hQ 3
    norm_num at this; linarith
  have hQT : 8 ≤ Q ^ 3 * T := by
    have : Q ^ 3 * 1 ≤ Q ^ 3 * T := mul_le_mul_of_nonneg_left hT (by positivity)
    linarith
  have hQT0 : 0 ≤ Q * T := by positivity
  have e : (Q ^ 2 * T) ^ 2 = (Q * T) * (Q ^ 3 * T) := by ring
  have h5 : (Q * T) * 8 ≤ (Q * T) * (Q ^ 3 * T) := mul_le_mul_of_nonneg_left hQT hQT0
  have h6 : Q * (T + 2) ≤ 3 * (Q * T) := by
    have : Q * 2 ≤ Q * (2 * T) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  rw [e]; linarith

/-- Attempt at `leaf_jutila_nonprincipal_near_one1129`, the reduction of Jutila 1977 pages 51
to 54. The three inputs are exactly the external results the argument needs: the far range
leaf `leaf_jutila_far_range1129` above, Linnik's density lemma, Lemma 8 of page 51, quoted
from Prachar page 331, and the well spaced count of page 54, Huxley's form 3.7 of Halasz's
inequality with the weights `C(m, χ)`. The last two are CITED results, isolated as the sorry
leaves `leaf_jutila_linnik_lemma8_1129` and `leaf_jutila_wellspaced_count1129` in
`SPLIT_jutila_nonprincipal1129.lean`, a file that imports this one, so their statements are
repeated here as hypotheses. Everything between them, the grouping of zeros by character and
box, the multiplicity count per group, the parity cut into two well spaced systems, and the
combination of constants, is proved here with no `sorry`. -/
theorem jutila_nonprincipal_reduction1129
    (hfarLeaf : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → α < 1 - ε → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)))
    (hlin : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Σ r : ℕ, DirichletCharacter ℂ r) (α t₀ : ℝ),
      0 ≤ α → α < 1 →
      ∀ G : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ G, (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = c ∧ 2 ≤ z.1 ∧
          z.2.1.IsPrimitive ∧ Lfun481 z.2.1 z.2.2 = 0 ∧ α ≤ z.2.2.re ∧ z.2.2.re ≤ 1 ∧
          |z.2.2.im - t₀| ≤ (1 - α) / 2) →
        (∑ z ∈ G, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * ((1 - α) * Real.log ((c.1 : ℝ) * (|t₀| + 1)) + 1))
    (hwell : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 →
      1 ≤ T →
      ∀ S : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ S, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∀ z ∈ S, ∀ w ∈ S, z ≠ w →
          (⟨z.1, z.2.1⟩ : Σ r : ℕ, DirichletCharacter ℂ r) = ⟨w.1, w.2.1⟩ →
          1 / Real.log (Q ^ 2 * T) ≤ |z.2.2.im - w.2.2.im|) →
        (S.card : ℝ) ≤ C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  classical
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨C1, hC1, h1⟩ := hfarLeaf (ε / 2) hε2
  obtain ⟨C8, hC8, h8⟩ := hlin
  obtain ⟨CJ, hCJ, hJ⟩ := hwell (ε / 2) hε2
  refine ⟨C1 + 2 * CJ * C8 * (4 / ε + 3), by positivity, ?_⟩
  intro α T Q hα45 hαε hα1 hT F hF
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Q ^ 2 * T := ⟨_, rfl⟩
  rw [← hD]
  have hT0 : 0 ≤ T := by linarith
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have hDe0 : 0 ≤ D ^ ((2 + ε) * (1 - α)) := Real.rpow_nonneg hD0 _
  have hK0 : 0 ≤ 2 * CJ * C8 * (4 / ε + 3) := by positivity
  rcases F.eq_empty_or_nonempty with hFe | ⟨z0, hz0⟩
  · rw [hFe, Finset.sum_empty]
    positivity
  -- moduli at least two, so `Q ≥ 2` and `D ≥ 4`
  have hQ2 : (2 : ℝ) ≤ Q := by
    obtain ⟨⟨h1z, hQz, -⟩, hne⟩ := hF z0 hz0
    have : 2 ≤ z0.1 := by omega
    have : (2 : ℝ) ≤ z0.1 := by exact_mod_cast this
    linarith
  have hD4 : 4 ≤ D := by
    rw [hD]
    have : (2 : ℝ) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by norm_num) hQ2 2
    have : Q ^ 2 * 1 ≤ Q ^ 2 * T := mul_le_mul_of_nonneg_left hT (by positivity)
    nlinarith
  have hD1 : 1 ≤ D := by linarith
  have hDpos : 0 < D := by linarith
  have hmono : ∀ a b : ℝ, a ≤ b → D ^ a ≤ D ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hD1 hab
  have hsum0 : 0 ≤ ∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ) :=
    Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  by_cases hfar : α < 1 - ε / 2
  · -- the strip `1 - ε ≤ α < 1 - ε / 2`, Jutila page 51 first sentence at `ε / 2`
    have a := h1 α T Q hα45 hfar hT F (fun z hz => (hF z hz).1)
    rw [← hD] at a
    have hex : (2 + ε / 2) * (1 - α) ≤ (2 + ε) * (1 - α) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have b := hmono _ _ hex
    have c : C1 * D ^ ((2 + ε / 2) * (1 - α)) ≤ C1 * D ^ ((2 + ε) * (1 - α)) :=
      mul_le_mul_of_nonneg_left b hC1
    have hK1 : 0 ≤ 2 * CJ * C8 * (4 / ε + 3) * D ^ ((2 + ε) * (1 - α)) := mul_nonneg hK0 hDe0
    have e7 : (C1 + 2 * CJ * C8 * (4 / ε + 3)) * D ^ ((2 + ε) * (1 - α)) =
        C1 * D ^ ((2 + ε) * (1 - α)) + 2 * CJ * C8 * (4 / ε + 3) * D ^ ((2 + ε) * (1 - α)) := by
      ring
    rw [e7]; linarith
  rw [not_lt] at hfar
  -- the scale `Δ = 1 / log D` of display 3.1
  have hlogD : 1 < Real.log D := by
    have he : Real.exp 1 < D := by
      have := Real.exp_one_lt_d9
      linarith
    have := Real.log_lt_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have hlogpos : 0 < Real.log D := by linarith
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 1 / Real.log D := ⟨_, rfl⟩
  have hΔpos : 0 < Δ := by rw [hΔ]; positivity
  have hΔ1 : Δ < 1 := by rw [hΔ, div_lt_one hlogpos]; exact hlogD
  have hΔlog : Δ * Real.log D = 1 := by rw [hΔ]; field_simp
  -- grouping by character and box index
  let g : (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) → (Σ r : ℕ, DirichletCharacter ℂ r) × ℤ :=
    fun z => (⟨z.1, z.2.1⟩, ⌊z.2.2.im / Δ⌋)
  set K := F.image g with hKdef
  -- the bound on one group, by Lemma 8
  have hgroup : ∀ κ ∈ K, (∑ z ∈ F with g z = κ, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ))
      ≤ C8 * (2 * (1 - α) * Real.log D + 3) := by
    intro κ hκ
    obtain ⟨w, hwF, hwκ⟩ := Finset.mem_image.mp hκ
    obtain ⟨⟨hw1, hwQ, -, -, -, -, hwT⟩, hwne⟩ := hF w hwF
    set α' := min α (1 - Δ) with hα'
    set t₀ := ((κ.2 : ℝ) + 1 / 2) * Δ with ht₀
    have hα'0 : 0 ≤ α' := le_min (by linarith) (by linarith)
    have hα'1 : α' < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hΔα' : Δ ≤ 1 - α' := by have := min_le_right α (1 - Δ); linarith
    have key := h8 κ.1 α' t₀ hα'0 hα'1 (F.filter (fun z => g z = κ)) (by
      intro z hz
      rw [Finset.mem_filter] at hz
      obtain ⟨hzF, hzκ⟩ := hz
      obtain ⟨⟨hz1, -, hzp, hz0, hzα, hzr, -⟩, hzne⟩ := hF z hzF
      have hk : ⌊z.2.2.im / Δ⌋ = κ.2 := congrArg Prod.snd hzκ
      have f1 := Int.floor_le (z.2.2.im / Δ)
      have f2 := Int.lt_floor_add_one (z.2.2.im / Δ)
      rw [hk] at f1 f2
      rw [le_div_iff₀ hΔpos] at f1
      rw [div_lt_iff₀ hΔpos] at f2
      refine ⟨congrArg Prod.fst hzκ, by omega, hzp, hz0,
        le_trans (min_le_left _ _) hzα, hzr, ?_⟩
      rw [abs_le]
      constructor <;> linarith)
    refine le_trans key (mul_le_mul_of_nonneg_left ?_ hC8)
    -- `κ.1.1 = w.1`, with `2 ≤ w.1 ≤ Q`, and `|t₀| ≤ T + 1`
    have hc : κ.1.1 = w.1 := by rw [← hwκ]
    have hk : ⌊w.2.2.im / Δ⌋ = κ.2 := by rw [← hwκ]
    have f1 := Int.floor_le (w.2.2.im / Δ)
    have f2 := Int.lt_floor_add_one (w.2.2.im / Δ)
    rw [hk] at f1 f2
    rw [le_div_iff₀ hΔpos] at f1
    rw [div_lt_iff₀ hΔpos] at f2
    have hwT' := abs_le.mp hwT
    have ht₀T : |t₀| ≤ T + 1 := by
      rw [abs_le]; constructor <;> linarith
    have hc2 : (2 : ℝ) ≤ (κ.1.1 : ℝ) := by
      rw [hc]; have : 2 ≤ w.1 := by omega
      exact_mod_cast this
    have hcQ : (κ.1.1 : ℝ) ≤ Q := by rw [hc]; exact hwQ
    have habs0 : 0 ≤ |t₀| := abs_nonneg _
    have harg1 : 1 ≤ (κ.1.1 : ℝ) * (|t₀| + 1) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hargD : (κ.1.1 : ℝ) * (|t₀| + 1) ≤ D ^ 2 := by
      rw [hD]
      exact jutila_lemma8_arg_infile1129 Q T _ _ hQ2 hT hcQ (by linarith) habs0 ht₀T
    have hL0 : 0 ≤ Real.log ((κ.1.1 : ℝ) * (|t₀| + 1)) := Real.log_nonneg harg1
    have hL : Real.log ((κ.1.1 : ℝ) * (|t₀| + 1)) ≤ 2 * Real.log D := by
      have := Real.log_le_log (by linarith) hargD
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hA0 : 0 ≤ 1 - α' := by linarith
    have hA : 1 - α' ≤ (1 - α) + Δ := by
      rcases le_total α (1 - Δ) with h | h
      · rw [min_eq_left h] at hα'; rw [hα']; linarith
      · rw [min_eq_right h] at hα'; rw [hα']; linarith
    have hmul : (1 - α') * Real.log ((κ.1.1 : ℝ) * (|t₀| + 1)) ≤
        ((1 - α) + Δ) * (2 * Real.log D) :=
      mul_le_mul hA hL hL0 (by linarith)
    have e2 : ((1 - α) + Δ) * (2 * Real.log D) = 2 * (1 - α) * Real.log D + 2 := by
      linear_combination 2 * hΔlog
    linarith
  -- the count of groups, by the parity cut and the well spaced bound
  have : Nonempty (Σ r : ℕ, DirichletCharacter ℂ r × ℂ) := ⟨z0⟩
  let rep := Function.invFunOn g (F : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ))
  have hrep : ∀ κ ∈ K, rep κ ∈ F ∧ g (rep κ) = κ := by
    intro κ hκ
    obtain ⟨w, hwF, hwκ⟩ := Finset.mem_image.mp hκ
    have := Function.invFunOn_pos (f := g)
      (s := (F : Set (Σ r : ℕ, DirichletCharacter ℂ r × ℂ))) ⟨w, by simpa using hwF, hwκ⟩
    exact ⟨by simpa using this.1, this.2⟩
  have hpart : ∀ P : ℤ → Prop, ∀ [DecidablePred P], ∀ k k' : ℤ, P k → P k' → k % 2 = k' % 2 →
      ((K.filter (fun κ => P κ.2)).card : ℝ) ≤ CJ * D ^ ((2 + ε / 2) * (1 - α)) := by
    intro P _ hP
    set Kp := K.filter (fun κ => P κ.2)
    have hinj : Set.InjOn rep (Kp : Set _) := by
      intro a ha b hb hab
      have ha' := (hrep a (Finset.mem_filter.mp ha).1).2
      have hb' := (hrep b (Finset.mem_filter.mp hb).1).2
      rw [← ha', ← hb', hab]
    have hcard := Finset.card_image_of_injOn hinj
    rw [← hcard]
    have := hJ α T Q hα45 hfar hα1 hT (Kp.image rep) (by
      intro z hz
      obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp hz
      exact hF _ (hrep κ (Finset.mem_filter.mp hκ).1).1) (by
      intro z hz w hw hzw hzwc
      obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hw
      have hκ' := Finset.mem_filter.mp hκ
      have hμ' := Finset.mem_filter.mp hμ
      have e1 := (hrep κ hκ'.1).2
      have e2 := (hrep μ hμ'.1).2
      rw [← hD, ← hΔ]
      apply jutila_parity_spacing_infile1129 Δ _ _ hΔpos
      · have a1 : ⌊(rep κ).2.2.im / Δ⌋ = κ.2 := congrArg Prod.snd e1
        have a2 : ⌊(rep μ).2.2.im / Δ⌋ = μ.2 := congrArg Prod.snd e2
        rw [a1, a2]; exact hP _ _ hκ'.2 hμ'.2
      · intro hfl
        apply hzw
        have : κ = μ := by
          rw [← e1, ← e2]
          exact Prod.ext hzwc hfl
        rw [this])
    rw [← hD] at this
    exact this
  have hKcard : (K.card : ℝ) ≤ 2 * CJ * D ^ ((2 + ε / 2) * (1 - α)) := by
    have e := Finset.card_filter_add_card_filter_not (s := K)
      (fun κ : (Σ r : ℕ, DirichletCharacter ℂ r) × ℤ => κ.2 % 2 = 0)
    have a := hpart (fun k => k % 2 = 0) (by intro k k' hk hk'; rw [hk, hk'])
    have b := hpart (fun k => ¬ k % 2 = 0) (by intro k k' hk hk'; omega)
    have e' : ((K.filter (fun κ => κ.2 % 2 = 0)).card : ℝ) +
        ((K.filter (fun κ => ¬ κ.2 % 2 = 0)).card : ℝ) = (K.card : ℝ) := by
      exact_mod_cast e
    linarith
  -- sum over groups
  have hsplit : (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) =
      ∑ κ ∈ K, ∑ z ∈ F with g z = κ, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ) :=
    (Finset.sum_fiberwise_of_maps_to (fun z hz => Finset.mem_image_of_mem g hz) _).symm
  have hB0 : 0 ≤ C8 * (2 * (1 - α) * Real.log D + 3) := by
    apply mul_nonneg hC8
    have : 0 ≤ 2 * (1 - α) * Real.log D := by
      apply mul_nonneg (by linarith) hlogpos.le
    linarith
  have hsumK : (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
      (K.card : ℝ) * (C8 * (2 * (1 - α) * Real.log D + 3)) := by
    rw [hsplit]
    have := Finset.sum_le_sum hgroup
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  -- absorbing the factor of Lemma 8: `(1 - α) log D ≤ (2 / ε) D^((ε / 2)(1 - α))`
  set y := (ε / 2) * (1 - α) with hy
  have hy0 : 0 ≤ y := by rw [hy]; exact mul_nonneg hε2.le (by linarith)
  have hDy : D ^ y = Real.exp (Real.log D * y) := Real.rpow_def_of_pos hDpos y
  have hDy1 : 1 ≤ D ^ y := Real.one_le_rpow hD1 hy0
  have hlogfac : 2 * (1 - α) * Real.log D + 3 ≤ (4 / ε + 3) * D ^ y := by
    have hx := Real.add_one_le_exp (Real.log D * y)
    rw [← hDy] at hx
    have h1' : (1 - α) * Real.log D = (2 / ε) * (Real.log D * y) := by
      rw [hy]; field_simp
    have h2' : 2 * (1 - α) * Real.log D ≤ (4 / ε) * D ^ y := by
      have : (2 / ε) * (Real.log D * y) ≤ (2 / ε) * D ^ y :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e4 : (4 / ε) * D ^ y = 2 * ((2 / ε) * D ^ y) := by ring
      have e5 : 2 * (1 - α) * Real.log D = 2 * ((1 - α) * Real.log D) := by ring
      rw [e5, h1', e4]; linarith
    have e6 : (4 / ε + 3) * D ^ y = (4 / ε) * D ^ y + 3 * D ^ y := by ring
    rw [e6]; linarith
  have hexp : D ^ ((2 + ε / 2) * (1 - α)) * D ^ y = D ^ ((2 + ε) * (1 - α)) := by
    rw [← Real.rpow_add hDpos, hy]; congr 1; ring
  have hpow0 : 0 ≤ D ^ ((2 + ε / 2) * (1 - α)) := Real.rpow_nonneg hD0 _
  have hfinal : (K.card : ℝ) * (C8 * (2 * (1 - α) * Real.log D + 3)) ≤
      2 * CJ * C8 * (4 / ε + 3) * D ^ ((2 + ε) * (1 - α)) := by
    calc (K.card : ℝ) * (C8 * (2 * (1 - α) * Real.log D + 3))
        ≤ (2 * CJ * D ^ ((2 + ε / 2) * (1 - α))) * (C8 * ((4 / ε + 3) * D ^ y)) := by
          apply mul_le_mul hKcard (mul_le_mul_of_nonneg_left hlogfac hC8) hB0
          positivity
      _ = 2 * CJ * C8 * (4 / ε + 3) * (D ^ ((2 + ε / 2) * (1 - α)) * D ^ y) := by ring
      _ = 2 * CJ * C8 * (4 / ε + 3) * D ^ ((2 + ε) * (1 - α)) := by rw [hexp]
  have hC1e : 0 ≤ C1 * D ^ ((2 + ε) * (1 - α)) := mul_nonneg hC1 hDe0
  have e7 : (C1 + 2 * CJ * C8 * (4 / ε + 3)) * D ^ ((2 + ε) * (1 - α)) =
      C1 * D ^ ((2 + ε) * (1 - α)) + 2 * CJ * C8 * (4 / ε + 3) * D ^ ((2 + ε) * (1 - α)) := by
    ring
  rw [e7]; linarith

/-- LEAF: Jutila 1977 pages 51 to 54, section 3, the main argument: primitive non principal
characters, moduli at least two, in the range `1 - ε ≤ α ≤ 1`, by the well spaced reduction with
Linnik's lemma 8, the pseudocharacter detector of lemma 6, Halasz's inequality lemma 7 in Huxley's
form 3.7, and Graham's lemma 4. Class HARD. -/
theorem leaf_jutila_nonprincipal_near_one1129 :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ α T Q : ℝ, 4 / 5 ≤ α → 1 - ε ≤ α → α ≤ 1 → 1 ≤ T →
      ∀ F : Finset (Σ r : ℕ, DirichletCharacter ℂ r × ℂ),
        (∀ z ∈ F, z ∈ jutilaRect481 α T Q ∧ z.1 ≠ 1) →
        (∑ z ∈ F, (analyticOrderNatAt (Lfun481 z.2.1) z.2.2 : ℝ)) ≤
          C * (Q ^ 2 * T) ^ ((2 + ε) * (1 - α)) := by
  sorry

/-- Jutila 1977 page 46, Theorem 1, display 1.8, assembled from the three leaves of section 3.
No `sorry` in this proof. -/
theorem jutilaTheorem18_split1129 : JutilaTheorem18_481 := by
  intro ε hε
  obtain ⟨C1, hC1, h1⟩ := leaf_jutila_far_range1129 ε hε
  obtain ⟨C2, hC2, h2⟩ := leaf_jutila_zeta_near_one1129 ε hε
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

/-- P0045 journal page 774, the density sentence after display 8, CONDITIONAL ON the three
Jutila leaves above through `jutilaStatement481_of_theorem18`. No `sorry` in this proof. -/
theorem jutilaStatement481_split1129 : JutilaStatement481 :=
  jutilaStatement481_of_theorem18 jutilaTheorem18_split1129

end

end LeanLab.LPZ2007

#print axioms LeanLab.LPZ2007.jutilaTheorem18_split1129
#print axioms LeanLab.LPZ2007.jutilaStatement481_split1129
