import LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-!
# Statement audit of the major arc area of P0082, burst fable-20261129, session S8

Source P0082: J. Brüdern and A. Perelli, Goldbach numbers in sparse sequences,
Ann. Inst. Fourier 48 (1998) 353-378, https://doi.org/10.5802/aif.1621, section 4,
journal pages 358 to 364, read from the page images. Notes with the verdict table:
`notes/fable-20261129/ExceptionalSet-audit1129_major.md`.

The audit found no FALSE statement. Its one mismatch with print is a QUESTION: the four case
leaves of `Decomp559b` quantify over every `a > 0`, while P0082 page 358 display (9) fixes one
constant `c`. This file records, with proofs and no admitted step, what the audit established
about that quantifier and about `SelectedRealZero`.

* `selected_real_zero_small`, PROVED: the selection of display (9) holds for EVERY `0 < a ≤ a₀`,
  not only for one `a`. Same proof as `Decomp559b.leaf_selected_real_zero`.
* `selected_one_iff`, PROVED: `SelectedRealZero a P 1` is exactly the absent case of display (9).
* `selected_ne_one_zero`, PROVED: a selected conductor `r ≠ 1` carries an actual real zero in
  `[1 - a / log P, 1)` of a primitive quadratic character modulo `r`.
* `selected_eq_one_of_no_real_zero`, PROVED: if no primitive character of conductor at most `P`
  has a real zero in that interval, the selected conductor is 1. So the three exceptional case
  leaves are vacuous whenever such zeros do not exist, for example under GRH; their hypotheses
  are not known to be satisfiable and they cannot be refuted in Lean.
* `pointwise_major_character_of_one_a`, PROVED: the route theorem
  `Decomp559b.pointwise_major_character_from_selected_cases` needs the four case bounds at ONE
  constant `a` for which the selection holds. CONDITIONAL ON its explicit hypotheses.
* `pointwise_major_character_of_small_a`, PROVED: hence the four case bounds for `0 < a ≤ a₁`,
  any `a₁ > 0`, suffice. This is the literal reading of Lemmas 2 and 3 with the constant of
  display (9) at most the Landau Page constant. CONDITIONAL ON its explicit hypotheses.

No admitted step, no new definition. AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.ExceptionalSet.AuditMajor1129

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b

/-- P0082 page 358 display (9) and the sentence after it, uniform in the constant: there is
`a₀ > 0` such that for EVERY `0 < a ≤ a₀` and every `P ≥ 2` a conductor `r ≤ P` is selected.
The proof is the proof of `Decomp559b.leaf_selected_real_zero` with `a` free below the
threshold `min (c / (2 K)) (1 / 4)`. PROVED. -/
theorem selected_real_zero_small :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∀ P : ℝ, 2 ≤ P →
      ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ P ∧ SelectedRealZero a P r := by
  have primitive_eq_of_lift_eq (r q M : ℕ) [NeZero M]
      (χ : DirichletCharacter ℂ r) (ψ : DirichletCharacter ℂ q)
      (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (hr : r ∣ M) (hq : q ∣ M)
      (heq : DirichletCharacter.changeLevel hr χ = DirichletCharacter.changeLevel hq ψ) :
      r = q ∧ HEq χ ψ := by
    have hlevel : r = q := by
      calc
        r = χ.conductor := hχ.symm
        _ = (DirichletCharacter.changeLevel hr χ).conductor :=
          (DirichletCharacter.conductor_changeLevel χ hr).symm
        _ = (DirichletCharacter.changeLevel hq ψ).conductor := congrArg _ heq
        _ = ψ.conductor := DirichletCharacter.conductor_changeLevel ψ hq
        _ = q := hψ
    subst q
    exact ⟨rfl, heq_of_eq (DirichletCharacter.changeLevel_injective hr heq)⟩

  have selected_zero_pos (a P β : ℝ) (ha : a ≤ 1 / 4) (hP : 2 ≤ P)
      (hβ : 1 - a / Real.log P ≤ β) : 0 < β := by
    have hlog2 : (1 / 4 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogP : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
    have hlogP0 : 0 < Real.log P := by linarith
    have hlt : a / Real.log P < 1 := (div_lt_one hlogP0).mpr (by linarith)
    linarith

  have primitive_principal_nonvanishing (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (β : ℝ)
      (hβ0 : 0 < β) (hβ1 : β < 1) : χ = 1 → χ.LFunction β ≠ 0 := by
    intro heq hz
    have hq : q = 1 := by
      have hc : χ.conductor = q := hp
      rw [heq, DirichletCharacter.conductor_one] at hc
      exact hc.symm
    subst q
    have hneg := (LeanLab.PNTPort.DirichletZF.riemannZeta_real_neg hβ0 hβ1).2
    rw [heq, DirichletCharacter.LFunction_modOne_eq] at hz
    rw [hz] at hneg
    simp at hneg

  have log_product_scale (M : ℕ) [NeZero M] (P : ℝ) (hP : 2 ≤ P)
      (hM : (M : ℝ) ≤ P ^ 2) :
      Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) ≤ (Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) * Real.log P := by
    have hM0 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogP : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP
    have h6 : (0 : ℝ) < 6 * LeanLab.PNTPort.DirichletZF.Z := by have := LeanLab.PNTPort.DirichletZF.one_le_Z; linarith
    have hL : 0 ≤ Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by have := LeanLab.PNTPort.DirichletZF.one_le_Z; linarith)
    have hlogM : Real.log (M : ℝ) ≤ 2 * Real.log P := by
      have h := Real.log_le_log hM0 hM
      rwa [Real.log_pow] at h
    have hconstant : Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) ≤ Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 * Real.log P := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlogP hL
    have hb : LeanLab.PNTPort.DirichletZF.Bt M 0 = (6 * LeanLab.PNTPort.DirichletZF.Z) * M := by unfold LeanLab.PNTPort.DirichletZF.Bt; simp; ring
    rw [hb, Real.log_mul h6.ne' hM0.ne']
    nlinarith only [hconstant, hlogM]

  have selection_strip_inside (c a P β : ℝ) (hc : 0 < c) (ha0 : 0 ≤ a)
      (ha : a ≤ c / (2 * (Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2)))
      (M : ℕ) [NeZero M] (hP : 2 ≤ P) (hM : (M : ℝ) ≤ P ^ 2)
      (hβ : 1 - a / Real.log P ≤ β) :
      1 - c / Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) < β := by
    have hL : 0 ≤ Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by have := LeanLab.PNTPort.DirichletZF.one_le_Z; linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK : 0 < Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2 := by positivity
    have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
    have hlogM : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) := by linarith [LeanLab.PNTPort.DirichletZF.one_le_log_Bt (N := M) 0]
    have hbound := log_product_scale M P hP hM
    have hak : a * (Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2) ≤ c / 2 := by
      have h := (le_div_iff₀ (by positivity : 0 < 2 * (Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2))).mp ha
      nlinarith only [h]
    have hmul := mul_le_mul_of_nonneg_left hbound ha0
    have hmul' := mul_le_mul_of_nonneg_right hak hlogP.le
    have hdiv : a / Real.log P < c / Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) := by
      rw [div_lt_div_iff₀ hlogP hlogM]
      nlinarith only [hmul, hmul', mul_pos hc hlogP]
    linarith

  classical
  obtain ⟨c, c', hc, hc', H⟩ := LeanLab.PNTPort.DirichletZF.zero_free_region_real
  let K := Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) / Real.log 2 + 2
  have hL : 0 ≤ Real.log (6 * LeanLab.PNTPort.DirichletZF.Z) := Real.log_nonneg (by have := LeanLab.PNTPort.DirichletZF.one_le_Z; linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min (c / (2 * K)) (1 / 4), lt_min (div_pos hc (by positivity)) (by norm_num), ?_⟩
  intro a ha haa
  have ha4 : a ≤ 1 / 4 := haa.trans (min_le_right _ _)
  have hac : a ≤ c / (2 * K) := haa.trans (min_le_left _ _)
  intro P hP
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  have hP2 : P ≤ P ^ 2 := by nlinarith
  have hpositive (β : ℝ) (hβ : 1 - a / Real.log P ≤ β) : 0 < β :=
    selected_zero_pos a P β ha4 hP hβ
  have hbox (M : ℕ) [NeZero M] (hM : (M : ℝ) ≤ P ^ 2)
      (β : ℝ) (hβ : 1 - a / Real.log P ≤ β) :
      1 - c / Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) < β :=
    selection_strip_inside c a P β hc ha.le hac M hP hM hβ
  by_cases hfree : ∀ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
      1 ≤ q → (q : ℝ) ≤ P → χ.IsPrimitive →
        ∀ σ : ℝ, 1 - a / Real.log P ≤ σ → σ < 1 → χ.LFunction σ ≠ 0
  · exact ⟨1, le_rfl, by exact_mod_cast hP1, Or.inl ⟨rfl, hfree⟩⟩
  push Not at hfree
  obtain ⟨r, hrzero, χ, hr1, hrP, hp, β, hβ, hβ1, hz⟩ := hfree
  letI : NeZero r := hrzero
  have hχ : χ ≠ 1 := fun heq => primitive_principal_nonvanishing r χ hp β (hpositive β hβ) hβ1 heq hz
  have hβbox := hbox r (hrP.trans hP2) β hβ
  have hreal : χ ^ 2 = 1 := by
    rcases (H r χ hχ).1 (β : ℂ) hz with hleft | hright
    · simp only [Complex.ofReal_re, Complex.ofReal_im] at hleft
      exact False.elim (not_lt_of_ge hleft hβbox)
    · exact hright.2.2.1
  refine ⟨r, hr1, hrP, Or.inr ⟨hrzero, χ, β, hp, hreal, hχ,
    hpositive β hβ, hβ, hβ1, hz, ?_⟩⟩
  intro q hqzero ψ hq1 hqP hψ σ hσ hσ1 hσzero
  letI : NeZero q := hqzero
  have hψne : ψ ≠ 1 :=
    fun heq => primitive_principal_nonvanishing q ψ hψ σ (hpositive σ hσ) hσ1 heq hσzero
  let M := q * r
  haveI : NeZero M := ⟨Nat.mul_ne_zero (NeZero.ne q) (NeZero.ne r)⟩
  have hM : (M : ℝ) ≤ P ^ 2 := by
    dsimp [M]
    push_cast
    nlinarith only [mul_le_mul hqP hrP (Nat.cast_nonneg r) hP0.le]
  let dq : q ∣ M := Nat.dvd_mul_right q r
  let dr : r ∣ M := Nat.dvd_mul_left r q
  have hψlift : DirichletCharacter.changeLevel dq ψ ≠ 1 :=
    fun heq => hψne ((DirichletCharacter.changeLevel_eq_one_iff dq).mp heq)
  have hχlift : DirichletCharacter.changeLevel dr χ ≠ 1 :=
    fun heq => hχ ((DirichletCharacter.changeLevel_eq_one_iff dr).mp heq)
  have hσlift : (DirichletCharacter.changeLevel dq ψ).LFunction σ = 0 := by
    rw [DirichletCharacter.LFunction_changeLevel dq ψ (Or.inl hψne), hσzero, zero_mul]
  have hβlift : (DirichletCharacter.changeLevel dr χ).LFunction β = 0 := by
    rw [DirichletCharacter.LFunction_changeLevel dr χ (Or.inl hχ), hz, zero_mul]
  have hlogM : 0 < Real.log (LeanLab.PNTPort.DirichletZF.Bt M 0) := by linarith [LeanLab.PNTPort.DirichletZF.one_le_log_Bt (N := M) 0]
  obtain ⟨hlifts, hzeros⟩ := (H M (DirichletCharacter.changeLevel dq ψ) hψlift).2
    (DirichletCharacter.changeLevel dr χ) hχlift (σ : ℂ) (β : ℂ) hσlift hβlift
    (by simpa only [Complex.ofReal_re] using (hbox M hM σ hσ).le)
    (by simp only [Complex.ofReal_im, abs_zero]; positivity)
    (by simpa only [Complex.ofReal_re] using (hbox M hM β hβ).le)
    (by simp only [Complex.ofReal_im, abs_zero]; positivity)
  obtain ⟨hlevels, hcharacters⟩ := primitive_eq_of_lift_eq q r M ψ χ hψ hp dq dr hlifts
  exact ⟨hlevels, hcharacters, Complex.ofReal_injective hzeros⟩

/-- P0082 page 358 display (9), absent case. `SelectedRealZero a P 1` says exactly that no
primitive character of conductor at most `P` has a real zero in `[1 - a / log P, 1)`: the
second alternative would need a nonprincipal character modulo 1. PROVED. -/
theorem selected_one_iff (a P : ℝ) :
    SelectedRealZero a P 1 ↔
      ∀ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
        1 ≤ q → (q : ℝ) ≤ P → χ.IsPrimitive →
          ∀ σ : ℝ, 1 - a / Real.log P ≤ σ → σ < 1 → χ.LFunction σ ≠ 0 := by
  constructor
  · rintro (⟨_, hfree⟩ | ⟨_, χ, _, _, _, hne, _⟩)
    · exact hfree
    · exact absurd (Subsingleton.elim χ 1) hne
  · exact fun h => Or.inl ⟨rfl, h⟩

/-- P0082 page 358 display (9), exceptional case. A selected conductor `r ≠ 1` carries an
actual real zero `β` with `1 - a / log P ≤ β < 1` of a primitive quadratic nonprincipal
character modulo `r`. PROVED. -/
theorem selected_ne_one_zero (a P : ℝ) (r : ℕ) (h : SelectedRealZero a P r) (hr : r ≠ 1) :
    ∃ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive ∧ χ ^ 2 = 1 ∧ χ ≠ 1 ∧
        1 - a / Real.log P ≤ β ∧ β < 1 ∧ χ.LFunction β = 0 := by
  rcases h with ⟨h1, _⟩ | ⟨hz, χ, β, hp, hsq, hne, _, hlo, hhi, hzero, _⟩
  · exact absurd h1 hr
  · exact ⟨hz, χ, β, hp, hsq, hne, hlo, hhi, hzero⟩

/-- Vacuity of the exceptional cases. If no primitive character of conductor at most `P` has a
real zero in `[1 - a / log P, 1)`, as GRH would give, then every selected conductor `r ≤ P`
equals 1. So the hypotheses `r ≠ 1` and `1 < gcd(m, r)` of the three exceptional case leaves of
`Decomp559b` can then never hold. PROVED. -/
theorem selected_eq_one_of_no_real_zero (a P : ℝ) (r : ℕ) (hr1 : 1 ≤ r) (hrP : (r : ℝ) ≤ P)
    (hfree : ∀ (q : ℕ) (_ : NeZero q) (χ : DirichletCharacter ℂ q),
      1 ≤ q → (q : ℝ) ≤ P → χ.IsPrimitive →
        ∀ σ : ℝ, 1 - a / Real.log P ≤ σ → σ < 1 → χ.LFunction σ ≠ 0)
    (h : SelectedRealZero a P r) : r = 1 := by
  by_contra hne
  obtain ⟨hz, χ, β, hp, _, _, hlo, hhi, hzero⟩ := selected_ne_one_zero a P r h hne
  exact hfree r hz χ hr1 hrP hp β hlo hhi hzero

/-- P0082 pages 362 to 364, Lemma 7, cases (i), (ii a), (ii b), (ii d). The route theorem
`Decomp559b.pointwise_major_character_from_selected_cases` uses the four case bounds at ONE
constant `a` only, the one for which the selection of display (9) holds. Same proof with the
constant and the four bounds as hypotheses.
CONDITIONAL ON the selection `hselect` and the four case bounds at that `a`. -/
theorem pointwise_major_character_of_one_a (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (hapos : 0 < a)
    (hselect : ∀ P : ℝ, 2 ≤ P → ∃ r : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ P ∧ SelectedRealZero a P r)
    (Ha : type_of% (leaf_absent_selected γ h1 h2 a hapos))
    (Hb : type_of% (leaf_coprime_selected γ h1 h2 a hapos))
    (Hd : type_of% (leaf_prime_product_selected γ h1 h2 a hapos))
    (He : type_of% (leaf_near_zero_selected γ h1 h2 a hapos)) :
    type_of% (pointwise_major_character_from_selected_cases γ h1 h2) := by
  obtain ⟨δa, hδa, ha⟩ := Ha
  obtain ⟨δb, hδb, hb⟩ := Hb
  obtain ⟨δd, hδd, hd⟩ := Hd
  obtain ⟨δe, hδe, he⟩ := He
  refine ⟨min δa (min δb (min δd δe)), lt_min hδa (lt_min hδb (lt_min hδd hδe)), ?_⟩
  intro δ hδ hδsmall
  have hdeltas := lt_min_iff.mp hδsmall
  have hdeltas' := lt_min_iff.mp hdeltas.2
  have hdeltas'' := lt_min_iff.mp hdeltas'.2
  obtain ⟨κa, hκa, ha⟩ := ha δ hδ hdeltas.1
  obtain ⟨κb, hκb, hb⟩ := hb δ hδ hdeltas'.1
  obtain ⟨κd, hκd, hd⟩ := hd δ hδ hdeltas''.1
  obtain ⟨κe, hκe, he⟩ := he δ hδ hdeltas''.2
  refine ⟨min κa (min κb (min κd κe)), lt_min hκa (lt_min hκb (lt_min hκd hκe)), ?_⟩
  intro κ hκ hκsmall
  have hkappas := le_min_iff.mp hκsmall
  have hkappas' := le_min_iff.mp hkappas.2
  have hkappas'' := le_min_iff.mp hkappas'.2
  obtain ⟨ca, Aa, hca, hAa, Na, ha⟩ := ha κ hκ hkappas.1
  obtain ⟨cb, Ab, hcb, hAb, Nb, hb⟩ := hb κ hκ hkappas'.1
  obtain ⟨cd, Ad, hcd, hAd, Nd, hd⟩ := hd κ hκ hkappas''.1
  obtain ⟨ce, Ae, hce, hAe, Ne, he⟩ := he κ hκ hkappas''.2
  let c := min ca (min cb (min cd ce))
  let A := Aa + Ab + Ad + Ae
  have hc : 0 < c := lt_min hca (lt_min hcb (lt_min hcd hce))
  have hA : 0 < A := by dsimp [A]; positivity
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp hlog)
  have hP : Tendsto (fun N : ℕ => F γ N ^ (6 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 6 * δ)).comp hF
  obtain ⟨Np, hNp⟩ := eventually_atTop.mp (hP.eventually_ge_atTop 2)
  refine ⟨c, A, hc, hA, max Np (max Na (max Nb (max Nd Ne))), ?_⟩
  intro N hN
  have hNs := max_le_iff.mp hN
  have hNs' := max_le_iff.mp hNs.2
  have hNs'' := max_le_iff.mp hNs'.2
  have hNs''' := max_le_iff.mp hNs''.2
  obtain ⟨r, hr, hrP, hs⟩ := hselect _ (hNp N hNs.1)
  refine ⟨r, hr, hrP, selected_shape a _ r hs, ?_⟩
  intro j hj n hn heven hm
  dsimp only
  have hX : 0 ≤ F γ N := (Real.exp_pos _).le
  have hP0 : 0 ≤ F γ N ^ (6 * δ) := Real.rpow_nonneg hX _
  have hD : 0 ≤ divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
    unfold divisorError
    apply add_nonneg
    · apply mul_nonneg (by positivity)
      exact sum_nonneg (fun q _ => by positivity)
    · apply mul_nonneg (by positivity)
      exact tsum_nonneg (fun q => by split_ifs <;> positivity)
  have hca' : c ≤ ca := min_le_left _ _
  have hcb' : c ≤ cb := (min_le_right _ _).trans (min_le_left _ _)
  have hcd' : c ≤ cd := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hce' : c ≤ ce := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAa' : Aa ≤ A := by dsimp [A]; linarith
  have hAb' : Ab ≤ A := by dsimp [A]; linarith
  have hAd' : Ad ≤ A := by dsimp [A]; linarith
  have hAe' : Ae ≤ A := by dsimp [A]; linarith
  have transfer (ci Ai w : ℝ) (hw : 0 ≤ w) (hci : c ≤ ci) (hAi : Ai ≤ A)
      (h : ci * F γ N * w ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
        Ai * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j)) :
      c * F γ N * w ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n + j)).re +
        A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n + j) := by
    have hleft := mul_le_mul_of_nonneg_right hci (mul_nonneg hX hw)
    have hright := mul_le_mul_of_nonneg_right hAi (mul_nonneg hX hD)
    nlinarith only [hleft, hright, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hcase
    have hh := ha N hNs'.1 r hr hrP hs j hj n hn heven hm hcase
    simpa only [mul_one] using transfer ca Aa 1 (by norm_num) hca' hAa' (by simpa using hh)
  · intro hcase hgcd
    have hh := hb N hNs''.1 r hr hrP hs j hj n hn heven hm hcase hgcd
    simpa only [mul_one] using transfer cb Ab 1 (by norm_num) hcb' hAb' (by simpa using hh)
  · intro hgcd hprime
    have hh := hd N hNs'''.1 r hr hrP hs j hj n hn heven hm hgcd hprime
    simpa only [mul_one] using transfer cd Ad 1 (by norm_num) hcd' hAd' (by simpa using hh)
  · intro hgcd hprime hsmall
    exact transfer ce Ae _ (Real.rpow_nonneg (Real.exp_pos _).le _) hce' hAe'
      (he N hNs'''.2 r hr hrP hs j hj n hn heven hm hgcd hprime hsmall)

/-- P0082 pages 362 to 364, Lemma 7, with the constant of page 358 display (9) restricted to
`0 < a ≤ a₁`. The four case bounds for small `a` only already give the route theorem
`Decomp559b.pointwise_major_character_from_selected_cases`. For `a` at most the Landau Page
constant each case bound is Lemma 2 or Lemma 3 of P0082 read with `c := a`, so this is the
literally cited form. CONDITIONAL ON the four case bounds for `0 < a ≤ a₁`. -/
theorem pointwise_major_character_of_small_a (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a₁ : ℝ) (ha₁ : 0 < a₁)
    (Ha : ∀ (a : ℝ) (ha : 0 < a), a ≤ a₁ → type_of% (leaf_absent_selected γ h1 h2 a ha))
    (Hb : ∀ (a : ℝ) (ha : 0 < a), a ≤ a₁ → type_of% (leaf_coprime_selected γ h1 h2 a ha))
    (Hd : ∀ (a : ℝ) (ha : 0 < a), a ≤ a₁ →
      type_of% (leaf_prime_product_selected γ h1 h2 a ha))
    (He : ∀ (a : ℝ) (ha : 0 < a), a ≤ a₁ → type_of% (leaf_near_zero_selected γ h1 h2 a ha)) :
    type_of% (pointwise_major_character_from_selected_cases γ h1 h2) := by
  obtain ⟨a₀, ha₀, hsel⟩ := selected_real_zero_small
  have hpos : 0 < min a₀ a₁ := lt_min ha₀ ha₁
  exact pointwise_major_character_of_one_a γ h1 h2 (min a₀ a₁) hpos
    (hsel _ hpos (min_le_left _ _))
    (Ha _ hpos (min_le_right _ _)) (Hb _ hpos (min_le_right _ _))
    (Hd _ hpos (min_le_right _ _)) (He _ hpos (min_le_right _ _))

/-- Type check: the restricted hypotheses are instances of the four existing case leaves of
`Decomp559b`, so the small `a` form is weaker than what those leaves assert. -/
example (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) :
    type_of% (pointwise_major_character_from_selected_cases γ h1 h2) :=
  pointwise_major_character_of_small_a γ h1 h2 1 one_pos
    (fun a ha _ => leaf_absent_selected γ h1 h2 a ha)
    (fun a ha _ => leaf_coprime_selected γ h1 h2 a ha)
    (fun a ha _ => leaf_prime_product_selected γ h1 h2 a ha)
    (fun a ha _ => leaf_near_zero_selected γ h1 h2 a ha)

end LeanLab.ExceptionalSet.AuditMajor1129
