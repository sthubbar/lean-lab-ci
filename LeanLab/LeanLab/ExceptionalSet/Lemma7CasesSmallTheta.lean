import LeanLab.ExceptionalSet.ConditionalBrudernPerelli732

/-!
Burst fable-20261129, session S2, unit cases_small, track T1.
Source P0082, J. Bruedern and A. Perelli, The addition of primes and power, Ann. Inst. Fourier 48
(1998), https://doi.org/10.5802/aif.1621, Lemma 3 page 358 and Lemma 7 cases ii a, ii b, ii d on
pages 362 to 364. Lemma 3 rests on P0015, Montgomery and Vaughan 1975, where the exponent `δ`
of the major arcs is a small absolute constant, page 354.

The three exceptional case leaves `leaf_coprime_selected`, `leaf_prime_product_selected` and
`leaf_near_zero_selected` of `UpJ200/Decomp559b.lean` are derived on main from the named
hypothesis `DQCaseIIbP0082.BPLemma3Hyp`, which asks for Lemma 3 at every `θ < 6/100` with
constants independent of `θ`. Montgomery and Vaughan give Lemma 3 only for small `θ`. Each leaf
only asks for `δ < δ₀` with `δ₀` free, so the small `θ` form `BPLemma3SmallTheta` below is
enough: every proof takes `δ₀` also below `θ₀ / 6`, as `Lemma2MVSplit.leaf_absent_selected_of_small`
did for the absent case. The proofs are the existing ones of `UpJ200/CaseIIaFromLemma3.lean`,
`UpJ200/DQCaseIIbP0082.lean` and `UpJ200/CaseIIdFromLemma3.lean`, copied with that one change.
No existing proof uses Lemma 3 at a `θ` other than `6 δ`, so there is no obstruction.

Everything here is CONDITIONAL ON `BPLemma3SmallTheta`, and `theorem1_of_small` also on
`KarLemma1` and `KarLemma2`. No sorry. AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.Lemma7CasesSmallTheta

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu)
open LeanLab.ExceptionalSet.UpJ200
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.Decomp559b (SelectedRealZero)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected
  (singSeries SingSeriesLowerHyp LandauRealZeroHyp combine_ii_a ratio_small sqrt_log_sq_le)
open LeanLab.ExceptionalSet.UpJ200.DQDisplay21P0082 (twistedSing Itilde singFactor Itilde_abs_le)
open LeanLab.ExceptionalSet.UpJ200.DQCaseIIbP0082 (BPLemma3Hyp char_vanishes combine_ii_b)
open LeanLab.ExceptionalSet.UpJ200.CaseIIaFromLemma3 (twistedSing_abs_le_coprime)
open LeanLab.ExceptionalSet.UpJ200.DQLeafNearZeroSelected (CaseIIdMajorLowerHyp)
open LeanLab.ExceptionalSet.UpJ200.CaseIIdFromLemma3 (tildeS_eq_twistedSing tildeI_eq_Itilde)
open LeanLab.ExceptionalSet.UpJ200.DQCaseIIdSplit

/-- NAMED HYPOTHESIS, cited result. P0082 page 358 Lemma 3 with the definitions of page 359
displays 12 and 13, in the small `θ` form: the body of `DQCaseIIbP0082.BPLemma3Hyp` after its
`∃ P₀`, verbatim, asked only for `0 < θ < θ₀`, where `θ₀ ≤ 6/100` is a positive constant that
may depend on the parameter `a`, like `C` and `c₂`. This is what the source gives: P0015,
Montgomery and Vaughan 1975, page 354, takes the major arc exponent `δ` to be a small positive
absolute constant, and P0082 page 357 fixes `δ` small with `P = X^{6δ}`. -/
def BPLemma3SmallTheta : Prop :=
  ∀ a : ℝ, 0 < a → ∃ C c₂ θ₀ : ℝ, 0 < C ∧ 0 < c₂ ∧ 0 < θ₀ ∧ θ₀ ≤ 6 / 100 ∧
    ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
    ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
    ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
      χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m →
        |(R1 (X ^ θ) X m).re - (m * singSeries m + Itilde β (X ^ θ) m * twistedSing χ m)| ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
            ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) +
          C * X * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) * (1 - β) *
            Real.exp (-(c₂ / θ)) * Real.log (X ^ θ)

/-- P0082 page 358 Lemma 3: the all `θ < 6/100` form `BPLemma3Hyp` gives the small `θ` form,
with `θ₀ = 6/100`. PROVED. So `BPLemma3SmallTheta` is the weaker hypothesis. -/
theorem bpLemma3SmallTheta_of_hyp (h : BPLemma3Hyp) : BPLemma3SmallTheta := by
  intro a ha
  obtain ⟨C, c₂, hC, hc₂, hL⟩ := h a ha
  exact ⟨C, c₂, 6 / 100, hC, hc₂, by norm_num, le_refl _, hL⟩

/-- P0082 page 363 case ii a, first step, small `θ` form of
`CaseIIaFromLemma3.coprime_bound_of_lemma3`: Lemma 3 of page 358 with the twisted term bounded by
displays 12 and 13 of page 359. CONDITIONAL ON `BPLemma3SmallTheta`. -/
theorem coprime_bound_of_small (hL3 : BPLemma3SmallTheta) :
    ∀ a : ℝ, 0 < a → ∃ C c₂ θ₀ : ℝ, 0 < C ∧ 0 < c₂ ∧ 0 < θ₀ ∧ θ₀ ≤ 6 / 100 ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
      ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
      ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
        χ.LFunction β = 0 →
        ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m → Int.gcd m r = 1 →
          |(R1 (X ^ θ) X m).re - m * singSeries m| ≤
            C * X * divisorError r (X ^ θ) m +
            (C + 1) * X * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) *
              ((r : ℝ) / (r.totient : ℝ) ^ 2) +
            C * X * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) * (1 - β) *
              Real.exp (-(c₂ / θ)) * Real.log (X ^ θ) := by
  intro a ha
  obtain ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hθ₀6, hL⟩ := hL3 a ha
  refine ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hθ₀6, ?_⟩
  intro θ hθ hθ6
  obtain ⟨P₀, hL⟩ := hL θ hθ hθ6
  refine ⟨P₀, ?_⟩
  intro X hX hP0 r hr hr1 hrP hsel hrz χ β hχ hχ2 hχne hβlo hβ1 hβz m hm hmX hev hgcd
  have h := hL X hX hP0 r hr hr1 hrP hsel hrz χ β hχ hχ2 hχne hβlo hβ1 hβz m hm hmX hev
  set M : ℝ := (m.toNat : ℝ) / (m.toNat.totient : ℝ) with hMdef
  set ρ : ℝ := (r : ℝ) / (r.totient : ℝ) ^ 2 with hρdef
  have hφm : 0 < (m.toNat.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφr : 0 < (r.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hM0 : 0 ≤ M := by positivity
  have hρ0 : 0 ≤ ρ := by positivity
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (show (0 : ℤ) ≤ m by omega)
  -- the twisted term, displays 12 and 13
  have hI := Itilde_abs_le β (X ^ θ) hβ1.le m (by omega)
  have hS := twistedSing_abs_le_coprime hr χ m hm hgcd
  have hTw : |Itilde β (X ^ θ) m * twistedSing χ m| ≤ X * M * ρ := by
    rw [abs_mul]
    calc |Itilde β (X ^ θ) m| * |twistedSing χ m| ≤ (m : ℝ) * (ρ * M) :=
          mul_le_mul hI hS (abs_nonneg _) hm0
      _ ≤ X * (ρ * M) := mul_le_mul_of_nonneg_right hmX (by positivity)
      _ = X * M * ρ := by ring
  -- the middle error term, `|χ~(m)|² ≤ 1`
  have hχm : ‖χ (m : ZMod r)‖ ^ 2 ≤ 1 := by
    have := DirichletCharacter.norm_le_one χ (m : ZMod r)
    have h0 := norm_nonneg (χ (m : ZMod r))
    nlinarith
  have hE1 : C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M ≤
      C * X * M * ρ := by
    have he : C * X * ‖χ (m : ZMod r)‖ ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M =
        (C * X * M * ρ) * ‖χ (m : ZMod r)‖ ^ 2 := by
      rw [hρdef]; ring
    rw [he]
    have : 0 ≤ C * X * M * ρ := by positivity
    nlinarith
  have h' := abs_le.mp h
  have hT' := abs_le.mp hTw
  rw [abs_le]
  constructor <;> nlinarith

/-- P0082 page 363 case ii a. The exact statement of `Decomp559b.leaf_coprime_selected`,
CONDITIONAL ON `BPLemma3SmallTheta`, `SingSeriesLowerHyp` and `LandauRealZeroHyp`; no sorry.
The proof of `CaseIIaFromLemma3.leaf_coprime_selected_of_lemma3_hyps` with `δ₀` also below
`θ₀ / 6`. -/
theorem leaf_coprime_selected_of_small_hyps (hL3 : BPLemma3SmallTheta) (hS : SingSeriesLowerHyp)
    (hLa : LandauRealZeroHyp) :
    type_of% @LeanLab.ExceptionalSet.UpJ200.Decomp559b.leaf_coprime_selected := by
  intro γ h1 h2 a ha
  obtain ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hθ₀6, hL⟩ := coprime_bound_of_small hL3 a ha
  obtain ⟨c₀, hc₀, hSing⟩ := hS
  obtain ⟨c₃, hc₃, hLand⟩ := hLa
  have hε : 0 < c₀ / (8 * (C + 1)) := by positivity
  refine ⟨min (min (1 / 100) (c₀ * c₂ / (48 * C * a))) (θ₀ / 6),
    lt_min (lt_min (by norm_num) (by positivity)) (by positivity), ?_⟩
  intro δ hδ hδs
  have hδ1 : δ < 1 / 100 := (lt_min_iff.mp (lt_min_iff.mp hδs).1).1
  have hδ2 : δ < c₀ * c₂ / (48 * C * a) := (lt_min_iff.mp (lt_min_iff.mp hδs).1).2
  have hδ3 : δ < θ₀ / 6 := (lt_min_iff.mp hδs).2
  obtain ⟨P₀, hL⟩ := hL (6 * δ) (by positivity) (by linarith)
  refine ⟨1, one_pos, ?_⟩
  intro κ _ _
  refine ⟨c₀ / 4, C, by positivity, hC, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp hlog)
  have hP : Tendsto (fun N : ℕ => F γ N ^ (6 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 6 * δ)).comp hF
  set L : ℝ := a * (2401 / (c₀ / (8 * (C + 1))) ^ 4) / c₃ with hLdef
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hP.eventually_ge_atTop (max P₀ (max 2 (Real.exp L))))
  refine ⟨N₀, ?_⟩
  intro N hN r hr hrP hsel j hj n hn heven hm hr1 hgcd
  have hPge := hN₀ N hN
  simp only [max_le_iff] at hPge
  obtain ⟨hP0, hP2, hPL⟩ := hPge
  have hX : 0 < F γ N := Real.exp_pos _
  have hlogPpos : 0 < Real.log (F γ N ^ (6 * δ)) := Real.log_pos (by linarith)
  have hlogPL : L ≤ Real.log (F γ N ^ (6 * δ)) := by
    rw [← Real.log_exp L]; exact Real.log_le_log (Real.exp_pos _) hPL
  rcases id hsel with ⟨h1', _⟩ | ⟨hrz, χ, β, hχ, hχ2, hχne, _, hβlo, hβone, hβzero, _⟩
  · exact absurd h1' hr1
  -- the window gives X / 2 < m
  have hwin : F γ N / 2 < (nu γ n : ℝ) := by
    simp only [window, Finset.mem_filter] at hn; exact hn.2.1
  have hmR : F γ N / 2 < ((nu γ n + j : ℤ) : ℝ) := by
    rcases hj with rfl | rfl <;> push_cast <;> linarith
  have hm1 : (1 : ℤ) ≤ nu γ n + j := by
    have : (0 : ℝ) < ((nu γ n + j : ℤ) : ℝ) := by linarith
    have : (0 : ℤ) < nu γ n + j := by exact_mod_cast this
    omega
  have hbound := hL (F γ N) hX hP0 r hr hr1 hrP hsel
    hrz χ β hχ hχ2 hχne hβlo hβone hβzero (nu γ n + j) hm1 hm heven hgcd
  set m : ℤ := nu γ n + j with hmdef
  set M : ℝ := (m.toNat : ℝ) / (m.toNat.totient : ℝ) with hMdef
  have hφm : 0 < (m.toNat.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hM1 : 1 ≤ M := by
    rw [hMdef, one_le_div hφm]; exact_mod_cast Nat.totient_le _
  -- main term, page 362 case i
  have hS := hSing m hm1 heven
  have hmS : c₀ * F γ N * M / 2 ≤ (m : ℝ) * singSeries m := by
    have h0 : 0 ≤ c₀ * M := by positivity
    have hA : (m : ℝ) * (c₀ * M) ≤ (m : ℝ) * singSeries m :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    nlinarith
  -- display 10 gives r / φ(r)^2 small
  have hr2 : 2 ≤ r := by omega
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hland := hLand r hrz χ β hχ hχ2 hχne hβone hβzero
  have hden : 0 < Real.sqrt r * Real.log r ^ 2 := by
    have : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
    positivity
  have hβa : (1 - β) * Real.log (F γ N ^ (6 * δ)) ≤ a := by
    have : 1 - β ≤ a / Real.log (F γ N ^ (6 * δ)) := by linarith
    exact (le_div_iff₀ hlogPpos).mp this
  have hr3 : 2401 / (c₀ / (8 * (C + 1))) ^ 4 ≤ (r : ℝ) ^ 3 := by
    have hsl := sqrt_log_sq_le r hrR
    have hq : c₃ / (r : ℝ) ^ 3 ≤ c₃ / (Real.sqrt r * Real.log r ^ 2) :=
      div_le_div_of_nonneg_left hc₃.le hden hsl
    have hq2 : c₃ / (r : ℝ) ^ 3 * Real.log (F γ N ^ (6 * δ)) ≤ a := by
      have := mul_le_mul_of_nonneg_right (hq.trans hland) hlogPpos.le
      linarith
    have hr3pos : 0 < (r : ℝ) ^ 3 := by positivity
    have hq3 : c₃ * Real.log (F γ N ^ (6 * δ)) ≤ a * (r : ℝ) ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr3pos] at hq2; exact hq2
    have hq4 : c₃ * L ≤ a * (r : ℝ) ^ 3 :=
      le_trans (mul_le_mul_of_nonneg_left hlogPL hc₃.le) hq3
    have hcL : c₃ * L = a * (2401 / (c₀ / (8 * (C + 1))) ^ 4) := by
      rw [hLdef]; field_simp
    rw [hcL] at hq4
    exact le_of_mul_le_mul_left hq4 ha
  have hρ := ratio_small r hr2 _ hε hr3
  have hCX : 0 ≤ (C + 1) * F γ N * M := by positivity
  have hE2 : (C + 1) * F γ N * M * ((r : ℝ) / (r.totient : ℝ) ^ 2) ≤ F γ N * M * c₀ / 8 := by
    have := mul_le_mul_of_nonneg_left hρ hCX
    have he : (C + 1) * F γ N * M * (c₀ / (8 * (C + 1))) = F γ N * M * c₀ / 8 := by
      field_simp
    linarith
  -- the exponential factor is small for small δ
  have hexp : Real.exp (-(c₂ / (6 * δ))) ≤ 6 * δ / c₂ := by
    have hx : 0 < c₂ / (6 * δ) := by positivity
    have hx2 : c₂ / (6 * δ) ≤ Real.exp (c₂ / (6 * δ)) := by
      have := Real.add_one_le_exp (c₂ / (6 * δ)); linarith
    rw [Real.exp_neg, ← one_div]
    calc 1 / Real.exp (c₂ / (6 * δ)) ≤ 1 / (c₂ / (6 * δ)) :=
          one_div_le_one_div_of_le hx hx2
      _ = 6 * δ / c₂ := by rw [one_div_div]
  have hCX' : 0 ≤ C * F γ N * M := by positivity
  have hE3 : C * F γ N * M * (1 - β) * Real.exp (-(c₂ / (6 * δ))) *
      Real.log (F γ N ^ (6 * δ)) ≤ F γ N * M * c₀ / 8 := by
    have hre : C * F γ N * M * (1 - β) * Real.exp (-(c₂ / (6 * δ))) *
        Real.log (F γ N ^ (6 * δ)) = C * F γ N * M *
          (((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-(c₂ / (6 * δ)))) := by ring
    have hprod : ((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-(c₂ / (6 * δ))) ≤
        a * (6 * δ / c₂) :=
      mul_le_mul hβa hexp (Real.exp_pos _).le ha.le
    have hsmall : C * (a * (6 * δ / c₂)) ≤ c₀ / 8 := by
      have h48 : δ * (48 * C * a) < c₀ * c₂ := (lt_div_iff₀ (by positivity)).mp hδ2
      rw [show C * (a * (6 * δ / c₂)) = (6 * C * a * δ) / c₂ by ring,
        div_le_iff₀ hc₂]
      nlinarith
    rw [hre]
    calc C * F γ N * M * (((1 - β) * Real.log (F γ N ^ (6 * δ))) *
          Real.exp (-(c₂ / (6 * δ)))) ≤ C * F γ N * M * (a * (6 * δ / c₂)) :=
          mul_le_mul_of_nonneg_left hprod hCX'
      _ = F γ N * M * (C * (a * (6 * δ / c₂))) := by ring
      _ ≤ F γ N * M * (c₀ / 8) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = F γ N * M * c₀ / 8 := by ring
  have hb' : |(R1 (F γ N ^ (6 * δ)) (F γ N) m).re - m * singSeries m| ≤
      C * F γ N * divisorError r (F γ N ^ (6 * δ)) m +
        (C + 1) * F γ N * M * ((r : ℝ) / (r.totient : ℝ) ^ 2) +
        C * F γ N * M * (1 - β) * Real.exp (-(c₂ / (6 * δ))) *
          Real.log (F γ N ^ (6 * δ)) := hbound
  exact combine_ii_a c₀ C (F γ N) M _ _ _ _ _ hc₀ hX.le hM1 hb' hmS hE2 hE3

/-- P0082 page 363 case ii a, the exact type of `Decomp559b.leaf_coprime_selected`,
CONDITIONAL ON the cited `BPLemma3SmallTheta` only, Lemma 3 of page 358 for small `θ`.
The singular series bound of page 362 case i is `Prep1121SingSeries.singSeriesLowerHyp_split`
and display 10 of page 358 is `Task672.landauRealZeroHyp_proved672`. -/
theorem leaf_coprime_selected_of_small (H : BPLemma3SmallTheta) :
    type_of% @LeanLab.ExceptionalSet.UpJ200.Decomp559b.leaf_coprime_selected :=
  leaf_coprime_selected_of_small_hyps H Prep1121SingSeries.singSeriesLowerHyp_split
    LeanLab.ExceptionalSet.Task672.landauRealZeroHyp_proved672

/-- P0082 page 363 case ii b. The statement `PrimeProductSelectedP0082`, CONDITIONAL ON
`BPLemma3SmallTheta` and `SingSeriesLowerHyp`; no sorry. The proof of
`DQCaseIIbP0082.leaf_prime_product_selected_of_hyps` with `δ₀` also below `θ₀ / 6`. -/
theorem primeProductSelected_of_small_hyps (hL3 : BPLemma3SmallTheta) (hS : SingSeriesLowerHyp) :
    DQLeafPrimeProductSelected.PrimeProductSelectedP0082 := by
  intro γ h1 h2 a ha
  obtain ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hθ₀6, hL⟩ := hL3 a ha
  obtain ⟨c₀, hc₀, hSing⟩ := hS
  refine ⟨min (min (1 / 100) (c₀ * c₂ / (48 * C * a))) (θ₀ / 6),
    lt_min (lt_min (by norm_num) (by positivity)) (by positivity), ?_⟩
  intro δ hδ hδs
  have hδ1 : δ < 1 / 100 := (lt_min_iff.mp (lt_min_iff.mp hδs).1).1
  have hδ2 : δ < c₀ * c₂ / (48 * C * a) := (lt_min_iff.mp (lt_min_iff.mp hδs).1).2
  have hδ3 : δ < θ₀ / 6 := (lt_min_iff.mp hδs).2
  refine ⟨1, one_pos, ?_⟩
  obtain ⟨P₀, hL⟩ := hL (6 * δ) (by positivity) (by linarith)
  intro κ _ _
  refine ⟨c₀ / 8, C, by positivity, hC, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp hlog)
  have hP : Tendsto (fun N : ℕ => F γ N ^ (6 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 6 * δ)).comp hF
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hP.eventually_ge_atTop (max P₀ 2))
  refine ⟨N₀, ?_⟩
  intro N hN r hr hrP hsel j hj n hn heven hm hgcd hex
  have hPge := hN₀ N hN
  simp only [max_le_iff] at hPge
  obtain ⟨hP0, hP2⟩ := hPge
  have hX : 0 < F γ N := Real.exp_pos _
  have hlogPpos : 0 < Real.log (F γ N ^ (6 * δ)) := Real.log_pos (by linarith)
  have hr1 : r ≠ 1 := by
    rintro rfl
    simp at hgcd
  rcases id hsel with ⟨h1', _⟩ | ⟨hrz, χ, β, hχ, hχ2, hχne, _, hβlo, hβone, hβzero, _⟩
  · exact absurd h1' hr1
  -- the window gives X / 2 < m
  have hwin : F γ N / 2 < (nu γ n : ℝ) := by
    simp only [window, Finset.mem_filter] at hn; exact hn.2.1
  have hmR : F γ N / 2 < ((nu γ n + j : ℤ) : ℝ) := by
    rcases hj with rfl | rfl <;> push_cast <;> linarith
  have hm1 : (1 : ℤ) ≤ nu γ n + j := by
    have : (0 : ℝ) < ((nu γ n + j : ℤ) : ℝ) := by linarith
    have : (0 : ℤ) < nu γ n + j := by exact_mod_cast this
    omega
  have hbound := hL (F γ N) hX hP0 r hr hr1 hrP hsel
    hrz χ β hχ hχ2 hχne hβlo hβone hβzero (nu γ n + j) hm1 hm heven
  set m : ℤ := nu γ n + j with hmdef
  -- the middle error term vanishes
  have hχm : χ (m : ZMod r) = 0 := char_vanishes χ m (by omega) hgcd
  rw [hχm, norm_zero] at hbound
  set M : ℝ := (m.toNat : ℝ) / (m.toNat.totient : ℝ) with hMdef
  have hmt : 1 ≤ m.toNat := by omega
  have hφm : 0 < (m.toNat.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hM1 : 1 ≤ M := by
    rw [hMdef, one_le_div hφm]; exact_mod_cast Nat.totient_le _
  -- main term
  have hSm := hSing m hm1 heven
  have hS0 : 0 ≤ singSeries m := DQDisplay21P0082.singSeries_nonneg m
  have hmS : c₀ * F γ N * M / 2 ≤ (m : ℝ) * singSeries m := by
    have h0 : 0 ≤ c₀ * M := by positivity
    have hA : (m : ℝ) * (c₀ * M) ≤ (m : ℝ) * singSeries m :=
      mul_le_mul_of_nonneg_left hSm (by linarith)
    nlinarith
  -- display 21 and the trivial bound for `I~`
  have hm0 : m ≠ 0 := by omega
  have hmpos : (0 : ℝ) ≤ m := by
    have : (0 : ℤ) ≤ m := by omega
    exact_mod_cast this
  have hex' : ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m := by
    obtain ⟨p, hp, hpr, hp3, hpm⟩ := hex
    exact ⟨p, hp, hpr, hp3, hpm⟩
  have h21 := DQDisplay21P0082.display21_third χ m hm0 heven hex'
  have hI := DQDisplay21P0082.Itilde_abs_le β (F γ N ^ (6 * δ)) hβone.le m (by omega)
  have hIS : |Itilde β (F γ N ^ (6 * δ)) m * twistedSing χ m| ≤ (m : ℝ) * singSeries m / 3 := by
    rw [abs_mul]
    calc |Itilde β (F γ N ^ (6 * δ)) m| * |twistedSing χ m| ≤ (m : ℝ) * (singSeries m / 3) :=
          mul_le_mul hI h21 (abs_nonneg _) hmpos
      _ = (m : ℝ) * singSeries m / 3 := by ring
  -- the exponential factor is small for small δ
  have hexp : Real.exp (-(c₂ / (6 * δ))) ≤ 6 * δ / c₂ := by
    have hx : 0 < c₂ / (6 * δ) := by positivity
    have hx2 : c₂ / (6 * δ) ≤ Real.exp (c₂ / (6 * δ)) := by
      have := Real.add_one_le_exp (c₂ / (6 * δ)); linarith
    rw [Real.exp_neg, ← one_div]
    calc 1 / Real.exp (c₂ / (6 * δ)) ≤ 1 / (c₂ / (6 * δ)) :=
          one_div_le_one_div_of_le hx hx2
      _ = 6 * δ / c₂ := by rw [one_div_div]
  have hβa : (1 - β) * Real.log (F γ N ^ (6 * δ)) ≤ a := by
    have : 1 - β ≤ a / Real.log (F γ N ^ (6 * δ)) := by linarith
    exact (le_div_iff₀ hlogPpos).mp this
  have hCX : 0 ≤ C * F γ N * M := by positivity
  have hE3 : C * F γ N * M * (1 - β) * Real.exp (-(c₂ / (6 * δ))) *
      Real.log (F γ N ^ (6 * δ)) ≤ F γ N * M * c₀ / 8 := by
    have hre : C * F γ N * M * (1 - β) * Real.exp (-(c₂ / (6 * δ))) *
        Real.log (F γ N ^ (6 * δ)) = C * F γ N * M *
          (((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-(c₂ / (6 * δ)))) := by ring
    have hprod : ((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-(c₂ / (6 * δ))) ≤
        a * (6 * δ / c₂) :=
      mul_le_mul hβa hexp (Real.exp_pos _).le ha.le
    have hsmall : C * (a * (6 * δ / c₂)) ≤ c₀ / 8 := by
      have h48 : δ * (48 * C * a) < c₀ * c₂ := (lt_div_iff₀ (by positivity)).mp hδ2
      rw [show C * (a * (6 * δ / c₂)) = (6 * C * a * δ) / c₂ by ring,
        div_le_iff₀ hc₂]
      nlinarith
    rw [hre]
    calc C * F γ N * M * (((1 - β) * Real.log (F γ N ^ (6 * δ))) *
          Real.exp (-(c₂ / (6 * δ)))) ≤ C * F γ N * M * (a * (6 * δ / c₂)) :=
          mul_le_mul_of_nonneg_left hprod hCX
      _ = F γ N * M * (C * (a * (6 * δ / c₂))) := by ring
      _ ≤ F γ N * M * (c₀ / 8) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = F γ N * M * c₀ / 8 := by ring
  have hb' : |(R1 (F γ N ^ (6 * δ)) (F γ N) m).re -
      ((m : ℝ) * singSeries m + Itilde β (F γ N ^ (6 * δ)) m * twistedSing χ m)| ≤
      C * F γ N * divisorError r (F γ N ^ (6 * δ)) m +
        C * F γ N * M * (1 - β) * Real.exp (-(c₂ / (6 * δ))) *
          Real.log (F γ N ^ (6 * δ)) := by
    have hz : C * F γ N * (0 : ℝ) ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 * M = 0 := by ring
    have := hbound
    rw [hz, add_zero] at this
    exact this
  exact combine_ii_b c₀ C (F γ N) M _ _ _ _ _ hc₀ hX.le hM1 hb' hIS hmS hE3

/-- P0082 page 363 case ii b, the exact type of `Decomp559b.leaf_prime_product_selected`,
CONDITIONAL ON the cited `BPLemma3SmallTheta` only, Lemma 3 of page 358 for small `θ`. The
singular series bound of page 362 case i is `Prep1121SingSeries.singSeriesLowerHyp_split`. -/
theorem leaf_prime_product_selected_of_small (H : BPLemma3SmallTheta) :
    type_of% @LeanLab.ExceptionalSet.UpJ200.Decomp559b.leaf_prime_product_selected :=
  DQLeafPrimeProductSelected.leaf_prime_product_selected_of_hyp
    (primeProductSelected_of_small_hyps H Prep1121SingSeries.singSeriesLowerHyp_split)

/-- P0082 page 358 Lemma 3, display 20 on page 363, for even `m` with `(m, r~) > 1`, small `θ`
form of `CaseIIdFromLemma3.bp_lemma3_shared_of_lemma3`. The middle error term vanishes by
`char_vanishes`, page 363 case ii b. CONDITIONAL ON `BPLemma3SmallTheta`. -/
theorem bp_lemma3_shared_of_small (hL3 : BPLemma3SmallTheta) :
    ∀ a : ℝ, 0 < a → ∃ C c₂ θ₀ : ℝ, 0 < C ∧ 0 < c₂ ∧ 0 < θ₀ ∧ θ₀ ≤ 6 / 100 ∧
      ∀ θ : ℝ, 0 < θ → θ < θ₀ → ∃ P₀ : ℝ, ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
      ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ → SelectedRealZero a (X ^ θ) r →
      ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
        χ.LFunction β = 0 →
        ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m → 1 < Int.gcd m r →
          |(R1 (X ^ θ) X m).re - ((m : ℝ) * singSeries m + tildeI β (X ^ θ) m * tildeS χ m)| ≤
            C * X * divisorError r (X ^ θ) m +
            C * X * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) * (1 - β) *
              Real.exp (-(c₂ / θ)) * Real.log (X ^ θ) := by
  intro a ha
  obtain ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hθ₀6, hL⟩ := hL3 a ha
  refine ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hθ₀6, ?_⟩
  intro θ hθ hθ1
  obtain ⟨P₀, hP⟩ := hL θ hθ hθ1
  refine ⟨P₀, ?_⟩
  intro X hX hPX r hr hr1 hrX hsel hnz χ β hp hsq hne hβlo hβ1 hz m hm hmX hev hgcd
  have hb := hP X hX hPX r hr hr1 hrX hsel hnz χ β hp hsq hne hβlo hβ1 hz m hm hmX hev
  have hχm : χ (m : ZMod r) = 0 := char_vanishes χ m (by omega) hgcd
  rw [hχm, norm_zero] at hb
  rw [tildeI_eq_Itilde, tildeS_eq_twistedSing]
  have hz0 : C * X * (0 : ℝ) ^ 2 * (r : ℝ) / (r.totient : ℝ) ^ 2 *
      ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) = 0 := by ring
  rw [hz0, add_zero] at hb
  exact hb

/-- P0082 page 364 case ii d. The named hypothesis
`DQLeafNearZeroSelected.CaseIIdMajorLowerHyp`, CONDITIONAL ON `BPLemma3SmallTheta`. The proof of
`CaseIIdFromLemma3.caseIIdMajorLowerHyp_of_lemma3` with `δ₀` also below `θ₀ / 6`. -/
theorem caseIIdMajorLowerHyp_of_small (hL3 : BPLemma3SmallTheta) : CaseIIdMajorLowerHyp := by
  intro γ h1 h2 a ha
  obtain ⟨C, c₂, θ₀, hC, hc₂, hθ₀, hθ₀6, hL3θ⟩ := bp_lemma3_shared_of_small hL3 a ha
  obtain ⟨c₀, hc₀, hS⟩ := LeanLab.ExceptionalSet.Task672.singSeriesLowerHyp_proved672
  set K : ℝ := 4 * C * Real.exp a / c₀ with hK
  have hKpos : 0 < K := by positivity
  refine ⟨min (min (1 / 100) (c₂ / (6 * (|Real.log K| + 1)))) (θ₀ / 6),
    lt_min (lt_min (by norm_num) (by positivity)) (by positivity), ?_⟩
  intro δ hδ hδlt
  have hδ1 : δ < 1 / 100 := (lt_min_iff.mp (lt_min_iff.mp hδlt).1).1
  have hδ2 : δ < c₂ / (6 * (|Real.log K| + 1)) := (lt_min_iff.mp (lt_min_iff.mp hδlt).1).2
  have hδ3 : δ < θ₀ / 6 := (lt_min_iff.mp hδlt).2
  have hθ : (6 * δ : ℝ) < θ₀ := by linarith
  obtain ⟨P₀, hL3⟩ := hL3θ (6 * δ) (by positivity) hθ
  refine ⟨c₀ * Real.exp (-a) / 4, C, by positivity, hC, ?_⟩
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp hlog)
  have hP : Tendsto (fun N : ℕ => F γ N ^ (6 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 6 * δ)).comp hF
  have hQ : Tendsto (fun N : ℕ => F γ N ^ (1 - 6 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - 6 * δ)).comp hF
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hP.eventually_ge_atTop (max P₀ 2)).and (hQ.eventually_ge_atTop 2))
  refine ⟨N₀, ?_⟩
  intro N hN r hr hrP hsel m hev hlow hle hgcd hprod hrz χ β hp hreal hne hβ0 hβlo hβ1 hz
  obtain ⟨hPN, hQN⟩ := hN₀ N hN
  have hX : 0 < F γ N := Real.exp_pos _
  have hP2 : 2 ≤ F γ N ^ (6 * δ) := le_trans (le_max_right _ _) hPN
  have hPP₀ : P₀ ≤ F γ N ^ (6 * δ) := le_trans (le_max_left _ _) hPN
  have hsplit : F γ N = F γ N ^ (6 * δ) * F γ N ^ (1 - 6 * δ) := by
    rw [← Real.rpow_add hX]; simp
  have hPX : F γ N ^ (6 * δ) ≤ F γ N / 2 := by
    have hPpos : 0 ≤ F γ N ^ (6 * δ) := by linarith
    have := mul_le_mul_of_nonneg_left hQN hPpos
    rw [← hsplit] at this; linarith
  have hmpos : (0 : ℝ) < m := by linarith
  have hm1 : 1 ≤ m := by
    have : (0 : ℤ) < m := by exact_mod_cast hmpos
    omega
  have hr1 : r ≠ 1 := by
    rintro rfl; simp at hgcd
  have hbound := hL3 (F γ N) hX hPP₀ r hr hr1 hrP hsel hrz χ β hp
    hreal hne hβlo hβ1 hz m hm1 hle hev hgcd
  have := hrz
  set X := F γ N with hXdef
  set P := X ^ (6 * δ) with hPdef
  set M : ℝ := (m.toNat : ℝ) / (m.toNat.totient : ℝ) with hMdef
  have hmnat : 1 ≤ m.toNat := by omega
  have hφpos : (0 : ℝ) < (m.toNat.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hM : 1 ≤ M := by
    rw [hMdef, le_div_iff₀ hφpos, one_mul]; exact_mod_cast Nat.totient_le _
  have hSm : c₀ * M ≤ singSeries m := hS m hm1 hev
  have hS0 : 0 ≤ singSeries m := le_trans (by positivity) hSm
  have hSt := leaf_tildeS_le_of_empty r χ m hm1 hev hprod
  obtain ⟨hI0, hI⟩ := tildeI_bounds β P m hβ0 hβ1.le hm1
  have hL : 0 < Real.log P := Real.log_pos (by linarith)
  have hLm : Real.log P ≤ Real.log m := Real.log_le_log (by linarith) (by linarith)
  have hβa : (1 - β) * Real.log P ≤ a := by
    have h' : 1 - β ≤ a / Real.log P := by linarith
    calc (1 - β) * Real.log P ≤ a / Real.log P * Real.log P :=
          mul_le_mul_of_nonneg_right h' hL.le
      _ = a := div_mul_cancel₀ a hL.ne'
  have hgap := gap_lower m β (Real.log P) a hmpos hL hLm hβ1 hβa
  have hmain := main_term_lower m (singSeries m) (tildeI β P m) (tildeS χ m) ((m : ℝ) ^ β)
    hS0 hI0 hI hSt
  set y := (1 - β) * Real.log P with hydef
  have hy0 : 0 ≤ y := by
    have : 0 < 1 - β := by linarith
    positivity
  have hea : 0 < Real.exp (-a) := Real.exp_pos _
  have hT : c₀ * Real.exp (-a) * M * y * X / 2 ≤
      (m : ℝ) * singSeries m + tildeI β P m * tildeS χ m := by
    have e1 : singSeries m * ((m : ℝ) * y * Real.exp (-a)) ≤ singSeries m * ((m : ℝ) - (m : ℝ) ^ β) :=
      mul_le_mul_of_nonneg_left hgap hS0
    have e2 : c₀ * M * ((m : ℝ) * y * Real.exp (-a)) ≤ singSeries m * ((m : ℝ) * y * Real.exp (-a)) :=
      mul_le_mul_of_nonneg_right hSm (by positivity)
    have e3 : c₀ * M * (X / 2 * y * Real.exp (-a)) ≤ c₀ * M * ((m : ℝ) * y * Real.exp (-a)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow.le hy0) hea.le
    have e4 : c₀ * Real.exp (-a) * M * y * X / 2 = c₀ * M * (X / 2 * y * Real.exp (-a)) := by ring
    linarith
  have hR := (abs_le.mp hbound).1
  have hcmp : |Real.log K| + 1 < c₂ / (6 * δ) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hδ2
    linarith
  have hexpK : Real.exp (-(c₂ / (6 * δ))) ≤ K⁻¹ := by
    rw [← Real.exp_log hKpos, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have := le_abs_self (Real.log K)
    linarith
  have hCE : C * Real.exp (-(c₂ / (6 * δ))) ≤ c₀ * Real.exp (-a) / 4 := by
    have hKinv : C * K⁻¹ = c₀ * Real.exp (-a) / 4 := by
      rw [hK, Real.exp_neg]
      field_simp
    calc C * Real.exp (-(c₂ / (6 * δ))) ≤ C * K⁻¹ := mul_le_mul_of_nonneg_left hexpK hC.le
      _ = _ := hKinv
  have hR' : (m : ℝ) * singSeries m + tildeI β P m * tildeS χ m - C * X * divisorError r P m -
      C * Real.exp (-(c₂ / (6 * δ))) * X * M * y ≤ (R1 P X m).re := by
    have e : C * X * M * (1 - β) * Real.exp (-(c₂ / (6 * δ))) * Real.log P =
        C * Real.exp (-(c₂ / (6 * δ))) * X * M * y := by rw [hydef]; ring
    linarith
  have hfin := combine_ii_d (R1 P X m).re ((m : ℝ) * singSeries m + tildeI β P m * tildeS χ m)
    (C * X * divisorError r P m) (C * Real.exp (-(c₂ / (6 * δ)))) c₀ (Real.exp (-a)) M X y
    hR' hT hCE hM hX.le hy0 hc₀ hea
  have e : c₀ * Real.exp (-a) / 4 * (1 - β) * Real.log P * X =
      c₀ * Real.exp (-a) / 4 * y * X := by rw [hydef]; ring
  linarith

/-- P0082 page 364 case ii d, the exact type of `Decomp559b.leaf_near_zero_selected`,
CONDITIONAL ON the cited `BPLemma3SmallTheta` only, Lemma 3 of page 358 for small `θ`.
Display 10 of page 358 is `Task672.realZeroDistanceHyp_proved672`. -/
theorem leaf_near_zero_selected_of_small (H : BPLemma3SmallTheta) :
    type_of% @LeanLab.ExceptionalSet.UpJ200.Decomp559b.leaf_near_zero_selected :=
  DQLeafNearZeroSelected.leaf_near_zero_selected_of_hyps (caseIIdMajorLowerHyp_of_small H)
    LeanLab.ExceptionalSet.Task672.realZeroDistanceHyp_proved672

/-- P0082 page 354 Theorem 1, CONDITIONAL ON three named printed inputs: `KarLemma1` and
`KarLemma2`, Karacuba 1971 pages 243 and 244, and `BPLemma3SmallTheta`, P0082 Lemma 3 page 358
for small `θ`. The absent case, page 362 case i, is
`Integrate1122WallsMV.leaf_absent_selected_of_mv` with the proved
`Wire1122Lemma55.rem66_lemma55_proved` and `AbsentSelected732.absent_gallagher_43`, the route of
`AbsentSelected732.absent_selected_of_gallagher`. Binary Goldbach stays open. -/
theorem theorem1_of_small
    (hK1 : LeanLab.ExceptionalSet.U1539.KaracubaSplit.KarLemma1)
    (hK2 : LeanLab.ExceptionalSet.U1539.KaracubaSplit.KarLemma2)
    (H : BPLemma3SmallTheta) :
    LeanLab.ExceptionalSet.BrudernPerelli1998.Theorem1 :=
  LeanLab.ExceptionalSet.Integrate1122.theorem1_of_karacuba_and_leaves
    (LeanLab.ExceptionalSet.U1539.KaracubaSplit.karacubaThm1Named_of_vinogradov hK1 hK2)
    (LeanLab.ExceptionalSet.Integrate1122WallsMV.leaf_absent_selected_of_mv
      LeanLab.ExceptionalSet.Wire1122Lemma55.rem66_lemma55_proved
      AbsentSelected732.absent_gallagher_43)
    (leaf_coprime_selected_of_small H)
    (leaf_prime_product_selected_of_small H)
    (leaf_near_zero_selected_of_small H)

end LeanLab.ExceptionalSet.Lemma7CasesSmallTheta
