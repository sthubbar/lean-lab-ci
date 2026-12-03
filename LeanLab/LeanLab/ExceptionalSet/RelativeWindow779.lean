import LeanLab.ExceptionalSet.SignedMajor779
import LeanLab.ExceptionalSet.SignedMargin779

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Filter
open DQDisplay21P0082 (twistedSing)
open U1539 (R1 calE nu)
open BrudernPerelli1998 (F)
open DecompJ200 (window)
open Decomp527a (divisorError)

/-- P0082 page 364, case ii d. A relative estimate restricted to negative
twisted series and a zero within log two over log m suffices for the full
relative estimate. AI wrote the Lean code. Goldbach is open. -/
theorem relative_window_of_negative_close
    (hadverse : ∀ (γ : ℝ), 1 < γ → γ < 3 / 2 → ∀ (a : ℝ), 0 < a →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ b A K : ℝ, 0 < b ∧ 0 < A ∧ 0 < K ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          let X := F γ N
          let P := X ^ (6 * δ)
          let E := calE γ κ N
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ P → SelectedRealZero a P r →
            ∀ j : ℤ, (j = 0 ∨ j = 1) → ∀ n ∈ window γ N,
              let m := nu γ n + j
              Even m → (m : ℝ) ≤ X → 1 < Int.gcd m r →
              (¬ ∃ p : ℕ, p.Prime ∧ p ∣ r ∧ 3 < p ∧ ¬ (p : ℤ) ∣ m) →
              (r : ℝ) ≤ E ^ (1 / 7 : ℝ) →
              ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
                χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 0 < β →
                1 - a / Real.log P ≤ β → β < 1 → χ.LFunction β = 0 →
                twistedSing χ m < 0 → (1 - β) * Real.log m < Real.log 2 →
                b * X * (1 - β) ≤ (R1 P X m).re + A * X * divisorError r P m +
                  K * X * E ^ (-(1 / 9 : ℝ))) :
    type_of% @leaf_empty_product_relative_window := by
  intro γ h1 h2 a ha
  obtain ⟨δa, hδa, hbad⟩ := hadverse γ h1 h2 a ha
  obtain ⟨δg, hδg, hgood⟩ := major_lower_of_signed_half a ha
  refine ⟨min δa δg, lt_min hδa hδg, fun δ hδ hd => ?_⟩
  obtain ⟨hda, hdg⟩ := lt_min_iff.mp hd
  obtain ⟨κ₀, hκ₀, hbad⟩ := hbad δ hδ hda
  obtain ⟨c, Ag, X₀, hc, hAg, hgood⟩ := hgood δ hδ hdg
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨b, Aa, K, hb, hAa, hK, Na, hbad⟩ := hbad κ hκ hk
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨Ng, hNg⟩ := eventually_atTop.mp (hF.eventually_ge_atTop (max X₀ 2))
  refine ⟨min b c, max Aa Ag, K, lt_min hb hc, lt_max_of_lt_left hAa, hK, max Na Ng, ?_⟩
  intro N hN X P E r hr hrP hsel j hj n hn m hev hm hg hemp hsmall hrz χ β hp hs hne hβ hlo hhi hz
  obtain ⟨hNa, hNg'⟩ := max_le_iff.mp hN
  obtain ⟨hX₀, hX₂⟩ := max_le_iff.mp (hNg N hNg')
  change 2 ≤ X at hX₂
  have hX : 0 < X := by linarith
  have hD := Decomp527a.divisorError_nonneg r P m (Real.rpow_nonneg hX.le _)
  have hfloor := (Finset.mem_filter.mp hn).2.1
  have hmlo : X / 2 < (m : ℝ) := by
    change F γ N / 2 < ((nu γ n + j : ℤ) : ℝ)
    rcases hj with rfl | rfl
    · simpa only [add_zero] using hfloor
    · push_cast
      linarith
  have hm1 : 1 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    exact Int.add_one_le_iff.mpr (by exact_mod_cast this)
  have liftD {A : ℝ} (hle : A ≤ max Aa Ag) :
      A * X * divisorError r P m ≤ max Aa Ag * X * divisorError r P m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hX.le) hD
  have liftb {v : ℝ} (hle : min b c ≤ v) :
      min b c * X * (1 - β) ≤ v * X * (1 - β) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle hX.le) (by linarith)
  by_cases hsign : 0 ≤ twistedSing χ m ∨ Real.log 2 ≤ (1 - β) * Real.log m
  · have hhalf := signed_half_of_nonnegative_or_gap r χ β P m hβ hhi.le hm1 hev hemp hsign
    have hbound := hgood X hX₀ (by linarith) r hr hrP hsel hrz χ β hp hs hne hβ hlo hhi hz
      m hmlo hm hev hg hhalf
    have hcX := mul_nonneg hc.le hX.le
    have hgap : c * X * (1 - β) ≤ c * X := by
      simpa using mul_le_mul_of_nonneg_left (show 1 - β ≤ 1 by linarith) hcX
    have hrest : 0 ≤ K * X * E ^ (-(1 / 9 : ℝ)) :=
      mul_nonneg (mul_nonneg hK.le hX.le) (Real.rpow_nonneg (Real.exp_pos _).le _)
    linarith only [liftb (min_le_right b c), hgap, hbound, liftD (le_max_right Aa Ag), hrest]
  · push_neg at hsign
    have hbound := hbad N hNa r hr hrP hsel j hj n hn hev hm hg hemp hsmall hrz χ β hp hs hne
      hβ hlo hhi hz hsign.1 hsign.2
    exact (liftb (min_le_left b c)).trans (hbound.trans
      (add_le_add (add_le_add le_rfl (liftD (le_max_left Aa Ag))) le_rfl))

end LeanLab.ExceptionalSet.UpJ200.Decomp559b
