import LeanLab.ExceptionalSet.Recut1202CoprimeSelected
import LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelectedDecisions
import LeanLab.ExceptionalSet.UpJ200.Lemma3MVSplit
import LeanLab.Zinoviev1997.TotientTail

/-!
Split of `leaf_coprime_even_err` of `LeanLab.ExceptionalSet.Recut1202CoprimeSelected`,
design queue item of 2026-12-17, FREE-nv-15 task10454.

The target keeps the additive divisor error and asks for a lower bound on the real part
of the major arc integral at even frequencies `ν_n` coprime to the exceptional conductor.
The proof follows P0082 page 363 case ii a: the singular series dominates `m/φ(m)`,
the real zero satisfies `1-β ≫ r^{-1/2}(log r)^{-2}`, and Montgomery-Vaughan Lemma 3
gives `R₁ = m𝔖(m) + O(X·divisorError + X·m/φ(m)·r/φ(r)² + X·m/φ(m)·(1-β)e^{-c/θ}log X)`.
The assembly combines these with the window bound `ν_n > F γ N / 2`, the totient ratio
bound, and the exponential decay for small `δ`.

AI wrote the Lean code. Binary Goldbach is open.
-/

namespace LeanLab.ExceptionalSet.UpJ200.Decomp559b

open Real Finset Filter
open LeanLab.ExceptionalSet.BrudernPerelli1998 (F)
open LeanLab.ExceptionalSet.U1539 (R1 nu calE)
open LeanLab.ExceptionalSet.UpJ200.DecompJ200 (window)
open LeanLab.ExceptionalSet.UpJ200.Decomp527a (divisorError)
open LeanLab.ExceptionalSet.UpJ200.DQLeafCoprimeSelected (singSeries combine_ii_a ratio_small sqrt_log_sq_le)

/-- LEAF: The singular series for even integers is bounded below by a constant times `m/φ(m)`.
This is P0082 page 362 case i, Montgomery and Vaughan 1975 section 6. -/
theorem leaf_F10454_singular_series_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ m : ℤ, 1 ≤ m → Even m →
      c₀ * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) ≤ singSeries m := by
  sorry

/-- LEAF: A real zero `β < 1` of the L-function of a real nonprincipal primitive
Dirichlet character satisfies `1 - β ≥ c₃ / (√r (log r)²)` for an absolute constant `c₃ > 0`.
This is P0082 page 358 display 10, Davenport chapter 14. -/
theorem leaf_F10454_landau_real_zero_bound :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
      χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → β < 1 → χ.LFunction β = 0 →
        c₃ / (Real.sqrt r * Real.log r ^ 2) ≤ 1 - β := by
  sorry

/-- LEAF: Montgomery-Vaughan Lemma 3 specialized to even `m` coprime to the exceptional
conductor `r`. The major arc integral `R₁` at `m` satisfies
`|R₁.re - m 𝔖(m)| ≤ C X divisorError + C X (m/φ(m)) (r/φ(r)²) + C X (m/φ(m)) (1-β) e^{-c₂/θ} log X`
with `θ = 6δ < 6/100`. This is P0082 page 358 Lemma 3 with displays 12-15 absorbed. -/
theorem leaf_F10454_mv_estimate_coprime :
    ∀ a : ℝ, 0 < a → ∃ C c₂ : ℝ, 0 < C ∧ 0 < c₂ ∧ ∃ P₀ : ℝ,
      ∀ θ : ℝ, 0 < θ → θ < 6 / 100 → ∀ X : ℝ, 0 < X → P₀ ≤ X ^ θ →
      ∀ r : ℕ, 1 ≤ r → r ≠ 1 → (r : ℝ) ≤ X ^ θ →
        SelectedRealZero a (X ^ θ) r →
      ∀ (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → 1 - a / Real.log (X ^ θ) ≤ β → β < 1 →
        χ.LFunction β = 0 →
      ∀ m : ℤ, 1 ≤ m → (m : ℝ) ≤ X → Even m → Int.gcd m r = 1 →
        |(R1 (X ^ θ) X m).re - m * singSeries m| ≤
          C * X * divisorError r (X ^ θ) m +
          C * X * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) * ((r : ℝ) / (r.totient : ℝ) ^ 2) +
          C * X * ((m.toNat : ℝ) / (m.toNat.totient : ℝ)) * (1 - β) *
            Real.exp (-(c₂ / θ)) * Real.log (X ^ θ) := by
  sorry

/-- LEAF: For a selected conductor `r` with parameter `a`, if `r` is sufficiently large
then `r / φ(r)² ≤ ε`. The threshold depends on `ε` and the constant from the Landau bound.
This is the arithmetic step of `ratio_small` specialized to the selected zero region. -/
theorem leaf_F10454_ratio_bound_selected :
    ∀ (a : ℝ) (ha : 0 < a) (c₃ : ℝ) (hc₃ : 0 < c₃) (ε : ℝ) (hε : 0 < ε),
      ∃ R : ℕ, ∀ (r : ℕ) (_ : NeZero r) (χ : DirichletCharacter ℂ r) (β : ℝ),
        χ.IsPrimitive → χ ^ 2 = 1 → χ ≠ 1 → β < 1 → χ.LFunction β = 0 →
        c₃ / (Real.sqrt r * Real.log r ^ 2) ≤ 1 - β →
        1 - a / Real.log (F 1 r) ≤ β →
        R ≤ r →
        (r : ℝ) / (r.totient : ℝ) ^ 2 ≤ ε := by
  sorry

/-- LEAF: For sufficiently small `δ > 0`, the exponential factor satisfies
`exp(-c₂ / (6δ)) ≤ 6δ / c₂`. This is the elementary estimate used to control the
exceptional zero contribution when `δ` is below the threshold. -/
theorem leaf_F10454_exponential_decay :
    ∀ (c₂ : ℝ) (hc₂ : 0 < c₂),
      ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₁ →
        Real.exp (-(c₂ / (6 * δ))) ≤ 6 * δ / c₂ := by
  sorry

/-- LEAF: For `n` in the floor window `window γ N`, the frequency `ν_n` satisfies
`ν_n > F γ N / 2`. This follows directly from the definition of the window. -/
theorem leaf_F10454_window_lower_bound :
    ∀ (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2) (N : ℕ) (n : ℕ),
      n ∈ window γ N → (nu γ n : ℝ) > F γ N / 2 := by
  sorry

/-- Assembly of `leaf_coprime_even_err`: the singular series lower bound, Landau real
zero bound, and Montgomery-Vaughan estimate supply the main term and error terms;
the ratio bound and exponential decay make the errors small for small `δ` and large `N`;
the window bound gives `m > X/2`; the arithmetic combination `combine_ii_a` yields the
final inequality with the divisor error term. -/
theorem leaf_coprime_even_err_F10454 (γ : ℝ) (h1 : 1 < γ) (h2 : γ < 3 / 2)
    (a : ℝ) (ha : 0 < a) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
        ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ F γ N ^ (6 * δ) →
            SelectedRealZero a (F γ N ^ (6 * δ)) r →
            ∀ n ∈ window γ N, Even (nu γ n) →
              ((nu γ n : ℤ) : ℝ) ≤ F γ N →
              r ≠ 1 → Int.gcd (nu γ n) r = 1 →
                c * F γ N ≤
                  (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re +
                    A * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n) := by
  -- Obtain the constants from the three main analytic hypotheses
  obtain ⟨c₀, hc₀, hSing⟩ := leaf_F10454_singular_series_lower_bound
  obtain ⟨c₃, hc₃, hLand⟩ := leaf_F10454_landau_real_zero_bound
  obtain ⟨C, c₂, hC, hc₂, P₀, hMV⟩ := leaf_F10454_mv_estimate_coprime a ha
  -- Obtain the exponential decay threshold δ₁
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := leaf_F10454_exponential_decay c₂ hc₂
  -- Choose δ₀ as the minimum of all required bounds
  have h₁ : 0 < c₀ * c₂ / (48 * C * a) := by positivity
  have h₂ : 0 < (1 : ℝ) / 100 := by norm_num
  have h₃ : 0 < min (1 / 100 : ℝ) (min (c₀ * c₂ / (48 * C * a)) δ₁) := by
    exact lt_min (by norm_num) (lt_min (by positivity) hδ₁_pos)
  use min (1 / 100 : ℝ) (min (c₀ * c₂ / (48 * C * a)) δ₁)
  constructor
  · exact h₃
  intro δ hδ hδs
  have hδ₁ : δ < 1 / 100 := by
    calc δ < min (1 / 100 : ℝ) (min (c₀ * c₂ / (48 * C * a)) δ₁) := hδs
      _ ≤ 1 / 100 := by apply min_le_left
  have hδ₂ : δ < c₀ * c₂ / (48 * C * a) := by
    calc δ < min (1 / 100 : ℝ) (min (c₀ * c₂ / (48 * C * a)) δ₁) := hδs
      _ ≤ min (c₀ * c₂ / (48 * C * a)) δ₁ := by apply min_le_right
      _ ≤ c₀ * c₂ / (48 * C * a) := by apply min_le_left
  have hδ₃ : δ < δ₁ := by
    calc δ < min (1 / 100 : ℝ) (min (c₀ * c₂ / (48 * C * a)) δ₁) := hδs
      _ ≤ min (c₀ * c₂ / (48 * C * a)) δ₁ := by apply min_le_right
      _ ≤ δ₁ := by apply min_le_right
  -- Use κ₀ = 1 as in the reference proof
  use 1
  constructor
  · norm_num
  intro κ hκ hκs
  -- Choose c = c₀/4 and A = C
  use c₀ / 4, C
  constructor
  · linarith
  constructor
  · linarith
  -- Choose ε for the ratio bound
  have hε : 0 < c₀ / (8 * C) := by positivity
  -- The actual N₀ choice uses the tendsto arguments from the reference proof
  have hlog : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hF : Tendsto (fun N : ℕ => F γ N) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by linarith : 0 < γ)).comp hlog)
  have hP : Tendsto (fun N : ℕ => F γ N ^ (6 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 6 * δ)).comp hF
  set L : ℝ := a * (2401 / (c₀ / (8 * C)) ^ 4) / c₃ with hLdef
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (hP.eventually_ge_atTop (max P₀ (max 2 (Real.exp L))))
  use N₀
  intro N hN r hr hrP hsel n hn heven hm hr1 hgcd
  have hPge := hN₀ N hN
  simp only [max_le_iff] at hPge
  obtain ⟨hP0, hP2, hPL⟩ := hPge
  have hX : 0 < F γ N := Real.exp_pos _
  have hlogPpos : 0 < Real.log (F γ N ^ (6 * δ)) := Real.log_pos (by linarith)
  have hlogPL : L ≤ Real.log (F γ N ^ (6 * δ)) := by
    rw [← Real.log_exp L]; exact Real.log_le_log (Real.exp_pos _) hPL
  -- Case split on the selected zero condition
  rcases id hsel with ⟨h1', _⟩ | ⟨hrz, χ, β, hχ, hχ2, hχne, _, hβlo, hβone, hβzero, _⟩
  · exfalso
    exact absurd h1' hr1
  -- Use the window lower bound
  have hwin : F γ N / 2 < (nu γ n : ℝ) := by
    have hwin' : (nu γ n : ℝ) > F γ N / 2 := leaf_F10454_window_lower_bound γ h1 h2 N n hn
    linarith
  -- Set up the MV estimate
  have hmR : F γ N / 2 < ((nu γ n : ℤ) : ℝ) := by exact_mod_cast hwin
  have hm1 : (1 : ℤ) ≤ nu γ n := by
    have : (0 : ℝ) < ((nu γ n : ℤ) : ℝ) := by linarith
    have : (0 : ℤ) < nu γ n := by exact_mod_cast this
    omega
  have hbound := hMV (6 * δ) (by positivity) (by linarith) (F γ N) hX hP0 r hr hr1 hrP hsel
    hrz χ β hχ hχ2 hχne hβlo hβone hβzero (nu γ n) hm1 hm heven hgcd
  -- Main term lower bound from singular series
  set m : ℤ := nu γ n with hmdef
  set M : ℝ := (m.toNat : ℝ) / (m.toNat.totient : ℝ) with hMdef
  have hmt : 1 ≤ m.toNat := by omega
  have hφm : 0 < (m.toNat.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hM1 : 1 ≤ M := by
    rw [hMdef, one_le_div hφm]; exact_mod_cast Nat.totient_le _
  have hM0 : 0 ≤ M := by linarith
  -- Singular series bound
  have hS := hSing m hm1 heven
  have hmS : c₀ * F γ N * M / 2 ≤ (m : ℝ) * singSeries m := by
    have h0 : 0 ≤ c₀ * M := by positivity
    have hA : (m : ℝ) * (c₀ * M) ≤ (m : ℝ) * singSeries m :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    nlinarith
  -- Ratio bound: r / φ(r)² ≤ c₀ / (8C)
  have hr2 : 2 ≤ r := by
    by_contra h
    have h' : r ≤ 1 := by omega
    have h'' : r = 1 := by omega
    contradiction
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hland := hLand r hrz χ β hχ hχ2 hχne hβone hβzero
  have hden : 0 < Real.sqrt r * Real.log r ^ 2 := by
    have : 0 < Real.log r := Real.log_pos (by exact_mod_cast (show 1 < r by omega))
    positivity
  have hβa : (1 - β) * Real.log (F γ N ^ (6 * δ)) ≤ a := by
    have : 1 - β ≤ a / Real.log (F γ N ^ (6 * δ)) := by linarith
    exact (le_div_iff₀ hlogPpos).mp this
  have hr3 : 2401 / (c₀ / (8 * C)) ^ 4 ≤ (r : ℝ) ^ 3 := by
    have hsl := sqrt_log_sq_le r hrR
    have hq : c₃ / (r : ℝ) ^ 3 ≤ c₃ / (Real.sqrt r * Real.log r ^ 2) :=
      div_le_div_of_nonneg_left hc₃.le hden hsl
    have hq2 : c₃ / (r : ℝ) ^ 3 * Real.log (F γ N ^ (6 * δ)) ≤ a := by
      have := mul_le_mul_of_nonneg_right (hq.trans hland) hlogPpos.le
      linarith
    have hr3pos : 0 < (r : ℝ) ^ 3 := by positivity
    have hq3 : c₃ * Real.log (F γ N ^ (6 * δ)) ≤ a * (r : ℝ) ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr3pos] at hq2; exact hq2
    have hq4 : c₃ * L ≤ a * (r : ℝ) ^ 3 := by
      le_trans (mul_le_mul_of_nonneg_left hlogPL hc₃.le) hq3
    have hcL : c₃ * L = a * (2401 / (c₀ / (8 * C)) ^ 4) := by
      rw [hLdef]; field_simp
    rw [hcL] at hq4
    exact le_of_mul_le_mul_left hq4 ha
  have hρ := ratio_small r hr2 _ hε hr3
  have hCX : 0 ≤ C * F γ N * M := by positivity
  have hE2 : C * F γ N * M * ((r : ℝ) / (r.totient : ℝ) ^ 2) ≤ F γ N * M * c₀ / 8 := by
    have := mul_le_mul_of_nonneg_left hρ hCX
    have he : C * F γ N * M * (c₀ / (8 * C)) = F γ N * M * c₀ / 8 := by
      field_simp
    linarith
  -- Exponential decay bound using the LEAF lemma
  have hexp : Real.exp (-(c₂ / (6 * δ))) ≤ 6 * δ / c₂ := by
    exact hδ₁ δ hδ hδ₃
  have h1β : 0 ≤ 1 - β := by linarith
  have hE3 : C * F γ N * M * (1 - β) * Real.exp (-(c₂ / (6 * δ))) *
      Real.log (F γ N ^ (6 * δ)) ≤ F γ N * M * c₀ / 8 := by
    have hre : C * F γ N * M * (1 - β) * Real.exp (-(c₂ / (6 * δ))) *
        Real.log (F γ N ^ (6 * δ)) = C * F γ N * M *
          (((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-(c₂ / (6 * δ)))) := by ring
    have hprod : ((1 - β) * Real.log (F γ N ^ (6 * δ))) * Real.exp (-(c₂ / (6 * δ))) ≤
        a * (6 * δ / c₂) :=
      mul_le_mul hβa hexp (Real.exp_pos _).le ha.le
    have hsmall : C * (a * (6 * δ / c₂)) ≤ c₀ / 8 := by
      have h48 : δ * (48 * C * a) < c₀ * c₂ := (lt_div_iff₀ (by positivity)).mp hδ₂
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
  -- Apply the arithmetic combination lemma
  have hb' : |(R1 (F γ N ^ (6 * δ)) (F γ N) m).re - m * singSeries m| ≤
      C * F γ N * divisorError r (F γ N ^ (6 * δ)) m +
        C * F γ N * M * ((r : ℝ) / (r.totient : ℝ) ^ 2) +
        C * F γ N * M * (1 - β) * Real.exp (-(c₂ / (6 * δ))) *
          Real.log (F γ N ^ (6 * δ)) := hbound
  have hfinal : c₀ / 4 * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) m).re + C * F γ N * divisorError r (F γ N ^ (6 * δ)) m := by
    have h_comb := combine_ii_a c₀ C (F γ N) M _ _ _ _ _ hc₀ hX.le hM1 hb' hmS hE2 hE3
    simpa [hmdef] using h_comb
  -- Convert to the target statement
  have hXpos : 0 < F γ N := Real.exp_pos _
  have h₁ : (c₀ / 4 : ℝ) * F γ N ≤ (R1 (F γ N ^ (6 * δ)) (F γ N) (nu γ n)).re + C * F γ N * divisorError r (F γ N ^ (6 * δ)) (nu γ n) := by
    simpa [hmdef] using hfinal
  linarith

end LeanLab.ExceptionalSet.UpJ200.Decomp559b

#print axioms LeanLab.ExceptionalSet.UpJ200.Decomp559b.leaf_coprime_even_err_F10454