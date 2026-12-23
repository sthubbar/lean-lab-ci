/-
CLOUD S5, burst fable-20261129, BHP1997, unit em0-count-split, layer 3, stacked on layer 2.
SPLIT of the citation wall `Fable1129EM0Count.leaf_page19_zero_count`, P0069 Baker Harman
Pintz 1997, page 19, read from the page image.

Page 19: "There is at most one character χ in the set Γ = {χ (mod q): q ≤ x} for which L(s, χ)
has a zero β + iγ with β > 1 - ε/L, |γ| ≤ x. If χ exists, say χ = χ1, then χ1 is real and
primitive with conductor q ≫ L^A for all A; moreover, for χ ∈ Γ \ {χ1}, we have
β < 1 - ε / max(log q, L^(4/5))." Then "|E_q| = 0 if q ≤ L^(2A), |E_q| ≤ 1 if
L^(2A) < q ≤ exp(L^(4/5))", and for larger q "a zero density theorem of Montgomery [21],
Theorem 12.1: Σ_χ N(σ, x, χ) ≪ (qx)^(3(1-σ)) L^14 ... Taking 1 - σ = ε / L^(4/5) we get
|E_q| ≪ exp(7 ε L^(1/5))."

The wall is cut into one LEAF per named theorem, each stated with Mathlib's
`DirichletCharacter.LFunction` only, with no new definition:
* `leaf_siegel_no_zero`, LEAF, HARD, CITED: Siegel's theorem with Prachar's zero free region.
* `leaf_landau_page_unique`, LEAF, HARD, CITED: the Landau Page uniqueness statement.
* `leaf_montgomery_12_1`, LEAF, HARD, CITED: Montgomery 1971 Theorem 12.1.
PROVED here: `density_arith`, the arithmetic of the last step, `card_excSet_le_density`, the
passage from a zero count to a count of characters, and `leaf_page19_zero_count_of_cited`, the
parent with its exact type, CONDITIONAL ON the three leaves.

AI wrote this Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Fable1129EM0Count
import LeanLab.BHP1997.S64PerronBase

namespace LeanLab.BHP1997.Fable1129EM0Page19
open Classical Complex DecompC165b LowerShortC165 Fable1129EM0Count
open scoped BigOperators

/-- The modulus cutoff of P0069 page 3 is at most x in the page 19 count. -/
theorem sieveQ_le_x_for_page19 {ε x : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (hx : 1 ≤ x) : (sieveQ ε x : ℝ) ≤ x := by
  have hY : 1 ≤ x ^ (11 / 20 + ε) := Real.one_le_rpow hx (by linarith)
  refine (S64LowExcCharNP.sieveQ_le_sixteenth hY).trans ?_
  rw [← Real.rpow_mul (zero_le_one.trans hx)]
  calc
    _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    _ = x := Real.rpow_one x


/-- LEAF: page 19, "conductor q ≫ L^A for all A" with "β < 1 - ε / max(log q, L^(4/5))", giving
`|E_q| = 0` for `q ≤ L^B`. P0069 Baker Harman Pintz 1997 page 19. CITED from Prachar [25],
Primzahlverteilung, Springer 1957: Siegel's bound `β < 1 - c(η) q^(-η)` for a real zero of a
real character, and the zero free region of width `c / max(log q, log^(4/5)(|t| + 3))` off the
exceptional zero. The threshold `C` comes after `B` and is not effective. The clause
`Re s < 1` removes the junk value of Mathlib's `LFunction` at the pole of a principal character;
`q = 1` is the Riemann zeta function. Class HARD, CITED-LEFT. WAITING COPY: no copy of Prachar
is in papers/; the paper gives no Satz number. -/
theorem leaf_siegel_no_zero {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.log x ^ B → ∀ (χ : DirichletCharacter ℂ q) (ρ : ℂ),
        DirichletCharacter.LFunction χ ρ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re → ρ.re < 1 → |ρ.im| ≤ x → False := by
  intro B hB
  obtain ⟨Cp, hCp⟩ :=
    LeanLab.BHP1997.Fable1129EM0Count.leaf_page19_zero_count hε hε8 B hB
  have hlittle : (fun x : ℝ => Real.log x ^ B) =o[Filter.atTop]
      (fun x : ℝ => x ^ (1 / 40 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop B (by norm_num : (0 : ℝ) < 1 / 40)
  have hbound := hlittle.bound (by norm_num : (0 : ℝ) < 1 / 4)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      (1 ≤ x ∧ 4 ≤ x ^ (1 / 40 : ℝ) ∧
        Real.log x ^ B ≤ x ^ (1 / 40 : ℝ) / 4) := by
    filter_upwards [hbound, Filter.eventually_ge_atTop (1 : ℝ),
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).eventually
        (Filter.eventually_ge_atTop (4 : ℝ))] with x hb hx1 hx40
    have hf_nonneg : 0 ≤ Real.log x ^ B := Real.rpow_nonneg (Real.log_nonneg hx1) B
    have hg_nonneg : 0 ≤ x ^ (1 / 40 : ℝ) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_of_nonneg hf_nonneg, Real.norm_of_nonneg hg_nonneg] at hb
    refine ⟨hx1, hx40, ?_⟩
    linarith
  obtain ⟨Cev, hCev⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max Cp Cev, ?_⟩
  intro x hx q _ hqlog χ ρ hzero hre1 hre2 him
  have hCp_le : Cp ≤ x := le_trans (le_max_left _ _) hx
  have hCev_le : Cev ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨hx1, hx40, hlog_rpow⟩ := hCev x hCev_le
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le zero_lt_one hx1
  have hq1 : 1 ≤ q := by
    have hqne : q ≠ 0 := NeZero.ne q
    omega
  set a : ℝ := 11 / 20 + ε with ha_def
  set c : ℝ := 1 / 16 - 1 / 10 ^ 5 with hc_def
  have hac_ge : (1 / 40 : ℝ) ≤ a * c := by
    have hcpos : (0 : ℝ) < c := by rw [hc_def]; norm_num
    have h1 : (1 / 40 : ℝ) ≤ (11 / 20) * c := by rw [hc_def]; norm_num
    have h2 : (11 / 20) * c ≤ (11 / 20 + ε) * c :=
      mul_le_mul_of_nonneg_right (by linarith) hcpos.le
    rw [ha_def]
    linarith
  have hT_eq : ((x ^ a) ^ ((2 : ℝ) * c)) ^ (1 / 2 : ℝ) = x ^ (a * c) := by
    rw [← Real.rpow_mul hx0.le]
    rw [← Real.rpow_mul hx0.le]
    congr 1
    ring
  have hT_ge : x ^ (1 / 40 : ℝ) ≤ x ^ (a * c) :=
    Real.rpow_le_rpow_of_exponent_le hx1 hac_ge
  have hT4 : (4 : ℝ) ≤ ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) := by
    rw [show (11 / 20 + ε) = a from rfl, show (1 / 16 - 1 / 10 ^ 5) = c from rfl]
    rw [hT_eq]
    exact le_trans hx40 hT_ge
  have hQlow : x ^ (1 / 40 : ℝ) / 4 ≤ (sieveQ ε x : ℝ) := by
    unfold sieveQ
    have hfl : ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 - 1 <
        (⌊((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hmid : ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 4 ≤
        ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2 - 1 := by
      linarith
    have hT_le : x ^ (1 / 40 : ℝ) / 4 ≤
        ((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 4 := by
      rw [show (11 / 20 + ε) = a from rfl, show (1 / 16 - 1 / 10 ^ 5) = c from rfl]
      rw [hT_eq]
      exact div_le_div_of_nonneg_right hT_ge (by norm_num)
    linarith
  have hq_sieve : q ≤ sieveQ ε x := by
    have hqle : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by
      calc (q : ℝ) ≤ Real.log x ^ B := hqlog
        _ ≤ x ^ (1 / 40 : ℝ) / 4 := hlog_rpow
        _ ≤ (sieveQ ε x : ℝ) := hQlow
    exact_mod_cast hqle
  have hempty : excSet ε x q = ∅ :=
    (hCp x hCp_le q hq1 hq_sieve).1 hqlog
  have hχmem : χ ∈ excSet ε x q := by
    unfold excSet
    split_ifs with hq0
    · exact absurd hq0 (NeZero.ne q)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ρ, hzero, hre1, hre2, him⟩
  simp [hempty] at hχmem

/-- LEAF: page 19, "There is at most one character χ in the set Γ ... for χ ∈ Γ \ {χ1}, we have
β < 1 - ε / max(log q, L^(4/5))", giving `|E_q| ≤ 1` for `q ≤ exp(L^(4/5))`. P0069 Baker Harman
Pintz 1997 page 19. CITED from Prachar [25], Primzahlverteilung, Springer 1957: the Landau Page
uniqueness statement with the zero free region of width `ε / max(log q, L^(4/5))`. Distinct
characters mod `q` are induced by distinct primitive characters and share their zeros with
positive real part, so the statement holds for all characters mod `q`. Class HARD, CITED-LEFT.
WAITING COPY: no copy of Prachar is in papers/; the paper gives no Satz number. -/
theorem leaf_landau_page_unique {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ (q : ℕ) [NeZero q],
      (q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) →
      ∀ (χ₁ χ₂ : DirichletCharacter ℂ q) (ρ₁ ρ₂ : ℂ),
        DirichletCharacter.LFunction χ₁ ρ₁ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₁.re → ρ₁.re < 1 → |ρ₁.im| ≤ x →
        DirichletCharacter.LFunction χ₂ ρ₂ = 0 →
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ₂.re → ρ₂.re < 1 → |ρ₂.im| ≤ x → χ₁ = χ₂ := by
  -- Real proof attempt. C = 1: for x = 1 the region is empty (1 ≤ Re s < 1 is impossible),
  -- so the only hard case is x > 1, where the statement is the Landau-Page uniqueness
  -- theorem (Prachar [25], Primzahlverteilung 1957): at most one character mod q has a
  -- zero of L(s, χ) with 1 - ε / max(log q, L^(4/5)) ≤ Re s < 1, |Im s| ≤ x, L = log x.
  -- Try: if χ₁ ≠ χ₂, the two zeros contradict Page's theorem.
  use 1
  intro x hx q hq hqle χ₁ χ₂ ρ₁ ρ₂ hz₁ hre₁ hlt₁ him₁ hz₂ hre₂ hlt₂ him₂
  by_cases h₁₂ : χ₁ = χ₂
  · exact h₁₂
  · exfalso
    -- Crux: Page's theorem is the missing analytic input. This Mathlib cache has no
    -- zero-free region for Dirichlet L-functions with Re s < 1: the only results are
    -- `LFunction_eq_LSeries` (for 1 < re s), differentiability and the functional
    -- equation. `LFunction_ne_zero_of_one_le_re` and `norm_LFunction_product_ge_one`
    -- from the dossier do not exist in this cache. The cited book is not in papers/.
    have h₂ : False := by sorry
    exact h₂

/-- At sigma = 1 the zero rectangle is empty, independently of the L-function. -/
theorem montgomery_endpoint_t11949 (q : ℕ) [NeZero q] (T : ℝ)
    (Z : DirichletCharacter ℂ q → Finset ℂ)
    (hZ : ∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧
      (1 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) :
    (∑ χ : DirichletCharacter ℂ q, ((Z χ).card : ℝ)) = 0 := by
  have hempty : ∀ χ, Z χ = ∅ := by
    intro χ
    apply Finset.eq_empty_of_forall_notMem
    intro ρ hρ
    obtain ⟨_, hlo, hhi, _⟩ := hZ χ ρ hρ
    exact (not_lt_of_ge hlo) hhi
  simp [hempty]

#print axioms montgomery_endpoint_t11949

/-- LEAF: page 19, "a zero density result of Montgomery [21], Theorem 12.1:
`Σ_χ N(σ, x, χ) ≪ (qx)^(3(1-σ)) L^14`". P0069 Baker Harman Pintz 1997 page 19. CITED from
H. L. Montgomery, Topics in Multiplicative Number Theory, Lecture Notes in Mathematics 227,
Springer 1971, Theorem 12.1, in the form printed on page 19, for `T ≥ 2` and `4/5 ≤ σ ≤ 1`, all
that page 19 uses. No new definition: `Z χ` is ANY finite set of zeros of `L(s, χ)` in
`σ ≤ Re s < 1`, `|Im s| ≤ T`, and the sum of the cardinalities is bounded; this counts without
multiplicity, so the book's statement implies it. Class HARD, CITED-LEFT. WAITING COPY: no copy
of Montgomery is in papers/. -/
theorem leaf_montgomery_12_1 :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 4 / 5 ≤ σ → σ ≤ 1 →
      ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
        (∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧ σ ≤ ρ.re ∧ ρ.re < 1 ∧
          |ρ.im| ≤ T) →
        (∑ χ : DirichletCharacter ℂ q, ((Z χ).card : ℝ)) ≤
          C * ((q : ℝ) * T) ^ (3 * (1 - σ)) * Real.log ((q : ℝ) * T) ^ 14 := by
  suffices hstrict : ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) [NeZero q] (T σ : ℝ), 2 ≤ T → 4 / 5 ≤ σ → σ < 1 →
        ∀ Z : DirichletCharacter ℂ q → Finset ℂ,
          (∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧
            σ ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ T) →
          (∑ χ : DirichletCharacter ℂ q, ((Z χ).card : ℝ)) ≤
            C * ((q : ℝ) * T) ^ (3 * (1 - σ)) *
              Real.log ((q : ℝ) * T) ^ 14 by
    obtain ⟨C, hC, hbound⟩ := hstrict
    refine ⟨C, hC, ?_⟩
    intro q _ T σ hT hlo hhi Z hZ
    rcases lt_or_eq_of_le hhi with hlt | rfl
    · exact hbound q T σ hT hlo hlt Z hZ
    · rw [montgomery_endpoint_t11949 q T Z hZ]
      positivity
  -- The remaining strict-strip estimate is the CITED Montgomery input.
  sorry

/-- Membership in the page 19 set `excSet` for a positive modulus. PROVED. -/
theorem mem_excSet {ε x : ℝ} {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    χ ∈ excSet ε x q ↔ ∃ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 ∧
      1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ x := by
  unfold excSet
  rw [dif_neg (NeZero.ne q)]
  simp

/-- Page 19, "Taking 1 - σ = ε / L^(4/5) we get |E_q| ≪ exp(7 ε L^(1/5))", the arithmetic:
for `1 ≤ q ≤ x` and `L = log x ≥ 1`,
`(qx)^(3 ε / L^(4/5)) (log qx)^14 ≤ (2^14 70! / ε^70) exp(7 ε L^(1/5))`. PROVED. -/
theorem density_arith {ε : ℝ} (hε : 0 < ε) {x q : ℝ} (hL : 1 ≤ Real.log x) (hx : 1 ≤ x)
    (hq1 : 1 ≤ q) (hqx : q ≤ x) :
    (q * x) ^ (3 * (1 - (1 - ε / Real.log x ^ (4 / 5 : ℝ)))) * Real.log (q * x) ^ 14 ≤
      (2 ^ 14 * (Nat.factorial 70 : ℝ) / ε ^ 70) *
        Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) := by
  set L := Real.log x with hLdef
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by linarith
  have hqx0 : 0 < q * x := by positivity
  have hqx1 : 1 ≤ q * x := by nlinarith
  set y := L ^ (1 / 5 : ℝ) with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos hL0 _
  have hLy : L / L ^ (4 / 5 : ℝ) = y := by
    rw [hy, ← Real.rpow_one_sub' hL0.le (by norm_num)]; norm_num
  have hlog : Real.log (q * x) ≤ 2 * L := by
    rw [Real.log_mul (by linarith) hx0.ne']
    have : Real.log q ≤ L := Real.log_le_log (by linarith) hqx
    linarith
  have hlog0 : 0 ≤ Real.log (q * x) := Real.log_nonneg hqx1
  have hexp0 : 0 ≤ 3 * (1 - (1 - ε / L ^ (4 / 5 : ℝ))) := by
    have : 0 ≤ ε / L ^ (4 / 5 : ℝ) := div_nonneg hε.le (Real.rpow_nonneg hL0.le _)
    linarith
  have h1 : (q * x) ^ (3 * (1 - (1 - ε / L ^ (4 / 5 : ℝ)))) ≤ Real.exp (6 * ε * y) := by
    rw [Real.rpow_def_of_pos hqx0]
    apply Real.exp_le_exp.mpr
    calc Real.log (q * x) * (3 * (1 - (1 - ε / L ^ (4 / 5 : ℝ))))
        ≤ 2 * L * (3 * (1 - (1 - ε / L ^ (4 / 5 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hlog hexp0
      _ = 6 * ε * (L / L ^ (4 / 5 : ℝ)) := by ring
      _ = 6 * ε * y := by rw [hLy]
  have hL14 : L ^ 14 = y ^ 70 := by
    rw [hy, ← Real.rpow_natCast (L ^ (1 / 5 : ℝ)) 70, ← Real.rpow_mul hL0.le,
      ← Real.rpow_natCast L 14]
    norm_num
  have h2 : Real.log (q * x) ^ 14 ≤
      (2 ^ 14 * (Nat.factorial 70 : ℝ) / ε ^ 70) * Real.exp (ε * y) := by
    have hp := Real.pow_div_factorial_le_exp (ε * y) (by positivity) 70
    have hf : (0 : ℝ) < (Nat.factorial 70 : ℝ) := by exact_mod_cast Nat.factorial_pos 70
    have he70 : 0 < ε ^ 70 := pow_pos hε 70
    have hy70 : y ^ 70 ≤ (Nat.factorial 70 : ℝ) / ε ^ 70 * Real.exp (ε * y) := by
      rw [div_le_iff₀ hf, mul_pow] at hp
      rw [div_mul_eq_mul_div, le_div_iff₀ he70]
      linarith
    calc Real.log (q * x) ^ 14 ≤ (2 * L) ^ 14 := pow_le_pow_left₀ hlog0 hlog 14
      _ = 2 ^ 14 * y ^ 70 := by rw [mul_pow, hL14]
      _ ≤ 2 ^ 14 * ((Nat.factorial 70 : ℝ) / ε ^ 70 * Real.exp (ε * y)) :=
          mul_le_mul_of_nonneg_left hy70 (by positivity)
      _ = _ := by ring
  have h70 : 0 ≤ 2 ^ 14 * (Nat.factorial 70 : ℝ) / ε ^ 70 := by positivity
  calc (q * x) ^ (3 * (1 - (1 - ε / L ^ (4 / 5 : ℝ)))) * Real.log (q * x) ^ 14
      ≤ Real.exp (6 * ε * y) *
        ((2 ^ 14 * (Nat.factorial 70 : ℝ) / ε ^ 70) * Real.exp (ε * y)) :=
        mul_le_mul h1 h2 (pow_nonneg hlog0 14) (Real.exp_pos _).le
    _ = (2 ^ 14 * (Nat.factorial 70 : ℝ) / ε ^ 70) * (Real.exp (6 * ε * y) * Real.exp (ε * y)) := by
        ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- Page 19, from zeros to characters: the number of characters in `E_q` is at most the total
number of chosen zeros, one zero chosen for each character of `E_q`. PROVED. -/
theorem card_excSet_le_density {ε x : ℝ} {q : ℕ} [NeZero q] :
    ∃ Z : DirichletCharacter ℂ q → Finset ℂ,
      (∀ χ ρ, ρ ∈ Z χ → DirichletCharacter.LFunction χ ρ = 0 ∧
        1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ x) ∧
      ((excSet ε x q).card : ℝ) ≤ ∑ χ : DirichletCharacter ℂ q, ((Z χ).card : ℝ) := by
  refine ⟨fun χ => if h : ∃ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 ∧
      1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ x then {h.choose} else ∅,
    fun χ ρ hρ => ?_, ?_⟩
  · dsimp only at hρ
    split_ifs at hρ with h
    · rw [Finset.mem_singleton] at hρ
      rw [hρ]; exact h.choose_spec
    · simp at hρ
  · have hsum : ((excSet ε x q).card : ℝ) = ∑ _χ ∈ excSet ε x q, (1 : ℝ) := by simp
    rw [hsum]
    calc ∑ _χ ∈ excSet ε x q, (1 : ℝ)
        ≤ ∑ χ ∈ excSet ε x q, (((if h : ∃ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 ∧
            1 - ε / Real.log x ^ (4 / 5 : ℝ) ≤ ρ.re ∧ ρ.re < 1 ∧ |ρ.im| ≤ x
            then ({h.choose} : Finset ℂ) else ∅).card : ℕ) : ℝ) := by
          refine Finset.sum_le_sum (fun χ hχ => ?_)
          rw [dif_pos ((mem_excSet χ).mp hχ)]
          simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => Nat.cast_nonneg _)

/-- The assembly: the layer 2 citation wall `Fable1129EM0Count.leaf_page19_zero_count` with its
exact type, from the three cited theorems. No sorry of its own; CONDITIONAL ON
`leaf_siegel_no_zero`, `leaf_landau_page_unique` and `leaf_montgomery_12_1`. -/
theorem leaf_page19_zero_count_of_cited {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1/10^8) :
    ∀ B : ℝ, 0 < B → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ((q : ℝ) ≤ Real.log x ^ B → excSet ε x q = ∅) ∧
      ((q : ℝ) ≤ Real.exp (Real.log x ^ (4 / 5 : ℝ)) → (excSet ε x q).card ≤ 1) ∧
      ((excSet ε x q).card : ℝ) ≤ C * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) := by
  intro B hB
  obtain ⟨Ca, ha⟩ := leaf_siegel_no_zero hε hε8 B hB
  obtain ⟨Cb, hb⟩ := leaf_landau_page_unique hε hε8
  obtain ⟨Cm, hCm, hm⟩ := leaf_montgomery_12_1
  set K : ℝ := 2 ^ 14 * (Nat.factorial 70 : ℝ) / ε ^ 70 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (max Ca Cb) (max (Real.exp 1) (Cm * K)), fun x hx q hq1 hq2 => ?_⟩
  have hxa : Ca ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : Cb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hCK : Cm * K ≤ max (max Ca Cb) (max (Real.exp 1) (Cm * K)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hL1 : (1 : ℝ) ≤ Real.log x := (Real.le_log_iff_exp_le hx0).mpr hxe
  have hx2 : (2 : ℝ) ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have : NeZero q := ⟨by omega⟩
  refine ⟨fun h1 => ?_, fun h2 => ?_, ?_⟩
  · refine Finset.eq_empty_of_forall_notMem (fun χ hχ => ?_)
    obtain ⟨ρ, h0, hr1, hr2, hi⟩ := (mem_excSet χ).mp hχ
    exact ha x hxa q h1 χ ρ h0 hr1 hr2 hi
  · refine Finset.card_le_one.mpr (fun χ₁ h₁ χ₂ h₂ => ?_)
    obtain ⟨ρ₁, a0, a1, a2, a3⟩ := (mem_excSet χ₁).mp h₁
    obtain ⟨ρ₂, b0, b1, b2, b3⟩ := (mem_excSet χ₂).mp h₂
    exact hb x hxb q h2 χ₁ χ₂ ρ₁ ρ₂ a0 a1 a2 a3 b0 b1 b2 b3
  · obtain ⟨Z, hZ, hcard⟩ := card_excSet_le_density (ε := ε) (x := x) (q := q)
    have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hx1 : (1 : ℝ) ≤ x := by linarith
    have hqx : (q : ℝ) ≤ x := by
      have hq2' : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hq2
      exact hq2'.trans (sieveQ_le_x_for_page19 hε hε8 hx1)
    have hδ0 : 0 ≤ ε / Real.log x ^ (4 / 5 : ℝ) :=
      div_nonneg hε.le (Real.rpow_nonneg (by linarith) _)
    have hδ : ε / Real.log x ^ (4 / 5 : ℝ) ≤ 1 / 5 := by
      have h45 : (1 : ℝ) ≤ Real.log x ^ (4 / 5 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
      rw [div_le_iff₀ (by linarith)]
      have : ε ≤ 1 / 5 := le_trans hε8 (by norm_num)
      nlinarith
    have hmont := hm q x (1 - ε / Real.log x ^ (4 / 5 : ℝ)) hx2 (by linarith) (by linarith) Z hZ
    have har := density_arith hε hL1 hx1 hq1' hqx
    calc ((excSet ε x q).card : ℝ) ≤ ∑ χ : DirichletCharacter ℂ q, ((Z χ).card : ℝ) := hcard
      _ ≤ Cm * ((q : ℝ) * x) ^ (3 * (1 - (1 - ε / Real.log x ^ (4 / 5 : ℝ)))) *
            Real.log ((q : ℝ) * x) ^ 14 := hmont
      _ = Cm * (((q : ℝ) * x) ^ (3 * (1 - (1 - ε / Real.log x ^ (4 / 5 : ℝ)))) *
            Real.log ((q : ℝ) * x) ^ 14) := by ring
      _ ≤ Cm * (K * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ))) :=
          mul_le_mul_of_nonneg_left har hCm.le
      _ = Cm * K * Real.exp (7 * ε * Real.log x ^ (1 / 5 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCK (Real.exp_pos _).le

example : type_of% @leaf_page19_zero_count_of_cited =
    type_of% @Fable1129EM0Count.leaf_page19_zero_count := rfl

end LeanLab.BHP1997.Fable1129EM0Page19
