/-
Split of the HARD LEAF `leaf_wu_R2_small_conductor`, Split118WuR2.lean, J. Wu, Quart. J. Math.
Oxford 44 (1993), 109 to 128, page 118, relations 3.5 and 3.6. ROUTE BURST burst-20261210,
session S1, KEEP GOING on target Cai2002, part p11 of claude/Cai2002-S1-b1210.

* LEAF `leaf_wu_R2_coprime_removal`, class EASY to MEDIUM: relation 3.5, dropping (n, m) = 1
  from E_m changes it by at most L times 2 log^2 (2 x).
* LEAF `leaf_wu_R2_small_unrestricted`, class HARD, a CITED wall, Wu Lemma 2.5: the small
  conductor sum with the unrestricted inner sum, relation 3.6.
* LEAF `leaf_wu_R2_small_removal_budget`, class EASY: the total cost of 3.5 over f at most
  log x ^ r and primitive chi, at most K y / log x ^ (A + 1).
* PROVED `wu_R2_small_conductor_of_parts`: the exact statement of `leaf_wu_R2_small_conductor`.

Part p12: `leaf_wu_R2_small_removal_budget` PROVED, statement unchanged.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- LEAF: Wu 1993 page 118, relation 3.5. The n with (n, m) > 1 and Lambda(n) nonzero are the
powers p^k of the primes p | m; with z < l n at most z + h at most 2 x there are at most
log (2 x) / log p of them for each p, each of weight log p, so at most omega(m) log (2 x), at
most 2 log^2 (2 x) for m at most x; each l has |g(l) chi(l)| at most 1. For large x, since m is at
most Q at most x. Class EASY to MEDIUM. -/
theorem leaf_wu_R2_coprime_removal :
    ∀ θ B : ℝ, 3 / 5 ≤ θ → θ ≤ 1 → 0 < B → ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ (g : ℕ → ℝ), (∀ n, |g n| ≤ 1) → ∀ (L m f : ℕ) (χ : DirichletCharacter ℂ f) (z h : ℝ),
        1 ≤ m → (m : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B → 0 ≤ h → h ≤ x ^ θ →
        x / 2 < z → z ≤ x →
        ‖wuEm g L m χ z h -
          ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m), (g l : ℂ) * χ (l : ZMod f) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          (L : ℝ) * (2 * log (2 * x) ^ 2) := by
  sorry

open Classical in
/-- LEAF: Wu 1993 page 118, relation 3.6 by Lemma 2.5: for primitive chi of conductor f at most
log x ^ r the sums over n of Lambda(n) chi(n) in (z/l, (z + h)/l] are O((h/l) exp(-c sqrt(log)))
plus a power saving, since l at most x^((5 theta - 3)/2 - epsilon) gives y/l at least
(x/l)^((3 + epsilon)/5); Cauchy Schwarz on g. For every choice of m, h, z. Every r and B.
Class HARD, a CITED wall: Wu Lemma 2.5, with Siegel's theorem behind it. -/
theorem leaf_wu_R2_small_unrestricted :
    ∀ θ ε A B r : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B → 0 < r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                  (g l : ℂ) * χ (l : ZMod f) *
                  ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                      Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * x ^ θ / log x ^ (A + 1) := by
  sorry

/-- The number of characters mod f in a filter is at most phi(f). -/
theorem wu_prim_card_le (f : ℕ) (hf : 1 ≤ f) (P : DirichletCharacter ℂ f → Prop) [DecidablePred P] :
    (((univ : Finset (DirichletCharacter ℂ f)).filter P).card : ℝ) ≤ f.totient := by
  have : NeZero f := ⟨by omega⟩
  have h1 := Finset.card_filter_le (univ : Finset (DirichletCharacter ℂ f)) P
  have h2 : (univ : Finset (DirichletCharacter ℂ f)).card = f.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ f
  exact_mod_cast h2 ▸ h1

open Classical in
/-- Proved here, formerly a LEAF: the cost of relation 3.5 summed, Wu 1993 page 118: at most log x ^ r conductors, at
most phi(f) primitive characters mod f, each costing L 2 log^2 (2 x), L at most
x^((5 theta - 3)/2 - epsilon), a power below x^theta for theta at most 1. Class EASY. -/
theorem leaf_wu_R2_small_removal_budget :
    ∀ θ ε A B r : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B → 0 < r →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
        ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
            1 / (f.totient : ℝ) *
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) * (2 * log (2 * x) ^ 2) ≤
          K * x ^ θ / log x ^ (A + 1) := by
  intro θ ε A B r hε hθ hθ1 hA hB hr
  have hev := (isLittleO_log_rpow_rpow_atTop (r + A + 3) hε).bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨8, by norm_num, max x1 3, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog0 : 0 < log x := by linarith
  have hkey : log x ^ (r + A + 3) ≤ x ^ ε := by
    have := hx1 x ((le_max_left _ _).trans hx)
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hlog0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at this
  set Lr := ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) with hLr
  set c : ℝ := Lr * (2 * log (2 * x) ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  set F := (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r)
    with hF
  have hterm : ∀ f ∈ F, 1 / (f.totient : ℝ) *
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), c ≤ c := by
    intro f hf
    have hf1 : 1 ≤ f := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hf).1).1; omega
    have hφ : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr hf1
    rw [Finset.sum_const, nsmul_eq_mul]
    have := wu_prim_card_le f hf1 (fun χ => χ.IsPrimitive)
    rw [one_div, ← mul_assoc]
    have hinv : (f.totient : ℝ)⁻¹ *
        (((univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive)).card : ℝ) ≤ 1 := by
      rw [inv_mul_le_iff₀ hφ, mul_one]; exact this
    calc _ ≤ 1 * c := mul_le_mul_of_nonneg_right hinv hc0
      _ = c := one_mul c
  have hcard : (F.card : ℝ) ≤ log x ^ r := by
    have hsub : F ⊆ Icc 1 ⌊log x ^ r⌋₊ := by
      intro f hf
      rw [hF, Finset.mem_filter, Finset.mem_Icc] at hf
      exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_floor hf.2⟩
    have h1 : F.card ≤ ⌊log x ^ r⌋₊ := by simpa using Finset.card_le_card hsub
    calc (F.card : ℝ) ≤ (⌊log x ^ r⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ log x ^ r := Nat.floor_le (by positivity)
  have hL : Lr ≤ x ^ θ / x ^ ε := by
    rw [← Real.rpow_sub hx0]
    calc Lr ≤ x ^ ((5 * θ - 3) / 2 - ε) := Nat.floor_le (by positivity)
      _ ≤ x ^ (θ - ε) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlog2 : log (2 * x) ≤ 2 * log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlog2' : log (2 * x) ^ 2 ≤ 4 * log x ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have h0 : 0 ≤ log (2 * x) := Real.log_nonneg (by linarith)
    nlinarith [hlog2, h0]
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 ε
  have hpowA : log x ^ (A + 1) * log x ^ r * log x ^ (2 : ℝ) = log x ^ (r + A + 3) := by
    rw [← Real.rpow_add hlog0, ← Real.rpow_add hlog0]; ring_nf
  have hLA : 0 < log x ^ (A + 1) := Real.rpow_pos_of_pos hlog0 _
  calc ∑ f ∈ F, 1 / (f.totient : ℝ) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), c
      ≤ ∑ f ∈ F, c := Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ log x ^ r * ((x ^ θ / x ^ ε) * (2 * (4 * log x ^ (2 : ℝ)))) := by
        apply mul_le_mul hcard _ hc0 (by positivity)
        apply mul_le_mul hL (by linarith) (by positivity) (by positivity)
    _ ≤ 8 * x ^ θ / log x ^ (A + 1) := by
        rw [le_div_iff₀ hLA]
        have e : log x ^ r * (x ^ θ / x ^ ε * (2 * (4 * log x ^ (2 : ℝ)))) * log x ^ (A + 1) =
            8 * x ^ θ * (log x ^ (r + A + 3) / x ^ ε) := by
          rw [← hpowA]; field_simp; ring
        rw [e]
        have : log x ^ (r + A + 3) / x ^ ε ≤ 1 := by rw [div_le_one hxe]; exact hkey
        have h8 : 0 ≤ 8 * x ^ θ := by positivity
        nlinarith

open Classical in
/-- The exact statement of `leaf_wu_R2_small_conductor` from the three LEAFs of this file. -/
theorem wu_R2_small_conductor_of_parts : type_of% leaf_wu_R2_small_conductor := by
  intro θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_wu_R2_small_unrestricted θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨K2, hK2, x2, H2⟩ := leaf_wu_R2_small_removal_budget θ ε A B r hε hθ hθ1 hA hB hr
  obtain ⟨x3, H3⟩ := leaf_wu_R2_coprime_removal θ B (by linarith) hθ1 hB
  refine ⟨K1 + K2, by positivity, max x1 (max x2 x3), fun x hx g hg M H Z hMHZ => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg M H Z hMHZ
  have e2 := H2 x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
  have hx3 : x3 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  set Lr := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLr
  set c : ℝ := (Lr : ℝ) * (2 * log (2 * x) ^ 2) with hc
  have hpt : ∀ f (χ : DirichletCharacter ℂ f),
      ‖wuEm g Lr (M f χ) χ (Z f χ) (H f χ)‖ ≤
        ‖∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ + c := by
    intro f χ
    obtain ⟨hm1, hmQ, hh0, hh, hz1, hz2⟩ := hMHZ f χ
    have := H3 x hx3 g hg Lr (M f χ) f χ (Z f χ) (H f χ) hm1 hmQ hh0 hh hz1 hz2
    have t := norm_sub_norm_le (wuEm g Lr (M f χ) χ (Z f χ) (H f χ))
      (∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f))
    linarith
  calc _ ≤ ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊).filter
          (fun (f : ℕ) => (f : ℝ) ≤ log x ^ r),
        (1 / (f.totient : ℝ) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖∑ l ∈ (Icc 1 Lr).filter (fun l => l.Coprime (M f χ)),
              (g l : ℂ) * χ (l : ZMod f) *
              ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                  Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
         1 / (f.totient : ℝ) *
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), c) := by
        refine Finset.sum_le_sum (fun f _ => ?_)
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => hpt f χ)) (by positivity)
    _ = _ := Finset.sum_add_distrib
    _ ≤ K1 * x ^ θ / log x ^ (A + 1) + K2 * x ^ θ / log x ^ (A + 1) := add_le_add e1 e2
    _ = (K1 + K2) * x ^ θ / log x ^ (A + 1) := by ring

#print axioms wu_prim_card_le
#print axioms leaf_wu_R2_small_removal_budget
#print axioms wu_R2_small_conductor_of_parts

end LeanLab.Cai2002
