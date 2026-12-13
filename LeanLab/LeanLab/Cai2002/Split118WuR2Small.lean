/-
Split of the HARD LEAF `leaf_wu_R2_small_conductor`, Split118WuR2.lean, J. Wu, Quart. J. Math.
Oxford 44 (1993), 109 to 128, page 118, relations 3.5 and 3.6. ROUTE BURST burst-20261210,
session S1, KEEP GOING on target Cai2002, part p11 of claude/Cai2002-S1-b1210.

* `leaf_wu_R2_coprime_removal`, formerly a LEAF of class EASY to MEDIUM, relation 3.5, dropping
  (n, m) = 1 from E_m changes it by at most L times 2 log^2 (2 x): PROVED in burst-20261211,
  session S2, statement unchanged, with helpers `wu_nonCoprime_vm_sum`, `wu_two_pow_card_le`,
  `wu_card_le_two_log`, `wu_ite_aux`.
* LEAF `leaf_wu_R2_small_unrestricted`, class HARD, a CITED wall, Wu Lemma 2.5: the small
  conductor sum with the unrestricted inner sum, relation 3.6.
* LEAF `leaf_wu_R2_small_removal_budget`, class EASY: the total cost of 3.5 over f at most
  log x ^ r and primitive chi, at most K y / log x ^ (A + 1).
* PROVED `wu_R2_small_conductor_of_parts`: the exact statement of `leaf_wu_R2_small_conductor`.

Part p12: `leaf_wu_R2_small_removal_budget` PROVED, statement unchanged.
Burst-20261211 S2: `leaf_wu_R2_coprime_removal` PROVED, statement unchanged.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- von Mangoldt mass of n at most N with (n, m) > 1 is at most omega(m) log R, for N at most R. -/
theorem wu_nonCoprime_vm_sum (m N : ℕ) (hm : 1 ≤ m) (R : ℝ) (hR : 1 ≤ R) (hN : (N : ℝ) ≤ R) :
    ∑ n ∈ (range (N + 1)).filter (fun n => ¬ n.Coprime m),
        (ArithmeticFunction.vonMangoldt n : ℝ) ≤ (m.primeFactors.card : ℝ) * Real.log R := by
  classical
  set T := (range (N + 1)).filter (fun n => ¬ n.Coprime m) with hT
  set S := m.primeFactors.sigma (fun p => Icc 1 (Nat.log p N)) with hS
  have hsub : T.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0) ⊆
      S.image (fun pk : (_ : ℕ) × ℕ => pk.1 ^ pk.2) := by
    intro n hn
    rw [Finset.mem_filter, hT, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨⟨hnN, hnc⟩, hvm⟩ := hn
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hvm
    obtain ⟨p, k, hp0, hk, rfl⟩ := hpp
    have hp : p.Prime := Nat.prime_iff.mpr hp0
    have hpm : p ∈ m.primeFactors := by
      rw [Nat.mem_primeFactors]
      refine ⟨hp, ?_, by omega⟩
      by_contra hpd
      apply hnc
      exact (Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd))
    rw [Finset.mem_image]
    refine ⟨⟨p, k⟩, ?_, rfl⟩
    rw [hS, Finset.mem_sigma]
    refine ⟨hpm, Finset.mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hp.one_lt (Nat.le_of_lt_succ hnN)⟩⟩
  have hnn : ∀ n : ℕ, 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := fun n =>
    ArithmeticFunction.vonMangoldt_nonneg
  calc ∑ n ∈ T, (ArithmeticFunction.vonMangoldt n : ℝ)
      = ∑ n ∈ T.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0),
          (ArithmeticFunction.vonMangoldt n : ℝ) := by
        rw [Finset.sum_filter_ne_zero]
    _ ≤ ∑ n ∈ S.image (fun pk : (_ : ℕ) × ℕ => pk.1 ^ pk.2),
          (ArithmeticFunction.vonMangoldt n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnn i)
    _ ≤ ∑ pk ∈ S, (ArithmeticFunction.vonMangoldt (pk.1 ^ pk.2) : ℝ) :=
        Finset.sum_image_le_of_nonneg (fun u _ => hnn u)
    _ = ∑ p ∈ m.primeFactors, ∑ k ∈ Icc 1 (Nat.log p N), (Real.log p) := by
        rw [hS, Finset.sum_sigma]
        refine Finset.sum_congr rfl (fun p hp => Finset.sum_congr rfl (fun k hk => ?_))
        have hp' := Nat.prime_of_mem_primeFactors hp
        rw [ArithmeticFunction.vonMangoldt_apply_pow (show k ≠ 0 by have := (Finset.mem_Icc.mp hk).1; omega),
          ArithmeticFunction.vonMangoldt_apply_prime hp']
    _ ≤ ∑ p ∈ m.primeFactors, Real.log R := by
        refine Finset.sum_le_sum (fun p hp => ?_)
        have hp' := Nat.prime_of_mem_primeFactors hp
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp only [add_tsub_cancel_right]
        rcases Nat.eq_zero_or_pos (Nat.log p N) with h0 | h0
        · rw [h0]; simp; exact Real.log_nonneg hR
        · have hN0 : N ≠ 0 := by
            rintro rfl; simp at h0
          have h1 : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p hN0
          have h2 : ((p : ℝ)) ^ Nat.log p N ≤ R := by
            have : ((p ^ Nat.log p N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
            push_cast at this; linarith
          have hpos : (0 : ℝ) < (p : ℝ) ^ Nat.log p N := by
            have := hp'.pos; positivity
          have := Real.log_le_log hpos h2
          rw [Real.log_pow] at this
          linarith
    _ = (m.primeFactors.card : ℝ) * Real.log R := by
        rw [Finset.sum_const, nsmul_eq_mul]



/-- Number of distinct prime factors: 2 ^ omega(m) divides into m. -/
theorem wu_two_pow_card_le (m : ℕ) (hm : 1 ≤ m) : 2 ^ m.primeFactors.card ≤ m := by
  calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ m := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)

/-- omega(m) is at most 2 log R when 1 at most m at most R and 1 at most R: omega(m) log 2 at most log m. -/
theorem wu_card_le_two_log (m : ℕ) (R : ℝ) (hm : 1 ≤ m) (hmR : (m : ℝ) ≤ R) :
    (m.primeFactors.card : ℝ) ≤ 2 * Real.log R := by
  have h1 : ((2 : ℝ)) ^ m.primeFactors.card ≤ (m : ℝ) := by exact_mod_cast wu_two_pow_card_le m hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (m.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log R := by
    have := Real.log_le_log (by positivity) (h1.trans hmR)
    rwa [Real.log_pow] at this
  have h3 := Real.log_two_gt_d9
  have hlogR : 0 ≤ Real.log R := le_trans (by positivity) h2
  have hc : (0 : ℝ) ≤ m.primeFactors.card := by positivity
  nlinarith



theorem wu_ite_aux (P1 P2 Q : Prop) [Decidable P1] [Decidable P2] [Decidable Q] (F : ℂ) :
    (if P1 ∧ P2 ∧ Q then F else 0) - (if P1 ∧ P2 then F else 0) =
      -(if P1 ∧ P2 ∧ ¬ Q then F else 0) := by
  by_cases h1 : P1 <;> by_cases h2 : P2 <;> by_cases h3 : Q <;> simp [h1, h2, h3]

/-- Proved here, formerly a LEAF: Wu 1993 page 118, relation 3.5. The n with (n, m) > 1 and Lambda(n) nonzero are the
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
  intro θ B hθ hθ1 hB
  refine ⟨3, fun x hx g hg L m f χ z h hm1 hmQ hh0 hhx hz1 hz2 => ?_⟩
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogB : 1 ≤ log x ^ B := Real.one_le_rpow hlog1 hB.le
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hxθ : x ^ (θ - 1 / 2) ≤ x := by
    calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = x := Real.rpow_one x
  have hxθ' : x ^ θ ≤ x := by
    calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hθ1
      _ = x := Real.rpow_one x
  have hmx : (m : ℝ) ≤ x := by
    calc (m : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B := hmQ
      _ ≤ x ^ (θ - 1 / 2) := div_le_self (by positivity) hlogB
      _ ≤ x := hxθ
  set N := ⌊z + h⌋₊ with hN
  have hNle : (N : ℝ) ≤ 2 * x := by
    have : (N : ℝ) ≤ z + h := Nat.floor_le (by linarith)
    linarith
  have h2x : 1 ≤ 2 * x := by linarith
  have hlog2x : 0 ≤ log (2 * x) := Real.log_nonneg h2x
  have hvm := wu_nonCoprime_vm_sum m N hm1 (2 * x) h2x hNle
  have hcard := wu_card_le_two_log m (2 * x) hm1 (by linarith)
  set D : ℝ := ∑ n ∈ (range (N + 1)).filter (fun n => ¬ n.Coprime m),
    (ArithmeticFunction.vonMangoldt n : ℝ) with hDdef
  have hD : D ≤ 2 * log (2 * x) ^ 2 := by
    calc D ≤ (m.primeFactors.card : ℝ) * log (2 * x) := hvm
      _ ≤ (2 * log (2 * x)) * log (2 * x) := mul_le_mul_of_nonneg_right hcard hlog2x
      _ = 2 * log (2 * x) ^ 2 := by ring
  have hper : ∀ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
      ‖(g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (N + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime m),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) -
        (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (N + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ D := by
    intro l _
    rw [← mul_sub, norm_mul]
    have ha : ‖(g l : ℂ) * χ (l : ZMod f)‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |g l| * ‖χ (l : ZMod f)‖ ≤ 1 * 1 :=
            mul_le_mul (hg l) (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have key : ∑ n ∈ (range (N + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime m),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) -
          ∑ n ∈ (range (N + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) =
        -∑ n ∈ range (N + 1), if (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ ¬ n.Coprime m)
          then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0 := by
      simp only [Finset.sum_filter]
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun n _ => wu_ite_aux _ _ _ _)
    have hb : ‖∑ n ∈ (range (N + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime m),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) -
          ∑ n ∈ (range (N + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤ D := by
      rw [key, norm_neg]
      refine (norm_sum_le _ _).trans ?_
      rw [hDdef, Finset.sum_filter]
      refine Finset.sum_le_sum (fun n _ => ?_)
      by_cases hc : (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ ¬ n.Coprime m)
      · rw [if_pos hc, if_pos hc.2.2, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc _ ≤ (ArithmeticFunction.vonMangoldt n : ℝ) * 1 :=
              mul_le_mul_of_nonneg_left (DirichletCharacter.norm_le_one χ _)
                ArithmeticFunction.vonMangoldt_nonneg
          _ = _ := mul_one _
      · rw [if_neg hc, norm_zero]
        split_ifs
        · exact le_refl _
        · exact ArithmeticFunction.vonMangoldt_nonneg
    calc _ ≤ 1 * D := mul_le_mul ha hb (norm_nonneg _) zero_le_one
      _ = D := one_mul D
  have hsum : wuEm g L m χ z h - ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
      (g l : ℂ) * χ (l : ZMod f) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) =
      ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime m),
        ((g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (N + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime m),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) -
        (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (N + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)) := by
    unfold wuEm
    rw [← Finset.sum_sub_distrib]
  rw [hsum]
  refine (norm_sum_le _ _).trans ?_
  have h1 := Finset.sum_le_card_nsmul _ _ D hper
  rw [nsmul_eq_mul] at h1
  have hc : (((Icc 1 L).filter (fun l => l.Coprime m)).card : ℝ) ≤ L := by
    have := Finset.card_filter_le (Icc 1 L) (fun l => l.Coprime m)
    simp at this
    exact_mod_cast this
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun n _ => ArithmeticFunction.vonMangoldt_nonneg)
  calc _ ≤ _ := h1
    _ ≤ (L : ℝ) * D := mul_le_mul_of_nonneg_right hc hD0
    _ ≤ (L : ℝ) * (2 * log (2 * x) ^ 2) := mul_le_mul_of_nonneg_left hD (by positivity)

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
#print axioms leaf_wu_R2_coprime_removal
#print axioms leaf_wu_R2_small_removal_budget
#print axioms wu_R2_small_conductor_of_parts

end LeanLab.Cai2002
