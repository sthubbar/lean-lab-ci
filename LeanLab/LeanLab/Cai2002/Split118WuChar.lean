/-
Second level split of the cited wall `leaf_split118_wu_thm1_psi_bdd`, Split118WuPsi.lean:
J. Wu, Theoremes generalises de Bombieri-Vinogradov dans les petits intervalles,
Quart. J. Math. Oxford 44 (1993), 109 to 128, Theoreme 1, display 1.5, page 111, for
coefficients g with |g l| at most one. ROUTE BURST burst-20261209, session S4, KEEP GOING
on target Cai2002, branch part p2 of claude/Cai2002-S4-01.

Wu section 3, pages 116 to 117, writes relation 3.1, the character expansion of H, then
R <= R1 + R2 in 3.2, R1 the principal character part and R2 the sum over characters
other than the principal one, and proves R1 << y L^(-A) in 3.3 from the prime number
theorem, the rest of section 3 being the bound of R2. The split here follows 3.1 to 3.3:

* PROVED `wu_display31_pointwise`: the pointwise form of 3.1 and 3.2, for h at least 0, q at
  least one and a coprime to q the absolute value of the sum over l of g(l) H is at most
  1/phi(q) times the absolute value of the principal part plus the norm of the non principal
  part, from orthogonality of the Dirichlet characters, `wu_key_identity`.
* LEAF `leaf_split118_wu_R1_principal`, class MEDIUM: display 3.3, R1 << y L^(-A), for every
  B. The prime number theorem in short intervals for interval length at least
  (z/l)^(7/12 + epsilon), and the trivial bound below, with the sums over q and l.
* LEAF `leaf_split118_wu_R2_nonprincipal`, class HARD: the bound R2 << y L^(-A) for the sum over
  characters other than the principal one, Wu 3.4 to 3.14, the primitive character reduction,
  Lemma 2.5, Heath-Brown's identity, Lemmas 2.6 to 2.8 and Perelli Pintz Salerno. This is the
  cited wall.
* PROVED `wuThm1Psi_of_R1_R2`: `WuSumBound wuPsiH` from the two LEAFs and the identity, the
  same B as R2.

Definitions added, each cited: `wuE0` for E(z, h, l; chi_0) of Wu page 116, and `wuR2Inner`
for the quantity inside the max of R2, page 117, with Mathlib `DirichletCharacter`.
The maxima over a, h, z are written as a bound for every choice at each q, as in
`WuTheorem2Stmt`. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuPsi

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

/-- E(z, h, l; chi_0) of Wu 1993 page 116, relation 3.1, for the principal character chi_0
modulo q: the sum of Lambda(n) over z < l n <= z + h with (n, q) = 1, minus h/l. -/
def wuE0 (z h : ℝ) (q l : ℕ) : ℝ :=
  (∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q),
    (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l

open Classical in
/-- The quantity inside the max of R2 on Wu 1993 page 117, for one modulus q at least one:
the norm of the sum over l at most L with (l, q) = 1 of g(l) times the sum over the Dirichlet
characters chi modulo q other than the principal one of conj(chi(a)) chi(l) E(z, h, l; chi),
E(z, h, l; chi) = sum of Lambda(n) chi(n) over z < l n <= z + h. Zero for q = 0. -/
def wuR2Inner (g : ℕ → ℝ) (L : ℕ) (z h : ℝ) (q a : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    haveI : NeZero q := ⟨hq⟩
    ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) *
      ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
        conj (χ (a : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖

/-- The conjugate of a Dirichlet character value at a unit is the value at the inverse. -/
theorem wu_conj_char_apply_inv (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) {a : ZMod q}
    (ha : IsUnit a) : conj (χ a) = χ a⁻¹ := by
  have h1 : χ a⁻¹ * χ a = 1 := by
    rw [← map_mul, (ZMod.inv_mul_eq_one_of_isUnit ha a).2 rfl, map_one]
  have h2 : χ a ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h1; exact zero_ne_one h1
  have h3 : χ a⁻¹ = (χ a)⁻¹ := eq_inv_of_mul_eq_one_left h1
  rw [h3]
  have := MulChar.star_apply' χ a
  rw [MulChar.inv_apply_eq_inv'] at this
  simpa using this

/-- For h at least 0 and l at least 1, H of Wu page 111 is the von Mangoldt sum over
z < l n <= z + h with l n = a mod q, minus the main term. -/
theorem wuPsiH_eq_filter (z h : ℝ) (q a l : ℕ) (hh : 0 ≤ h) (hl : 1 ≤ l) :
    wuPsiH z h q a l =
      (∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter (fun n => l * n ≡ a [MOD q]),
        (ArithmeticFunction.vonMangoldt n : ℝ)) - (h / l) / (q.totient : ℝ) := by
  unfold wuPsiH wuWSum
  set F1 := (range (⌊z + h⌋₊ + 1)).filter
    (fun n => ((l * n : ℕ) : ℝ) ≤ z + h ∧ l * n ≡ a [MOD q]) with hF1
  set F0 := (range (⌊z⌋₊ + 1)).filter
    (fun n => ((l * n : ℕ) : ℝ) ≤ z ∧ l * n ≡ a [MOD q]) with hF0
  have hsub : F0 ⊆ F1 := by
    intro n hn
    simp only [hF0, hF1, mem_filter, mem_range] at hn ⊢
    obtain ⟨h1, h2, h3⟩ := hn
    refine ⟨?_, h2.trans (by linarith), h3⟩
    have := Nat.floor_le_floor (show z ≤ z + h by linarith)
    omega
  have hset : F1 \ F0 = ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter
        (fun n => l * n ≡ a [MOD q]) := by
    ext n
    rw [Finset.mem_sdiff]
    simp only [hF0, hF1, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨⟨h1, ?_, h2⟩, h3⟩
      by_contra hc
      push Not at hc
      apply h4
      refine ⟨?_, hc, h3⟩
      have hn : (n : ℝ) ≤ ((l * n : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left n hl
      have : n ≤ ⌊z⌋₊ := Nat.le_floor (hn.trans hc)
      omega
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      refine ⟨⟨h1, h3, h4⟩, ?_⟩
      rintro ⟨_, h6, _⟩
      linarith
  have := Finset.sum_sdiff hsub (f := fun n => (ArithmeticFunction.vonMangoldt n : ℝ))
  rw [hset] at this
  linarith

open Classical in
/-- Wu 1993 relation 3.1, page 116, for one l coprime to q: phi(q) times H equals E for the
principal character plus the sum over the non principal characters of conj(chi(a)) chi(l) E.
By orthogonality, Mathlib `DirichletCharacter.sum_char_inv_mul_char_eq`. PROVED. -/
theorem wu_key_identity (z h : ℝ) (q a l : ℕ) [NeZero q] (hh : 0 ≤ h) (ha : a.Coprime q)
    (hl : l.Coprime q) (hl1 : 1 ≤ l) :
    ((q.totient : ℝ) : ℂ) * ((wuPsiH z h q a l : ℝ) : ℂ) = ((wuE0 z h q l : ℝ) : ℂ) +
      ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
        conj (χ (a : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
  have hq0 : (q.totient : ℝ) ≠ 0 := by
    have := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q)); positivity
  have hA := wuPsiH_eq_filter z h q a l hh hl1
  have haU : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have hlU : IsUnit (l : ZMod q) := (ZMod.isUnit_iff_coprime l q).2 hl
  generalize hS : (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) = S at hA ⊢
  have hfull : ∑ χ : DirichletCharacter ℂ q, conj (χ (a : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) =
      ((q.totient : ℝ) : ℂ) *
        ((∑ n ∈ S.filter (fun n => l * n ≡ a [MOD q]),
          (ArithmeticFunction.vonMangoldt n : ℝ) : ℝ) : ℂ) := by
    calc _ = ∑ χ : DirichletCharacter ℂ q, ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (χ (a : ZMod q)⁻¹ * χ ((l * n : ℕ) : ZMod q)) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [wu_conj_char_apply_inv q χ haU, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          push_cast
          rw [map_mul]; ring
      _ = ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) *
            ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * χ ((l * n : ℕ) : ZMod q) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (if (a : ZMod q) = ((l * n : ℕ) : ZMod q) then (q.totient : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ haU]
      _ = _ := by
          rw [Finset.sum_filter, Complex.ofReal_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          by_cases hmod : l * n ≡ a [MOD q]
          · have hz : (a : ZMod q) = ((l * n : ℕ) : ZMod q) :=
              (ZMod.natCast_eq_natCast_iff _ _ _).2 hmod.symm
            rw [if_pos hz, if_pos hmod]
            push_cast
            ring
          · have hz : ¬ (a : ZMod q) = ((l * n : ℕ) : ZMod q) := fun hc =>
              hmod ((ZMod.natCast_eq_natCast_iff _ _ _).1 hc.symm)
            rw [if_neg hz, if_neg hmod]
            simp
  have hprin : conj ((1 : DirichletCharacter ℂ q) (a : ZMod q)) *
        (1 : DirichletCharacter ℂ q) (l : ZMod q) *
        ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)
      = ((∑ n ∈ S.filter (fun n => n.Coprime q),
          (ArithmeticFunction.vonMangoldt n : ℝ) : ℝ) : ℂ) := by
    rw [MulChar.one_apply haU, MulChar.one_apply hlU]
    simp only [map_one, one_mul]
    push_cast
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hc : n.Coprime q
    · have : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).2 hc
      simp [MulChar.one_apply this, hc]
    · have : ¬ IsUnit (n : ZMod q) := fun hu => hc ((ZMod.isUnit_iff_coprime n q).1 hu)
      simp [MulChar.map_nonunit _ this, hc]
  have hsplit : ∑ χ : DirichletCharacter ℂ q, conj (χ (a : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) =
      (conj ((1 : DirichletCharacter ℂ q) (a : ZMod q)) * (1 : DirichletCharacter ℂ q) (l : ZMod q) *
        ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * (1 : DirichletCharacter ℂ q) (n : ZMod q)) +
      ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
        conj (χ (a : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
    have hpt : ∀ χ : DirichletCharacter ℂ q,
        conj (χ (a : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) =
        (if χ = 1 then conj ((1 : DirichletCharacter ℂ q) (a : ZMod q)) *
          (1 : DirichletCharacter ℂ q) (l : ZMod q) *
          ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) *
            (1 : DirichletCharacter ℂ q) (n : ZMod q) else 0) +
        (if χ = 1 then 0 else conj (χ (a : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ S, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
      intro χ
      by_cases hχ : χ = 1
      · subst hχ; simp
      · simp [hχ]
    rw [Finset.sum_congr rfl (fun χ _ => hpt χ), Finset.sum_add_distrib]
    simp
  have hE0 : wuE0 z h q l = (∑ n ∈ S.filter (fun n => n.Coprime q),
      (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l := by
    unfold wuE0
    congr 2
    rw [← hS, Finset.filter_filter]
    refine Finset.filter_congr fun n _ => ?_
    simp only [and_assoc]
  rw [hE0, hA]
  have h2 : ((q.totient : ℝ) : ℂ) * ((((∑ n ∈ S.filter (fun n => l * n ≡ a [MOD q]),
      (ArithmeticFunction.vonMangoldt n : ℝ)) - h / l / (q.totient : ℝ) : ℝ)) : ℂ) =
      ((q.totient : ℝ) : ℂ) * ((∑ n ∈ S.filter (fun n => l * n ≡ a [MOD q]),
          (ArithmeticFunction.vonMangoldt n : ℝ) : ℝ) : ℂ) - ((h / l : ℝ) : ℂ) := by
    push_cast
    have h3 : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hq0
    have h4 : (l : ℂ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
    field_simp
  rw [h2, ← hfull, hsplit, hprin]
  push_cast
  ring

open Classical in
/-- Wu 1993 relations 3.1 and 3.2, pages 116 and 117, in the pointwise form: for h at least 0,
q at least one and a coprime to q, the absolute value of the sum over l, (l, q) = 1, of g(l) H
is at most 1/phi(q) times the absolute value of the g weighted principal part plus the norm
of the non principal part. PROVED from `wu_key_identity` and the triangle inequality. -/
theorem wu_display31_pointwise :
    ∀ (g : ℕ → ℝ) (L : ℕ) (z h : ℝ) (q a : ℕ), 0 ≤ h → 0 < q → a.Coprime q →
      |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuPsiH z h q a l| ≤
        1 / (q.totient : ℝ) *
          (|∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 z h q l| +
            wuR2Inner g L z h q a) := by
  intro g L z h q a hh hq ha
  haveI : NeZero q := ⟨hq.ne'⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq
  unfold wuR2Inner
  rw [dif_neg hq.ne']
  have hcomplex : ((q.totient : ℝ) : ℂ) *
        ((∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuPsiH z h q a l : ℝ) : ℂ) =
      ((∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 z h q l : ℝ) : ℂ) +
      ∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) *
        ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
    rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
    have hk := wu_key_identity z h q a l hh ha hl2 (Finset.mem_Icc.1 hl1).1
    push_cast
    rw [mul_left_comm]
    push_cast at hk
    rw [hk]
    ring
  have hnorm : (q.totient : ℝ) *
      |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuPsiH z h q a l| ≤
      |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuE0 z h q l| +
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) *
        ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := by
    have e : ‖((q.totient : ℝ) : ℂ) *
        ((∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuPsiH z h q a l : ℝ) : ℂ)‖ =
        (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), g l * wuPsiH z h q a l| := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hφ]
    rw [← e, hcomplex]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hφ]
  linarith

/-- LEAF: Wu 1993 display 3.3, page 117: R1(Q, x, y) << y L^(-A), the principal character
part, for every B, with the maxima over h and z written as a bound for every choice. Proof
plan after review: split on h at y / log^(A+3) x, not on l. For smaller h the trivial bound
h/l + 1 integers in the interval; for larger h the prime number theorem in short intervals
of Huxley with a log power saving, valid for every l at most L since h/l is at least
(z/l)^(7/12 + epsilon), the reason for the exponent (5 theta - 3)/2 of L. Class MEDIUM. -/
theorem leaf_split118_wu_R1_principal :
    ∀ θ ε A B : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 0 < B →
      ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (h z : ℕ → ℝ), (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| ≤ K * x ^ θ / log x ^ A := by
  sorry

/-- LEAF: the non principal part R2 of Wu 1993, page 117, bounded by y L^(-A) for a suitable
B: Wu sections 2 and 3, relations 3.4 to 3.14, with the reduction to primitive characters,
Lemma 2.5 for conductors up to L^r, and the hybrid large sieve with Heath-Brown's identity
for larger conductors. Class HARD, a CITED wall. -/
theorem leaf_split118_wu_R2_nonprincipal :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (q.totient : ℝ) *
          wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q (a q) ≤
            K * x ^ θ / log x ^ A := by
  classical
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B, hB, K2, hK2, x2, H2⟩ := leaf_split118_wu_thm1_psi_bdd θ ε A hε hθ hθ1 hA
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_split118_wu_R1_principal θ ε A B hε hθ hθ1 hA hB
  refine ⟨B, hB, K1 + K2, by positivity, max x1 x2, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx1 : x1 ≤ x := (le_max_left _ _).trans hx
  have hx2 : x2 ≤ x := (le_max_right _ _).trans hx
  have e1 := H1 x hx1 g hg h z hh hz
  have e2 := H2 x hx2 g hg a h z ha hh hz
  have hpoint : ∀ (q : ℕ), 1 ≤ q → ∀ (a0 : ℕ), a0.Coprime q →
      1 / (q.totient : ℝ) *
          wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q a0 ≤
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuPsiH (z q) (h q) q a0 l| +
        1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| := by
    intro q hq1 a0 ha0
    have hq0 : q ≠ 0 := by omega
    haveI : NeZero q := ⟨hq0⟩
    have hqpos : 0 < q := by omega
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hqpos
    have hh0 : 0 ≤ h q := (hh q).1
    have hcomplex : ((q.totient : ℝ) : ℂ) *
          ((∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
              g l * wuPsiH (z q) (h q) q a0 l : ℝ) : ℂ) =
        ((∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l : ℝ) : ℂ) +
        ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          (g l : ℂ) *
            ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
              conj (χ (a0 : ZMod q)) * χ (l : ZMod q) *
                ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                    z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.1 hl
      have hk := wu_key_identity (z q) (h q) q a0 l hh0 ha0 hl2 (Finset.mem_Icc.1 hl1).1
      push_cast
      rw [mul_left_comm]
      push_cast at hk
      rw [hk]
      ring
    have hnormR2 : wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q a0 =
        ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          (g l : ℂ) *
            ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
              conj (χ (a0 : ZMod q)) * χ (l : ZMod q) *
                ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                    z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := by
      unfold wuR2Inner
      rw [dif_neg hq0]
    let Hsum : ℝ := ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * wuPsiH (z q) (h q) q a0 l
    let Esum : ℝ := ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      g l * wuE0 (z q) (h q) q l
    let S : ℂ := ∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
      (g l : ℂ) *
        ∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else
          conj (χ (a0 : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                z q < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z q + h q),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))
    have hS : S = ((q.totient : ℝ) : ℂ) * ((Hsum : ℝ) : ℂ) - ((Esum : ℝ) : ℂ) := by
      dsimp only [S, Hsum, Esum]
      rw [hcomplex]
      ring
    have hnormR2' : wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q a0 = ‖S‖ := by
      rw [hnormR2]
    have hle : ‖S‖ ≤ (q.totient : ℝ) * |Hsum| + |Esum| := by
      calc ‖S‖ = ‖((q.totient : ℝ) : ℂ) * ((Hsum : ℝ) : ℂ) - ((Esum : ℝ) : ℂ)‖ := by rw [hS]
        _ ≤ ‖((q.totient : ℝ) : ℂ) * ((Hsum : ℝ) : ℂ)‖ + ‖((Esum : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ = (q.totient : ℝ) * |Hsum| + |Esum| := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφ]
    have hle' : wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q a0 ≤
        (q.totient : ℝ) * |Hsum| + |Esum| := by
      rw [hnormR2']
      exact hle
    have hmul := mul_le_mul_of_nonneg_left hle'
      (show (0 : ℝ) ≤ 1 / (q.totient : ℝ) by positivity)
    have hfinal : 1 / (q.totient : ℝ) *
          ((q.totient : ℝ) * |Hsum| + |Esum|) =
        |Hsum| + 1 / (q.totient : ℝ) * |Esum| := by
      field_simp
    exact hmul.trans_eq hfinal
  have hsum_le :
      ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (q.totient : ℝ) *
          wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q (a q)
        ≤ ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
            |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
              g l * wuPsiH (z q) (h q) q (a q) l| +
          ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (q.totient : ℝ) *
            |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
              g l * wuE0 (z q) (h q) q l| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q hq =>
      hpoint q (Finset.mem_Icc.mp hq).1 (a q) (ha q)
  have hmain :
      ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (q.totient : ℝ) *
          wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q (a q)
        ≤ K2 * x ^ θ / log x ^ A + K1 * x ^ θ / log x ^ A :=
    hsum_le.trans (add_le_add e2 e1)
  have hring : K2 * x ^ θ / log x ^ A + K1 * x ^ θ / log x ^ A =
      (K1 + K2) * x ^ θ / log x ^ A := by ring
  exact hmain.trans_eq hring

/-- Display 1.5 of Wu in the von Mangoldt form from the three LEAFs of this file: the
pointwise form of 3.1 and 3.2 bounds each term of the sum over q, and the sum is at most
R1 plus R2. -/
theorem wuThm1Psi_of_R1_R2 : WuSumBound wuPsiH := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B, hB, K2, hK2, x2, H2⟩ := leaf_split118_wu_R2_nonprincipal θ ε A hε hθ hθ1 hA
  obtain ⟨K1, hK1, x1, H1⟩ := leaf_split118_wu_R1_principal θ ε A B hε hθ hθ1 hA hB
  refine ⟨B, hB, K1 + K2, by positivity, max x1 x2, fun x hx g hg a h z ha hh hz => ?_⟩
  have e1 := H1 x ((le_max_left _ _).trans hx) g hg h z hh hz
  have e2 := H2 x ((le_max_right _ _).trans hx) g hg a h z ha hh hz
  calc ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
          g l * wuPsiH (z q) (h q) q (a q) l|
      ≤ ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊,
        (1 / (q.totient : ℝ) *
          |∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime q),
            g l * wuE0 (z q) (h q) q l| +
         1 / (q.totient : ℝ) *
          wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q (a q)) := by
        refine Finset.sum_le_sum (fun q hq => ?_)
        have hq0 : 0 < q := (mem_Icc.mp hq).1
        have := wu_display31_pointwise g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q)
          q (a q) (hh q).1 hq0 (ha q)
        linarith
    _ = _ := Finset.sum_add_distrib
    _ ≤ K1 * x ^ θ / log x ^ A + K2 * x ^ θ / log x ^ A := add_le_add e1 e2
    _ = (K1 + K2) * x ^ θ / log x ^ A := by ring

#print axioms wu_conj_char_apply_inv
#print axioms wuPsiH_eq_filter
#print axioms wu_key_identity
#print axioms wu_display31_pointwise
#print axioms wuThm1Psi_of_R1_R2

end LeanLab.Cai2002
