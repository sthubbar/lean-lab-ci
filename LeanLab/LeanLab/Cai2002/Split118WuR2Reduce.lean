/-
Split of the MEDIUM LEAF `leaf_wu_R2_primitive_reduction`, Split118WuR2.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 117. ROUTE BURST burst-20261210, session S1,
KEEP GOING on target Cai2002, part p8 of claude/Cai2002-S1-b1210.

* LEAF `leaf_wu_R2_inner_primitive`, class MEDIUM: for one q, the quantity of `wuR2Inner` is at
  most the sum over f | q, f at least 2, and primitive chi mod f of |E_q(z, h, chi)|.
* LEAF `leaf_wu_inv_totient_multiples`, class EASY to MEDIUM: the sum of 1/phi(q) over q at most
  N with f | q is at most C (1 + log N) / phi(f).
* PROVED `wuR2_reduction_of_parts`: the exact statement of `leaf_wu_R2_primitive_reduction`,
  by swapping the sums over q and f and choosing, for each f and chi, the q with f | q of
  largest |E_q|.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

open Classical in
/-- LEAF: Wu 1993 page 117, the passage to primitive characters for one modulus q at least 1
and a prime to q. Each non principal chi mod q is induced by a unique primitive chi* mod f,
f | q, f at least 2, with distinct chi giving distinct pairs; for (l, q) = 1, chi(l) = chi*(l);
chi(n) = chi*(n) when (n, q) = 1 and 0 otherwise; |conj chi(a)| = 1. The triangle inequality
over chi gives the bound with E_q. Class MEDIUM. -/
theorem leaf_wu_R2_inner_primitive :
    ∀ (g : ℕ → ℝ) (L q a : ℕ), 1 ≤ q → a.Coprime q → ∀ z h : ℝ,
      wuR2Inner g L z h q a ≤
        ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖wuEm g L q χ z h‖ := by
  sorry

/-- LEAF: Wu 1993 page 117, "Puisque": the sum of 1/phi(q) over q at most N with q = 0 mod f is
O(log N / phi(f)). With q = r f, phi(r f) at least phi(r) phi(f), and the sum of 1/phi(r) over
r at most N is O(1 + log N). Class EASY to MEDIUM. -/
theorem leaf_wu_inv_totient_multiples :
    ∃ C : ℝ, 0 < C ∧ ∀ N f : ℕ, 1 ≤ N → 1 ≤ f →
      ∑ q ∈ (Icc 1 N).filter (fun q => f ∣ q), 1 / (q.totient : ℝ) ≤
        C * (1 + log N) / (f.totient : ℝ) := by
  sorry

/-- For large x, Q = x^(theta - 1/2) / log x ^ B is at least 1. -/
theorem wu_Q_ge_one (θ B : ℝ) (hθ : 3 / 5 ≤ θ) :
    ∃ x1 : ℝ, ∀ x : ℝ, x1 ≤ x → 1 ≤ x ^ (θ - 1 / 2) / log x ^ B := by
  have hδ : 0 < θ - 1 / 2 := by linarith
  have hev := (isLittleO_log_rpow_rpow_atTop B hδ).bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max x1 3, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hlog : 0 < log x := Real.log_pos (by linarith)
  have h := hx1 x ((le_max_left _ _).trans hx)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at h
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog B), one_mul]
  exact h

/-- The exact statement of `leaf_wu_R2_primitive_reduction` from the two LEAFs of this file. -/
theorem wuR2_reduction_of_parts : type_of% leaf_wu_R2_primitive_reduction := by
  classical
  intro θ ε B hε hθ hθ1 hB
  obtain ⟨C, hC, HC⟩ := leaf_wu_inv_totient_multiples
  obtain ⟨x1, hx1⟩ := wu_Q_ge_one θ B (by linarith)
  refine ⟨2 * C, by positivity, max x1 3, fun x hx g hg a h z ha hh hz => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hQ1 : 1 ≤ x ^ (θ - 1 / 2) / log x ^ B := hx1 x ((le_max_left _ _).trans hx)
  have hlog : 1 ≤ log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set Q := x ^ (θ - 1 / 2) / log x ^ B with hQ
  set N := ⌊Q⌋₊ with hN
  set L := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hL
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hQ1)
  -- the value to maximize, for a modulus q and a primitive chi mod f
  let E : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℝ := fun f χ q => ‖wuEm g L q χ (z q) (h q)‖
  -- the candidate moduli
  let S : ℕ → Finset ℕ := fun f => (Icc 1 N).filter (fun q => f ∣ q)
  let M : (f : ℕ) → DirichletCharacter ℂ f → ℕ := fun f χ =>
    if hf : (S f).Nonempty then Classical.choose ((S f).exists_max_image (E f χ) hf) else 1
  have hMmem : ∀ f χ, (S f).Nonempty → M f χ ∈ S f := by
    intro f χ hf
    simp only [M, dite_cond_eq_true (eq_true hf)]
    exact (Classical.choose_spec ((S f).exists_max_image (E f χ) hf)).1
  have hMmax : ∀ f χ q, q ∈ S f → E f χ q ≤ E f χ (M f χ) := by
    intro f χ q hq
    have hf : (S f).Nonempty := ⟨q, hq⟩
    simp only [M, dite_cond_eq_true (eq_true hf)]
    exact (Classical.choose_spec ((S f).exists_max_image (E f χ) hf)).2 q hq
  have hMbd : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ Q := by
    intro f χ
    by_cases hf : (S f).Nonempty
    · have hm := hMmem f χ hf
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      exact ⟨hm.1.1, (Nat.cast_le.mpr hm.1.2).trans (Nat.floor_le (by linarith))⟩
    · simp only [M, dite_cond_eq_false (eq_false hf)]
      exact ⟨le_rfl, by exact_mod_cast hQ1⟩
  refine ⟨M, fun f χ => h (M f χ), fun f χ => z (M f χ), fun f χ =>
    ⟨(hMbd f χ).1, (hMbd f χ).2, (hh _).1, (hh _).2, (hz _).1, (hz _).2⟩, ?_⟩
  -- pointwise bound and the swap of sums
  set P : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive) with hP
  have step1 : ∑ q ∈ Icc 1 N, 1 / (q.totient : ℝ) * wuR2Inner g L (z q) (h q) q (a q) ≤
      ∑ q ∈ Icc 1 N, ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f),
        1 / (q.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) := by
    refine Finset.sum_le_sum (fun q hq => ?_)
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (leaf_wu_R2_inner_primitive g L q (a q) hq1 (ha q) (z q) (h q)).trans ?_
    refine Finset.sum_le_sum (fun f hf => Finset.sum_le_sum (fun χ _ => ?_))
    have hfq : f ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hf).1
    exact hMmax f χ q (Finset.mem_filter.mpr ⟨hq, hfq⟩)
  have step2 : ∑ q ∈ Icc 1 N, ∑ f ∈ q.divisors.filter (fun f => 2 ≤ f),
        1 / (q.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) =
      ∑ f ∈ Icc 2 N, ∑ q ∈ S f, 1 / (q.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) := by
    refine Finset.sum_comm' (fun q f => ?_)
    simp only [S, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hq1, hqN⟩, ⟨hfq, hq0⟩, hf2⟩
      exact ⟨⟨⟨hq1, hqN⟩, hfq⟩, hf2, (Nat.le_of_dvd (by omega) hfq).trans hqN⟩
    · rintro ⟨⟨⟨hq1, hqN⟩, hfq⟩, hf2, hfN⟩
      exact ⟨⟨hq1, hqN⟩, ⟨hfq, by omega⟩, hf2⟩
  have hlogN : 1 + log N ≤ 2 * log x := by
    have hNx : (N : ℝ) ≤ x := by
      have h1 : (N : ℝ) ≤ Q := Nat.floor_le (by linarith)
      have h2 : Q ≤ x := by
        rw [hQ, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) B)]
        have hb : 1 ≤ log x ^ B := Real.one_le_rpow hlog hB.le
        have hxθ : x ^ (θ - 1 / 2) ≤ x := by
          calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ = x := Real.rpow_one x
        nlinarith
      exact h1.trans h2
    have : log N ≤ log x := Real.log_le_log (by exact_mod_cast hN1) hNx
    linarith
  have step3 : ∀ f ∈ Icc 2 N, ∑ q ∈ S f, 1 / (q.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) ≤
      2 * C * log x * (1 / (f.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ)) := by
    intro f hf
    have hf1 : 1 ≤ f := by have := (Finset.mem_Icc.mp hf).1; omega
    rw [← Finset.sum_mul]
    have hE : 0 ≤ ∑ χ ∈ P f, E f χ (M f χ) := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have h1 := HC N f hN1 hf1
    have hφ : (0 : ℝ) < f.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    calc (∑ q ∈ S f, 1 / (q.totient : ℝ)) * ∑ χ ∈ P f, E f χ (M f χ)
        ≤ C * (1 + log N) / (f.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) :=
          mul_le_mul_of_nonneg_right h1 hE
      _ ≤ C * (2 * log x) / (f.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ) := by
          apply mul_le_mul_of_nonneg_right _ hE
          apply div_le_div_of_nonneg_right _ hφ.le
          exact mul_le_mul_of_nonneg_left hlogN hC.le
      _ = _ := by ring
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ ∑ f ∈ Icc 2 N, 2 * C * log x * (1 / (f.totient : ℝ) * ∑ χ ∈ P f, E f χ (M f χ)) :=
        Finset.sum_le_sum step3
    _ = _ := by rw [← Finset.mul_sum]

#print axioms wu_Q_ge_one
#print axioms wuR2_reduction_of_parts

end LeanLab.Cai2002
