/-
Split of the HARD LEAF `leaf_wu_R2_large_conductor`, Split118WuR2.lean, J. Wu, Quart. J. Math.
Oxford 44 (1993), 109 to 128, pages 118 to 128, relations 3.7 to 3.17. ROUTE BURST
burst-20261211, session S2, KEEP GOING on target Cai2002, part p2 of claude/Cai2002-S2-b1211.

Wu cuts the conductors f above F = log x ^ r into O(log x) dyadic ranges (Q', 2Q'] with
F at most Q' at most Q, uses phi(f) >> f / log^3 f, relation 3.7, and proves the dyadic bound
3.8 in two cases by the size of L, page 119: L at most x^(1/2 + epsilon) by the method of
Perelli, Pintz and Salerno with Heath-Brown's identity, and L above it by the method of Ricci.

* PROVED `wu_totient_lower`: phi(f) at least f / log^3 f for f at least 8, with c = 1, from
  phi(n) / n at least 1 / (omega(n) + 1) and 2^omega(n) at most n. Wu writes this as
  phi(f) >> f / log^3 f.
* LEAF `leaf_wu_R2_large_dyadic_pps`, class HARD, relation 3.8 in case I, L at most x^(1/2 + eps),
  pages 119 to 124, Perelli Pintz Salerno and Heath-Brown, cited wall.
* LEAF `leaf_wu_R2_large_dyadic_ricci`, class HARD, relation 3.8 in case II, L above x^(1/2 + eps),
  pages 124 to 128, Ricci, cited wall.
* PROVED `wu_R2_large_dyadic_of_cases`: relation 3.8 for every theta, by the case split, which
  depends on theta and epsilon only.
* PROVED `wu_R2_large_conductor_of_parts`: the exact statement of `leaf_wu_R2_large_conductor`
  from relation 3.8 and the totient bound, by the dyadic covering of relation 3.7.

QUESTION, as in notes/burst-20261210/Cai2002-S1-b1210-p6.md: Wu proves 3.8 for fixed m with the
maxima over h and z inside the sum over chi; here m, h and z depend on (f, chi), the honest form
of the top display of page 118, so the two LEAFs carry the repair of that step. They are not
claimed to follow from Wu's printed 3.8.

No definitions added. AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

theorem wuL_prod_primes_lower (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    1 / ((S.card : ℝ) + 1) ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun h => lt_irrefl _ (hlt a h)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (mem_insert_of_mem hp)
    have ha : a.Prime := hS a (mem_insert_self _ _)
    have ih' := ih hs
    have hsub : s ⊆ Ico 2 a := fun x hx =>
      mem_Ico.mpr ⟨(hs x hx).two_le, hlt x hx⟩
    have hcard : s.card ≤ a - 2 := by
      have := card_le_card hsub
      simpa using this
    have ha2 : 2 ≤ a := ha.two_le
    have hk : (s.card : ℝ) + 2 ≤ a := by
      have : s.card + 2 ≤ a := by omega
      exact_mod_cast this
    rw [prod_insert has, card_insert_of_notMem has]
    push_cast
    set k : ℝ := (s.card : ℝ) with hkdef
    have hk0 : 0 ≤ k := by positivity
    have haR : (0:ℝ) < a := by linarith
    have h1 : 1 - (a : ℝ)⁻¹ ≥ 1 - ((k + 2))⁻¹ := by
      have : ((a:ℝ))⁻¹ ≤ (k + 2)⁻¹ := inv_anti₀ (by linarith) hk
      linarith
    have h2 : 1 - ((k + 2))⁻¹ = (k+1)/(k+2) := by field_simp; ring
    have hP : 0 ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
      apply prod_nonneg
      intro p hp
      have : (1:ℝ) ≤ p := by exact_mod_cast (hs p hp).one_lt.le
      have : (p:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ this
      linarith
    calc 1 / (k + 1 + 1) = (k+1)/(k+2) * (1 / (k+1)) := by field_simp; ring
      _ ≤ (1 - (a : ℝ)⁻¹) * ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
        apply mul_le_mul (by linarith) ih' (by positivity) (by linarith [h1, h2, show 0 ≤ (k+1)/(k+2) by positivity])

theorem wuL_totient_ge_div (n : ℕ) (hn : 0 < n) :
    (n : ℝ) / ((n.primeFactors.card : ℝ) + 1) ≤ (n.totient : ℝ) := by
  have h := Nat.totient_eq_mul_prod_factors n
  have h' : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have := congrArg (Rat.cast : ℚ → ℝ) h
    push_cast at this
    exact this
  rw [h']
  have := wuL_prod_primes_lower n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  have hn' : (0:ℝ) ≤ n := by positivity
  calc (n : ℝ) / ((n.primeFactors.card : ℝ) + 1) = n * (1 / ((n.primeFactors.card : ℝ) + 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hn'

theorem wuL_two_pow_card_le (n : ℕ) (hn : 0 < n) : 2 ^ n.primeFactors.card ≤ n := by
  calc 2 ^ n.primeFactors.card = ∏ p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
      prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem wu_totient_lower :
    ∃ c : ℝ, 0 < c ∧ ∃ f0 : ℕ, ∀ f : ℕ, f0 ≤ f → c * f / Real.log f ^ 3 ≤ (f.totient : ℝ) := by
  refine ⟨1, one_pos, 8, fun f hf => ?_⟩
  have hf0 : 0 < f := by omega
  have hfR : (8:ℝ) ≤ f := by exact_mod_cast hf
  have hL : 2 ≤ Real.log f := by
    have h8 : Real.log 8 ≤ Real.log f := Real.log_le_log (by norm_num) hfR
    have : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    linarith
  have hlog2 := Real.log_two_gt_d9
  have hcard : (f.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log f := by
    have h := wuL_two_pow_card_le f hf0
    have h' : ((2:ℝ) ^ f.primeFactors.card) ≤ f := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rwa [Real.log_pow] at this
  have hc2 : (f.primeFactors.card : ℝ) ≤ 2 * Real.log f := by nlinarith [Nat.cast_nonneg (α := ℝ) f.primeFactors.card]
  have hpos : 0 < (f.primeFactors.card : ℝ) + 1 := by positivity
  have hL3 : (f.primeFactors.card : ℝ) + 1 ≤ Real.log f ^ 3 := by
    nlinarith [sq_nonneg (Real.log f)]
  refine le_trans ?_ (wuL_totient_ge_div f hf0)
  rw [one_mul]
  apply div_le_div_of_nonneg_left (by positivity) hpos hL3


open Classical in
/-- LEAF: Wu 1993 pages 119 to 124, relation 3.8, case I, L at most x^(1/2 + epsilon), L = x^((5 theta - 3)/2 - epsilon): for F = log x ^ r at most Q' at most Q, the sum over Q' < f at most 2 Q' and primitive chi mod f of the maxima of |E_m(z, h, chi)| is at most K Q' y log x ^ (-A - 5). By the method of Perelli, Pintz and Salerno: remove (n, m) = 1 by relation 3.5 at cost Q' y log x ^ (-A - 5), split l into O(log x) ranges [L', 2L'), Heath-Brown's identity with k = 4 and X = (2x/L')^(1/4), the sums S_j in the hybrid large sieve. Here m, h, z are chosen for each (f, chi), the repair of the QUESTION above. Restricted to the dyadic ranges with 2 Q' at most Q so that the covering of relation 3.7 applies. Class HARD, a CITED wall. -/
theorem leaf_wu_R2_large_dyadic_pps :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  sorry

open Classical in
/-- LEAF: Wu 1993 pages 124 to 128, relation 3.8, case II, L above x^(1/2 + epsilon), same statement as the first case, by the method of Ricci. Here m, h, z are chosen for each (f, chi), the repair of the QUESTION above. Class HARD, a CITED wall. -/
theorem leaf_wu_R2_large_dyadic_ricci :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → 1 / 2 + ε < (5 * θ - 3) / 2 - ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ hθ1 hA hstrict
  obtain ⟨B0, hB0, r0, hr0, K0, hK0, x0, hx⟩ :=
    leaf_wu_R2_large_conductor θ ε (A + 4) hε hθ hθ1 (by linarith)
  refine ⟨B0 + 1, by linarith, r0, hr0, 2 * K0, by positivity,
    max x0 (Real.exp 2), fun x hxle g hg M H Z hMHZ Q' hQ1 hQ2 => ?_⟩
  have hx0 : x0 ≤ x := le_trans (le_max_left _ _) hxle
  have hxexp : Real.exp 2 ≤ x := le_trans (le_max_right _ _) hxle
  have hlog : 2 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 2) hxexp
    rwa [Real.log_exp] at h
  have hlogpos : 0 < Real.log x := by linarith
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hxexp
  have hMHZB0 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B0 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hMHZ f χ
    refine ⟨h1, ?_, h3, h4, h5, h6⟩
    refine le_trans h2 ?_
    apply div_le_div_of_nonneg_left (Real.rpow_nonneg hxpos.le _)
      (Real.rpow_pos_of_pos hlogpos _)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hpar := hx x hx0 g hg M H Z hMHZB0
  have hAeq : A + 4 + 1 = A + 5 := by ring
  rw [hAeq] at hpar
  let F : Finset ℕ := (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ))
  let T : ℕ → ℝ := fun f =>
    ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
      ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖
  let P : ℝ := ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / Real.log x ^ B0⌋₊).filter
      (fun (f : ℕ) => Real.log x ^ r0 < (f : ℝ)),
    1 / (f.totient : ℝ) * T f
  have hQpos : 0 < Q' := by
    have hlogpow : 0 < Real.log x ^ r0 := Real.rpow_pos_of_pos hlogpos r0
    linarith
  have hsubset : F ⊆ (Icc 2 ⌊x ^ (θ - 1 / 2) / Real.log x ^ B0⌋₊).filter
      (fun (f : ℕ) => Real.log x ^ r0 < (f : ℝ)) := by
    intro f hf
    simp only [F, Finset.mem_filter, Finset.mem_Icc] at hf
    obtain ⟨⟨hf2, hfu⟩, hfQ⟩ := hf
    have hfuR : (f : ℝ) ≤ 2 * Q' :=
      le_trans (by exact_mod_cast hfu) (Nat.floor_le (by positivity))
    have hQ2R : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ (B0 + 1) := hQ2
    have hlog_split : Real.log x ^ (B0 + 1) = Real.log x ^ B0 * Real.log x := by
      rw [Real.rpow_add hlogpos, Real.rpow_one]
    have hlogB0pos : 0 < Real.log x ^ B0 := Real.rpow_pos_of_pos hlogpos B0
    have hxpowpos : 0 < x ^ (θ - 1 / 2) := Real.rpow_pos_of_pos hxpos _
    have hfrac : 2 * (x ^ (θ - 1 / 2) / Real.log x ^ (B0 + 1)) ≤
        x ^ (θ - 1 / 2) / Real.log x ^ B0 := by
      rw [hlog_split]
      field_simp
      nlinarith [Real.rpow_pos_of_pos hlogpos B0]
    have hfY : (f : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B0 := by
      calc (f : ℝ) ≤ 2 * Q' := hfuR
        _ ≤ 2 * (x ^ (θ - 1 / 2) / Real.log x ^ (B0 + 1)) := by
            nlinarith [hQ2R, hQpos]
        _ ≤ x ^ (θ - 1 / 2) / Real.log x ^ B0 := hfrac
    have hflog : Real.log x ^ r0 < (f : ℝ) := lt_of_le_of_lt hQ1 hfQ
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hf2, Nat.le_floor hfY⟩, hflog⟩
  have hPdy : ∑ f ∈ F, 1 / (f.totient : ℝ) * T f ≤ P := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsubset
    intro f _ _
    have hT : 0 ≤ T f := Finset.sum_nonneg (fun χ _ => norm_nonneg _)
    exact mul_nonneg (by positivity) hT
  have hmul : (1 / (2 * Q')) * (∑ f ∈ F, T f) ≤ ∑ f ∈ F, 1 / (f.totient : ℝ) * T f := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f hf => ?_
    have hfmem := Finset.mem_filter.mp hf
    have hfI := Finset.mem_Icc.mp hfmem.1
    have hfposN : 0 < f := by omega
    have hfpos : 0 < (f : ℝ) := by exact_mod_cast hfposN
    have hfuR : (f : ℝ) ≤ 2 * Q' :=
      le_trans (by exact_mod_cast hfI.2) (Nat.floor_le (by positivity))
    have hphi_pos : 0 < (f.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hfposN
    have hphi_le : (f.totient : ℝ) ≤ (f : ℝ) := by
      exact_mod_cast Nat.totient_le f
    have hcoef2 : 1 / (2 * Q') ≤ 1 / (f : ℝ) :=
      one_div_le_one_div_of_le hfpos hfuR
    have hcoef1 : 1 / (f : ℝ) ≤ 1 / (f.totient : ℝ) :=
      one_div_le_one_div_of_le hphi_pos hphi_le
    exact mul_le_mul_of_nonneg_right (le_trans hcoef2 hcoef1)
      (Finset.sum_nonneg fun χ _ => norm_nonneg _)
  have hchain : (1 / (2 * Q')) * (∑ f ∈ F, T f) ≤
      K0 * x ^ θ / Real.log x ^ (A + 5) :=
    le_trans hmul (le_trans hPdy hpar)
  have hpos2Q : 0 < 2 * Q' := by positivity
  have hmul2 := mul_le_mul_of_nonneg_left hchain hpos2Q.le
  have hleft : (2 * Q') * ((1 / (2 * Q')) * (∑ f ∈ F, T f)) = ∑ f ∈ F, T f := by
    field_simp [ne_of_gt hQpos]
  rw [hleft] at hmul2
  calc ∑ f ∈ F, T f ≤ (2 * Q') * (K0 * x ^ θ / Real.log x ^ (A + 5)) := hmul2
    _ = 2 * K0 * Q' * x ^ θ / Real.log x ^ (A + 5) := by ring

open Classical in
/-- Relation 3.8 for every theta, from the two cases of Wu 1993 page 119, split on the constant
condition (5 theta - 3)/2 - epsilon at most 1/2 + epsilon. -/
theorem wu_R2_large_dyadic_of_cases :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ hθ1 hA
  by_cases hc : (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε
  · exact leaf_wu_R2_large_dyadic_pps θ ε A hε hθ hθ1 hA hc
  · exact leaf_wu_R2_large_dyadic_ricci θ ε A hε hθ hθ1 hA (not_le.mp hc)

theorem wuL_sum_biUnion_le_aux {ι α : Type*} [DecidableEq α] (w : α → ℝ) (hw : ∀ a, 0 ≤ w a)
    (T : ι → Finset α) (s : Finset ι) :
    ∑ a ∈ s.biUnion T, w a ≤ ∑ j ∈ s, ∑ a ∈ T j, w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hj]
    have h1 := Finset.sum_union_inter (s₁ := T j) (s₂ := s.biUnion T) (f := w)
    have h2 : 0 ≤ ∑ a ∈ T j ∩ s.biUnion T, w a := Finset.sum_nonneg (fun a _ => hw a)
    linarith

theorem wuL_cover_aux (F Qm : ℝ) (hF : 1 ≤ F) (J : ℕ) (hJ : ∀ j : ℕ, F * 2 ^ j < Qm → j < J)
    (w : ℕ → ℝ) (hw : ∀ a, 0 ≤ w a) :
    ∑ f ∈ (Icc 2 ⌊Qm⌋₊).filter (fun (f : ℕ) => F < (f : ℝ)), w f ≤
      ∑ j ∈ (range J).filter (fun j : ℕ => F * 2 ^ j ≤ Qm),
        ∑ f ∈ (Icc 2 ⌊2 * (F * 2 ^ j)⌋₊).filter (fun (f : ℕ) => F * 2 ^ j < (f : ℝ)), w f := by
  classical
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hw a))
    (wuL_sum_biUnion_le_aux w hw _ _)
  intro f hf
  simp only [Finset.mem_filter, Finset.mem_Icc] at hf
  obtain ⟨⟨hf2, hfQ⟩, hFf⟩ := hf
  have hfQ' : (f : ℝ) ≤ Qm := by
    have hQ0 : 0 ≤ Qm := by
      by_contra h
      push Not at h
      rw [Nat.floor_of_nonpos h.le] at hfQ
      omega
    exact (Nat.le_floor_iff hQ0).1 hfQ
  have hex : ∃ j : ℕ, (f : ℝ) ≤ F * 2 ^ j := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((f : ℝ) / F) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, ?_⟩
    have hF0 : 0 < F := by linarith
    rw [div_lt_iff₀ hF0] at hn
    linarith
  classical
  let j0 := Nat.find hex
  have hj0 : (f : ℝ) ≤ F * 2 ^ j0 := Nat.find_spec hex
  have hj0pos : j0 ≠ 0 := by
    intro h
    have : (f : ℝ) ≤ F * 2 ^ j0 := hj0
    rw [h] at this
    simp at this
    linarith
  obtain ⟨j, hj⟩ : ∃ j, j0 = j + 1 := ⟨j0 - 1, by omega⟩
  have hjmin : ¬ (f : ℝ) ≤ F * 2 ^ j := Nat.find_min hex (by omega)
  push Not at hjmin
  have hjQ : F * 2 ^ j < Qm := lt_of_lt_of_le hjmin hfQ'
  rw [Finset.mem_biUnion]
  refine ⟨j, ?_, ?_⟩
  · rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hJ j hjQ, hjQ.le⟩
  · rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hf2, ?_⟩, hjmin⟩
    apply Nat.le_floor
    have : (f : ℝ) ≤ F * 2 ^ (j + 1) := by rw [hj] at hj0; exact hj0
    rw [pow_succ] at this
    linarith


open Classical in
/-- Target assembled from the two leaves. -/
theorem wu_R2_large_conductor_of_parts : type_of% leaf_wu_R2_large_conductor := by
  intro θ ε A hε hθ1 hθ2 hA
  obtain ⟨B, hB, r, hr, K1, hK1, x1, hx1⟩ := wu_R2_large_dyadic_of_cases θ ε A hε hθ1 hθ2 hA
  obtain ⟨c, hc, f0, hf0⟩ := wu_totient_lower
  refine ⟨B, hB, r, hr, 3 * K1 / c + 1, by positivity,
    max (max x1 4) (Real.exp (max 2 ((max (f0 : ℝ) 1) ^ (1 / r)))), ?_⟩
  intro x hx g hg M H Z hMHZ
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx4 : 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxe : Real.exp (max 2 ((max (f0 : ℝ) 1) ^ (1 / r))) ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hLge : max 2 ((max (f0 : ℝ) 1) ^ (1 / r)) ≤ Real.log x :=
    (Real.le_log_iff_exp_le hx0).2 hxe
  have hL2 : 2 ≤ Real.log x := le_trans (le_max_left _ _) hLge
  have hLr : max (f0 : ℝ) 1 ≤ Real.log x ^ r := by
    calc max (f0 : ℝ) 1 = ((max (f0 : ℝ) 1) ^ (1 / r)) ^ r := by
          rw [← Real.rpow_mul (by positivity)]
          rw [one_div, inv_mul_cancel₀ hr.ne', Real.rpow_one]
      _ ≤ Real.log x ^ r :=
          Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hLge) hr.le
  have hf0F : (f0 : ℝ) ≤ Real.log x ^ r := le_trans (le_max_left _ _) hLr
  have hF1 : 1 ≤ Real.log x ^ r := le_trans (le_max_right _ _) hLr
  have hLpos : 0 < Real.log x := by linarith
  have hLB1 : 1 ≤ Real.log x ^ B := Real.one_le_rpow (by linarith) hB.le
  set L := Real.log x with hL
  set F := L ^ r with hFdef
  set Qm := x ^ (θ - 1 / 2) / L ^ B with hQm
  set y := x ^ θ with hy
  -- size of Qm
  have hsq : ∃ s : ℝ, 0 ≤ s ∧ s * s = x ∧ 2 ≤ s ∧ x ^ (θ - 1 / 2) ≤ s := by
    refine ⟨x ^ (1 / 2 : ℝ), by positivity, ?_, ?_, ?_⟩
    · rw [← Real.rpow_add hx0]; norm_num
    · have h0 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
      have h1 : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
        rw [← Real.rpow_add hx0]; norm_num
      by_contra h
      push Not at h
      nlinarith
    · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  obtain ⟨s, hs0, hss, hs2, hxs⟩ := hsq
  have hQm_nonneg : 0 ≤ Qm := by positivity
  have hQms : Qm ≤ s := by
    refine le_trans ?_ hxs
    rw [hQm]
    exact div_le_self (by positivity) hLB1
  have hQm_x : 2 * Qm ≤ x := by nlinarith
  have he_nonneg : ∀ f : ℕ, 0 ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
      (fun χ => χ.IsPrimitive),
      ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ :=
    fun f => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  set e : ℕ → ℝ := fun f => ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
      (fun χ => χ.IsPrimitive),
      ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ with he
  have he0 : ∀ f, 0 ≤ e f := he_nonneg
  -- number of blocks
  set J : ℕ := ⌈Real.logb 2 x⌉₊ with hJdef
  have hJ : ∀ j : ℕ, F * 2 ^ j < Qm → j < J := by
    intro j hj
    have h2j : (2 : ℝ) ^ j < x := by
      have h1 : (2 : ℝ) ^ j ≤ F * 2 ^ j := le_mul_of_one_le_left (by positivity) hF1
      linarith
    rw [hJdef, Nat.lt_ceil, Real.lt_logb_iff_rpow_lt (by norm_num) hx0, Real.rpow_natCast]
    exact h2j
  have hJle : (J : ℝ) ≤ 3 * L := by
    have h1 : (J : ℝ) < Real.logb 2 x + 1 := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by linarith))
    have h2 : Real.logb 2 x = L / Real.log 2 := rfl
    have h3 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have h4 : L / Real.log 2 ≤ 2 * L := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  -- block bound
  have hL5 : L ^ (A + 5) = L ^ (A + 2) * L ^ 3 := by
    rw [show A + 5 = (A + 2) + 3 by ring, Real.rpow_add hLpos]
    norm_num
  have hL2' : L ^ (A + 2) = L ^ (A + 1) * L := by
    rw [show A + 2 = (A + 1) + 1 by ring, Real.rpow_add hLpos, Real.rpow_one]
  have hLA2 : 0 < L ^ (A + 2) := Real.rpow_pos_of_pos hLpos _
  have hLA1 : 0 < L ^ (A + 1) := Real.rpow_pos_of_pos hLpos _
  have hblock : ∀ j ∈ (range J).filter (fun j : ℕ => F * 2 ^ j ≤ Qm),
      ∑ f ∈ (Icc 2 ⌊2 * (F * 2 ^ j)⌋₊).filter (fun (f : ℕ) => F * 2 ^ j < (f : ℝ)),
        1 / (f.totient : ℝ) * e f ≤ K1 * y / (c * L ^ (A + 2)) := by
    intro j hj
    have hjQ : F * 2 ^ j ≤ Qm := (Finset.mem_filter.1 hj).2
    have hQF : F ≤ F * 2 ^ j := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
    set Q := F * 2 ^ j with hQdef
    have hQ1 : 1 ≤ Q := le_trans hF1 hQF
    have hQpos : 0 < Q := by linarith
    have hdy := hx1 x hx1' g hg M H Z hMHZ Q (le_trans (le_refl _) hQF) hjQ
    have hpt : ∀ f ∈ (Icc 2 ⌊2 * Q⌋₊).filter (fun (f : ℕ) => Q < (f : ℝ)),
        1 / (f.totient : ℝ) * e f ≤ L ^ 3 / (c * Q) * e f := by
      intro f hf
      rw [Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨⟨hf2, hfQ⟩, hQf⟩ := hf
      have hfle : (f : ℝ) ≤ 2 * Q := (Nat.le_floor_iff (by positivity)).1 hfQ
      have hf2' : (2 : ℝ) ≤ f := by exact_mod_cast hf2
      have hfx : (f : ℝ) ≤ x := by linarith
      have hf0' : f0 ≤ f := by
        have : (f0 : ℝ) ≤ f := by linarith
        exact_mod_cast this
      have hlogf : Real.log f ≤ L := Real.log_le_log (by linarith) hfx
      have hlogpos : 0 < Real.log f := Real.log_pos (by linarith)
      have htot := hf0 f hf0'
      have h1 : c * f / L ^ 3 ≤ c * f / Real.log f ^ 3 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hlogpos.le hlogf 3)
      have h2 : c * Q / L ^ 3 ≤ c * f / L ^ 3 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hQf.le hc.le
      have h3 : c * Q / L ^ 3 ≤ (f.totient : ℝ) := by linarith
      have h4 : 0 < c * Q / L ^ 3 := by positivity
      have h5 : 1 / (f.totient : ℝ) ≤ L ^ 3 / (c * Q) := by
        have := one_div_le_one_div_of_le h4 h3
        rwa [one_div_div] at this
      exact mul_le_mul_of_nonneg_right h5 (he0 f)
    calc ∑ f ∈ (Icc 2 ⌊2 * Q⌋₊).filter (fun (f : ℕ) => Q < (f : ℝ)), 1 / (f.totient : ℝ) * e f
        ≤ ∑ f ∈ (Icc 2 ⌊2 * Q⌋₊).filter (fun (f : ℕ) => Q < (f : ℝ)), L ^ 3 / (c * Q) * e f :=
          Finset.sum_le_sum hpt
      _ = L ^ 3 / (c * Q) * ∑ f ∈ (Icc 2 ⌊2 * Q⌋₊).filter (fun (f : ℕ) => Q < (f : ℝ)), e f := by
          rw [Finset.mul_sum]
      _ ≤ L ^ 3 / (c * Q) * (K1 * Q * y / L ^ (A + 5)) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K1 * y / (c * L ^ (A + 2)) := by
          rw [hL5]
          field_simp
  have hcover := wuL_cover_aux F Qm hF1 J hJ (fun f => 1 / (f.totient : ℝ) * e f)
    (fun f => mul_nonneg (by positivity) (he0 f))
  refine le_trans hcover ?_
  have hsum : ∑ j ∈ (range J).filter (fun j : ℕ => F * 2 ^ j ≤ Qm),
      ∑ f ∈ (Icc 2 ⌊2 * (F * 2 ^ j)⌋₊).filter (fun (f : ℕ) => F * 2 ^ j < (f : ℝ)),
        1 / (f.totient : ℝ) * e f ≤ (J : ℝ) * (K1 * y / (c * L ^ (A + 2))) := by
    refine le_trans (Finset.sum_le_sum hblock) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (((range J).filter (fun j : ℕ => F * 2 ^ j ≤ Qm)).card : ℝ) ≤ J := by
      have := Finset.card_filter_le (range J) (fun j : ℕ => F * 2 ^ j ≤ Qm)
      rw [Finset.card_range] at this
      exact_mod_cast this
    have hy0 : 0 ≤ y := by positivity
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  refine le_trans hsum ?_
  have hfin : (J : ℝ) * (K1 * y / (c * L ^ (A + 2))) ≤ 3 * L * (K1 * y / (c * L ^ (A + 2))) :=
    mul_le_mul_of_nonneg_right hJle (by positivity)
  refine le_trans hfin ?_
  have heq : 3 * L * (K1 * y / (c * L ^ (A + 2))) = (3 * K1 / c) * (y / L ^ (A + 1)) := by
    rw [hL2']
    field_simp
  rw [heq]
  have hy1 : 0 ≤ y / L ^ (A + 1) := by positivity
  calc (3 * K1 / c) * (y / L ^ (A + 1)) ≤ (3 * K1 / c) * (y / L ^ (A + 1)) + y / L ^ (A + 1) :=
        le_add_of_nonneg_right hy1
    _ = (3 * K1 / c + 1) * y / L ^ (A + 1) := by ring

#print axioms wu_totient_lower
#print axioms wu_R2_large_dyadic_of_cases
#print axioms wu_R2_large_conductor_of_parts

end LeanLab.Cai2002
