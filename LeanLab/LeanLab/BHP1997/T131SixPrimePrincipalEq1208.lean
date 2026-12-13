/-
P0069, Baker Harman Pintz 1997, page 42. ROUTE BURST S3 burst-20261208, KEEP GOING after S3-01.

Proof of the statement of the EASY LEAF
`T131SixPrimePrincipal1208.leaf_sixPrime_principal_mod_one`, on branch
claude/BHP1997-S3-01-princ: for large x and q at most log x to the power A, the principal
character mod q is 1 on the six prime count, so the I1 average against it is the average
against the trivial character mod 1. Every prime factor of a counted k is at least x to the
power 0.10, which exceeds log x to the power A for large x. The file imports no split file.

AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Decomp312a
import LeanLab.BHP1997.MinorantDefs1208

namespace LeanLab.BHP1997.T131SixPrimePrincipalEq1208
open Classical Complex DecompC165b Decomp312a Decomp312c Decomp132
open LeanLab.BHP1997.Task308 LeanLab.BHP1997.MinorantDefs1208
open scoped BigOperators
open Filter MeasureTheory

set_option quotPrecheck false

/-- P0069 page 42, the region of the displayed integral, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "Region42" => {α : Fin 5 → ℝ | α 0 ≤ α 1 ∧ α 1 ≤ α 2 ∧ α 2 ≤ α 3 ∧
  α 3 ≤ α 4 ∧ α 4 ≤ 1 - ∑ i, α i ∧ 1 - ∑ i, α i < 0.18 ∧
  0.46 ≤ α 0 + α 1 + α 2 ∧ α 0 + α 1 + α 2 ≤ 0.5}

/-- P0069 pages 41 and 42, the cutoffs of Lemma 28, as in T131DiscardedSplit1208 and T131C5SixPrime1208. -/
local notation "c5Cut" => (fun (n : Fin 6 → ℕ) (i : Fin 6) =>
  if i = Fin.last 5 then ((n 4 : ℕ) : ℝ) else ((n i : ℕ) : ℝ))

/-- P0069 page 42, the count of six prime tuples n1 to n6 with product k, n5 at most n6, and
exponents of n1 to n5 in the region D, whose density the integral of page 42 measures. -/
local notation "sixPrime" D => (fun (x : ℝ) (k : ℕ) =>
  ∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5),
    (1 : ℝ))

/-- Every factor of a counted tuple is at least x to the power 1/10. PROVED. -/
theorem sixPrime_factor_ge (D : (Fin 5 → ℝ) → Prop) (hD : ∀ α, D α → α ∈ Region42)
    {x : ℝ} (hx0 : 0 < x) (hL0 : 0 < Real.log x) (n : Fin 6 → ℕ)
    (hR : D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x))
    (hp : ∀ i, (n i).Prime) (h45 : n 4 ≤ n 5) :
    ∀ i : Fin 6, x ^ (1 / 10 : ℝ) ≤ (n i : ℝ) := by
  set L := Real.log x with hLdef
  have hreg := hD _ hR
  simp only [Set.mem_ofPred_eq, Fin.sum_univ_five] at hreg
  obtain ⟨h01, h12, h23, h34, h4s, hs, hlo, _⟩ := hreg
  have ha0 : 1 / 10 ≤ Real.log (n (Fin.castSucc 0) : ℝ) / L := by linarith
  have hbig : ∀ j : Fin 5, 1 / 10 ≤ Real.log (n j.castSucc : ℝ) / L := by
    intro j
    match j with
    | 0 => exact ha0
    | 1 => exact ha0.trans h01
    | 2 => exact ha0.trans (h01.trans h12)
    | 3 => exact ha0.trans (h01.trans (h12.trans h23))
    | 4 => exact ha0.trans (h01.trans (h12.trans (h23.trans h34)))
  have hx10 : x ^ (1 / 10 : ℝ) = Real.exp (L / 10) := by
    rw [Real.rpow_def_of_pos hx0, ← hLdef]; ring_nf
  have hcut : ∀ j : Fin 5, x ^ (1 / 10 : ℝ) ≤ (n j.castSucc : ℝ) := by
    intro j
    have h1 := hbig j
    rw [le_div_iff₀ hL0] at h1
    have hpos : (0 : ℝ) < (n j.castSucc : ℝ) := by exact_mod_cast (hp j.castSucc).pos
    rw [hx10]
    calc Real.exp (L / 10) ≤ Real.exp (Real.log (n j.castSucc : ℝ)) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = (n j.castSucc : ℝ) := Real.exp_log hpos
  intro i
  refine Fin.lastCases ?_ (fun j => hcut j) i
  have h4 := hcut 4
  have hc4 : (Fin.castSucc (4 : Fin 5) : Fin 6) = 4 := rfl
  rw [hc4] at h4
  have : (n 4 : ℝ) ≤ (n 5 : ℝ) := by exact_mod_cast h45
  exact h4.trans this

/-- The statement of the EASY LEAF
`T131SixPrimePrincipal1208.leaf_sixPrime_principal_mod_one`. PROVED. -/
theorem sixPrime_principal_mod_one (D : (Fin 5 → ℝ) → Prop)
    (hD : ∀ α, D α → α ∈ Region42) (A : ℝ) (hA : 0 < A) :
    ∀ᶠ x : ℝ in atTop, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ q) =
        referenceAverage (sixPrime D) x (1 : DirichletCharacter ℂ 1) := by
  have hlo := (isLittleO_log_rpow_rpow_atTop A (by norm_num : (0 : ℝ) < 1 / 10)).bound
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hlo, eventually_gt_atTop (Real.exp 1)] with x hlx hxe
  intro q hq hqA
  have hx0 : 0 < x := lt_trans (Real.exp_pos 1) hxe
  have hL1 : 1 < Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hxe
  have hL0 : 0 < Real.log x := by linarith
  have hxpos : 0 < x ^ (1 / 10 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hqx : (q : ℝ) < x ^ (1 / 10 : ℝ) := by
    have h1 : Real.log x ^ A ≤ 1 / 2 * x ^ (1 / 10 : ℝ) := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
        Real.norm_of_nonneg hxpos.le] at hlx
      exact hlx
    linarith
  unfold referenceAverage
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases h0 : (∑ n ∈ (Fintype.piFinset fun _ : Fin 6 => k.divisors).filter
      (fun n => ∏ i, n i = k ∧
        D (fun i : Fin 5 => Real.log (n i.castSucc : ℝ) / Real.log x) ∧
        (∀ i, (n i).Prime) ∧ n 4 ≤ n 5), (1 : ℝ)) = 0
  · simp only [h0, Complex.ofReal_zero, zero_mul]
  obtain ⟨n, hn, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
  have hmemf := Finset.mem_filter.mp hn
  obtain ⟨hprod, hR, hp, h45⟩ := hmemf.2
  have hge := sixPrime_factor_ge D hD hx0 hL0 n hR hp h45
  have hcop : k.Coprime q := by
    rw [← hprod]
    apply Nat.Coprime.prod_left
    intro i _
    rw [(hp i).coprime_iff_not_dvd]
    intro hdvd
    have hle : n i ≤ q := Nat.le_of_dvd (by omega) hdvd
    have hle' : (n i : ℝ) ≤ (q : ℝ) := by exact_mod_cast hle
    linarith [hge i]
  have hu : IsUnit ((k : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime k q).mpr hcop
  have hu1 : IsUnit ((k : ℕ) : ZMod 1) := isUnit_of_subsingleton _
  rw [MulChar.one_apply hu, MulChar.one_apply hu1]

end LeanLab.BHP1997.T131SixPrimePrincipalEq1208

#print axioms LeanLab.BHP1997.T131SixPrimePrincipalEq1208.sixPrime_factor_ge
#print axioms LeanLab.BHP1997.T131SixPrimePrincipalEq1208.sixPrime_principal_mod_one
