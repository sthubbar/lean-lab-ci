/-
Kumchev and Liu 2007. The finite comparison in page 21 display 74.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.KumchevLiu2007.SPLIT_block_square_relative_model
import LeanLab.KumchevLiu2007.Decomp542a

namespace LeanLab.KumchevLiu2007.Task791

open Filter Task556a
open scoped Topology BigOperators
attribute [local instance] Classical.propDecidable

/-- P0088 page 21 display 74. The triple sum with any weight dominated
by the rough indicator is at most the three-prime-square count plus
the count with a semiprime in the third variable. The weight condition
is the one in page 8 display 38. The square and cutoff endpoints use
the lab windows. -/
theorem display74_three_prime_square_lower_of_rough {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ n : ℕ, ∀ coeff : ℕ → ℝ,
      let Y := windowY X ε
      let z := Task506b.z0 X B ε
      let U := Finset.range (⌊X⌋₊ + 1)
      let W := (U.product U).filter (fun v =>
        v.1.Prime ∧ v.2.Prime ∧ v.1 ^ 2 + v.2 ^ 2 ∈ primeWindow X Y)
      let S := (W.product (squareWindow Y)).filter (fun v =>
        v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 = n)
      (∀ m ∈ squareWindow Y, coeff m ≤ (roughWeight z m).re) →
      (∑ v ∈ S, coeff v.2) -
        ((S.filter (fun v => v.2 ∈ Task506b.semiprimes X B ε)).card : ℝ) ≤
        ((S.filter (fun v => v.2.Prime)).card : ℝ) := by
  classical
  filter_upwards [BlockSplit628.blockSquareParts_eventually B ε hB hε,
    Task506f.rough_support_parameters B ε hB hε,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with X hparts hparams hLX
  let Y := windowY X ε
  let T := Real.sqrt Y
  let z := Task506b.z0 X B ε
  have hY : 0 ≤ Y := hparams.1
  have hT : 4 ≤ T := hparams.2.1
  have hpow : Y ^ (1 / 4 : ℝ) = Real.sqrt T := by
    dsimp [T]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY]
    norm_num
  have hz : z ≤ T / 2 := by
    have hp : 1 ≤ Real.log X ^ B := Real.one_le_rpow hLX hB.le
    have hp' : (Real.log X ^ B) ^ (-2 : ℤ) ≤ 1 := by
      rw [zpow_neg]
      exact inv_le_one_of_one_le₀ (one_le_zpow₀ hp (by norm_num))
    change Y ^ (1/4 : ℝ) * (Real.log X ^ B) ^ (-2 : ℤ) ≤ T / 2
    calc
      _ ≤ Y ^ (1 / 4 : ℝ) := by
        exact mul_le_of_le_one_right (Real.rpow_nonneg hY _) hp'
      _ = Real.sqrt T := hpow
      _ ≤ T / 2 := by
        refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
        nlinarith [mul_nonneg (show 0 ≤ T by linarith) (show 0 ≤ T - 4 by linarith)]
  intro n coeff
  dsimp only
  let U := Finset.range (⌊X⌋₊ + 1)
  let W := (U.product U).filter (fun v =>
    v.1.Prime ∧ v.2.Prime ∧ v.1 ^ 2 + v.2 ^ 2 ∈ primeWindow X Y)
  let S := (W.product (squareWindow Y)).filter (fun v =>
    v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 = n)
  intro hcoeff
  change ((∑ v ∈ S, coeff v.2) - ((S.filter (fun v => v.2 ∈ Task506b.semiprimes X B ε)).card : ℝ) ≤
    ((S.filter (fun v => v.2.Prime)).card : ℝ))
  apply sub_le_iff_le_add'.mpr
  calc
    _ ≤ ∑ v ∈ S, ((if v.2.Prime then (1 : ℝ) else 0) +
        (if v.2 ∈ Task506b.semiprimes X B ε then (1 : ℝ) else 0)) := by
      refine Finset.sum_le_sum (fun v hv => ?_)
      have hmem : v.2 ∈ squareWindow Y :=
        (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).2
      have hzv : Task506b.z0 X B ε ≤ (v.2 : ℝ) := hz.trans (Finset.mem_filter.mp hmem).2.1
      refine (hcoeff v.2 hmem).trans_eq ?_
      by_cases hp : v.2.Prime <;> by_cases hs : v.2 ∈ Task506b.semiprimes X B ε <;>
        simpa [BlockSplit628.blockSquarePrimeWeight, BlockSplit628.blockSquareSemiprimeWeight,
          hzv, hp, hs] using congrArg Complex.re (hparts v.2 hmem)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
      simp [add_comm]

/-- P0088 page 21 after display 74. The composite third-root count is
the count of ordered prime factorizations of that root with the
smaller prime in the specified cutoff interval. -/
theorem display74_semiprime_count_eq_factor_count (X B ε : ℝ)
    (W : Finset (ℕ × ℕ)) (n : ℕ) :
    let Y := windowY X ε
    let U := (W.product (squareWindow Y)).filter (fun v =>
      v.1.1 ^ 2 + v.1.2 ^ 2 + v.2 ^ 2 = n ∧ v.2 ∈ Task506b.semiprimes X B ε)
    let V := (Task506b.primeWindow X B ε).sigma (Task542a.factorPrimes X ε)
    let S := (W.product V).filter (fun v => v.1.1 ^ 2 + v.1.2 ^ 2 + (v.2.1 * v.2.2) ^ 2 = n)
    U.card = S.card := by
  classical
  dsimp only
  symm
  apply Finset.card_bij (fun v _ => (v.1, v.2.1 * v.2.2))
  · intro v hv
    obtain ⟨hv, hn⟩ := Finset.mem_filter.mp hv
    obtain ⟨hW, hV⟩ := Finset.mem_product.mp hv
    obtain ⟨hp, hr⟩ := Finset.mem_sigma.mp hV
    obtain ⟨_, hr', hpr, hlo, hhi⟩ := Finset.mem_filter.mp hr
    have hcap := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.le_floor hhi.le))
    have hroot : v.2.1 * v.2.2 ∈ squareWindow (windowY X ε) :=
      Finset.mem_filter.mpr ⟨hcap, hlo, hhi⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hW, hroot⟩, hn,
      Finset.mem_filter.mpr ⟨hcap, hlo, hhi, v.2.1, hp, v.2.2, hr', hpr, rfl⟩⟩
  · intro v hv w hw he
    obtain ⟨hp, hr⟩ := Finset.mem_sigma.mp (Finset.mem_product.mp (Finset.mem_filter.mp hv).1).2
    obtain ⟨hq, hs⟩ := Finset.mem_sigma.mp (Finset.mem_product.mp (Finset.mem_filter.mp hw).1).2
    have hp' := (Finset.mem_filter.mp hp).2.1
    have hq' := (Finset.mem_filter.mp hq).2.1
    have hr' := (Finset.mem_filter.mp hr).2
    have hs' := (Finset.mem_filter.mp hs).2
    obtain ⟨hpq, hrs⟩ := Task542a.ordered_prime_products_injective _ _ _ _
      hp' hr'.1 hq' hs'.1 hr'.2.1 hs'.2.1 (congrArg Prod.snd he)
    have hpair : v.1 = w.1 := congrArg (fun u : (ℕ × ℕ) × ℕ => u.1) he
    exact Prod.ext hpair (Sigma.ext hpq (heq_of_eq hrs))
  · intro v hv
    obtain ⟨hv, hn, hsemi⟩ := Finset.mem_filter.mp hv
    have hW := (Finset.mem_product.mp hv).1
    obtain ⟨hcap, hlo, hhi, p, hp, r, hr, hpr, heq⟩ := Finset.mem_filter.mp hsemi
    have hp1 := (Finset.mem_filter.mp hp).2.1.one_le
    have hrq : r ≤ v.2 := by rw [heq]; nlinarith
    have hrange := Finset.mem_range.mpr (hrq.trans_lt (Finset.mem_range.mp hcap))
    have hrF : r ∈ Task542a.factorPrimes X ε p := Finset.mem_filter.mpr
      ⟨hrange, hr, hpr, by simpa only [← heq] using hlo, by simpa only [← heq] using hhi⟩
    refine ⟨⟨v.1, ⟨p, r⟩⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hW, Finset.mem_sigma.mpr ⟨hp, hrF⟩⟩, ?_⟩, Prod.ext rfl heq.symm⟩
    simpa only [← heq] using hn

end LeanLab.KumchevLiu2007.Task791
