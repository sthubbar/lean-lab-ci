import LeanLab.ExceptionalSet.KaracubaSplit
import LeanLab.ExceptionalSet.KarLemma2Split

/-!
Split of `LeanLab.ExceptionalSet.U1539.KaracubaSplit.leaf_karLemma2`, the estimate of a Weyl sum
from a rational approximation of one coefficient, Karacuba's Lemma 2, p. 243-244.

The statement there is a single inequality. Under `1 ≤ n`, `0 < m`, `0 < P`, `2 ≤ r ≤ n + 1`, a
rational approximation `α r = a/q + θ/q²` of the coefficient of `x^r` with coprime `a, q`,
`1 < q < P^r` and `|θ| ≤ 1`, the Weyl sum `Σ_{x=1}^{P} e(m Σ_{j ≤ n+1} α_j x^j)` is smaller than
`(8n)^(n l/2) · m^(2ρ/τ) · P^(1-ρ)`, where `τ` is `karTau P q r`, `l = log(12 n (n+1)/τ)` and
`ρ = τ/(3 n² l)`.

`karTau` is defined by three cases in the size of the denominator `q` against the powers
`P^1, ..., P^(r-1)` of the range, which are the diminishing ranges of the method, and `τ` is the
quantity that case produces. The split is that case analysis, one leaf per case, each stating the
same bound with `τ` already at its value for its own case:

* `leaf_karLemma2_q_small`, `q ≤ P`: there `τ = log q / log P`, so the saving is
  `ρ = log q / (3 n² l log P)`;
* `leaf_karLemma2_q_unit`, `P < q ≤ P^(r-1)`: there `τ = 1`, so `l = log(12 n (n+1))` and
  `ρ = 1/(3 n² l)`;
* `leaf_karLemma2_q_large`, `P^(r-1) < q`: there `τ = r - log q / log P`.

The three ranges of `q` are disjoint and cover every `q` with `1 < q < P^r`, so each leaf is one
estimate on one range, strictly weaker than the target, and the three together lose nothing.
`P = 1` lies in no range, because `1 < q < P^r = 1` has no solution, so the `log P` in the first
and third ranges is never a Lean division by zero. Each range is inhabited: `n = 1, P = 8, r = 2,
q = 2` lies in the first, `n = 2, P = 2, r = 3, q = 3` in the second, and `n = 1, P = 2, r = 2,
q = 3` in the third.

The assembly `leaf_karLemma2_split` splits on `q ≤ P` and then on `q ≤ P^(r-1)`, rewrites
`karTau` by the matching branch of its definition, and applies the leaf of the case at hand. It
uses no further input, and the statement of the target is left exactly as it is.

AI wrote this Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539


/-! ### Local helpers for the range leaves

The three range leaves below are restrictions of `KarLemma2` to the three ranges of `q`.
`KarLemma2` is proved in `KarLemma2Split` from its two degree ranges and `KarLemma1`;
`KarLemma1` is assembled here from the threshold mean value estimate
`intervalPowerMoment_vinogradov`, using local copies of the cube-moment lemma and the
exponent induction steps. New helpers end with the chat tag `_j9x4`. -/

private theorem s5_03_eC_add_j9x4 (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC; rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem s5_03_conj_eC_j9x4 (x : ℝ) : (starRingEnd ℂ) (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

private theorem s5_03_integral_eC_int_j9x4 (k : ℤ) :
    ∫ α in (0:ℝ)..1, eC (α * k) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [eC]
  · have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [Complex.I_ne_zero, hpi, this]
    have h := integral_exp_mul_complex (a := (0:ℝ)) (b := 1) hc
    have e : (fun α : ℝ => eC (α * k)) =
        fun α : ℝ => Complex.exp (2 * Real.pi * Complex.I * k * α) := by
      funext α; unfold eC; congr 1; push_cast; ring
    rw [e, h]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * k * ((1:ℝ):ℂ)) = 1 := by
      rw [Complex.ofReal_one, mul_one,
        show (2 * Real.pi * Complex.I * k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

private theorem s5_03_eC_prod_j9x4 {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ s, eC (g i) = eC (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [eC]
  | cons a s ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, s5_03_eC_add_j9x4]

private theorem s5_03_char_factor_j9x4 {n : ℕ} (α : Fin n → ℝ) (v : Fin n → ℤ) :
    eC (∑ j, α j * (v j : ℝ)) = ∏ j, eC (α j * (v j : ℝ)) :=
  (s5_03_eC_prod_j9x4 Finset.univ (fun j => α j * (v j : ℝ))).symm

private theorem s5_03_char_integral_j9x4 {n : ℕ} (v : Fin n → ℤ) :
    ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1),
      eC (∑ j, α j * (v j : ℝ)) = if v = 0 then 1 else 0 := by
  have hi (j : Fin n) :
      ∫ t in Set.Icc (0:ℝ) 1, eC (t * (v j : ℝ)) = if v j = 0 then 1 else 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    exact s5_03_integral_eC_int_j9x4 _
  simp only [s5_03_char_factor_j9x4]
  rw [MeasureTheory.volume_pi, MeasureTheory.Measure.restrict_pi_pi,
    MeasureTheory.integral_fintype_prod_eq_prod (f := fun j x => eC (x * (v j : ℝ)))]
  simp only [hi, Finset.prod_boole, Finset.mem_univ, true_implies, funext_iff, Pi.zero_apply]

private theorem s5_03_sum_reindex_j9x4 {n b : ℕ} {X : Type*} (V : X → Fin n → ℤ) (α : Fin n → ℝ)
    (u : Fin b → X) :
    ∑ i, ∑ j : Fin n, α j * (V (u i) j : ℝ) = ∑ j, α j * (((∑ i, V (u i)) j : ℤ) : ℝ) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_apply]
  push_cast
  rw [Finset.mul_sum]

private theorem s5_03_moment_collisions_j9x4 {n : ℕ} {X : Type*} [Fintype X]
    (V : X → Fin n → ℤ) (b : ℕ) :
    (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1),
      ‖∑ x, eC (∑ j, α j * (V x j : ℝ))‖^(2*b)) =
      ∑ u : Fin b → X, ∑ v : Fin b → X, if ∑ i, V (u i) = ∑ i, V (v i) then (1:ℝ) else 0 := by
  classical
  let box := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1)
  let A (u : Fin b → X) := ∑ i, V (u i)
  have hpow (α : Fin n → ℝ) :
      (∑ x, eC (∑ j, α j * (V x j : ℝ)))^b
        = ∑ u : Fin b → X, eC (∑ j, α j * (((A u) j : ℤ) : ℝ)) := by
    rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [s5_03_eC_prod_j9x4, s5_03_sum_reindex_j9x4]
  have hpt (α : Fin n → ℝ) :
      ((‖∑ x, eC (∑ j, α j * (V x j : ℝ))‖^(2*b) : ℝ) : ℂ) =
      ∑ u : Fin b → X, ∑ v : Fin b → X,
        eC (∑ j, α j * (((A u - A v)) j : ℝ)) := by
    rw [Nat.mul_comm, pow_mul, ← norm_pow, hpow]
    push_cast
    rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [s5_03_conj_eC_j9x4, ← s5_03_eC_add_j9x4]
    congr 1
    rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.sub_apply]
    push_cast
    ring
  have hcompact : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hint (w : Fin n → ℤ) :
      MeasureTheory.IntegrableOn (fun α : Fin n → ℝ => eC (∑ j, α j * (w j : ℝ))) box := by
    apply ContinuousOn.integrableOn_compact hcompact
    apply Continuous.continuousOn
    change Continuous (fun α : Fin n → ℝ => eC (∑ j, α j * (w j : ℝ)))
    unfold eC
    fun_prop
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [hpt]
  rw [MeasureTheory.integral_finsetSum Finset.univ
      (fun u _ => MeasureTheory.integrable_finsetSum _ fun v _ => hint (A u - A v))]
  push_cast
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun v _ => hint (A u - A v))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [s5_03_char_integral_j9x4]
  simp only [sub_eq_zero, A]
  split_ifs <;> norm_num

private theorem equal_moments_translate_j9x4 {R ι : Type*} [CommRing R] [Fintype ι]
    (u v : ι → R) (c : R) (n : ℕ)
    (h : ∀ t ≤ n, ∑ i, u i ^ t = ∑ i, v i ^ t) :
    ∑ i, (u i + c) ^ n = ∑ i, (v i + c) ^ n := by
  simp only [add_pow]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro t ht
  simp_rw [← Finset.sum_mul, h t (by simpa using Finset.mem_range.mp ht)]

private theorem integral_eq_intervalPowerMoment_j9x4 (n P b : ℕ) :
    (∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0:ℝ) 1),
      ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x:ℝ)^(j.val+1))‖^(2*b)) =
      intervalPowerMoment n P b := by
  classical
  let V (x : Fin P) (j : Fin n) : ℤ := ((x.val : ℤ)+1)^(j.val+1)
  have hsum (α : Fin n → ℝ) :
      ∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x:ℝ)^(j.val+1)) =
        ∑ x : Fin P, eC (∑ j : Fin n, α j * (V x j : ℝ)) := by
    symm
    refine Finset.sum_bij (fun x _ => x.val+1) ?_ ?_ ?_ ?_
    · intro x _; simp only [Finset.mem_Icc]; omega
    · intro x _ y _ he; apply Fin.ext; omega
    · intro y hy
      have := Finset.mem_Icc.mp hy
      exact ⟨⟨y-1,by omega⟩,Finset.mem_univ _,by dsimp; omega⟩
    · intro x _
      change eC _ = eC _
      simp only [V]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
  rw [show (fun α : Fin n → ℝ => ‖∑ x ∈ Finset.Icc 1 P,
    eC (∑ j : Fin n, α j * (x:ℝ)^(j.val+1))‖^(2*b)) =
    (fun α => ‖∑ x : Fin P, eC (∑ j : Fin n, α j * (V x j : ℝ))‖^(2*b)) from
      funext fun α => by rw [hsum]]
  rw [s5_03_moment_collisions_j9x4]
  unfold intervalPowerMoment
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  let X (i : Fin b) : ℤ := (u i).val
  let Y (i : Fin b) : ℤ := (v i).val
  have translate (f g : Fin b → ℤ) (c : ℤ)
      (h : ∀ j : Fin n, ∑ i, f i^(j.val+1) = ∑ i, g i^(j.val+1)) (j : Fin n) :
      ∑ i, (f i+c)^(j.val+1) = ∑ i, (g i+c)^(j.val+1) := by
    apply equal_moments_translate_j9x4
    intro t ht
    cases t with
    | zero => simp
    | succ t => exact h ⟨t,by omega⟩
  have iff' : (∑ i, V (u i)) = (∑ i, V (v i)) ↔ powerSumVector n u = powerSumVector n v := by
    constructor
    · intro h
      have h' (j : Fin n) : ∑ i, (X i+1)^(j.val+1) = ∑ i, (Y i+1)^(j.val+1) := by
        simpa [V, X, Y, Finset.sum_apply] using congrFun h j
      funext j
      have hs := translate _ _ (-1) h' j
      simp only [add_neg_cancel, add_assoc, add_zero] at hs
      unfold powerSumVector
      dsimp only [X,Y] at hs
      exact_mod_cast hs
    · intro h
      have h' (j : Fin n) : ∑ i, (X i)^(j.val+1) = ∑ i, (Y i)^(j.val+1) := by
        dsimp only [X,Y]
        exact_mod_cast congrFun h j
      funext j
      simpa [V,X,Y,Finset.sum_apply] using translate _ _ 1 h' j
  by_cases h : powerSumVector n u = powerSumVector n v
  · rw [ite_eq_left (iff'.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt iff'.mp h), ite_eq_right h]

private theorem leaf_mvt_threshold_j9x4 :
    ∀ n : ℕ, 12 ≤ n → ∀ l : ℕ, 0 < l → ∀ P : ℕ, 0 < P →
      ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x : ℝ) ^ ((j : ℕ) + 1))‖ ^
          (2 * (n * l + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) : ℕ) <
        (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
        (P : ℝ) ^ ((2 * (n * l + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
          + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l) := by
  intro n hn l hl P hP
  rw [integral_eq_intervalPowerMoment_j9x4]
  simpa only [Nat.cast_add, Nat.cast_mul] using intervalPowerMoment_vinogradov n l P hn hl hP

private theorem leaf_integral_step_j9x4 :
    ∀ n : ℕ, 12 ≤ n → ∀ b : ℕ, ∀ P : ℕ, 0 < P →
      ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x : ℝ) ^ ((j : ℕ) + 1))‖ ^
          (2 * (Nat.succ b) : ℕ) ≤
        (P : ℝ) ^ 2 *
          ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
            ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x : ℝ) ^ ((j : ℕ) + 1))‖ ^
              (2 * (b) : ℕ) := by
  intro n _ b P hP
  set s : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1) with hs
  set S : (Fin n → ℝ) → ℂ :=
    fun α => ∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x : ℝ) ^ ((j : ℕ) + 1)) with hS
  have hScont : Continuous S := by
    refine continuous_finsetSum _ (fun x _ => ?_)
    refine (by unfold eC; fun_prop : Continuous fun t : ℝ => eC t).comp ?_
    refine continuous_finsetSum _ (fun j _ => ?_)
    exact (continuous_apply j).mul continuous_const
  have hle : ∀ α : Fin n → ℝ, ‖S α‖ ≤ (P : ℝ) := by
    intro α
    calc ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x : ℝ) ^ ((j : ℕ) + 1))‖
        ≤ ∑ x ∈ Finset.Icc 1 P, ‖eC (∑ j : Fin n, α j * (x : ℝ) ^ ((j : ℕ) + 1))‖ :=
          norm_sum_le _ _
      _ = ∑ x ∈ Finset.Icc 1 P, (1 : ℝ) := Finset.sum_congr rfl fun x _ => norm_eC _
      _ = (P : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
  have hscomp : IsCompact s := by rw [hs]; exact isCompact_univ_pi fun _ => isCompact_Icc
  have hint : ∀ k : ℕ, MeasureTheory.IntegrableOn (fun α : Fin n → ℝ => ‖S α‖ ^ k) s := by
    intro k
    exact ContinuousOn.integrableOn_compact hscomp (hScont.norm.pow k).continuousOn
  have key : ∀ α : Fin n → ℝ, ‖S α‖ ^ (2 * Nat.succ b) ≤ (P : ℝ) ^ 2 * ‖S α‖ ^ (2 * b) := by
    intro α
    have hstep : ‖S α‖ ^ (2 * Nat.succ b) = ‖S α‖ ^ (2 * b) * ‖S α‖ ^ 2 := by
      rw [show 2 * Nat.succ b = 2 * b + 2 from by omega, pow_add]
    have hsq : ‖S α‖ ^ 2 ≤ (P : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hle α) 2
    calc ‖S α‖ ^ (2 * Nat.succ b) = ‖S α‖ ^ (2 * b) * ‖S α‖ ^ 2 := hstep
      _ ≤ ‖S α‖ ^ (2 * b) * (P : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (P : ℝ) ^ 2 * ‖S α‖ ^ (2 * b) := by ring
  calc ∫ α in s, ‖S α‖ ^ (2 * Nat.succ b)
      ≤ ∫ α in s, (P : ℝ) ^ 2 * ‖S α‖ ^ (2 * b) :=
        MeasureTheory.integral_mono (hint (2 * Nat.succ b))
          (MeasureTheory.Integrable.const_mul (hint (2 * b)) _) key
    _ = (P : ℝ) ^ 2 * ∫ α in s, ‖S α‖ ^ (2 * b) := MeasureTheory.integral_const_mul _ _

private theorem leaf_rpow_step_identity_j9x4 :
    ∀ n : ℕ, 12 ≤ n → ∀ l : ℕ, 0 < l → ∀ b : ℕ, ∀ P : ℕ, 0 < P →
      (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
      (P : ℝ) ^ ((2 * (Nat.succ b) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
        + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l) =
        (P : ℝ) ^ 2 *
          ((20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
          (P : ℝ) ^ ((2 * (b) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
            + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l)) := by
  intro n _ l _ b P hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hcast : 2 * ((Nat.succ b : ℕ) : ℝ) = 2 * (b : ℝ) + 2 := by
    have hb : Nat.succ b = b + 1 := rfl
    rw [hb]
    push_cast
    ring
  have hexp : 2 * ((Nat.succ b : ℕ) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
        + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l =
      ((2 * (b : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
        + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l)) + 2 := by
    rw [hcast]
    ring
  have hp2 : (P : ℝ) ^ (2 : ℝ) = (P : ℝ) ^ 2 := by norm_num
  rw [hexp, Real.rpow_add hPpos, hp2]
  ring

private theorem karLemma1_of_threshold_j9x4 (n l : ℕ) (hn : 12 ≤ n) (hl : 0 < l)
    (P : ℕ) (hP : 0 < P) :
    ∀ b : ℕ, n * l + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊) ≤ b →
      ∫ α in Set.pi Set.univ (fun _ : Fin n => Set.Icc (0 : ℝ) 1),
        ‖∑ x ∈ Finset.Icc 1 P, eC (∑ j : Fin n, α j * (x : ℝ) ^ ((j : ℕ) + 1))‖ ^
          (2 * (b) : ℕ) <
        (20 * n : ℝ) ^ (((n * (n + 1) : ℕ) : ℝ) / 2 * l) *
        (P : ℝ) ^ ((2 * (b) : ℝ) - ((n * (n + 1) : ℕ) : ℝ) / 2
          + ((n * (n + 1) : ℕ) : ℝ) / 2 * (1 - 1 / (n : ℝ)) ^ l) := by
  intro b hb
  refine Nat.le_induction (m := n * l + (⌊((n * (n + 1) : ℕ) : ℝ) / 4 + 1⌋₊)) ?base ?step b hb
  case base =>
    have h := leaf_mvt_threshold_j9x4 n hn l hl P hP
    simpa using h
  case step =>
    intro m _ ih
    have hstep := leaf_integral_step_j9x4 n hn m P hP
    have hid := leaf_rpow_step_identity_j9x4 n hn l hl m P hP
    have hP2 : (0 : ℝ) < (P : ℝ) ^ 2 := pow_pos (by exact_mod_cast hP) 2
    rw [hid]
    exact lt_of_le_of_lt hstep (mul_lt_mul_of_pos_left ih hP2)

private theorem karLemma1_j9x4 : KarLemma1 := by
  intro n hn l hl b hb P hP
  exact karLemma1_of_threshold_j9x4 n l hn hl P hP b hb

private theorem karLemma2_j9x4 : KarLemma2 :=
  karLemma2_of_leaves karLemma1_j9x4

/-- LEAF. The first range of the estimate, `q ≤ P`: for `1 ≤ n`, `0 < m`, `0 < P`, `2 ≤ r ≤ n+1`,
a coefficient `α r = a/q + θ/q²` with `(a, q) = 1`, `1 < q < P^r`, `|θ| ≤ 1` and `q ≤ P`, the Weyl
sum is smaller than `(8n)^(n l/2) · m^(2ρ/τ) · P^(1-ρ)` with `τ = log q / log P`, `l` and `ρ` as
written below. This is the target's inequality on the small denominator range only, with `τ` at the
value `karTau` gives there; it asks for nothing on the other two ranges. Nonempty: `n = 1, m = 1,
P = 8, r = 2, a = 1, q = 2, θ = 0, α 2 = 1/2, α 1 = 0`. -/
theorem leaf_karLemma2_q_small :
    ∀ n m P : ℕ, 1 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
      ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
        α r = a / q + θ / (q : ℝ) ^ 2 → (q : ℝ) ≤ (P : ℝ) →
        let τ := Real.log (q : ℝ) / Real.log (P : ℝ)
        let l := Real.log (12 * n * (n + 1) / τ)
        let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
        ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ <
          (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr hsmall
  have h := karLemma2_j9x4 n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr
  simpa only [karTau, if_pos hsmall] using h

/-- LEAF. The second range of the estimate, `P < q ≤ P^(r-1)`: under the same hypotheses on
`n, m, P, r, α, a, q, θ` plus `P < q` and `q ≤ P^(r-1)`, the same Weyl sum is smaller than
`(8n)^(n l/2) · m^(2ρ/τ) · P^(1-ρ)` with `τ = 1` there, so `l = log(12 n (n+1))` and
`ρ = 1/(3 n² l)`. This is the second range only; it says nothing about `q ≤ P` or `P^(r-1) < q`.
For `r = 2` the range is empty, as it must be, since `P^(r-1) = P`; it is inhabited for `r ≥ 3`,
for example `n = 2, m = 1, P = 2, r = 3, a = 1, q = 3, θ = 0, α 3 = 1/3, α 1 = α 2 = 0`. -/
theorem leaf_karLemma2_q_unit :
    ∀ n m P : ℕ, 1 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
      ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
        α r = a / q + θ / (q : ℝ) ^ 2 → (P : ℝ) < (q : ℝ) →
        (q : ℝ) ≤ (P : ℝ) ^ (r - 1) →
        let τ := (1 : ℝ)
        let l := Real.log (12 * n * (n + 1) / τ)
        let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
        ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ <
          (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr hPq hunit
  have h := karLemma2_j9x4 n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr
  simpa only [karTau, if_neg (not_le.mpr hPq), if_pos hunit] using h

/-- LEAF. The third range of the estimate, `P^(r-1) < q`: under the same hypotheses on
`n, m, P, r, α, a, q, θ` plus `P < q` and `P^(r-1) < q`, the same Weyl sum is smaller than
`(8n)^(n l/2) · m^(2ρ/τ) · P^(1-ρ)` with `τ = r - log q / log P` there. This is the third range
only, the one where the approximation carries the largest `τ`; it says nothing about the two ranges
below it. Nonempty: `n = 1, m = 1, P = 2, r = 2, a = 1, q = 3, θ = 0, α 2 = 1/3, α 1 = 0`, where
`τ = 2 - log 3 / log 2 > 0`. -/
theorem leaf_karLemma2_q_large :
    ∀ n m P : ℕ, 1 ≤ n → 0 < m → 0 < P → ∀ α : ℕ → ℝ, ∀ r : ℕ, 2 ≤ r → r ≤ n + 1 →
      ∀ (a : ℤ) (q : ℕ) (θ : ℝ), Int.gcd a q = 1 → 1 < q → (q : ℝ) < (P : ℝ) ^ r → |θ| ≤ 1 →
        α r = a / q + θ / (q : ℝ) ^ 2 → (P : ℝ) < (q : ℝ) →
        (P : ℝ) ^ (r - 1) < (q : ℝ) →
        let τ := (r : ℝ) - Real.log (q : ℝ) / Real.log (P : ℝ)
        let l := Real.log (12 * n * (n + 1) / τ)
        let ρ := τ / (3 * (n : ℝ) ^ 2 * l)
        ‖∑ x ∈ Finset.Icc 1 P, eC (m * ∑ j ∈ Finset.Icc 1 (n + 1), α j * (x : ℝ) ^ j)‖ <
          (8 * n : ℝ) ^ (0.5 * n * l) * (m : ℝ) ^ (2 * ρ / τ) * (P : ℝ) ^ (1 - ρ) := by
  intro n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr hPq hlarge
  have h := karLemma2_j9x4 n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr
  simpa only [karTau, if_neg (not_le.mpr hPq), if_neg (not_le.mpr hlarge)] using h

/-- Assembly of `KarLemma2` from the three range leaves. The denominator is compared with `P` and
then with `P^(r-1)`; those two comparisons exhaust every `q`, and `karTau` is the matching branch
of its definition in each case, so the leaf of the case at hand has exactly the goal's shape. No
other input is used, and `sorry` is not used. -/
theorem leaf_karLemma2_split : KarLemma2 := by
  intro n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr
  by_cases hsmall : (q : ℝ) ≤ (P : ℝ)
  · simpa only [karTau, if_pos hsmall]
      using leaf_karLemma2_q_small n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr hsmall
  · have hPq : (P : ℝ) < (q : ℝ) := lt_of_not_ge hsmall
    by_cases hunit : (q : ℝ) ≤ (P : ℝ) ^ (r - 1)
    · simpa only [karTau, if_neg hsmall, if_pos hunit]
        using leaf_karLemma2_q_unit n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr hPq hunit
    · have hlarge : (P : ℝ) ^ (r - 1) < (q : ℝ) := lt_of_not_ge hunit
      simpa only [karTau, if_neg hsmall, if_neg hunit]
        using leaf_karLemma2_q_large n m P hn hm hP α r hr2 hr1 a q θ hgcd hq1 hqr hθ hαr hPq hlarge

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
