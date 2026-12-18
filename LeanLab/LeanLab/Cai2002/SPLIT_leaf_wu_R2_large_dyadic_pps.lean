/-
Split of the leaf `leaf_wu_R2_large_dyadic_pps` of Split118WuR2Large.lean, the dyadic
conductor block of the large-conductor case whose l sum has length at most
x^(1/2 + eps).

Three steps along the printed route of the block estimate:

* the coprimality condition on the inner von Mangoldt index is removed at an additive
  cost bounded by K Q' x^theta / log x^(A + 5) over the whole conductor block;
* one binary logarithm block of the unrestricted inner sum carries the estimate with one
  extra logarithm in the denominator, separately for prime and for higher prime power
  inner indices;
* the assembly partitions the l sum into binary logarithm blocks, splits each block into
  the prime and the prime power part by the triangle inequality, and budgets the one
  extra logarithm against the number of blocks, which is at most three times log x.

No definitions added. AI wrote the Lean code.
-/
import LeanLab.Cai2002.Split118WuR2Large
import LeanLab.Cai2002.Split118WuR2Removal

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma splitPPS_wuEm_congr {g g' : ℕ → ℝ} {L : ℕ} (hgg : ∀ l ∈ Icc 1 L, g l = g' l)
    (m : ℕ) {f : ℕ} (χ : DirichletCharacter ℂ f) (z h : ℝ) :
    wuEm g L m χ z h = wuEm g' L m χ z h := by
  unfold wuEm
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [hgg l (Finset.mem_filter.mp hl).1]

private lemma splitPPS_norm_cut {S : Finset ℕ} {u p q : ℕ → ℂ}
    (h : ∀ l ∈ S, u l = p l + q l) :
    ‖∑ l ∈ S, u l‖ ≤ ‖∑ l ∈ S, p l‖ + ‖∑ l ∈ S, q l‖ := by
  have hsum : ∑ l ∈ S, u l = ∑ l ∈ S, p l + ∑ l ∈ S, q l := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun l hl => h l hl)
  rw [hsum]
  exact norm_add_le _ _

open Classical in
private lemma splitPPS_norm_blocks (LL J : ℕ) (m : ℕ)
    (hJ : ∀ l : ℕ, l ≤ LL → Nat.log 2 l < J) (c : ℕ → ℂ) :
    ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime m), c l‖ ≤
      ∑ j ∈ range J, ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime m ∧ Nat.log 2 l = j), c l‖ := by
  have hmaps : ∀ l ∈ (Icc 1 LL).filter (fun l => l.Coprime m), Nat.log 2 l ∈ range J := by
    intro l hl
    rw [Finset.mem_filter, Finset.mem_Icc] at hl
    rw [Finset.mem_range]
    exact hJ l hl.1.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.filter_filter]

open Classical in
private lemma splitPPS_inner_cut {f : ℕ} (χ : DirichletCharacter ℂ f) (z hh : ℝ) (l : ℕ) :
    ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
      (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) =
      ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
          (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
        ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
            (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
  classical
  have hsplit : ∀ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
      ((if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0) +
        (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) =
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
    intro n hn
    by_cases hp : n.Prime
    · rw [if_pos hp, if_neg (not_not.mpr hp), add_zero]
    · rw [if_neg hp, if_pos hp, zero_add]
  calc ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)
      = ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
          ((if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0) + (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) :=
        Finset.sum_congr rfl (fun n hn => (hsplit n hn).symm)
    _ = (∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
          (if n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) +
        (∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh),
          (if ¬ n.Prime then (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) else 0)) := Finset.sum_add_distrib
    _ = ∑ n ∈ ((range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh)).filter
            (fun n => n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
        ∑ n ∈ ((range (⌊z + hh⌋₊ + 1)).filter (fun n => z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh)).filter
            (fun n => ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
    _ = ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
            (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) +
        ∑ n ∈ (range (⌊z + hh⌋₊ + 1)).filter (fun n =>
            (z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + hh) ∧ ¬ n.Prime), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) := by
        rw [Finset.filter_filter, Finset.filter_filter]

open Classical in
/-- LEAF: removal of the coprimality condition on the inner von Mangoldt index. For the
dyadic conductor block, the sum of the restricted exponential sums over primitive
characters is at most the same sum with the inner restriction dropped, plus a constant
times Q' x^theta / log x^(A + 5) collecting the non-coprime inner indices over the whole
block. The l sum may be assumed supported below x^(1/2 + eps), which holds here because
the block length x^((5 theta - 3)/2 - eps) is at most x^(1/2 + eps). -/
theorem leaf_wu_R2_large_dyadic_pps_coprime_removal :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∀ B : ℝ, 0 < B → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
                ‖wuEm g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (M f χ) χ (Z f χ) (H f χ)‖ ≤
          (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
          K * Q' * x ^ θ / log x ^ (A + 5) := by
  intro θ ε A hε hθ1 hθ2 hA _hlen B hB
  obtain ⟨C, hC, HC⟩ := leaf_wu_R2_removal_count
  have hδ0 : (0 : ℝ) < min ε (1 / 2) := lt_min hε (by norm_num)
  have hlo :=
    (Asymptotics.isLittleO_log_rpow_rpow_atTop (A + 8) hδ0).bound
      (show (0 : ℝ) < 1 / (8 * C) by positivity)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp hlo
  refine ⟨1, one_pos, max x1 (Real.exp 1), ?_⟩
  intro x hx g hg _hgsupp M H Z hMHZ Q' hQ'1 hQQ
  have hxe : Real.exp 1 ≤ x := (le_max_right _ _).trans hx
  have hxpos : 0 < x := (Real.exp_pos 1).trans_le hxe
  have hx1' : 1 ≤ x := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hx2 : 2 ≤ x := by
    have := Real.add_one_le_exp (1 : ℝ)
    have := Real.exp_one_gt_d9
    linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hxe
  have hLpos : 0 < Real.log x := by linarith
  have hLB : 1 ≤ Real.log x ^ B := Real.one_le_rpow hL1 hB.le
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLLdef
  have hLLle : (LL : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
    Nat.floor_le (Real.rpow_nonneg hxpos.le _)
  have hLLx : (LL : ℝ) ≤ x := hLLle.trans (by
    calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
      _ = x := Real.rpow_one x)
  have hQx : Q' ≤ x ^ (θ - 1 / 2) := hQQ.trans (div_le_self (Real.rpow_nonneg hxpos.le _) hLB)
  set Blk := (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)) with hBlk
  set Prim : (f : ℕ) → Finset (DirichletCharacter ℂ f) :=
    fun f => (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive) with hPrim
  set D : ℝ := C * Real.log x ^ 3 * (x ^ θ * LL / x + 1) with hD
  have hcount : ∀ f ∈ Blk, ∀ χ ∈ Prim f,
      ∑ l ∈ Icc 1 LL, ∑ n ∈ ((range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ)).filter
              (fun n => ¬ n.Coprime (M f χ)),
            ArithmeticFunction.vonMangoldt n ≤ D := by
    intro f _ χ _
    obtain ⟨hM1, hMQ, hH0, hHy, hZ1, hZ2⟩ := hMHZ f χ
    have hMx : (M f χ : ℝ) ≤ x := hMQ.trans
      ((div_le_self (Real.rpow_nonneg hxpos.le _) hLB).trans
        (by calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
              _ = x := Real.rpow_one x))
    have hHx : H f χ ≤ x := hHy.trans (by
      calc x ^ θ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1' hθ1
        _ = x := Real.rpow_one x)
    refine (HC x hx2 (M f χ) LL hM1 hMx hLLx (Z f χ) (H f χ) hZ1 hZ2 hH0 hHx).trans ?_
    rw [hD]
    have h4 : H f χ * LL / x ≤ x ^ θ * LL / x := by gcongr
    have h3 : 0 ≤ C * Real.log x ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) h3
  have hfQ : ∀ f ∈ Blk, (f : ℝ) ≤ 2 * Q' := by
    intro f hf
    rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
    exact (Nat.cast_le.mpr hf.1.2).trans (Nat.floor_le (by linarith))
  have hpairs : ∑ f ∈ Blk, ((Prim f).card : ℝ) ≤ 4 * Q' ^ 2 := by
    have hsub : Blk ⊆ Icc 1 ⌊2 * Q'⌋₊ := by
      intro f hf
      rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
      exact ⟨by omega, hf.1.2⟩
    have hcard : (Blk.card : ℝ) ≤ 2 * Q' := by
      refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by linarith)
    calc ∑ f ∈ Blk, ((Prim f).card : ℝ) ≤ ∑ f ∈ Blk, 2 * Q' := by
          refine Finset.sum_le_sum (fun f hf => ?_)
          refine (wu_char_card_le f (by omega) _).trans ?_
          exact (Nat.cast_le.mpr (Nat.totient_le f)).trans (hfQ f hf)
      _ = Blk.card * (2 * Q') := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * Q' * (2 * Q') := mul_le_mul_of_nonneg_right hcard (by linarith)
      _ = 4 * Q' ^ 2 := by ring
  have hsum : ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖wuEm g LL (M f χ) χ (Z f χ) (H f χ)‖ ≤
      ∑ f ∈ Blk, ∑ χ ∈ Prim f,
        ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)),
          (g l : ℂ) * χ (l : ZMod f) *
          ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
              Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ +
      ∑ f ∈ Blk, ((Prim f).card : ℝ) * D := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun f hf => ?_)
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun χ hχ => ?_)
    exact (wu_R2_removal_pointwise g hg LL (M f χ) χ (Z f χ) (H f χ)).trans
      (add_le_add le_rfl (hcount f hf χ hχ))
  have hD0 : 0 ≤ D := by positivity
  have hQLL : Q' * LL ≤ x ^ (1 - ε) := by
    calc Q' * LL ≤ x ^ (θ - 1 / 2) * x ^ ((5 * θ - 3) / 2 - ε) :=
          mul_le_mul hQx hLLle (Nat.cast_nonneg _) (Real.rpow_nonneg hxpos.le _)
      _ = x ^ ((θ - 1 / 2) + ((5 * θ - 3) / 2 - ε)) := (Real.rpow_add hxpos _ _).symm
      _ ≤ x ^ (1 - ε) := Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)
  have hsplit : x ^ (1 - min ε (1 / 2)) = x * x ^ (-(min ε (1 / 2))) := by
    rw [show (1 : ℝ) - min ε (1 / 2) = 1 + -(min ε (1 / 2)) by ring, Real.rpow_add hxpos,
      Real.rpow_one]
  have hinvδ : x ^ (-(min ε (1 / 2))) = 1 / x ^ (min ε (1 / 2)) := by
    rw [Real.rpow_neg hxpos.le]
    exact (one_div _).symm
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos _
  have hQ'x : Q' ≤ x ^ θ * x ^ (-(min ε (1 / 2))) := by
    have hexp : x ^ θ * x ^ (-(min ε (1 / 2))) = x ^ (θ - min ε (1 / 2)) := by
      rw [← Real.rpow_add hxpos]
      ring
    rw [hexp]
    refine hQx.trans (Real.rpow_le_rpow_of_exponent_le hx1' ?_)
    linarith
  have hkey : Q' * (x ^ θ * LL / x + 1) ≤ 2 * x ^ θ * x ^ (-(min ε (1 / 2))) := by
    have h1 : Q' * (x ^ θ * LL / x) ≤ x ^ θ * x ^ (-(min ε (1 / 2))) := by
      rw [show Q' * (x ^ θ * LL / x) = x ^ θ * (Q' * LL) / x by ring]
      rw [div_le_iff₀ hxpos]
      calc x ^ θ * (Q' * LL) ≤ x ^ θ * x ^ (1 - ε) := by gcongr
        _ ≤ x ^ θ * (x * x ^ (-(min ε (1 / 2)))) := by
            rw [← hsplit]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hx1' (by linarith)) hxθ.le
        _ = x ^ θ * x ^ (-(min ε (1 / 2))) * x := by ring
    have h2 : Q' ≤ x ^ θ * x ^ (-(min ε (1 / 2))) := hQ'x
    nlinarith
  have hlog : Real.log x ^ (A + 8) ≤ 1 / (8 * C) * x ^ (min ε (1 / 2)) := by
    have hxa := hx1 x ((le_max_left _ _).trans hx)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hLpos.le _),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hxa
    exact hxa
  have hpow : Real.log x ^ (A + 8) = Real.log x ^ 3 * Real.log x ^ (A + 5) := by
    rw [show A + 8 = (3 : ℝ) + (A + 5) by ring, Real.rpow_add hLpos, Real.rpow_natCast]
  have hP5 : 0 < Real.log x ^ (A + 5) := Real.rpow_pos_of_pos hLpos _
  have herr : ∑ f ∈ Blk, ((Prim f).card : ℝ) * D ≤ 1 * Q' * x ^ θ / log x ^ (A + 5) := by
    rw [← Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_right hpairs hD0).trans ?_
    rw [hD, one_mul, le_div_iff₀ hP5]
    have hQ0 : 0 ≤ Q' := by linarith
    calc 4 * Q' ^ 2 * (C * Real.log x ^ 3 * (x ^ θ * LL / x + 1)) * Real.log x ^ (A + 5)
        = 4 * C * Q' * (Q' * (x ^ θ * LL / x + 1)) *
            (Real.log x ^ 3 * Real.log x ^ (A + 5)) := by ring
      _ ≤ 4 * C * Q' * (2 * x ^ θ * x ^ (-(min ε (1 / 2)))) *
            (1 / (8 * C) * x ^ (min ε (1 / 2))) := by
          rw [← hpow]
          gcongr
      _ = Q' * x ^ θ * (x ^ (-(min ε (1 / 2))) * x ^ (min ε (1 / 2))) := by
          field_simp
          ring
      _ = Q' * x ^ θ := by
          rw [hinvδ, one_div, inv_mul_cancel₀ (Real.rpow_pos_of_pos hxpos _).ne', mul_one]
  exact hsum.trans (add_le_add le_rfl herr)

open Classical in
/-- LEAF: the prime part of one binary logarithm block. For a fixed binary logarithm j of
the l index, with 2^j at most the block length, the conductor block sum over primitive
characters of that l block, with the inner weight supported at primes only, carries the
estimate with one extra logarithm in the denominator. This is the main character sum
step of the block: the l indices form a dyadic range and the estimate is the hybrid
large sieve step of the block argument. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_part :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
      ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      n.Prime)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  sorry

open Classical in
/-- LEAF: the higher prime power part of one binary logarithm block. Same block, same
bound and same one extra logarithm as the prime part, for the complementary inner
indices, where the von Mangoldt weight is supported on proper prime powers. The inner
indices zero and one contribute nothing, so this is the smaller prime power error step
of the block argument. -/
theorem leaf_wu_R2_large_dyadic_pps_block_prime_power_part :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A → (5 * θ - 3) / 2 - ε ≤ 1 / 2 + ε →
      ∃ B : ℝ, 0 < B ∧ ∃ r : ℝ, 0 < r ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) → (∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g l = 0) →
      ∀ (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ) (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ),
        (∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / log x ^ B ∧
          0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x) →
      ∀ Q' : ℝ, log x ^ r ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / log x ^ B →
      ∀ j : ℕ, 2 ^ j ≤ ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ →
        ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                  (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    ((Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
                      ¬ n.Prime)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
          K * Q' * x ^ θ / log x ^ (A + 6) := by
  sorry

open Classical in
/-- Assembly of the split: the coprime removal leaf, the two block part leaves, and the
logarithmic budget of one extra logarithm against the number of binary logarithm blocks
of the l sum. -/
theorem leaf_wu_R2_large_dyadic_pps_split :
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
  intro θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B1, hB1, r1, hr1, K1, hK1, x1, H1⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_part θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨B2, hB2, r2, hr2, K2, hK2, x2, H2⟩ :=
    leaf_wu_R2_large_dyadic_pps_block_prime_power_part θ ε A hε hθ1 hθ2 hA hle
  obtain ⟨K3, hK3, x3, H3⟩ :=
    leaf_wu_R2_large_dyadic_pps_coprime_removal θ ε A hε hθ1 hθ2 hA hle (max B1 B2)
      (lt_max_of_lt_left hB1)
  have hK12 : (0 : ℝ) < K1 + K2 := add_pos hK1 hK2
  have hKpos : (0 : ℝ) < K3 + 3 * (K1 + K2) :=
    add_pos hK3 (mul_pos (by norm_num : (0 : ℝ) < 3) hK12)
  refine ⟨max B1 B2, lt_max_of_lt_left hB1, max r1 r2, lt_max_of_lt_left hr1,
    K3 + 3 * (K1 + K2), hKpos, max (max (max x1 x2) x3) 3, ?_⟩
  intro x hx g hg M H Z hMHZ Q' hFQ' hQQ
  have hx3 : 3 ≤ x := by
    linarith [hx, le_max_right (max (max x1 x2) x3) 3]
  have hxa : x1 ≤ x := by
    linarith [hx, le_max_left x1 x2, le_max_left (max x1 x2) x3,
      le_max_left (max (max x1 x2) x3) 3]
  have hxb : x2 ≤ x := by
    linarith [hx, le_max_right x1 x2, le_max_left (max x1 x2) x3,
      le_max_left (max (max x1 x2) x3) 3]
  have hxc : x3 ≤ x := by
    linarith [hx, le_max_right (max x1 x2) x3, le_max_left (max (max x1 x2) x3) 3]
  have hx1 : 1 ≤ x := by linarith
  have hxpos : (0 : ℝ) < x := by linarith
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hlogpos : 0 < Real.log x := by linarith
  have hlogx0 : Real.log x ≠ 0 := ne_of_gt hlogpos
  have hlogmono : ∀ a b : ℝ, a ≤ b → Real.log x ^ a ≤ Real.log x ^ b :=
    fun a b hab => Real.rpow_le_rpow_of_exponent_le hlog hab
  have hdiv : ∀ a b : ℝ, a ≤ b →
      x ^ (θ - 1 / 2) / Real.log x ^ b ≤ x ^ (θ - 1 / 2) / Real.log x ^ a :=
    fun a b hab => div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_pos_of_pos hlogpos _) (hlogmono a b hab)
  have hMHZ1 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c', d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_left _ _)), c', d, e, f'⟩
  have hMHZ2 : ∀ f χ, 1 ≤ M f χ ∧ (M f χ : ℝ) ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 ∧
      0 ≤ H f χ ∧ H f χ ≤ x ^ θ ∧ x / 2 < Z f χ ∧ Z f χ ≤ x := by
    intro f χ
    obtain ⟨a, b, c', d, e, f'⟩ := hMHZ f χ
    exact ⟨a, b.trans (hdiv _ _ (le_max_right _ _)), c', d, e, f'⟩
  have hQ11 : Real.log x ^ r1 ≤ Q' := (hlogmono _ _ (le_max_left _ _)).trans hFQ'
  have hQ12 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B1 := hQQ.trans (hdiv _ _ (le_max_left _ _))
  have hQ21 : Real.log x ^ r2 ≤ Q' := (hlogmono _ _ (le_max_right _ _)).trans hFQ'
  have hQ22 : Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B2 := hQQ.trans (hdiv _ _ (le_max_right _ _))
  have hQ1 : 1 ≤ Q' := (Real.one_le_rpow hlog hr1.le).trans hQ11
  have hQ'0 : (0 : ℝ) < Q' := lt_of_lt_of_le zero_lt_one hQ1
  have hxθ0 : (0 : ℝ) < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hP6 : (0 : ℝ) < Real.log x ^ (A + 6) := Real.rpow_pos_of_pos hlogpos (A + 6)
  have hP5 : (0 : ℝ) < Real.log x ^ (A + 5) := Real.rpow_pos_of_pos hlogpos (A + 5)
  have hL5z : Real.log x ^ (A + 5) ≠ 0 := ne_of_gt hP5
  have hR6 : (0 : ℝ) ≤ (K1 + K2) * Q' * x ^ θ / log x ^ (A + 6) :=
    div_nonneg (mul_nonneg (mul_nonneg hK12.le hQ'0.le) hxθ0.le) hP6.le
  set g' : ℕ → ℝ := fun l => if (l : ℝ) ≤ x ^ (1 / 2 + ε) then g l else 0 with hg'
  have hg'1 : ∀ n, |g' n| ≤ 1 := by
    intro n
    simp only [hg']
    split_ifs
    · exact hg n
    · simp
  have hg'2 : ∀ l : ℕ, x ^ (1 / 2 + ε) < (l : ℝ) → g' l = 0 := by
    intro l hl
    simp only [hg']
    rw [if_neg (not_le.mpr hl)]
  have hgg : ∀ l ∈ Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊, g l = g' l := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have h1 : (l : ℝ) ≤ x ^ ((5 * θ - 3) / 2 - ε) :=
      le_trans (Nat.cast_le.mpr hl.2) (Nat.floor_le (Real.rpow_nonneg (by linarith) _))
    have h2 : x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 / 2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hle
    simp only [hg']
    rw [if_pos (le_trans h1 h2)]
  simp only [splitPPS_wuEm_congr hgg]
  set LL : ℕ := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ with hLL
  set J : ℕ := Nat.log 2 LL + 1 with hJ
  set Sn : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ l =>
    (g' l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hSn
  set SnP : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ l =>
    (g' l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          (Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
            n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hSnP
  set SnN : (f : ℕ) → DirichletCharacter ℂ f → ℕ → ℂ := fun f χ l =>
    (g' l : ℂ) * χ (l : ZMod f) *
      ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
          (Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ) ∧
            ¬ n.Prime),
        (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f) with hSnN
  have hrem := H3 x hxc g' hg'1 hg'2 M H Z hMHZ Q' hQ1 hQQ
  have hblock : ∀ (j : ℕ) (f : ℕ) (χ : DirichletCharacter ℂ f) (l : ℕ),
      l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j) →
        Sn f χ l = SnP f χ l + SnN f χ l := by
    intro j f χ l hl
    simp only [hSn, hSnP, hSnN]
    rw [splitPPS_inner_cut χ (Z f χ) (H f χ) l]
    ring
  have hcut : ∀ (j : ℕ) (f : ℕ) (χ : DirichletCharacter ℂ f),
      ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ ≤ ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖ :=
    fun j f χ => splitPPS_norm_cut (fun l hl => hblock j f χ l hl)
  have hj : ∀ j ∈ range J,
      ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖) ≤
        (K1 + K2) * Q' * x ^ θ / log x ^ (A + 6) := by
    intro j hjr
    by_cases h2j : 2 ^ j ≤ LL
    · have key1 := H1 x hxa g' hg'1 hg'2 M H Z hMHZ1 Q' hQ11 hQ12 j h2j
      have key2 := H2 x hxb g' hg'1 hg'2 M H Z hMHZ2 Q' hQ21 hQ22 j h2j
      calc ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
            ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
              (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖)
          = ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ +
            ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
              ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖ := by
            simp only [Finset.sum_add_distrib]
        _ ≤ K1 * Q' * x ^ θ / log x ^ (A + 6) + K2 * Q' * x ^ θ / log x ^ (A + 6) := add_le_add key1 key2
        _ = (K1 + K2) * Q' * x ^ θ / log x ^ (A + 6) := by ring
    · have hSje : ∀ (f : ℕ) (χ : DirichletCharacter ℂ f),
        (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j) = ∅ := by
        intro f χ
        apply Finset.eq_empty_of_forall_notMem
        intro l hl
        exfalso
        rw [Finset.mem_filter, Finset.mem_Icc] at hl
        have hl0 : l ≠ 0 := by omega
        have hpp : 2 ^ Nat.log 2 l ≤ l := Nat.pow_log_le_self 2 hl0
        rw [hl.2.2] at hpp
        exact h2j (hpp.trans hl.1.2)
      rw [Finset.sum_eq_zero]
      · exact hR6
      · intro f _
        refine Finset.sum_eq_zero (fun χ _ => ?_)
        rw [hSje f χ]
        simp
  have hL2half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hJle : (J : ℝ) ≤ 3 * Real.log x := by
    rcases Nat.eq_zero_or_pos LL with h0 | hpos
    · rw [hJ, h0, Nat.log_zero_right]
      push_cast
      linarith
    · have hp : 2 ^ Nat.log 2 LL ≤ LL := Nat.pow_log_le_self 2 (by omega)
      have hLLx : (LL : ℝ) ≤ x := by
        refine (Nat.floor_le (Real.rpow_nonneg (by linarith) _)).trans ?_
        calc x ^ ((5 * θ - 3) / 2 - ε) ≤ x ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
          _ = x := Real.rpow_one x
      have h2x : ((2 : ℝ) ^ Nat.log 2 LL) ≤ x := by
        exact_mod_cast (show ((2 ^ Nat.log 2 LL : ℕ) : ℝ) ≤ x from
          (Nat.cast_le.mpr hp).trans hLLx)
      have hL2L : (Nat.log 2 LL : ℝ) * Real.log 2 ≤ Real.log x := by
        have hlogpow := Real.log_le_log
          (pow_pos (by norm_num : (0 : ℝ) < 2) (Nat.log 2 LL)) h2x
        rwa [Real.log_pow] at hlogpow
      have hhalf : (1 / 2 : ℝ) * (Nat.log 2 LL : ℝ) ≤ Real.log x := by
        have h1 : (Nat.log 2 LL : ℝ) * (1 / 2) ≤ (Nat.log 2 LL : ℝ) * Real.log 2 :=
          mul_le_mul_of_nonneg_left hL2half (Nat.cast_nonneg (Nat.log 2 LL))
        linarith
      have hres : (Nat.log 2 LL : ℝ) ≤ 2 * Real.log x := by linarith
      rw [hJ]
      push_cast
      linarith
  have hpow : Real.log x ^ (A + 6) = Real.log x ^ (A + 5) * Real.log x := by
    rw [show A + 6 = (A + 5) + 1 by ring, Real.rpow_add hlogpos, Real.rpow_one]
  have hmain : ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)), Sn f χ l‖ ≤
      ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖) := by
    calc _ ≤ ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          ∑ j ∈ range J, ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ :=
          Finset.sum_le_sum (fun f _ => Finset.sum_le_sum (fun χ _ =>
            splitPPS_norm_blocks LL J (M f χ) (fun l hl => by
              rw [hJ]
              have hm := Nat.log_mono_right (b := 2) hl
              omega) (Sn f χ)))
      _ = ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), Sn f χ l‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun f _ => ?_)
          rw [Finset.sum_comm]
      _ ≤ ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖) :=
          Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun f _ =>
            Finset.sum_le_sum (fun χ _ => hcut j f χ)))
  have hb4 : ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖) ≤
      3 * (K1 + K2) * Q' * x ^ θ / log x ^ (A + 5) := by
    have h2 : ∑ j ∈ range J, ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), (‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnP f χ l‖ + ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ) ∧ Nat.log 2 l = j), SnN f χ l‖) ≤
        J * ((K1 + K2) * Q' * x ^ θ / log x ^ (A + 6)) := by
      refine le_trans (Finset.sum_le_sum hj) ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h3 : J * ((K1 + K2) * Q' * x ^ θ / log x ^ (A + 6)) ≤
        3 * Real.log x * ((K1 + K2) * Q' * x ^ θ / log x ^ (A + 6)) :=
      mul_le_mul_of_nonneg_right hJle hR6
    have h4 : 3 * Real.log x * ((K1 + K2) * Q' * x ^ θ / log x ^ (A + 6)) =
        3 * (K1 + K2) * Q' * x ^ θ / log x ^ (A + 5) := by
      rw [hpow]
      field_simp
    exact le_trans (le_trans h2 h3) (le_of_eq h4)
  have hfin : ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
      ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive), ‖∑ l ∈ (Icc 1 LL).filter (fun l => l.Coprime (M f χ)), Sn f χ l‖ + K3 * Q' * x ^ θ / log x ^ (A + 5) ≤
      (K3 + 3 * (K1 + K2)) * Q' * x ^ θ / log x ^ (A + 5) := by
    have h1 := add_le_add (le_trans hmain hb4)
      (le_refl (K3 * Q' * x ^ θ / log x ^ (A + 5)))
    calc _ ≤ 3 * (K1 + K2) * Q' * x ^ θ / log x ^ (A + 5) + K3 * Q' * x ^ θ / log x ^ (A + 5) := h1
      _ = (K3 + 3 * (K1 + K2)) * Q' * x ^ θ / log x ^ (A + 5) := by ring
  refine hrem.trans ?_
  exact hfin

#print axioms leaf_wu_R2_large_dyadic_pps_split

end LeanLab.Cai2002
