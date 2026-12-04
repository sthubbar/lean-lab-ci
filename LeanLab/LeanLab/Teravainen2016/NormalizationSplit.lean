/-
P0076, Section 4, page 15, the lower bound for G_1 after display 4.3.
Split of the uniform normalization leaf paper_enveloping_normalization_input in
MainInputsRestriction.lean into two cited LEAF pieces, a proved Mertens step and a proved assembly.
The paper chain is G_1 of z at least 10^-10 times the product over w < p < z of
the inverse of 1 - omega p / p, which is at least 10^-20 times log N to the 3/2
times log w to the -3/2. The assembly also uses phi W / W at most 1 / log w.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MainInputsRestriction
import LeanLab.AlmostPrimes.Decomp1528b

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016


/- The proofs below are the in-tree proofs of the two cited LEAFs of G1LowerSplit.lean and of
the Rankin tail, copied here as private helpers because G1LowerSplit.lean imports this file
and importing it back would be a cycle. Their statements are unchanged. -/

/-- For 0 at most x at most 1/2 the inverse of 1 - x is at most exp 2x. -/
private theorem inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have h1 : 0 < 1 - x := by linarith
  rw [inv_le_comm₀ h1 (Real.exp_pos _), ← Real.exp_neg]
  have h2 := Real.add_one_le_exp (2 * x)
  have h3 : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by rw [← Real.exp_add]; simp
  have h4 : 0 < Real.exp (-(2 * x)) := Real.exp_pos _
  nlinarith

/-- Page 15, the Mertens comparison of the Euler products at z^(1/K) and at z.
PROVED: the product over z^(1/K) < p at most z, p > w, of the inverse of 1 - omega p / p is at most
exp of 4 times the sum of 1/p there, since omega p is at most 2 and p > 10, and that sum is at most
log K + 4 by the lab's clean mertens2_block in AlmostPrimes/Decomp1528b. -/
private theorem euler_product_level_change :
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, wBig ≤ w → ∀ z : ℝ, 1 ≤ z →
      ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z),
          (1 - (envelopingOmega w p : ℝ) / p)⁻¹ ≤
        C * ∏ p ∈ (range (⌊z ^ (1 / K)⌋₊ + 1)).filter
          (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z ^ (1 / K)),
            (1 - (envelopingOmega w p : ℝ) / p)⁻¹ := by
  intro K hK
  refine ⟨Real.exp (4 * (Real.log K + 4)), Real.exp_pos _, ?_⟩
  intro w hw z hz
  have hwBig1 : (10 : ℝ) ≤ wBig := by
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Real.one_le_rpow (by norm_num) (by positivity))
  have hw10 : (10 : ℝ) ≤ w := hwBig1.trans hw
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  set y := z ^ (1 / K) with hy
  have hy1 : 1 ≤ y := Real.one_le_rpow hz (by positivity)
  have hyz : y ≤ z := by
    calc y ≤ z ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hz (by rw [div_le_one hK0]; exact hK)
      _ = z := Real.rpow_one z
  set f : ℕ → ℝ := fun p => (1 - (envelopingOmega w p : ℝ) / p)⁻¹ with hf
  set Fz := (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z) with hFz
  set Fy := (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ y) with hFy
  set G := Fz.filter (fun p : ℕ => y < (p : ℝ)) with hG
  have hsplit : Fz.filter (fun p : ℕ => ¬ y < (p : ℝ)) = Fy := by
    ext p
    simp only [hFz, hFy, mem_filter, mem_range, not_lt]
    constructor
    · rintro ⟨⟨-, hp, hwp, -⟩, hpy⟩
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hpy), hp, hwp, hpy⟩
    · rintro ⟨-, hp, hwp, hpy⟩
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor (hpy.trans hyz)), hp, hwp, hpy.trans hyz⟩, hpy⟩
  have hprod : ∏ p ∈ Fz, f p = (∏ p ∈ G, f p) * ∏ p ∈ Fy, f p := by
    rw [← prod_filter_mul_prod_filter_not Fz (fun p : ℕ => y < (p : ℝ)), hsplit]
  -- facts on primes in Fz
  have hx : ∀ p ∈ Fz, 0 ≤ (envelopingOmega w p : ℝ) / p ∧ (envelopingOmega w p : ℝ) / p ≤ 1 / 2 ∧
      (envelopingOmega w p : ℝ) / p ≤ 2 * (1 / (p : ℝ)) := by
    intro p hp
    have h := (mem_filter.mp hp).2
    have h10 : (10 : ℝ) < p := lt_of_le_of_lt hw10 (by exact_mod_cast h.2.1)
    have hω : (envelopingOmega w p : ℝ) ≤ 2 := by
      unfold envelopingOmega; split_ifs <;> norm_num
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by linarith)]; linarith
    · rw [mul_one_div]; exact div_le_div_of_nonneg_right hω (by linarith)
  have hf0 : ∀ p ∈ Fz, 0 ≤ f p := by
    intro p hp
    have := hx p hp
    simp only [hf]; apply inv_nonneg.mpr; linarith
  have hGexp : ∏ p ∈ G, f p ≤ Real.exp (4 * ∑ p ∈ G, (1 : ℝ) / p) := by
    rw [mul_sum, Real.exp_sum]
    apply prod_le_prod₀ (fun p hp => hf0 p (filter_subset _ _ hp))
    intro p hp
    obtain ⟨h0, h12, h2⟩ := hx p (filter_subset _ _ hp)
    calc f p ≤ Real.exp (2 * ((envelopingOmega w p : ℝ) / p)) := inv_one_sub_le_exp_two_mul h0 h12
      _ ≤ Real.exp (4 * (1 / (p : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  have hFy0 : 0 ≤ ∏ p ∈ Fy, f p := by
    apply prod_nonneg; intro p hp
    rw [← hsplit] at hp
    exact hf0 p (filter_subset _ _ hp)
  -- bound the sum over G by Mertens
  set y' := max y (w : ℝ) with hy'
  have hy'2 : 2 ≤ y' := le_trans (by linarith) (le_max_right y (w : ℝ))
  have hGsum : ∑ p ∈ G, (1 : ℝ) / p ≤ Real.log K + 4 := by
    by_cases hzy : z < y'
    · have hGe : G = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        have h1 := (mem_filter.mp hp)
        have h2 := (mem_filter.mp h1.1).2
        have hpw : (w : ℝ) < p := by exact_mod_cast h2.2.1
        have : y' < p := max_lt h1.2 hpw
        linarith [h2.2.2]
      rw [hGe, sum_empty]
      have := Real.log_nonneg hK
      linarith
    · push Not at hzy
      have hM := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block hy'2 hzy
      have hsub : G ⊆ (Ioc ⌊y'⌋₊ ⌊z⌋₊).filter Nat.Prime := by
        intro p hp
        have h1 := (mem_filter.mp hp)
        have h2 := (mem_filter.mp h1.1).2
        have hpw : (w : ℝ) < p := by exact_mod_cast h2.2.1
        have hpy' : y' < p := max_lt h1.2 hpw
        simp only [mem_filter, mem_Ioc]
        refine ⟨⟨?_, Nat.le_floor h2.2.2⟩, h2.1⟩
        exact (Nat.floor_lt (by linarith)).mpr hpy'
      have hle := sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => by positivity : ∀ p ∈ (Ioc ⌊y'⌋₊ ⌊z⌋₊).filter Nat.Prime, p ∉ G → (0 : ℝ) ≤ 1 / p)
      have hlogy' : 1 ≤ Real.log y' := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1)
          (by linarith [Real.exp_one_lt_d9, le_max_right y (w : ℝ)])
      have h4 : 4 / Real.log y' ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hz1 : 1 < z := by linarith
      have hlogz : 0 < Real.log z := Real.log_pos hz1
      have hlogy : Real.log y = Real.log z / K := by
        rw [hy, Real.log_rpow (by linarith)]; ring
      have hll : Real.log (Real.log z) - Real.log (Real.log y') ≤ Real.log K := by
        have hyy' : Real.log y ≤ Real.log y' := Real.log_le_log (by linarith) (le_max_left _ _)
        have hpos : 0 < Real.log z / K := div_pos hlogz hK0
        have : Real.log (Real.log z / K) ≤ Real.log (Real.log y') :=
          Real.log_le_log hpos (by rw [← hlogy]; exact hyy')
        rw [Real.log_div hlogz.ne' hK0.ne'] at this
        linarith
      have := (abs_le.mp hM).2
      linarith
  have hfin : ∏ p ∈ G, f p ≤ Real.exp (4 * (Real.log K + 4)) :=
    hGexp.trans (Real.exp_le_exp.mpr (by linarith))
  change ∏ p ∈ Fz, f p ≤ _ * ∏ p ∈ Fy, f p
  rw [hprod]
  exact mul_le_mul_of_nonneg_right hfin hFy0



/-- A product of a finset of primes is squarefree. -/
private theorem squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) : Squarefree (∏ p ∈ s, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq)
  · intro p hp; exact (hs p hp).squarefree

/-- Page 15, statement of leaf_G1_ge_product_sub_tail, PROVED. Since 1 + h p equals the inverse of
1 - omega p / p for w < p, the Euler product at y is the sum of h d over the divisors d of the
squarefree P of y, and the divisors at most z are terms of G_1 of z, whose other terms are
nonnegative. -/
private theorem G1_ge_product_sub_tail_proved :
    ∀ w : ℕ, wBig ≤ w → ∀ y z : ℝ, 1 ≤ y → y ≤ z →
      (∏ p ∈ (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ y),
          (1 - (envelopingOmega w p : ℝ) / p)⁻¹) -
        ∑ d ∈ (envelopingPrimeProduct w y).divisors.filter (fun d : ℕ => z < (d : ℝ)), envelopingH w d ≤
          envelopingG w 1 z := by
  intro w hw y z hy hyz
  set F := (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ y) with hF
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (mem_filter.mp hp).2.1
  set P := envelopingPrimeProduct w y with hP
  have hPF : P = ∏ p ∈ F, p := rfl
  have hPsq : Squarefree P := hPF ▸ squarefree_prod_primes F hFp
  have hPpf : P.primeFactors = F := by rw [hPF]; exact Nat.primeFactors_prod hFp
  set g : ArithmeticFunction ℝ := ArithmeticFunction.prodPrimeFactors
    (fun p => (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ)) with hg
  have hgm : g.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  have hexp := hgm.prodPrimeFactors_one_add_of_squarefree hPsq
  have hgH : ∀ d ∈ P.divisors, g d = envelopingH w d := by
    intro d hd
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    have hdsq : Squarefree d := hPsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd)
    rw [hg, ArithmeticFunction.prodPrimeFactors_apply hd0, envelopingH]
    simp only [hdsq, ↓reduceIte]
  have hgp : ∀ p ∈ F, 1 + g p = (1 - (envelopingOmega w p : ℝ) / p)⁻¹ := by
    intro p hp
    have hpp := hFp p hp
    have hwp : w < p := (mem_filter.mp hp).2.2.1
    have hwBig1 : (10 : ℝ) ≤ wBig := by
      calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (Real.one_le_rpow (by norm_num) (by positivity))
    have h10 : (10 : ℝ) < p := lt_of_le_of_lt (hwBig1.trans hw) (by exact_mod_cast hwp)
    have hω : envelopingOmega w p ≤ 2 := by
      unfold envelopingOmega; split_ifs <;> norm_num
    have hωp : envelopingOmega w p < p := by
      have : (10 : ℕ) < p := by exact_mod_cast h10
      omega
    rw [hg, ArithmeticFunction.prodPrimeFactors_apply hpp.ne_zero, hpp.primeFactors,
      prod_singleton, Nat.cast_sub hωp.le]
    have hωr : (envelopingOmega w p : ℝ) < p := by exact_mod_cast hωp
    have hp0 : (0 : ℝ) < p := by linarith
    have h1 : (p : ℝ) - envelopingOmega w p ≠ 0 := by linarith
    rw [one_sub_div hp0.ne', inv_div]
    field_simp
    ring
  have hprod : (∏ p ∈ F, (1 - (envelopingOmega w p : ℝ) / p)⁻¹) =
      ∑ d ∈ P.divisors, envelopingH w d := by
    rw [← prod_congr rfl hgp, ← hPpf, hexp]
    exact sum_congr rfl hgH
  rw [hprod, ← sum_filter_add_sum_filter_not P.divisors (fun d : ℕ => z < (d : ℝ)),
    add_sub_cancel_left]
  unfold envelopingG
  apply sum_le_sum_of_subset_of_nonneg
  · intro d hd
    obtain ⟨hd, hdz⟩ := mem_filter.mp hd
    push Not at hdz
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, Nat.le_floor hdz⟩, ?_⟩
    simpa only [Nat.lcm_one_left] using hdz
  · intro d _ _
    exact envelopingH_nonneg w d


/-- Page 15, Rankin's trick, PROVED: for s at least 0 and z positive, the sum of h d over the
divisors d of P of y above z is at most z^-s times the sum of h d d^s over all divisors. -/
private theorem rankin_divisor_ineq (w : ℕ) (y z s : ℝ) (hs : 0 ≤ s) (hz : 0 < z) :
    ∑ d ∈ (envelopingPrimeProduct w y).divisors.filter (fun d : ℕ => z < (d : ℝ)),
        envelopingH w d ≤
      z ^ (-s) * ∑ d ∈ (envelopingPrimeProduct w y).divisors,
        envelopingH w d * (d : ℝ) ^ s := by
  rw [Finset.mul_sum]
  calc ∑ d ∈ (envelopingPrimeProduct w y).divisors.filter (fun d : ℕ => z < (d : ℝ)),
          envelopingH w d
      ≤ ∑ d ∈ (envelopingPrimeProduct w y).divisors.filter (fun d : ℕ => z < (d : ℝ)),
          z ^ (-s) * (envelopingH w d * (d : ℝ) ^ s) := by
        apply Finset.sum_le_sum
        intro d hd
        have hzd : z < (d : ℝ) := (Finset.mem_filter.mp hd).2
        have h1 : 1 ≤ z ^ (-s) * (d : ℝ) ^ s := by
          rw [Real.rpow_neg hz.le]
          have hzs : 0 < z ^ s := Real.rpow_pos_of_pos hz s
          have hle : z ^ s ≤ (d : ℝ) ^ s := Real.rpow_le_rpow hz.le hzd.le hs
          rw [inv_mul_eq_div, le_div_iff₀ hzs]
          linarith
        have hh := envelopingH_nonneg w d
        nlinarith
    _ ≤ ∑ d ∈ (envelopingPrimeProduct w y).divisors,
          z ^ (-s) * (envelopingH w d * (d : ℝ) ^ s) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro d _ _
        have := envelopingH_nonneg w d
        positivity

/-- Page 15, the expansion of the Euler product of 1 + h p p^s over w < p at most y into
the sum of h d d^s over the divisors d of the squarefree P of y, as for the identity behind
display 4.3 and reference 10 Chapter 7. PROVED from Mathlib's squarefree expansion of a
multiplicative function, since h d d^s is the product over the primes of d on squarefree d. -/
private theorem divisor_sum_euler_product :
    ∀ w : ℕ, ∀ y s : ℝ, 0 ≤ s →
      ∑ d ∈ (envelopingPrimeProduct w y).divisors, envelopingH w d * (d : ℝ) ^ s =
        ∏ p ∈ (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ y),
          (1 + envelopingH w p * (p : ℝ) ^ s) := by
  intro w y s _
  set S := (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ y) with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hP : envelopingPrimeProduct w y = ∏ p ∈ S, p := rfl
  have hPsq : Squarefree (∏ p ∈ S, p) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hSp a ha) (hSp b hb)).mpr hab)
    · intro p hp; exact (hSp p hp).squarefree
  set g : ℕ → ℝ := fun p => (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ) * (p : ℝ) ^ s
  set F : ArithmeticFunction ℝ := ArithmeticFunction.prodPrimeFactors g
  have hF : F.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors g
  have key : ∀ d : ℕ, Squarefree d → envelopingH w d * (d : ℝ) ^ s = F d := by
    intro d hd
    have hd0 : d ≠ 0 := hd.ne_zero
    simp only [F, ArithmeticFunction.prodPrimeFactors_apply hd0, envelopingH, ite_eq_left_of_eq_true _ _ (eq_true hd), g]
    rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun i _ => Nat.cast_nonneg i)]
    congr 2
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  have hprime : ∀ p : ℕ, p.Prime → envelopingH w p * (p : ℝ) ^ s = F p := fun p hp =>
    key p hp.squarefree
  rw [hP, Finset.sum_congr rfl (fun d hd => key d (Squarefree.squarefree_of_dvd
      (Nat.dvd_of_mem_divisors hd) hPsq))]
  rw [← hF.prodPrimeFactors_one_add_of_squarefree hPsq, Nat.primeFactors_prod hSp]
  exact Finset.prod_congr rfl (fun p hp => by rw [hprime p (hSp p hp)])

/-- Page 15, h at a prime p is omega p over p - omega p. -/
private theorem envelopingH_prime (w p : ℕ) (hp : p.Prime) :
    envelopingH w p = (envelopingOmega w p : ℝ) / (p - envelopingOmega w p : ℕ) := by
  unfold envelopingH
  rw [ite_eq_left_of_eq_true _ _ (eq_true hp.squarefree), hp.primeFactors, Finset.prod_singleton]

/-- Page 15, the Mertens comparison in Rankin's trick, reference 10 Chapter 7. PROVED.
With s = 1 / log y and y > 1, p^s - 1 is at most 2 s log p for p at most y, h p is at most
4 / p for p > 10, and 1 + h p equals the inverse of 1 - omega p / p, so the ratio of the two
products is at most exp of 8 s times the sum of log p / p over p at most y, which the lab's
clean Mertens first theorem bound mertens1_upper_nat in AlmostPrimes/Decomp1528a makes at
most exp of 8 times 1 + log 4, using log y at least 1 whenever a prime above w lies below y. -/
private theorem rankin_mertens_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, wBig ≤ w → ∀ y : ℝ, 1 < y →
      ∏ p ∈ (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ y),
          (1 + envelopingH w p * (p : ℝ) ^ (1 / Real.log y)) ≤
        C * ∏ p ∈ (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ y),
          (1 - (envelopingOmega w p : ℝ) / p)⁻¹ := by
  refine ⟨Real.exp (8 * (1 + Real.log 4)), Real.exp_pos _, ?_⟩
  intro w hw y hy
  have hwBig1 : (10 : ℝ) ≤ wBig := by
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Real.one_le_rpow (by norm_num) (by positivity))
  have hw10 : (10 : ℝ) ≤ w := hwBig1.trans hw
  set S := (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ y) with hS
  set s := 1 / Real.log y with hs
  have hlogy0 : 0 < Real.log y := Real.log_pos hy
  have hs0 : 0 < s := by positivity
  -- per prime facts
  have hfacts : ∀ p ∈ S, 0 ≤ envelopingH w p ∧
      1 + envelopingH w p = (1 - (envelopingOmega w p : ℝ) / p)⁻¹ ∧
      envelopingH w p ≤ 4 * (1 / (p : ℝ)) ∧
      (p : ℝ) ^ s - 1 ≤ 2 * (s * Real.log p) ∧ 1 ≤ Real.log y := by
    intro p hp
    have h := (mem_filter.mp hp).2
    have h10 : (10 : ℝ) < p := lt_of_le_of_lt hw10 (by exact_mod_cast h.2.1)
    have hω2 : envelopingOmega w p ≤ 2 := by unfold envelopingOmega; split_ifs <;> omega
    have hω : (envelopingOmega w p : ℝ) ≤ 2 := by exact_mod_cast hω2
    have hp10 : 10 < p := by exact_mod_cast h10
    have hcast : ((p - envelopingOmega w p : ℕ) : ℝ) = (p : ℝ) - envelopingOmega w p := by
      rw [Nat.cast_sub (by omega)]
    have hden : 0 < (p : ℝ) - envelopingOmega w p := by linarith
    have hω0 : (0 : ℝ) ≤ envelopingOmega w p := Nat.cast_nonneg _
    have hHp := envelopingH_prime w p h.1
    rw [hcast] at hHp
    have hp0 : (0 : ℝ) < p := by linarith
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    have hlogpy : Real.log p ≤ Real.log y := Real.log_le_log hp0 h.2.2
    have hlogy1 : 1 ≤ Real.log y := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9
      linarith [h.2.2]
    refine ⟨envelopingH_nonneg w p, ?_, ?_, ?_, hlogy1⟩
    · rw [hHp]
      have : (1 - (envelopingOmega w p : ℝ) / p) = ((p : ℝ) - envelopingOmega w p) / p := by
        field_simp
      rw [this, inv_div]
      field_simp
      ring
    · rw [hHp, div_le_iff₀ hden]
      rw [show 4 * (1 / (p : ℝ)) * ((p : ℝ) - envelopingOmega w p) =
        4 - 4 * envelopingOmega w p / p by field_simp]
      have : (envelopingOmega w p : ℝ) / p ≤ 2 / p := div_le_div_of_nonneg_right hω hp0.le
      have : 2 / (p : ℝ) ≤ 1 / 5 := by rw [div_le_iff₀ hp0]; linarith
      have : 4 * (envelopingOmega w p : ℝ) / p = 4 * ((envelopingOmega w p : ℝ) / p) := by ring
      linarith
    · have hx0 : 0 ≤ s * Real.log p := by positivity
      have hx1 : s * Real.log p ≤ 1 := by
        rw [hs, one_div, inv_mul_le_iff₀ hlogy0]; linarith
      rw [Real.rpow_def_of_pos hp0, mul_comm]
      have := Real.abs_exp_sub_one_sub_id_le (x := s * Real.log p) (by rw [abs_le]; constructor <;> linarith)
      rw [abs_le] at this
      nlinarith
  -- per prime product bound
  have hper : ∀ p ∈ S, 1 + envelopingH w p * (p : ℝ) ^ s ≤
      (1 - (envelopingOmega w p : ℝ) / p)⁻¹ *
        Real.exp (8 * (s * (Real.log p / p))) := by
    intro p hp
    obtain ⟨ha0, ha1, ha4, hts, -⟩ := hfacts p hp
    have h := (mem_filter.mp hp).2
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast h.1.one_lt.le
    have ht1 : 1 ≤ (p : ℝ) ^ s := Real.one_le_rpow hp1 hs0.le
    rw [← ha1]
    set a := envelopingH w p
    set t := (p : ℝ) ^ s
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hq : a * (t - 1) ≤ 8 * (s * (Real.log p / p)) := by
      have hb : a * (t - 1) ≤ (4 * (1 / (p : ℝ))) * (2 * (s * Real.log p)) :=
        mul_le_mul ha4 hts (by linarith) (by positivity)
      calc a * (t - 1) ≤ (4 * (1 / (p : ℝ))) * (2 * (s * Real.log p)) := hb
        _ = 8 * (s * (Real.log p / p)) := by field_simp; ring
    have he := Real.add_one_le_exp (a * (t - 1))
    have : Real.exp (a * (t - 1)) ≤ Real.exp (8 * (s * (Real.log p / p))) := Real.exp_le_exp.mpr hq
    have h1 : 1 + a * t ≤ (1 + a) * (1 + a * (t - 1)) := by
      nlinarith [mul_nonneg (mul_nonneg ha0 ha0) (sub_nonneg.mpr ht1)]
    calc 1 + a * t ≤ (1 + a) * (1 + a * (t - 1)) := h1
      _ ≤ (1 + a) * Real.exp (8 * (s * (Real.log p / p))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hprod := Finset.prod_le_prod₀ (fun p hp => by
      have := (hfacts p hp).1
      have : (0:ℝ) ≤ (p : ℝ) ^ s := Real.rpow_nonneg (Nat.cast_nonneg _) _
      positivity) hper
  rw [Finset.prod_mul_distrib, ← Real.exp_sum] at hprod
  refine hprod.trans ?_
  rw [mul_comm (Real.exp _)]
  have hE0 : 0 ≤ ∏ p ∈ S, (1 - (envelopingOmega w p : ℝ) / p)⁻¹ := by
    apply Finset.prod_nonneg; intro p hp
    rw [← (hfacts p hp).2.1]; linarith [(hfacts p hp).1]
  apply mul_le_mul_of_nonneg_left _ hE0
  apply Real.exp_le_exp.mpr
  rcases S.eq_empty_or_nonempty with hSe | ⟨q, hq⟩
  · rw [hSe, Finset.sum_empty]; positivity
  have hlogy1 := (hfacts q hq).2.2.2.2
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  -- Mertens
  have hy1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hM := LeanLab.AlmostPrimes.Decomp1528a.mertens1_upper_nat ⌊y⌋₊ hy1
  have hsub : S ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    have h := mem_filter.mp hp
    rw [Nat.primesLE, Nat.mem_primesBelow]
    exact ⟨Finset.mem_range.mp h.1, h.2.1⟩
  have hsum : ∑ p ∈ S, Real.log p / p ≤ ∑ p ∈ Nat.primesLE ⌊y⌋₊, Real.log p / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by
      have : (0:ℝ) ≤ Real.log p := Real.log_natCast_nonneg p
      positivity)
  have hfl : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y :=
    Real.log_le_log (by exact_mod_cast hy1) (Nat.floor_le (by linarith))
  have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  calc s * ∑ p ∈ S, Real.log p / p ≤ s * (Real.log y + Real.log 4) :=
        mul_le_mul_of_nonneg_left (by linarith) hs0.le
    _ = 1 + s * Real.log 4 := by rw [hs]; field_simp
    _ ≤ 1 + Real.log 4 := by
        have : s ≤ 1 := by rw [hs, div_le_one hlogy0]; exact hlogy1
        nlinarith

/-- Page 15, the Rankin bound, PROVED from the Rankin divisor inequality and the two lemmas
above, with K = max 1 of log 2C so that e^-K C is at most 1/2. Exactly the statement of
leaf_rankin_tail in G1LowerSplit.lean. -/
private theorem rankin_tail_of_leaves :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ w : ℕ, wBig ≤ w → ∀ z : ℝ, 1 ≤ z →
      ∑ d ∈ (envelopingPrimeProduct w (z ^ (1 / K))).divisors.filter (fun d : ℕ => z < (d : ℝ)),
          envelopingH w d ≤
        (1 / 2) * ∏ p ∈ (range (⌊z ^ (1 / K)⌋₊ + 1)).filter
          (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z ^ (1 / K)),
            (1 - (envelopingOmega w p : ℝ) / p)⁻¹ := by
  obtain ⟨C, hC, HC⟩ := rankin_mertens_ratio
  refine ⟨max 1 (Real.log (2 * C)), le_max_left _ _, ?_⟩
  set K := max 1 (Real.log (2 * C)) with hKdef
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_left _ _)
  intro w hw z hz
  rcases hz.lt_or_eq with hz1 | hz1
  · set y := z ^ (1 / K) with hydef
    have hz0 : 0 < z := lt_trans one_pos hz1
    have hlogz : 0 < Real.log z := Real.log_pos hz1
    have hy1 : 1 < y := Real.one_lt_rpow hz1 (by positivity)
    have hlogy : Real.log y = Real.log z * (1 / K) := by rw [hydef, Real.log_rpow hz0]; ring
    have hlogy0 : 0 < Real.log y := Real.log_pos hy1
    set s := 1 / Real.log y with hsdef
    have hs0 : 0 ≤ s := by positivity
    have hR := rankin_divisor_ineq w y z s hs0 hz0
    rw [divisor_sum_euler_product w y s hs0] at hR
    have hM := HC w hw y hy1
    have hzs : z ^ (-s) = Real.exp (-K) := by
      rw [Real.rpow_def_of_pos hz0, hsdef, hlogy]
      congr 1
      field_simp
    have hexp : Real.exp (-K) ≤ 1 / (2 * C) := by
      have : Real.log (2 * C) ≤ K := le_max_right _ _
      calc Real.exp (-K) ≤ Real.exp (-Real.log (2 * C)) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / (2 * C) := by
          rw [Real.exp_neg, Real.exp_log (by positivity)]; simp
    have hPnn : 0 ≤ ∏ p ∈ (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ y),
          (1 + envelopingH w p * (p : ℝ) ^ s) := by
      apply Finset.prod_nonneg
      intro p _
      have := envelopingH_nonneg w p
      positivity
    set A := ∏ p ∈ (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ y),
          (1 + envelopingH w p * (p : ℝ) ^ s)
    set E := ∏ p ∈ (range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ y),
          (1 - (envelopingOmega w p : ℝ) / p)⁻¹
    rw [hzs] at hR
    have hCE : 0 ≤ C * E := le_trans hPnn hM
    have h1 : Real.exp (-K) * A ≤ Real.exp (-K) * (C * E) :=
      mul_le_mul_of_nonneg_left hM (Real.exp_pos _).le
    have h2 : Real.exp (-K) * (C * E) ≤ 1 / (2 * C) * (C * E) :=
      mul_le_mul_of_nonneg_right hexp hCE
    have h3 : 1 / (2 * C) * (C * E) = 1 / 2 * E := by field_simp
    linarith
  · subst hz1
    have hy : (1 : ℝ) ^ (1 / K) = 1 := Real.one_rpow _
    have hempty : (range (⌊(1 : ℝ)⌋₊ + 1)).filter
        (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ 1) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Nat.floor_one, Finset.notMem_empty,
        iff_false, not_and]
      intro _ hp _ hp1
      have := hp.two_le
      have : (2 : ℝ) ≤ p := by exact_mod_cast this
      linarith
    simp only [envelopingPrimeProduct, hy, hempty, Finset.prod_empty, Nat.divisors_one]
    rw [Finset.filter_singleton]
    norm_num



/-- LEAF: page 15, first inequality of the display after display 4.3,
G_1 of z is at least 10^-10 times the product over w < p < z of the inverse of 1 - omega p / p.
Class HARD. It is the Selberg sieve lower bound for the truncated sum G_1 of the
dimension 3/2 multiplicative weight h, as in reference 18 Section 4 and reference 10 Chapter 7.
The prime range uses the inclusive endpoint p at most z of envelopingPrimeProduct, see the
endpoint QUESTION in PROGRESS.md; any positive constant is allowed. -/
theorem leaf_G1_ge_euler_product :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : ℕ, wBig ≤ w → ∀ z : ℝ, 1 ≤ z →
      c₀ * ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z),
          (1 - (envelopingOmega w p : ℝ) / p)⁻¹ ≤ envelopingG w 1 z := by
  obtain ⟨K, hK, HT⟩ := rankin_tail_of_leaves
  obtain ⟨C, hC, HC⟩ := euler_product_level_change K hK
  refine ⟨1 / (2 * C), by positivity, ?_⟩
  intro w hw z hz
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  have hy1 : 1 ≤ z ^ (1 / K) := Real.one_le_rpow hz (by positivity)
  have hyz : z ^ (1 / K) ≤ z := by
    calc z ^ (1 / K) ≤ z ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hz (by rw [div_le_one hK0]; exact hK)
      _ = z := Real.rpow_one z
  have hA := G1_ge_product_sub_tail_proved w hw (z ^ (1 / K)) z hy1 hyz
  have hT := HT w hw z hz
  have hCz := HC w hw z hz
  set Ey := ∏ p ∈ (range (⌊z ^ (1 / K)⌋₊ + 1)).filter
    (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z ^ (1 / K)), (1 - (envelopingOmega w p : ℝ) / p)⁻¹
  set Ez := ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z),
    (1 - (envelopingOmega w p : ℝ) / p)⁻¹
  have h1 : 1 / (2 * C) * Ez ≤ 1 / (2 * C) * (C * Ey) :=
    mul_le_mul_of_nonneg_left hCz (by positivity)
  have h2 : 1 / (2 * C) * (C * Ey) = (1 / 2) * Ey := by field_simp
  linarith


/-! ### Mertens for the character chi_4

The in-tree development of Davenport, *Multiplicative Number Theory*, Chapter 4 for chi_4,
copied here as private helpers from the downstream files MertensMod4Bias.lean and
MertensMod4Split.lean (which import this file, so they cannot be imported here).  It gives the
bounded bias between the classes 1 and 3 mod 4, hence the exponent 3/2 of the sieve dimension,
hence leaf_euler_product_ge_log_ratio. -/

section Chi4MertensHelpers

open scoped ArithmeticFunction.vonMangoldt
open Filter Real

section Chi4MertensAux

open scoped ArithmeticFunction.vonMangoldt
open Filter

/-- chi_4 on odd and even arguments. -/
private lemma chi4_odd_w (χ : ℕ → ℝ)
    (hχ : ∀ n, χ n = if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0) (j : ℕ) :
    χ (2 * j + 1) = (-1) ^ j ∧ χ (2 * j + 2) = 0 := by
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · refine ⟨?_, ?_⟩
    · rw [hχ, if_pos (by omega), pow_mul]; simp
    · rw [hχ, if_neg (by omega), if_neg (by omega)]
  · refine ⟨?_, ?_⟩
    · rw [hχ, if_neg (by omega), if_pos (by omega), pow_succ, pow_mul]; simp
    · rw [hχ, if_neg (by omega), if_neg (by omega)]

/-- the partial sums of chi_4 m / m are the Leibniz partial sums. -/
private lemma chi4_sum_alt_w (χ : ℕ → ℝ)
    (hχ : ∀ n, χ n = if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0) (j : ℕ) :
    ∑ m ∈ Ioc 0 (2 * j), χ m / m = ∑ i ∈ range j, (-1 : ℝ) ^ i * (1 / (2 * i + 1)) ∧
    ∑ m ∈ Ioc 0 (2 * j + 1), χ m / m = ∑ i ∈ range (j + 1), (-1 : ℝ) ^ i * (1 / (2 * i + 1)) := by
  induction j with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [show 2 * 0 + 1 = 1 by rfl]
    simp [hχ]
  | succ j ih =>
    have h1 : ∑ m ∈ Ioc 0 (2 * (j + 1)), χ m / m = ∑ m ∈ Ioc 0 (2 * j + 1), χ m / m := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.sum_Ioc_succ_top (by omega),
        show 2 * j + 1 + 1 = 2 * j + 2 by ring, (chi4_odd_w χ hχ j).2]
      simp
    refine ⟨by rw [h1, ih.2], ?_⟩
    rw [Finset.sum_Ioc_succ_top (by omega), h1, ih.2, sum_range_succ _ (j + 1),
      show 2 * (j + 1) + 1 = 2 * (j + 1) + 1 by rfl, (chi4_odd_w χ hχ (j + 1)).1]
    push_cast; ring

/-- alternating series remainder for the Leibniz series, Real.tendsto_sum_pi_div_four. -/
private lemma leibniz_alt_bound_w (j : ℕ) :
    |∑ i ∈ range j, (-1 : ℝ) ^ i * (1 / (2 * i + 1)) - π / 4| ≤ 1 / (2 * j + 1) := by
  set f : ℕ → ℝ := fun i => 1 / (2 * i + 1) with hf
  have hfa : Antitone f := antitone_iff_forall_lt.mpr fun a b hab => by
    simp only [hf]; gcongr
  have hl : Tendsto (fun n => ∑ i ∈ range n, (-1 : ℝ) ^ i * f i) atTop (nhds (π / 4)) := by
    have := Real.tendsto_sum_pi_div_four
    refine this.congr (fun n => ?_)
    apply sum_congr rfl; intro i _; simp [hf, div_eq_mul_inv]
  change |∑ i ∈ range j, (-1 : ℝ) ^ i * f i - π / 4| ≤ f j
  rcases Nat.even_or_odd' j with ⟨t, rfl | rfl⟩
  · have a := hfa.alternating_series_le_tendsto hl t
    have b := hfa.tendsto_le_alternating_series hl t
    rw [sum_range_succ, pow_mul] at b
    simp at b
    rw [abs_le]; constructor <;> linarith
  · have a := hfa.alternating_series_le_tendsto hl (t + 1)
    have b := hfa.tendsto_le_alternating_series hl t
    rw [show 2 * (t + 1) = 2 * t + 1 + 1 by ring, sum_range_succ, pow_succ, pow_mul] at a
    simp at a
    rw [abs_le]; constructor <;> linarith

/-- Proved, formerly a LEAF: Davenport Chapter 4 input, the Leibniz series with its alternating
tail bound: the partial sum of chi_4 m / m over 1 ≤ m ≤ k differs from L 1 chi_4 = pi / 4 by at
most 1 / k. From Real.tendsto_sum_pi_div_four and the alternating series remainder estimate. -/
private theorem leaf_chi4_leibniz_tail_w (χ : ℕ → ℝ)
    (hχ : ∀ n, χ n = if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0)
    (k : ℕ) (hk : 1 ≤ k) :
    |∑ m ∈ Ioc 0 k, χ m / m - π / 4| ≤ 1 / k := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [(chi4_sum_alt_w χ hχ j).1]
    refine (leibniz_alt_bound_w j).trans ?_
    have : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    push_cast
    gcongr; linarith
  · rw [(chi4_sum_alt_w χ hχ j).2]
    refine (leibniz_alt_bound_w (j + 1)).trans ?_
    push_cast
    gcongr; linarith

/-- chi_4 weighted partial sums are alternating sums over odd arguments. -/
private lemma chi4_sum_weighted_w (χ : ℕ → ℝ)
    (hχ : ∀ n, χ n = if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0)
    (w : ℕ → ℝ) (j : ℕ) :
    ∑ m ∈ Ioc 0 (2 * j), χ m * w m = ∑ i ∈ range j, (-1 : ℝ) ^ i * w (2 * i + 1) ∧
    ∑ m ∈ Ioc 0 (2 * j + 1), χ m * w m = ∑ i ∈ range (j + 1), (-1 : ℝ) ^ i * w (2 * i + 1) := by
  induction j with
  | zero =>
    refine ⟨by simp, ?_⟩
    rw [show 2 * 0 + 1 = 1 by rfl]
    simp [hχ]
  | succ j ih =>
    have h1 : ∑ m ∈ Ioc 0 (2 * (j + 1)), χ m * w m = ∑ m ∈ Ioc 0 (2 * j + 1), χ m * w m := by
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.sum_Ioc_succ_top (by omega),
        show 2 * j + 1 + 1 = 2 * j + 2 by ring, (chi4_odd_w χ hχ j).2]
      simp
    refine ⟨by rw [h1, ih.2], ?_⟩
    rw [Finset.sum_Ioc_succ_top (by omega), h1, ih.2, sum_range_succ _ (j + 1),
      (chi4_odd_w χ hχ (j + 1)).1]

/-- partial sums of an alternating series with antitone nonnegative terms lie in [0, h 0]. -/
private lemma alt_antitone_bound_w : ∀ (n : ℕ) (h : ℕ → ℝ), Antitone h → (∀ i, 0 ≤ h i) →
    0 ≤ ∑ i ∈ range n, (-1 : ℝ) ^ i * h i ∧ ∑ i ∈ range n, (-1 : ℝ) ^ i * h i ≤ h 0 := by
  intro n
  induction n with
  | zero => intro h _ h0; simp [h0 0]
  | succ n ih =>
    intro h ha h0
    have := ih (fun i => h (i + 1)) (fun a b hab => ha (by omega)) (fun i => h0 _)
    rw [sum_range_succ']
    simp only [pow_succ, pow_zero, one_mul, mul_neg_one, neg_mul, sum_neg_distrib] at this ⊢
    have h10 : h 1 ≤ h 0 := ha (by omega)
    constructor <;> linarith [this.1, this.2]

/-- Proved, formerly a LEAF: Davenport Chapter 4, the bound for the sum of chi_4 n log n / n over
n at most N: it is an alternating series in the odd n whose terms log n / n decrease for n at
least 3, so its partial sums are bounded, here by log 3 / 3. -/
private theorem leaf_chi4_log_sum_bounded_w (χ : ℕ → ℝ)
    (hχ : ∀ n, χ n = if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, |∑ n ∈ Ioc 0 N, χ n * log n / n| ≤ B := by
  set w : ℕ → ℝ := fun n => log n / n with hw
  set g : ℕ → ℝ := fun i => w (2 * (i + 1) + 1) with hg
  have hga : Antitone g := by
    intro a b hab
    simp only [hg, hw]
    have he : exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    apply Real.log_div_self_antitoneOn
    · simp only [Set.mem_Ici]; push_cast; linarith [(Nat.cast_nonneg a : (0:ℝ) ≤ a)]
    · simp only [Set.mem_Ici]; push_cast; linarith [(Nat.cast_nonneg b : (0:ℝ) ≤ b)]
    · push_cast; gcongr
  have hg0 : ∀ i, 0 ≤ g i := fun i => by
    simp only [hg, hw]; apply div_nonneg (Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)])) (by positivity)
  have key : ∀ j : ℕ, |∑ i ∈ range j, (-1 : ℝ) ^ i * w (2 * i + 1)| ≤ g 0 := by
    intro j
    rcases j with _ | j
    · simp [hg0 0]
    rw [sum_range_succ']
    have := alt_antitone_bound_w j g hga hg0
    have hw1 : w (2 * 0 + 1) = 0 := by simp [hw]
    rw [hw1, mul_zero, add_zero]
    have hre : ∑ i ∈ range j, (-1 : ℝ) ^ (i + 1) * w (2 * (i + 1) + 1) =
        -∑ i ∈ range j, (-1 : ℝ) ^ i * g i := by
      rw [← sum_neg_distrib]; apply sum_congr rfl; intro i _; simp [hg, pow_succ]
    rw [hre, abs_neg, abs_le]; constructor <;> linarith [this.1, this.2, hg0 0]
  refine ⟨g 0, hg0 0, fun N => ?_⟩
  have hcongr : ∀ M, ∑ n ∈ Ioc 0 M, χ n * log n / n = ∑ n ∈ Ioc 0 M, χ n * w n := fun M => by
    apply sum_congr rfl; intro n _; simp [hw, mul_div_assoc]
  rw [hcongr]
  rcases Nat.even_or_odd' N with ⟨j, rfl | rfl⟩
  · rw [(chi4_sum_weighted_w χ hχ w j).1]; exact key j
  · rw [(chi4_sum_weighted_w χ hχ w j).2]; exact key (j + 1)


/-- chi_4 is completely multiplicative. -/
private lemma chi4_mul_w (χ : ℕ → ℝ)
    (hχ : ∀ n, χ n = if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0) (a b : ℕ) :
    χ (a * b) = χ a * χ b := by
  rw [hχ, hχ a, hχ b, Nat.mul_mod]
  have ha := Nat.mod_lt a (show 4 > 0 by norm_num)
  have hb := Nat.mod_lt b (show 4 > 0 by norm_num)
  generalize a % 4 = r at *
  generalize b % 4 = s at *
  interval_cases r <;> interval_cases s <;> norm_num

/-- Proved, formerly a LEAF: Davenport Chapter 4, the identity log n = sum over d dividing n of
Lambda d together with complete multiplicativity of chi_4, regrouped by d with Mathlib's
ArithmeticFunction.sum_Ioc_mul_eq_sum_sum: the sum of chi_4 n log n / n over n at most N
equals the sum over d at most N of chi_4 d Lambda d / d times the partial sum of chi_4 m / m
over m at most N / d. -/
private theorem leaf_chi4_log_convolution_w (χ : ℕ → ℝ)
    (hχ : ∀ n, χ n = if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, χ n * log n / n =
      ∑ d ∈ Ioc 0 N, χ d * Λ d / d * ∑ m ∈ Ioc 0 (N / d), χ m / m := by
  let f : ArithmeticFunction ℝ := ⟨fun n => χ n * Λ n / n, by simp⟩
  let g : ArithmeticFunction ℝ := ⟨fun n => χ n / n, by simp⟩
  have h := ArithmeticFunction.sum_Ioc_mul_eq_sum_sum f g N
  have hf : ∀ n, f n = χ n * Λ n / n := fun n => rfl
  have hg : ∀ n, g n = χ n / n := fun n => rfl
  simp only [hf, hg] at h
  rw [← h]
  apply sum_congr rfl
  intro n hn
  rw [mem_Ioc] at hn
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a * g b)]
  simp only [hf, hg]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn.1
  rw [← ArithmeticFunction.vonMangoldt_sum, mul_sum, sum_div]
  apply sum_congr rfl
  intro i hi
  have hdvd : i ∣ n := Nat.dvd_of_mem_divisors hi
  have hipos : 0 < i := Nat.pos_of_dvd_of_pos hdvd hn.1
  have hmul : i * (n / i) = n := Nat.mul_div_cancel' hdvd
  have hcast : (i : ℝ) * ((n / i : ℕ) : ℝ) = n := by exact_mod_cast hmul
  have hchi : χ i * χ (n / i) = χ n := by rw [← chi4_mul_w χ hχ, hmul]
  have hir : (0 : ℝ) < i := by exact_mod_cast hipos
  have hqr : (0 : ℝ) < ((n / i : ℕ) : ℝ) := by
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hn.1 hdvd) hipos
  rw [← hcast, ← hchi]
  field_simp

/-! ### Private helpers for `leaf_vonMangoldt_nonprime_bounded_w` -/

/-- Partial sums of a geometric series of ratio at most `1 / 2` are at most `2`. -/
private lemma geom_series_le_two_w {r : ℝ} (h0 : 0 ≤ r) (h1 : 2 * r ≤ 1) :
    ∀ K : ℕ, ∑ j ∈ Finset.range K, r ^ j ≤ 2 := by
  have key : ∀ K : ℕ, ∑ j ∈ Finset.range K, r ^ j ≤ 2 - 2 * r ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, pow_succ]
      have hK : (0 : ℝ) ≤ r ^ K := pow_nonneg h0 K
      nlinarith
  intro K
  have h2 := key K
  have h3 : (0 : ℝ) ≤ 2 * r ^ K := by positivity
  linarith

/-- `∑ k ∈ Icc 2 K, f k` as a range sum of `f (j + 2)`. -/
private lemma sum_Icc_two_eq_sum_range_w (K : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 2 K, f k = ∑ j ∈ Finset.range (K - 1), f (j + 2) := by
  rcases lt_or_ge K 2 with hK | hK
  · have h1 : K = 0 ∨ K = 1 := by omega
    rcases h1 with rfl | rfl
    · rw [Finset.Icc_eq_empty (by omega)]
      simp
    · rw [Finset.Icc_eq_empty (by omega)]
      simp
  · have himg : Finset.Icc 2 K =
        (Finset.range (K - 1)).map ⟨fun j => j + 2, fun a b h => Nat.add_right_cancel h⟩ := by
      ext k
      constructor
      · intro hk
        rw [Finset.mem_Icc] at hk
        refine Finset.mem_map.2 ⟨k - 2, Finset.mem_range.2 (by omega), ?_⟩
        show k - 2 + 2 = k
        omega
      · intro hk
        rw [Finset.mem_map] at hk
        obtain ⟨j, hj, rfl⟩ := hk
        rw [Finset.mem_range] at hj
        rw [Finset.mem_Icc]
        show 2 ≤ j + 2 ∧ j + 2 ≤ K
        omega
    rw [himg, Finset.sum_map]
    rfl

/-- The tail `∑ k ∈ Icc 2 K, log p / p ^ k` is at most `2 log p / p ^ 2` for `p ≥ 2`. -/
private lemma log_div_pow_tail_le_w {p : ℝ} (hp : 2 ≤ p) (K : ℕ) :
    ∑ k ∈ Finset.Icc 2 K, Real.log p / p ^ k ≤ 2 * (Real.log p / p ^ 2) := by
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : (0 : ℝ) ≤ 1 / p := by positivity
  have hr1 : 2 * (1 / p) ≤ 1 := by
    have h2 : 2 / p ≤ 1 := by
      rw [div_le_one hp0]
      linarith
    calc 2 * (1 / p) = 2 / p := by ring
      _ ≤ 1 := h2
  have hstep : ∀ j : ℕ, Real.log p / p ^ (j + 2) = (Real.log p / p ^ 2) * (1 / p) ^ j := by
    intro j
    have hpw : p ^ (j + 2) = p ^ 2 * p ^ j := by ring
    have hinv : (1 / p) ^ j = (p ^ j)⁻¹ := by rw [one_div, inv_pow]
    rw [hpw, hinv]
    field_simp
  have hlog : (0 : ℝ) ≤ Real.log p / p ^ 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  rw [sum_Icc_two_eq_sum_range_w]
  rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.range (K - 1)) => hstep j)]
  rw [← Finset.mul_sum]
  have hg := geom_series_le_two_w hr0 hr1 (K - 1)
  calc (Real.log p / p ^ 2) * ∑ j ∈ Finset.range (K - 1), (1 / p) ^ j
      ≤ (Real.log p / p ^ 2) * 2 := by gcongr
    _ = 2 * (Real.log p / p ^ 2) := by ring

/-- On a prime power `Λ d / d = log p / p ^ k`, `p = minFac d`, `k` the exponent. -/
private lemma vonMangoldt_div_eq_w {d : ℕ} (hd : IsPrimePow d) :
    Λ d / (d : ℝ) =
      Real.log (d.minFac : ℝ) / (d.minFac : ℝ) ^ (d.factorization d.minFac) := by
  have hΛ : Λ d = Real.log (d.minFac : ℝ) := by
    rw [ArithmeticFunction.vonMangoldt_apply, if_pos hd]
  have hd_pow : (d : ℝ) = (d.minFac : ℝ) ^ (d.factorization d.minFac) := by
    rw [← Nat.cast_pow, hd.minFac_pow_factorization_eq]
  rw [hΛ, hd_pow]

/-- The non-prime part of the von Mangoldt sum is bounded by the box sum over primes `p` and
exponents `k` with `2 ≤ k ≤ log 2 N`. -/
private lemma nonprime_vonMangoldt_sum_le_w (N : ℕ) :
    ∑ d ∈ (Finset.Ioc 0 N).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ)
      ≤ ∑ p ∈ Nat.primesLE N,
          ∑ k ∈ Finset.Icc 2 (Nat.log 2 N), Real.log (p : ℝ) / (p : ℝ) ^ k := by
  set S : Finset ℕ := (Finset.Ioc 0 N).filter (fun d => ¬ d.Prime) with hS
  set Spp : Finset ℕ := S.filter IsPrimePow with hSpp
  have hzero : ∑ d ∈ S.filter (fun d => ¬ IsPrimePow d), Λ d / (d : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.mem_filter] at hd
    rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hd.2, zero_div]
  have ha : ∑ d ∈ S, Λ d / (d : ℝ) = ∑ d ∈ Spp, Λ d / (d : ℝ) := by
    have h := Finset.sum_filter_add_sum_filter_not S IsPrimePow (fun d => Λ d / (d : ℝ))
    rw [hzero, add_zero] at h
    exact h.symm
  have hinj : ∀ a ∈ Spp, ∀ b ∈ Spp,
      ((a.minFac, a.factorization a.minFac) : ℕ × ℕ)
        = ((b.minFac, b.factorization b.minFac) : ℕ × ℕ) → a = b := by
    intro a ha' b hb' hab
    have haP : IsPrimePow a := (Finset.mem_filter.1 ha').2
    have hbP : IsPrimePow b := (Finset.mem_filter.1 hb').2
    have h1 : a.minFac = b.minFac := congrArg Prod.fst hab
    have h2 : a.factorization a.minFac = b.factorization b.minFac := congrArg Prod.snd hab
    rw [← haP.minFac_pow_factorization_eq, ← hbP.minFac_pow_factorization_eq, h2, h1]
  have hstep : ∑ d ∈ Spp, Λ d / (d : ℝ)
      = ∑ q ∈ Spp.image (fun d => ((d.minFac, d.factorization d.minFac) : ℕ × ℕ)),
          Real.log (q.1 : ℝ) / (q.1 : ℝ) ^ q.2 := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun d hd => vonMangoldt_div_eq_w (Finset.mem_filter.1 hd).2
  have hsub : Spp.image (fun d => ((d.minFac, d.factorization d.minFac) : ℕ × ℕ))
      ⊆ Nat.primesLE N ×ˢ Finset.Icc 2 (Nat.log 2 N) := by
    intro q hq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hq
    obtain ⟨hdS, hdP⟩ := Finset.mem_filter.1 hd
    obtain ⟨hdI, hdnp⟩ := Finset.mem_filter.1 hdS
    obtain ⟨hd0, hdN⟩ := Finset.mem_Ioc.1 hdI
    have hprime : (d.minFac).Prime := Nat.minFac_prime hdP.ne_one
    have hk0 : d.factorization d.minFac ≠ 0 := Nat.factorization_minFac_ne_zero hdP.one_lt
    have hk2 : 2 ≤ d.factorization d.minFac := by
      rcases Nat.lt_or_ge (d.factorization d.minFac) 2 with h | h
      · have hk1 : d.factorization d.minFac = 1 := by omega
        exact absurd (by
          rw [← hdP.minFac_pow_factorization_eq, hk1, pow_one]
          exact hprime) hdnp
      · exact h
    have hpow : 2 ^ d.factorization d.minFac ≤ N := by
      calc 2 ^ d.factorization d.minFac ≤ d.minFac ^ d.factorization d.minFac :=
            Nat.pow_le_pow_left hprime.two_le _
        _ = d := hdP.minFac_pow_factorization_eq
        _ ≤ N := hdN
    rw [Finset.mem_product, Nat.mem_primesLE, Finset.mem_Icc]
    exact ⟨⟨le_trans (Nat.minFac_le hd0) hdN, hprime⟩, hk2,
      Nat.le_log_of_pow_le (by norm_num) hpow⟩
  have hnn : ∀ q ∈ Nat.primesLE N ×ˢ Finset.Icc 2 (Nat.log 2 N),
      (0 : ℝ) ≤ Real.log (q.1 : ℝ) / (q.1 : ℝ) ^ q.2 := by
    intro q hq
    obtain ⟨hq1, _⟩ := Finset.mem_product.1 hq
    have hqp : (q.1).Prime := (Nat.mem_primesLE.1 hq1).2
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast hqp.one_le)) (by positivity)
  calc ∑ d ∈ S, Λ d / (d : ℝ)
      = ∑ d ∈ Spp, Λ d / (d : ℝ) := ha
    _ = ∑ q ∈ Spp.image (fun d => ((d.minFac, d.factorization d.minFac) : ℕ × ℕ)),
          Real.log (q.1 : ℝ) / (q.1 : ℝ) ^ q.2 := hstep
    _ ≤ ∑ q ∈ Nat.primesLE N ×ˢ Finset.Icc 2 (Nat.log 2 N),
          Real.log (q.1 : ℝ) / (q.1 : ℝ) ^ q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => hnn q hq
    _ = ∑ p ∈ Nat.primesLE N,
          ∑ k ∈ Finset.Icc 2 (Nat.log 2 N), Real.log (p : ℝ) / (p : ℝ) ^ k :=
        Finset.sum_product _ _ _

/-- The majorant `∑ n, log n / n ^ 2` is summable. -/
private lemma summable_log_div_sq_w :
    Summable (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ 2) := by
  have hmaj : ∀ n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ 2 ≤ 2 / (n : ℝ) ^ ((3 : ℝ) / 2) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      norm_num
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast h
    have hl : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := Real.log_le_rpow_div hn.le (show (0 : ℝ) < 1 / 2 by norm_num)
      calc Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) / (1 / 2) := h1
        _ = 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by ring
    have hkey : (n : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2) = (n : ℝ) ^ 2 := by
      rw [← Real.rpow_add hn]
      rw [show (3 : ℝ) / 2 + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hs : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hn _
    have ht : (0 : ℝ) < (n : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hn _
    rw [← hkey]
    rw [div_le_div_iff₀ (by positivity) ht]
    have h2 : (0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := hs.le
    nlinarith [hl, h2, hs, ht]
  have hbase : Summable (fun n : ℕ => 2 / (n : ℝ) ^ ((3 : ℝ) / 2)) := by
    have h := (Real.summable_one_div_nat_rpow (p := (3 : ℝ) / 2)).mpr (by norm_num)
    simpa [div_eq_mul_inv] using h.mul_left 2
  exact Summable.of_nonneg_of_le
    (fun n => div_nonneg (Real.log_natCast_nonneg n) (by positivity)) hmaj hbase

/-- LEAF: Davenport Chapter 4, the passage from Lambda to primes, the character free part: the
prime powers p ^ k with k at least 2 contribute a bounded amount to the sums of Lambda d / d,
since Lambda p ^ k = log p and the sum over p and k at least 2 of log p / p ^ k is at most the
sum of log p / p p - 1, which converges. The d with Lambda d = 0 contribute nothing.
Class MEDIUM. -/
private theorem leaf_vonMangoldt_nonprime_bounded_w :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, ∑ d ∈ (Ioc 0 N).filter (fun d => ¬ d.Prime), Λ d / d ≤ B := by
  have hsumm := summable_log_div_sq_w
  refine ⟨2 * ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ 2, ?_, fun N => ?_⟩
  · have hnn : (0 : ℝ) ≤ ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
      tsum_nonneg fun n => div_nonneg (Real.log_natCast_nonneg n) (by positivity)
    linarith
  · have h1 := nonprime_vonMangoldt_sum_le_w N
    have h2 : ∑ p ∈ Nat.primesLE N,
          ∑ k ∈ Finset.Icc 2 (Nat.log 2 N), Real.log (p : ℝ) / (p : ℝ) ^ k
        ≤ ∑ p ∈ Nat.primesLE N, 2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun p hp => ?_
      exact log_div_pow_tail_le_w (by exact_mod_cast (Nat.mem_primesLE.1 hp).2.two_le) _
    have hsub2 : Nat.primesLE N ⊆ Finset.Icc 2 N := by
      intro p hp
      rw [Nat.mem_primesLE] at hp
      exact Finset.mem_Icc.2 ⟨hp.2.two_le, hp.1⟩
    have h3 : ∑ p ∈ Nat.primesLE N, 2 * (Real.log (p : ℝ) / (p : ℝ) ^ 2)
        ≤ 2 * ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ 2 := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      calc ∑ p ∈ Nat.primesLE N, Real.log (p : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ p ∈ Finset.Icc 2 N, Real.log (p : ℝ) / (p : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2
              (fun x _ _ => div_nonneg (Real.log_natCast_nonneg x) (by positivity))
        _ ≤ ∑' n : ℕ, Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
            hsumm.sum_le_tsum _ (fun i _ => div_nonneg (Real.log_natCast_nonneg i) (by positivity))
    exact le_trans h1 (le_trans h2 h3)

/-- Proved from leaf_vonMangoldt_nonprime_bounded_w, formerly a LEAF: Davenport Chapter 4, the
passage from Lambda to primes: the primes d give exactly the prime sum since Lambda p = log p,
and the rest is bounded in absolute value by the sum of Lambda d / d over nonprime d. -/
private theorem leaf_chi4_prime_powers_w (χ : ℕ → ℝ)
    (hχ : ∀ n, χ n = if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ,
      |∑ d ∈ Ioc 0 N, χ d * Λ d / d - ∑ p ∈ Nat.primesLE N, χ p * log p / p| ≤ B := by
  obtain ⟨B, hB, HB⟩ := leaf_vonMangoldt_nonprime_bounded_w
  refine ⟨B, hB, fun N => ?_⟩
  have hset : (Ioc 0 N).filter Nat.Prime = Nat.primesLE N := by
    ext p
    simp only [mem_filter, mem_Ioc, Nat.primesLE, Nat.primesBelow, mem_range]
    constructor
    · rintro ⟨⟨_, h2⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨h1, hp⟩; exact ⟨⟨hp.pos, by omega⟩, hp⟩
  have hsplit := (sum_filter_add_sum_filter_not (Ioc 0 N) Nat.Prime (fun d => χ d * Λ d / d)).symm
  have hprime : ∑ d ∈ (Ioc 0 N).filter Nat.Prime, χ d * Λ d / d =
      ∑ p ∈ Nat.primesLE N, χ p * log p / p := by
    rw [hset]; apply sum_congr rfl; intro p hp
    have hp' : p.Prime := (Nat.mem_primesLE.1 hp).2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp']
  rw [hsplit, hprime, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun d _ => ?_).trans (HB N))
  have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_div, abs_mul, abs_of_nonneg hΛ, Nat.abs_cast]
  have hχ1 : |χ d| ≤ 1 := by rw [hχ]; split_ifs <;> simp
  gcongr
  calc |χ d| * Λ d ≤ 1 * Λ d := by gcongr
    _ = Λ d := one_mul _

private lemma chi4_abs_le_w (χ : ℕ → ℝ)
    (hχ : ∀ n, χ n = if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0) (n : ℕ) :
    |χ n| ≤ 1 := by
  rw [hχ]; split_ifs <;> simp

/-- floor bound: for 1 ≤ d ≤ N, the reciprocal of N / d is at most 2 d / N. -/
private lemma inv_div_le_w {N d : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    (1 : ℝ) / ((N / d : ℕ) : ℝ) ≤ 2 * d / N := by
  have hq : 1 ≤ N / d := (Nat.one_le_div_iff hd).2 hdN
  have hN : N < 2 * (N / d) * d := by
    have h1 := Nat.div_add_mod N d
    have h2 := Nat.mod_lt N hd
    have h3 : d ≤ d * (N / d) := Nat.le_mul_of_pos_right d hq
    nlinarith
  have hNr : (N : ℝ) ≤ 2 * ((N / d : ℕ) : ℝ) * d := by exact_mod_cast hN.le
  have hqpos : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hq
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le hd hdN)
  rw [div_le_div_iff₀ hqpos hNpos]
  linarith

/-- The Chebyshev step: Davenport Chapter 4 with Mathlib's Chebyshev.psi_le_const_mul_self.
Pi / 4 times the sum of chi_4 d Lambda d / d over d at most N is bounded. -/
private theorem chi4_vonMangoldt_bounded_w (χ : ℕ → ℝ)
    (hχ : ∀ n, χ n = if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, |∑ d ∈ Ioc 0 N, χ d * Λ d / d| ≤ B := by
  obtain ⟨BU, hBU, HU⟩ := leaf_chi4_log_sum_bounded_w χ hχ
  set C : ℝ := Real.log 4 + 4
  have hC : 0 ≤ C := by positivity
  refine ⟨2 * (BU + 2 * C), by positivity, ?_⟩
  intro N
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0; simp; positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  set T := ∑ d ∈ Ioc 0 N, χ d * Λ d / d
  set E := ∑ d ∈ Ioc 0 N, χ d * Λ d / d * (∑ m ∈ Ioc 0 (N / d), χ m / m - π / 4)
  have hid : π / 4 * T = ∑ n ∈ Ioc 0 N, χ n * log n / n - E := by
    rw [leaf_chi4_log_convolution_w χ hχ N]
    simp only [E, T]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl; intro d _; ring
  have hE : |E| ≤ 2 * C := by
    calc |E| ≤ ∑ d ∈ Ioc 0 N, |χ d * Λ d / d * (∑ m ∈ Ioc 0 (N / d), χ m / m - π / 4)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Ioc 0 N, 2 / (N : ℝ) * Λ d := by
          apply sum_le_sum; intro d hd
          rw [mem_Ioc] at hd
          have hdpos : (0 : ℝ) < d := by exact_mod_cast hd.1
          have hq : 1 ≤ N / d := (Nat.one_le_div_iff hd.1).2 hd.2
          have hL := leaf_chi4_leibniz_tail_w χ hχ (N / d) hq
          have hI := inv_div_le_w hd.1 hd.2
          have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hΛ, abs_of_pos hdpos]
          have hχ1 := chi4_abs_le_w χ hχ d
          calc |χ d| * Λ d / d * |∑ m ∈ Ioc 0 (N / d), χ m / m - π / 4|
              ≤ 1 * Λ d / d * (2 * d / N) := by
                gcongr
                exact hL.trans hI
            _ = 2 / (N : ℝ) * Λ d := by field_simp
      _ = 2 / (N : ℝ) * Chebyshev.psi N := by
          rw [← mul_sum, Chebyshev.psi, Nat.floor_natCast]
      _ ≤ 2 / (N : ℝ) * (C * N) := by
          gcongr; exact Chebyshev.psi_le_const_mul_self hNr.le
      _ = 2 * C := by field_simp
  have hT : π / 4 * |T| ≤ BU + 2 * C := by
    have h1 : |π / 4 * T| ≤ BU + 2 * C := by
      rw [hid]
      calc _ ≤ |∑ n ∈ Ioc 0 N, χ n * log n / n| + |E| := abs_sub _ _
        _ ≤ _ := add_le_add (HU N) hE
    rwa [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 4)] at h1
  have hpi : (1 : ℝ) / 2 ≤ π / 4 := by linarith [Real.pi_gt_three]
  nlinarith [abs_nonneg T]

/-- leaf_mertens_chi4 from the four LEAFs above, Davenport Chapter 4. -/
private theorem mertens_chi4_of_leaves_w :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ x : ℝ, 2 ≤ x →
      |∑ p ∈ Nat.primesLE ⌊x⌋₊,
        (if p % 4 = 1 then (1 : ℝ) else if p % 4 = 3 then -1 else 0) * log p / p| ≤ B₀ := by
  set χ : ℕ → ℝ := fun n => if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0 with hχd
  have hχ : ∀ n, χ n = if n % 4 = 1 then (1 : ℝ) else if n % 4 = 3 then -1 else 0 :=
    fun n => rfl
  obtain ⟨B1, hB1, H1⟩ := chi4_vonMangoldt_bounded_w χ hχ
  obtain ⟨B2, hB2, H2⟩ := leaf_chi4_prime_powers_w χ hχ
  refine ⟨B1 + B2, by positivity, fun x _ => ?_⟩
  set N := ⌊x⌋₊
  have h := H2 N
  have h1 := H1 N
  change |∑ p ∈ Nat.primesLE N, χ p * log p / p| ≤ B1 + B2
  have := abs_sub_abs_le_abs_sub (∑ p ∈ Nat.primesLE N, χ p * log p / p)
    (∑ d ∈ Ioc 0 N, χ d * Λ d / d)
  rw [abs_sub_comm] at this
  linarith


end Chi4MertensAux

/-- Abel summation for the sum of chi_4 p / p over a block of primes, for any weight chi, the weighted form of
abel_recip in AlmostPrimes/Decomp1528b. -/
private theorem abel_weighted_ns (χ : ℕ → ℝ) {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime,
        χ p / p =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊,
          χ p * log p / p) / log x -
        (∑ p ∈ Nat.primesLE ⌊y⌋₊,
          χ p * log p / p) / log y +
        ∫ t in y..x, (∑ p ∈ Nat.primesLE ⌊t⌋₊,
          χ p * log p / p) /
            (t * log t ^ 2) := by
  let c : ℕ → ℝ := fun n => if n.Prime then χ n * log n / n else 0
  let f : ℝ → ℝ := fun t => (log t)⁻¹
  have hs (t : ℝ) : (∑ k ∈ Icc 0 ⌊t⌋₊, c k) =
      ∑ p ∈ Nat.primesLE ⌊t⌋₊, χ p * log p / p := by
    simp only [c, ← sum_filter]
    congr 1
    ext k
    simp [Nat.mem_primesLE]
  have hd (t : ℝ) (ht : 1 < t) : HasDerivAt f (-(1 / (t * log t ^ 2))) t := by
    have ht0 : t ≠ 0 := by linarith
    have hl : log t ≠ 0 := (Real.log_pos ht).ne'
    convert (Real.hasDerivAt_log ht0).inv hl using 1
    field_simp
  have hc : ContinuousOn (fun t : ℝ => -(1 / (t * log t ^ 2))) (Set.Icc y x) := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl : log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hden : t * log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hl)
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := assumption)
  have hi : MeasureTheory.IntegrableOn (deriv f) (Set.Icc y x) := by
    exact hc.integrableOn_Icc.congr_fun
      (fun t ht => (hd t (by linarith [ht.1])).deriv.symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul c (by linarith : 0 ≤ y) hyx
    (fun t ht => (hd t (by linarith [ht.1])).differentiableAt) hi
  have hleft : (∑ k ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, f k * c k) =
      ∑ p ∈ (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime, χ p / p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    dsimp [f, c]
    split_ifs with hp
    · have hl : log (p : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
      field_simp
    · simp
  have hI : (∫ t in Set.Ioc y x, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, c k) =
      -(∫ t in y..x, (∑ p ∈ Nat.primesLE ⌊t⌋₊, χ p * log p / p) / (t * log t ^ 2)) := by
    rw [← intervalIntegral.integral_of_le hyx, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hyx] at ht
    change deriv f t * (∑ k ∈ Icc 0 ⌊t⌋₊, c k) =
      -((∑ p ∈ Nat.primesLE ⌊t⌋₊, χ p * log p / p) / (t * log t ^ 2))
    rw [(hd t (by linarith [ht.1])).deriv, hs]
    ring
  rw [hleft, hs, hs, hI] at h
  simpa [f, div_eq_mul_inv, mul_comm, sub_neg_eq_add] using h

/-- The statement of leaf_mertens_mod4_bias, CONDITIONAL ON mertens_chi4_of_leaves_w.
Abel summation gives a block bound 2 B_0 / log y, and log 2 is above 1/2. -/
private theorem leaf_mertens_mod4_bias_proved :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y x : ℝ, 2 ≤ y → y ≤ x →
      ∑ p ∈ ((Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime).filter (fun p => p % 4 = 1), (1 : ℝ) / p -
        ∑ p ∈ ((Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime).filter (fun p => p % 4 = 3), (1 : ℝ) / p ≤ B := by
  obtain ⟨B₀, hB₀, H⟩ := mertens_chi4_of_leaves_w
  refine ⟨4 * B₀, by positivity, ?_⟩
  intro y x hy hyx
  set χ : ℕ → ℝ := fun p => if p % 4 = 1 then (1 : ℝ) else if p % 4 = 3 then -1 else 0 with hχ
  set F := (Ioc ⌊y⌋₊ ⌊x⌋₊).filter Nat.Prime
  have heq : ∑ p ∈ F.filter (fun p => p % 4 = 1), (1 : ℝ) / p -
      ∑ p ∈ F.filter (fun p => p % 4 = 3), (1 : ℝ) / p = ∑ p ∈ F, χ p / p := by
    rw [Finset.sum_filter (s := F), Finset.sum_filter (s := F), ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    simp only [hχ]
    split_ifs with h1 h3 <;> first | omega | ring
  rw [heq, abel_weighted_ns χ hy hyx]
  have hx2 : 2 ≤ x := hy.trans hyx
  have hl2 : (1 / 2 : ℝ) < log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hly : 1 / 2 < log y := lt_of_lt_of_le hl2 (Real.log_le_log (by norm_num) hy)
  have hlx : 1 / 2 < log x := lt_of_lt_of_le hl2 (Real.log_le_log (by norm_num) hx2)
  have hlyp : 0 < log y := by linarith
  have hlxp : 0 < log x := by linarith
  set Bf : ℝ → ℝ := fun t => ∑ p ∈ Nat.primesLE ⌊t⌋₊, χ p * log p / p with hBf
  let w : ℝ → ℝ := fun t => 1 / (t * log t ^ 2)
  have hwi : IntervalIntegrable w MeasureTheory.volume y x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hyx]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hl : log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hden : t * log t ^ 2 ≠ 0 := mul_ne_zero ht0 (pow_ne_zero 2 hl)
    apply ContinuousAt.continuousWithinAt
    dsimp [w]
    fun_prop (disch := assumption)
  have hint : (∫ t in y..x, w t) = 1 / log y - 1 / log x := by
    have hd : ∀ t ∈ Set.uIcc y x,
        HasDerivAt (fun t : ℝ => -(log t)⁻¹) (w t) t := by
      intro t ht
      rw [Set.uIcc_of_le hyx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hl : log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      convert ((Real.hasDerivAt_log ht0).inv hl).neg using 1
      dsimp [w]
      field_simp
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hwi
    simpa only [one_div, neg_sub_neg] using hi
  have hbound : |∫ t in y..x, Bf t / (t * log t ^ 2)| ≤ ∫ t in y..x, B₀ * w t := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume)
      (f := fun t => Bf t / (t * log t ^ 2)) hyx
      (g := fun t => B₀ * w t) (Filter.Eventually.of_forall (fun t ht => by
        have ht2 : 2 ≤ t := le_trans hy ht.1.le
        have hden : 0 < t * log t ^ 2 := by
          have hlog := Real.log_pos (by linarith : 1 < t)
          positivity
        rw [Real.norm_eq_abs, abs_div, abs_of_pos hden]
        have h := H t ht2
        exact (div_le_div_of_nonneg_right h hden.le).trans_eq (by dsimp [w]; ring)))
      (hwi.const_mul B₀)
    exact hb
  rw [intervalIntegral.integral_const_mul, hint] at hbound
  have hBx := H x hx2
  have hBy := H y hy
  have h1 : Bf x / log x ≤ B₀ / log x := by
    rw [div_le_div_iff_of_pos_right hlxp]; exact (le_abs_self _).trans hBx
  have h2 : -(Bf y / log y) ≤ B₀ / log y := by
    rw [← neg_div, div_le_div_iff_of_pos_right hlyp]; exact (neg_le_abs _).trans hBy
  have h3 : (∫ t in y..x, Bf t / (t * log t ^ 2)) ≤ B₀ * (1 / log y - 1 / log x) :=
    (le_abs_self _).trans hbound
  have hiy : 1 / log y ≤ 2 := by rw [div_le_iff₀ hlyp]; linarith
  have hmain : Bf x / log x - Bf y / log y + ∫ t in y..x, Bf t / (t * log t ^ 2) ≤
      2 * B₀ * (1 / log y) := by
    have : B₀ / log x + B₀ / log y + B₀ * (1 / log y - 1 / log x) = 2 * B₀ * (1 / log y) := by
      ring
    linarith
  calc _ ≤ 2 * B₀ * (1 / log y) := hmain
    _ ≤ 2 * B₀ * 2 := mul_le_mul_of_nonneg_left hiy (by positivity)
    _ = 4 * B₀ := by ring

/-- Each local factor of the Euler product is at least the exponential of omega p / p,
since 1 - x is at most exp of -x. -/
private theorem exp_le_inv_one_sub_ns {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 0 < 1 - x := by linarith
  have h2 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [le_inv_comm₀ (Real.exp_pos x) h1, ← Real.exp_neg]
  exact h2

/-- The statement of leaf_euler_product_ge_log_ratio, CONDITIONAL ON leaf_mertens_mod4_bias_proved.
Page 15: the product is at least exp of the sum of omega p / p, which is the sum of 1/p plus the
sum over p = 3 mod 4 of 1/p, then mertens2_block and the bias leaf. -/
private theorem leaf_euler_product_ge_log_ratio_proved :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, wBig ≤ w → ∀ z : ℝ, 1 ≤ z →
      (Real.log z / Real.log w) ^ ((3 : ℝ) / 2) ≤
        C * ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z),
          (1 - (envelopingOmega w p : ℝ) / p)⁻¹ := by
  obtain ⟨B, hB0, HB⟩ := leaf_mertens_mod4_bias_proved
  refine ⟨Real.exp (6 + B / 2), Real.exp_pos _, ?_⟩
  intro w hw z hz1
  have hwBig1 : (10 : ℝ) ≤ wBig := by
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Real.one_le_rpow (by norm_num) (by positivity))
  have hw10 : (10 : ℝ) ≤ w := hwBig1.trans hw
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlogw1 : 1 ≤ Real.log w := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  set F := (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z) with hF
  -- facts about primes in F
  have hFp : ∀ p ∈ F, p.Prime ∧ w < p ∧ (10 : ℝ) < p := by
    intro p hp
    have h := (mem_filter.mp hp).2
    exact ⟨h.1, h.2.1, lt_of_le_of_lt hw10 (by exact_mod_cast h.2.1)⟩
  have hx : ∀ p ∈ F, (envelopingOmega w p : ℝ) / p < 1 := by
    intro p hp
    obtain ⟨-, -, h10⟩ := hFp p hp
    have hω : (envelopingOmega w p : ℝ) ≤ 2 := by
      unfold envelopingOmega; split_ifs <;> norm_num
    rw [div_lt_one (by linarith)]; linarith
  have hfac1 : ∀ p ∈ F, 1 ≤ (1 - (envelopingOmega w p : ℝ) / p)⁻¹ := by
    intro p hp
    have h0 : 0 ≤ (envelopingOmega w p : ℝ) / p := by positivity
    calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp ((envelopingOmega w p : ℝ) / p) := Real.exp_le_exp.mpr h0
      _ ≤ _ := exp_le_inv_one_sub_ns (hx p hp)
  have hP1 : 1 ≤ ∏ p ∈ F, (1 - (envelopingOmega w p : ℝ) / p)⁻¹ := one_le_prod₀ hfac1
  have hexpP : Real.exp (∑ p ∈ F, (envelopingOmega w p : ℝ) / p) ≤
      ∏ p ∈ F, (1 - (envelopingOmega w p : ℝ) / p)⁻¹ := by
    rw [Real.exp_sum]
    exact prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) (fun p hp => exp_le_inv_one_sub_ns (hx p hp))
  by_cases hzw : z < w
  · -- below w the ratio is below one and the product is at least one
    have hlz : 0 ≤ Real.log z := Real.log_nonneg hz1
    have hratio : Real.log z / Real.log w ≤ 1 := by
      rw [div_le_one hlogw]
      exact Real.log_le_log (by linarith) hzw.le
    have hr : (Real.log z / Real.log w) ^ ((3 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hlz hlogw.le) hratio (by norm_num)
    have hC1 : 1 ≤ Real.exp (6 + B / 2) := Real.one_le_exp (by positivity)
    calc _ ≤ 1 := hr
      _ ≤ Real.exp (6 + B / 2) * 1 := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hP1 (Real.exp_pos _).le
  · push_neg at hzw
    have hz10 : (10 : ℝ) ≤ z := hw10.trans hzw
    have hlogz : 0 < Real.log z := Real.log_pos (by linarith)
    -- F is the block of primes in mertens2_block
    have hFeq : F = (Ioc ⌊(w : ℝ)⌋₊ ⌊z⌋₊).filter Nat.Prime := by
      rw [Nat.floor_natCast]
      ext p
      simp only [hF, mem_filter, mem_range, mem_Ioc]
      constructor
      · rintro ⟨-, hp, hwp, hpz⟩
        exact ⟨⟨hwp, Nat.le_floor hpz⟩, hp⟩
      · rintro ⟨⟨hwp, hpz⟩, hp⟩
        refine ⟨by omega, hp, hwp, ?_⟩
        exact (Nat.le_floor_iff (by linarith)).mp hpz
    have hM := LeanLab.AlmostPrimes.Decomp1528b.mertens2_block (y := (w : ℝ)) (x := z) (le_trans (by norm_num) hw10) hzw
    rw [← hFeq] at hM
    have hS1 : Real.log (Real.log z) - Real.log (Real.log w) - 4 / Real.log w ≤
        ∑ p ∈ F, (1 : ℝ) / p := by
      have := (abs_le.mp hM).1; linarith
    have hbias := HB w z (le_trans (by norm_num) hw10) hzw
    rw [← hFeq] at hbias
    -- split the sum of 1/p by residue mod 4
    have hodd : ∀ p ∈ F, p % 4 = 1 ∨ p % 4 = 3 := by
      intro p hp
      obtain ⟨hpp, -, h10⟩ := hFp p hp
      have hne : p ≠ 2 := by
        intro h; rw [h] at h10; norm_num at h10
      have := hpp.eq_one_or_self_of_dvd 2
      rcases Nat.even_or_odd p with he | ho
      · exact absurd (this (even_iff_two_dvd.mp he)) (by omega)
      · have := Nat.odd_iff.mp ho; omega
    have hsplit : ∑ p ∈ F, (1 : ℝ) / p =
        ∑ p ∈ F.filter (fun p => p % 4 = 1), (1 : ℝ) / p +
          ∑ p ∈ F.filter (fun p => p % 4 = 3), (1 : ℝ) / p := by
      rw [← sum_filter_add_sum_filter_not F (fun p => p % 4 = 1)]
      congr 1
      apply sum_congr _ (fun _ _ => rfl)
      ext p
      simp only [mem_filter]
      constructor
      · rintro ⟨hp, h⟩; exact ⟨hp, by rcases hodd p hp with h' | h' <;> omega⟩
      · rintro ⟨hp, h⟩; exact ⟨hp, by omega⟩
    have hω : ∑ p ∈ F, (envelopingOmega w p : ℝ) / p =
        ∑ p ∈ F, (1 : ℝ) / p + ∑ p ∈ F.filter (fun p => p % 4 = 3), (1 : ℝ) / p := by
      rw [Finset.sum_filter (s := F) (fun p => p % 4 = 3), ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      obtain ⟨-, hwp, -⟩ := hFp p hp
      unfold envelopingOmega
      rw [if_neg (by omega)]
      rcases hodd p hp with h | h
      · rw [if_pos h, if_neg (by omega)]; push_cast; ring
      · rw [if_neg (by omega), if_pos h]; push_cast; ring
    have hsum : (3 / 2 : ℝ) * (Real.log (Real.log z) - Real.log (Real.log w)) - (6 + B / 2) ≤
        ∑ p ∈ F, (envelopingOmega w p : ℝ) / p := by
      have h4 : 4 / Real.log w ≤ 4 := by
        rw [div_le_iff₀ hlogw]; linarith
      rw [hω]; linarith
    have hratio : (Real.log z / Real.log w) ^ ((3 : ℝ) / 2) =
        Real.exp ((3 / 2 : ℝ) * (Real.log (Real.log z) - Real.log (Real.log w))) := by
      rw [Real.rpow_def_of_pos (div_pos hlogz hlogw), Real.log_div hlogz.ne' hlogw.ne']
      ring_nf
    rw [hratio]
    calc Real.exp ((3 / 2 : ℝ) * (Real.log (Real.log z) - Real.log (Real.log w)))
        = Real.exp (6 + B / 2) *
            Real.exp ((3 / 2 : ℝ) * (Real.log (Real.log z) - Real.log (Real.log w)) - (6 + B / 2)) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (6 + B / 2) * Real.exp (∑ p ∈ F, (envelopingOmega w p : ℝ) / p) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left hexpP (Real.exp_pos _).le

end Chi4MertensHelpers


/-- LEAF: page 15, second inequality of the display after display 4.3,
the product over w < p < z of the inverse of 1 - omega p / p is at least a constant times
log z to the 3/2 times log w to the -3/2, with log N equal to 10 log z.
Class MEDIUM. It is the Mertens estimate for primes in the classes 1 and 3 mod 4, where
omega p is 1 and 2, so the sum of omega p / p over w < p at most z is 3/2 log log z
minus 3/2 log log w up to a bounded error. For z below w the product is empty and the
left side is below one. -/
theorem leaf_euler_product_ge_log_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℕ, wBig ≤ w → ∀ z : ℝ, 1 ≤ z →
      (Real.log z / Real.log w) ^ ((3 : ℝ) / 2) ≤
        C * ∏ p ∈ (range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z),
          (1 - (envelopingOmega w p : ℝ) / p)⁻¹ :=
  leaf_euler_product_ge_log_ratio_proved

/-- Display 3.3 and display 3.4, the normalization phi W / W of the weight f
compared with log w, as used on page 15 to match the lower bound of G_1.
PROVED: every prime p at most w divides W = 2^J 3^3 times the primes 5 to w, so
phi W / W is at most the product over p at most w of 1 - 1/p, which is at most 1 / log w
by the lab's elementary Mertens bound mertens_prod_upper in AlmostPrimes/Decomp1528b. -/
theorem totient_ratio_le_inv_log :
    ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      (Nat.totient (WW J w).toNat : ℝ) / WW J w ≤ 1 / Real.log w := by
  intro J w hJ hw
  have hwBig1 : (10 : ℝ) ≤ wBig := by
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Real.one_le_rpow (by norm_num) (by positivity))
  have hw10 : (10 : ℝ) ≤ w := hwBig1.trans hw
  set n : ℕ := 2 ^ J * 27 * ∏ p ∈ Sw w, p with hn
  have hWn : WW J w = (n : ℤ) := by
    simp only [WW, Wmod, hn]; push_cast; ring
  have hn0 : n ≠ 0 := by
    rw [hn]
    refine mul_ne_zero (by positivity) ?_
    exact prod_ne_zero_iff.mpr fun p hp => (Sw_spec w p hp).1.ne_zero
  rw [hWn, Int.toNat_natCast]
  push_cast
  have hnr : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hφ : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  rw [hφ, mul_div_cancel_left₀ _ hnr.ne']
  have hsub : Nat.primesLE w ⊆ n.primeFactors := by
    intro p hp
    have hpp := Nat.prime_of_mem_primesLE hp
    have hpw : p ≤ w := Nat.le_of_mem_primesLE hp
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, hn0⟩
    rw [hn]
    by_cases h2 : p = 2
    · subst h2
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) _
    by_cases h3 : p = 3
    · subst h3
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (by norm_num) _) _
    have h5 : 5 ≤ p := by
      have := hpp.two_le
      rcases (show p = 4 ∨ 5 ≤ p by omega) with h4 | h4
      · subst h4; exact absurd hpp (by decide)
      · exact h4
    apply Dvd.dvd.mul_left
    apply dvd_prod_of_mem
    simp only [Sw, mem_filter, mem_Icc]
    exact ⟨⟨h5, hpw⟩, hpp⟩
  have hfac : ∀ p ∈ n.primeFactors, 0 ≤ 1 - (p : ℝ)⁻¹ ∧ 1 - (p : ℝ)⁻¹ ≤ 1 := by
    intro p hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    constructor
    · rw [sub_nonneg]; exact inv_le_one_of_one_le₀ h1
    · have : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
      linarith
  have hle : ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) ≤
      ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) := by
    rw [← prod_sdiff hsub]
    have h1 : ∏ p ∈ n.primeFactors \ Nat.primesLE w, (1 - (p : ℝ)⁻¹) ≤ 1 :=
      prod_le_one₀ (fun p hp => (hfac p (sdiff_subset hp)).1)
        (fun p hp => (hfac p (sdiff_subset hp)).2)
    have h2 : 0 ≤ ∏ p ∈ Nat.primesLE w, (1 - (p : ℝ)⁻¹) :=
      prod_nonneg fun p hp => (hfac p (hsub hp)).1
    nlinarith
  have hm := LeanLab.AlmostPrimes.Decomp1528b.mertens_prod_upper (x := (w : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at hm
  simp only [one_div] at hm ⊢
  exact hle.trans hm


/-- The uniform normalization comparison, exactly the statement of
paper_enveloping_normalization_input, CONDITIONAL ON the two LEAFs above.
Page 15: log L at most log M = 10 log z, then the two inequalities of the display. -/
theorem paper_enveloping_normalization_input_of_leaves :
    ∃ c : ℝ, 0 < c ∧ ∀ J w : ℕ, 5 ≤ J → wBig ≤ w →
      ∀ L M : ℕ, 1 ≤ L → L ≤ M → M ≤ 2 * L →
        Real.log L ^ ((3 : ℝ) / 2) *
          ((Nat.totient (WW J w).toNat : ℝ) / WW J w) ^ ((3 : ℝ) / 2) ≤
            c * envelopingG w 1 ((M : ℝ) ^ ((1 : ℝ) / 10)) := by
  obtain ⟨c₀, hc₀, HA⟩ := leaf_G1_ge_euler_product
  obtain ⟨CB, hCB, HB⟩ := leaf_euler_product_ge_log_ratio
  refine ⟨(10 : ℝ) ^ ((3 : ℝ) / 2) * CB / c₀, by positivity, ?_⟩
  intro J w hJ hw L M hL hLM hML
  have hwBig1 : (10 : ℝ) ≤ wBig := by
    calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ wBig := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (Real.one_le_rpow (by norm_num) (by positivity))
  have hw10 : (10 : ℝ) ≤ w := hwBig1.trans hw
  have hlogw : 0 < Real.log w := Real.log_pos (by linarith)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (hL.trans hLM)
  have hMpos : (0 : ℝ) < M := by linarith
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  set z : ℝ := (M : ℝ) ^ ((1 : ℝ) / 10) with hz
  have hz1 : 1 ≤ z := Real.one_le_rpow hM1 (by norm_num)
  have hlogz : Real.log z = Real.log M / 10 := by
    rw [hz, Real.log_rpow hMpos]; ring
  set r : ℝ := (Nat.totient (WW J w).toNat : ℝ) / WW J w with hr
  have hW0 : (0 : ℤ) < WW J w := by
    unfold WW Wmod
    apply mul_pos (by positivity)
    apply prod_pos
    intro p hp
    exact_mod_cast (Sw_spec w p hp).1.pos
  have hr0 : 0 ≤ r := div_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hW0.le)
  have hrle : r ≤ 1 / Real.log w := totient_ratio_le_inv_log J w hJ hw
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hlogLM : Real.log L ≤ Real.log M :=
    Real.log_le_log hLpos (by exact_mod_cast hLM)
  have hbase : Real.log L * r ≤ 10 * (Real.log z / Real.log w) := by
    calc Real.log L * r ≤ Real.log M * (1 / Real.log w) :=
          mul_le_mul hlogLM hrle hr0 (Real.log_nonneg hM1)
      _ = 10 * (Real.log z / Real.log w) := by rw [hlogz]; field_simp
  have hratio0 : 0 ≤ Real.log z / Real.log w :=
    div_nonneg (Real.log_nonneg hz1) hlogw.le
  have hB := HB w hw z hz1
  have hA := HA w hw z hz1
  calc Real.log L ^ ((3 : ℝ) / 2) * r ^ ((3 : ℝ) / 2)
      = (Real.log L * r) ^ ((3 : ℝ) / 2) := (Real.mul_rpow hlogL0 hr0).symm
    _ ≤ (10 * (Real.log z / Real.log w)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (mul_nonneg hlogL0 hr0) hbase (by norm_num)
    _ = (10 : ℝ) ^ ((3 : ℝ) / 2) * (Real.log z / Real.log w) ^ ((3 : ℝ) / 2) :=
        Real.mul_rpow (by norm_num) hratio0
    _ ≤ (10 : ℝ) ^ ((3 : ℝ) / 2) * (CB * ∏ p ∈ (range (⌊z⌋₊ + 1)).filter
          (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z), (1 - (envelopingOmega w p : ℝ) / p)⁻¹) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
    _ = (10 : ℝ) ^ ((3 : ℝ) / 2) * CB / c₀ * (c₀ * ∏ p ∈ (range (⌊z⌋₊ + 1)).filter
          (fun p => p.Prime ∧ w < p ∧ (p : ℝ) ≤ z), (1 - (envelopingOmega w p : ℝ) / p)⁻¹) := by
        field_simp
    _ ≤ (10 : ℝ) ^ ((3 : ℝ) / 2) * CB / c₀ * envelopingG w 1 z :=
        mul_le_mul_of_nonneg_left hA (by positivity)

end LeanLab.Teravainen2016
