/-
Heath-Brown identity 3.10 in tuple form.
Split of the HARD LEAF `leaf_wu_R2_case_one_dyadic_l`, Split118WuR2CaseOne.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, pages 120 and 121. ROUTE BURST burst-20261212,
session S2, unit S2-01, target Cai2002, branch claude/Cai2002-S2-b1212. See
notes/burst-20261212/Cai2002-S2-b1212.md.

* `wu_hb_vonMangoldt_tuple`: for n at most X^4, Lambda(n) is the sum over j = 1 to 4 of
  (-1)^(j-1) binom(4, j) times the sum over n = n_1 ... n_{2j} of log n_1 times the product of
  mu(n_k) cut at X, n_{j+1} to n_{2j}, the factors zeta giving the 1 of n_2 to n_j.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2DyadicHBDefs

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002

/-- Helper: the n-th value of a product of r arithmetic functions is the sum over tuples of
positive integers, bounded by any N at least n, with product n, of the product of the values. -/
theorem wu_hb_prod_apply_tuple (r : ℕ) (f : Fin r → ArithmeticFunction ℂ) (N n : ℕ)
    (hn : 1 ≤ n) (hN : n ≤ N) :
    (∏ k, f k) n =
      ∑ t ∈ (Fintype.piFinset (fun _ : Fin r => Icc 1 N)).filter (fun t => ∏ k, t k = n),
        ∏ k, f k (t k) := by
  induction r generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [Fintype.piFinset_of_isEmpty]
    simp only [ArithmeticFunction.one_apply, eq_comm]
    by_cases h : n = 1 <;> simp [h]
  | succ r ih =>
    rw [Fin.prod_univ_succ, ArithmeticFunction.mul_apply]
    have step : ∀ p ∈ Nat.divisorsAntidiagonal n,
        f 0 p.1 * (∏ k : Fin r, f k.succ) p.2 =
          ∑ s ∈ (Fintype.piFinset (fun _ : Fin r => Icc 1 N)).filter (fun s => ∏ k, s k = p.2),
            f 0 p.1 * ∏ k, f k.succ (s k) := by
      intro p hp
      rw [Nat.mem_divisorsAntidiagonal] at hp
      have hp2 : p.2 ∣ n := ⟨p.1, by rw [← hp.1]; ring⟩
      have hp2pos : 1 ≤ p.2 := Nat.pos_of_ne_zero (fun h => hp.2 (by
        rw [← hp.1, h]; simp))
      rw [ih (fun k => f k.succ) p.2 hp2pos ((Nat.le_of_dvd (by omega) hp2).trans hN),
        Finset.mul_sum]
    rw [Finset.sum_congr rfl step]
    rw [← Finset.sum_finset_product'
      (((Nat.divisorsAntidiagonal n) ×ˢ (Fintype.piFinset (fun _ : Fin r => Icc 1 N))).filter
        (fun x : (ℕ × ℕ) × (Fin r → ℕ) => ∏ k, x.2 k = x.1.2))
      (Nat.divisorsAntidiagonal n)
      (fun p => (Fintype.piFinset (fun _ : Fin r => Icc 1 N)).filter (fun s => ∏ k, s k = p.2))
      (f := fun (c : ℕ × ℕ) (a : Fin r → ℕ) => f 0 c.1 * ∏ k, f k.succ (a k)) ?hmem]
    · refine Finset.sum_bij' (fun x _ => (Fin.cons x.1.1 x.2 : Fin (r + 1) → ℕ))
        (fun t _ => ((t 0, ∏ k : Fin r, t k.succ), Fin.tail t)) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisorsAntidiagonal,
          Fintype.mem_piFinset] at hx ⊢
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
        have ha : 1 ≤ x.1.1 := Nat.pos_of_ne_zero (fun h => h2 (by rw [← h1, h]; simp))
        have hab : x.1.1 ≤ n := Nat.le_of_dvd (by omega) ⟨x.1.2, h1.symm⟩
        refine ⟨fun k => ?_, ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) k
          · simp only [Fin.cons_zero, Finset.mem_Icc]; omega
          · simp only [Fin.cons_succ]; exact h3 i
        · rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [h4]; exact h1
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_product, Nat.mem_divisorsAntidiagonal,
          Fintype.mem_piFinset] at ht ⊢
        obtain ⟨h1, h2⟩ := ht
        refine ⟨⟨⟨?_, by omega⟩, fun i => h1 i.succ⟩, rfl⟩
        rw [← h2, Fin.prod_univ_succ]
      · intro x hx
        simp only [Finset.mem_filter] at hx
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
        obtain ⟨_, h4⟩ := hx
        rw [h4]
      · intro t _
        simp
      · intro x _
        rw [Fin.prod_univ_succ]
        simp
    case hmem =>
      intro x
      simp only [Finset.mem_filter, Finset.mem_product]
      tauto

/-- Helper: vanishing of a Dirichlet product below the product of the bounds. -/
theorem wu_hb_vanish_mul (h1 h2 : ArithmeticFunction ℂ) (B1 B2 : ℝ) (hB1 : 0 ≤ B1)
    (hB2 : 0 ≤ B2) (h1v : ∀ m : ℕ, (m : ℝ) ≤ B1 → h1 m = 0)
    (h2v : ∀ m : ℕ, (m : ℝ) ≤ B2 → h2 m = 0) :
    ∀ m : ℕ, (m : ℝ) ≤ B1 * B2 → (h1 * h2) m = 0 := by
  intro m hm
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  rw [Nat.mem_divisorsAntidiagonal] at hx
  by_contra hne
  have h1ne : h1 x.1 ≠ 0 := fun h => hne (by rw [h, zero_mul])
  have h2ne : h2 x.2 ≠ 0 := fun h => hne (by rw [h, mul_zero])
  have a1 : B1 < (x.1 : ℝ) := by
    by_contra h; exact h1ne (h1v _ (not_lt.mp h))
  have a2 : B2 < (x.2 : ℝ) := by
    by_contra h; exact h2ne (h2v _ (not_lt.mp h))
  have : B1 * B2 < (x.1 : ℝ) * x.2 := mul_lt_mul'' a1 a2 hB1 hB2
  have e : (x.1 : ℝ) * x.2 = m := by exact_mod_cast hx.1
  linarith

/-- Helper: subtraction evaluates pointwise. -/
theorem wu_hb_sub_apply (f g : ArithmeticFunction ℂ) (n : ℕ) : (f - g) n = f n - g n := by
  rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply,
    ← sub_eq_add_neg]

/-- Helper: natural scalar multiples evaluate pointwise. -/
theorem wu_hb_nsmul_apply (k : ℕ) (f : ArithmeticFunction ℂ) (n : ℕ) :
    (k • f) n = k * f n := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ArithmeticFunction.add_apply, ih]; push_cast; ring

/-- DEFINITION, helper, Wu 1993 page 120, M(s) = the sum over n at most X of mu(n) n^(-s) of the
identity 3.10: the coefficient function n to mu(n) 1_{n at most X} as an arithmetic function. -/
def wuHBM (X : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if (n : ℝ) ≤ X then ((ArithmeticFunction.moebius n : ℤ) : ℂ) else 0, by simp⟩

/-- DEFINITION, helper, Wu 1993 page 120, the coefficient log n of -zeta'(s) in the identity
3.10, as an arithmetic function. -/
def wuHBLog : ArithmeticFunction ℂ := ⟨fun n => (Real.log n : ℂ), by simp⟩

/-- DEFINITION, helper, Wu 1993 page 120, the coefficient Lambda(n) of -zeta'(s)/zeta(s) on the
left of the identity 3.10, as a complex arithmetic function. -/
def wuHBLam : ArithmeticFunction ℂ := ⟨fun n => (ArithmeticFunction.vonMangoldt n : ℂ), by simp⟩

/-- Helper: Lambda times zeta is log. -/
theorem wu_hb_lam_mul_zeta :
    wuHBLam * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) = wuHBLog := by
  ext n
  rw [ArithmeticFunction.coe_mul_zeta_apply]
  show ∑ i ∈ n.divisors, ((ArithmeticFunction.vonMangoldt i : ℝ) : ℂ) = ((Real.log n : ℝ) : ℂ)
  rw [← ArithmeticFunction.vonMangoldt_sum]
  push_cast
  rfl

/-- Helper: 1 - zeta M vanishes at all n at most X. -/
theorem wu_hb_g_vanish (X : ℝ) :
    ∀ m : ℕ, (m : ℝ) ≤ X →
      (1 - (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * wuHBM X) m = 0 := by
  intro m hm
  rw [wu_hb_sub_apply, ArithmeticFunction.coe_zeta_mul_apply]
  have hfull : ∑ d ∈ m.divisors, wuHBM X d = ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have : (d : ℝ) ≤ X := by
      exact (Nat.cast_le.mpr (Nat.divisor_le hd)).trans hm
    show (if (d : ℝ) ≤ X then _ else 0) = _
    simp [this]
  rw [hfull]
  have h := congrArg (fun F : ArithmeticFunction ℤ => F m)
    ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h' : ∑ d ∈ m.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) =
      if m = 1 then 1 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℂ)) h
    simp only [Int.cast_sum] at this
    rw [this]; split_ifs <;> simp
  rw [h', ArithmeticFunction.one_apply]
  simp

/-- DEFINITION, helper, Wu 1993 page 120, the coefficient `wuHBCoeff` of the k-th variable of the
sums S_j as an arithmetic function, zero at 0. -/
def wuHBFac (X : ℝ) (j k : ℕ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else wuHBCoeff X j (fun _ => 0) k n, by simp⟩

/-- Helper: the product of the coefficient functions is log * zeta^(j-1) * M^j. -/
theorem wu_hb_fac_prod (X : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    ∏ k : Fin (2 * j), wuHBFac X j k.val =
      wuHBLog * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (j - 1) * wuHBM X ^ j := by
  have h0 : wuHBFac X j 0 = wuHBLog := by
    ext n
    by_cases hn : n = 0
    · subst hn; simp [wuHBFac, wuHBLog]
    · simp [wuHBFac, wuHBLog, wuHBCoeff, hn]
  have h1 : ∀ k, 1 ≤ k → k < j → wuHBFac X j k = (ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    intro k hk1 hk2
    ext n
    by_cases hn : n = 0
    · subst hn; simp [wuHBFac]
    · simp [wuHBFac, wuHBCoeff, hn, hk2, Nat.pos_iff_ne_zero.mp hk1,
        ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
  have h2 : ∀ k, j ≤ k → k < 2 * j → wuHBFac X j k = wuHBM X := by
    intro k hk1 hk2
    ext n
    by_cases hn : n = 0
    · subst hn; simp [wuHBFac]
    · have : k ≠ 0 := by omega
      simp [wuHBFac, wuHBCoeff, hn, this, not_lt.mpr hk1, hk2, wuHBM]
  rw [Fin.prod_univ_eq_prod_range (fun k => wuHBFac X j k) (2 * j)]
  rw [← Finset.prod_range_mul_prod_Ico _ (show j ≤ 2 * j by omega),
    ← Finset.prod_range_mul_prod_Ico _ (show 1 ≤ j from hj)]
  rw [Finset.prod_congr rfl (fun k hk => h1 k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2),
    Finset.prod_congr rfl (fun k hk => h2 k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2)]
  simp only [Finset.prod_const, Nat.card_Ico, Finset.prod_range_one]
  rw [h0]
  have : 2 * j - j = j := by omega
  rw [this]

/-- Helper: the tuple sum of the theorem is the n-th value of log * zeta^(j-1) * M^j. -/
theorem wu_hb_tuple_eq (X : ℝ) (j : ℕ) (hj : 1 ≤ j) (n : ℕ) (hn1 : 1 ≤ n) :
    ∑ t ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Icc 1 n)).filter (fun t => ∏ k, t k = n),
          ∏ k : Fin (2 * j), wuHBCoeff X j (fun _ => 0) k.val (t k) =
      (wuHBLog * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (j - 1) * wuHBM X ^ j) n := by
  rw [← wu_hb_fac_prod X j hj, wu_hb_prod_apply_tuple (2 * j) (fun k => wuHBFac X j k.val) n n
    hn1 le_rfl]
  refine Finset.sum_congr rfl (fun t ht => Finset.prod_congr rfl (fun k _ => ?_))
  rw [Finset.mem_filter, Fintype.mem_piFinset] at ht
  have hk := Finset.mem_Icc.mp (ht.1 k)
  show _ = (if t k = 0 then (0 : ℂ) else _)
  exact (ite_eq_right_iff.mpr (fun h => absurd h (by omega))).symm

/-- Helper: Lambda times (zeta M)^j. -/
theorem wu_hb_lam_pow (X : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    wuHBLam * ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * wuHBM X) ^ j =
      wuHBLog * (ArithmeticFunction.zeta : ArithmeticFunction ℂ) ^ (j - 1) * wuHBM X ^ j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [← wu_hb_lam_mul_zeta]
  simp only [Nat.add_sub_cancel]
  ring

/-- PROVED: Wu 1993 page 120, Heath-Brown's identity 3.10 with k = 4 at the level of coefficients:
-Lambda has the Dirichlet series zeta'/zeta, so for n at most X^4, where the second term
zeta'/zeta (1 - zeta M)^4 of 3.10 has no coefficient because 1 - zeta M = the sum over n > X of
c_n n^(-s), `wu_hb_zetaM_coeff` and `wu_hb_cn_vanish`, Lambda(n) is the sum over j = 1 to 4 of
(-1)^(j-1) binom(4, j) times the coefficient of n in zeta^(j-1) (-zeta') M^j, that is the sum
over the tuples t of j + (j - 1) ... of 2j positive integers with product n of the product of
the coefficients `wuHBCoeff`: log t_1, then 1 for t_2 to t_j, then mu(t_k) cut at X for t_{j+1}
to t_{2j}. Class MEDIUM, algebra of arithmetic functions. -/
theorem wu_hb_vonMangoldt_tuple (X : ℝ) (hX : 0 < X) (n : ℕ) (hn1 : 1 ≤ n) (hn : (n : ℝ) ≤ X ^ 4) :
    (ArithmeticFunction.vonMangoldt n : ℂ) =
      ∑ j ∈ Icc 1 4, ((-1 : ℂ) ^ (j - 1) * (Nat.choose 4 j : ℂ)) *
        ∑ t ∈ (Fintype.piFinset (fun _ : Fin (2 * j) => Icc 1 n)).filter (fun t => ∏ k, t k = n),
          ∏ k : Fin (2 * j), wuHBCoeff X j (fun _ => 0) k.val (t k) := by
  obtain ⟨g, hg⟩ : ∃ g : ArithmeticFunction ℂ, g = 1 - (ArithmeticFunction.zeta : ArithmeticFunction ℂ) * wuHBM X := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := hX.le
  have hg1 : ∀ m : ℕ, (m : ℝ) ≤ X → g m = 0 := (by rw [hg]; exact wu_hb_g_vanish X)
  have hg2 : ∀ m : ℕ, (m : ℝ) ≤ X * X → (g * g) m = 0 :=
    wu_hb_vanish_mul g g X X hX0 hX0 hg1 hg1
  have hg3 : ∀ m : ℕ, (m : ℝ) ≤ X * X * X → (g * g * g) m = 0 :=
    wu_hb_vanish_mul (g * g) g (X * X) X (by positivity) hX0 hg2 hg1
  have hg4 : ∀ m : ℕ, (m : ℝ) ≤ X * X * X * X → (g * g * g * g) m = 0 :=
    wu_hb_vanish_mul (g * g * g) g (X * X * X) X (by positivity) hX0 hg3 hg1
  have hX4 : X ^ 4 = X * X * X * X := by ring
  have hvan : (wuHBLam * g ^ 4) n = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [Nat.mem_divisorsAntidiagonal] at hx
    have hb : x.2 ≤ n := Nat.le_of_dvd (by omega) ⟨x.1, by rw [← hx.1]; ring⟩
    have : (g ^ 4) x.2 = 0 := by
      have e : g ^ 4 = g * g * g * g := by ring
      rw [e]
      exact hg4 _ (by rw [← hX4]; exact (Nat.cast_le.mpr hb).trans hn)
    rw [this, mul_zero]
  have hid : wuHBLam = (4 • (wuHBLam * ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * wuHBM X)) + 4 • (wuHBLam * ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * wuHBM X) ^ 3)) -
      (6 • (wuHBLam * ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * wuHBM X) ^ 2) + wuHBLam * ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * wuHBM X) ^ 4) + wuHBLam * g ^ 4 := by
    simp only [hg, nsmul_eq_mul]
    ring
  have hlam : (ArithmeticFunction.vonMangoldt n : ℂ) = wuHBLam n := rfl
  have e1 := wu_hb_lam_pow X 1 le_rfl
  rw [pow_one] at e1
  rw [hlam]
  conv_lhs => rw [hid]
  rw [ArithmeticFunction.add_apply, hvan, add_zero, wu_hb_sub_apply, ArithmeticFunction.add_apply,
    ArithmeticFunction.add_apply, wu_hb_nsmul_apply, wu_hb_nsmul_apply, wu_hb_nsmul_apply,
    e1, wu_hb_lam_pow X 2 (by norm_num),
    wu_hb_lam_pow X 3 (by norm_num), wu_hb_lam_pow X 4 (by norm_num)]
  have hI : Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hI]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [wu_hb_tuple_eq X 1 le_rfl n hn1, wu_hb_tuple_eq X 2 (by norm_num) n hn1,
    wu_hb_tuple_eq X 3 (by norm_num) n hn1, wu_hb_tuple_eq X 4 (by norm_num) n hn1]
  norm_num [Nat.choose]
  ring

#print axioms wu_hb_vonMangoldt_tuple

end LeanLab.Cai2002
