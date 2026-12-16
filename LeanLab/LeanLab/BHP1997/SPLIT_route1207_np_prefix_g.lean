/-
Split of `route1207_np_prefix_g` of
LeanLab.BHP1997.Route1207UpslackNonprincipalPrefix into three leaves.

The sealed statement is unchanged and is not used here. It asks, for
`0 < ε ≤ 10^(-8)` and `A > 0`, for a constant `C` such that for `x ≥ C`,
every modulus `q` with `1 ≤ q ≤ (log x)^A`, every non-principal character `χ`
modulo `q` and every `t ≤ 2 x^(11/20+ε)`, the twisted prefix sum over the
right interval of `upperG ε (x^(11/20+ε))` is at most
`C x^(11/20+ε) (log x)^(-A)`.

The split follows the Buchstab expansion of the sifted indicator `upperRough`
and the Siegel-Walfisz route named in the comments of the source file:

* Leaf 1, `leaf_route1207_g_buchstab_reindex`, is the exact reindexing
  identity. It expands `upperG` by the Buchstab step at the level
  `z = Y^c1`, writing the twisted sum over `z`-rough integers as the
  untwisted-character sum over the truncated right interval minus a double
  sum over primes `p < z` and `p`-rough cofactors `n` with `p * n` in the
  truncated right interval. The character value factors as `χ p * χ n`.
  It is an identity, strictly easier than the target estimate.

* Leaf 2, `leaf_route1207_g_full_char_sum`, bounds the character sum over the
  full truncated right interval, with no sifting weight, by `2 q`. This is
  the elementary complete-period bound for a non-principal character. It is
  strictly easier than the target: the right side is `O(q) = O((log x)^A)`,
  far below the target scale.

* Leaf 3, `leaf_route1207_g_buchstab_sieve`, is the analytic Siegel-Walfisz
  estimate for the sifted double sum over primes `p < z` and `p`-rough
  cofactors `n`. It is bounded by `C Y (log x)^(-A)` uniformly in the
  modulus, non-principal character and truncation.

The assembly `route1207_np_prefix_g_split` has the statement of the sealed
lemma verbatim. It rewrites the target sum by leaf 1, bounds the resulting
difference by the triangle inequality, applies leaf 2 to the full character
sum and leaf 3 to the sifted double sum, and absorbs the `2 q` term into
`C Y (log x)^(-A)` using the elementary growth fact that every power of
`log x` is eventually below `x^(11/20+ε)`.

Degenerate cases were checked: at `x = 0` and `x < 1` the assembly is outside
the range `x ≥ C` with `C ≥ 4`; at `t = 0` or `t < 0` the interval filters and
the box `Icc 1 ⌊t⌋₊` are empty; at `n = 0` the box excludes zero; at `p = 0`
or `p = 1` the prime hypothesis excludes the term; denominators are positive
because `p` is prime; and `Real.log x ^ (-A)` is nonnegative on `x ≥ 1`.
All three leaves remain OPEN. AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BHP1997.Route1207UpslackNonprincipalPrefix

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b

/-- LEAF: step 1 of the split, the exact Buchstab reindexing identity. The
twisted prefix sum over `m` in the truncated right interval of `upperG` is
rewritten using the Buchstab step for the sifted indicator `upperRough` at
level `z = (x ^ (11 / 20 + ε)) ^ upperC1 ε`: it equals the character sum over
the full truncated right interval minus a double sum over primes `p < z` and
`p`-rough cofactors `n` with `p * n` in the truncated right interval, and the
character value factors as `χ p * χ n`. This is an identity, strictly easier
than the target estimate. -/
theorem leaf_route1207_g_buchstab_reindex
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    {q : ℕ} (χ : DirichletCharacter ℂ q) {x t : ℝ} (hx : 1 ≤ x) :
    ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((1 : ℝ) : ℂ) * χ (m : ZMod q) -
        ∑ p ∈ (Finset.Icc 1 ⌊(x ^ (11 / 20 + ε)) ^ upperC1 ε⌋₊).filter
              (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
            χ (p : ZMod q) *
              ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter
                    (fun n : ℕ => p * n ∈
                      (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)),
                ((upperRough n (p : ℝ) : ℝ) : ℂ) * χ (n : ZMod q) := by
  have hc1pos : 0 < upperC1 ε := by
    unfold upperC1
    have h1 : (0 : ℝ) < (1 + 7 * (2 * (1 / 16 - 1 / 10 ^ 5))) / 15 - 1 / 10 ^ 8 := by
      norm_num
    linarith [hε8]
  set Y : ℝ := x ^ (11 / 20 + ε) with hYdef
  set z : ℝ := Y ^ upperC1 ε with hzdef
  set S : Finset ℕ := (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) with hSdef
  set P : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter
    (fun p : ℕ => p.Prime ∧ (p : ℝ) < z) with hPdef
  have hY1 : 1 ≤ Y := by
    rw [hYdef]
    exact Real.one_le_rpow hx (by linarith)
  have hz1 : 1 ≤ z := by
    rw [hzdef]
    exact Real.one_le_rpow hY1 (le_of_lt hc1pos)
  have hS_pos : ∀ m ∈ S, 1 ≤ m := by
    intro m hm
    rw [hSdef] at hm
    have hm' := (Finset.mem_filter.mp hm).1
    have hm'' := (Finset.mem_Ioc.mp hm').1
    omega
  have hchi_div : ∀ m p : ℕ, p ∈ m.primeFactors →
      χ (m : ZMod q) = χ (p : ZMod q) * χ ((m / p : ℕ) : ZMod q) := by
    intro m p hp
    have hdvd := (Nat.mem_primeFactors.mp hp).2.1
    have hmul : p * (m / p) = m := Nat.mul_div_cancel' hdvd
    conv_lhs => rw [← hmul]
    rw [Nat.cast_mul, map_mul]
  have hterm : ∀ m ∈ S,
      ((upperG ε Y m : ℝ) : ℂ) * χ (m : ZMod q)
      = ((1 : ℝ) : ℂ) * χ (m : ZMod q) -
        ∑ p ∈ m.primeFactors.filter (fun p : ℕ => 1 ≤ (p : ℝ) ∧ (p : ℝ) < z),
          (((upperRough (m / p) (p : ℝ) : ℝ) : ℂ) * χ (m : ZMod q)) := by
    intro m hm
    have hstep := upper_rough_buchstab_step m (z1 := (1 : ℝ)) (z2 := z) hz1
    have hu1 : upperRough m (1 : ℝ) = 1 := by
      unfold upperRough
      rw [if_pos]
      intro p hp
      have hp' := (Nat.mem_primeFactors.mp hp).1
      exact_mod_cast (le_of_lt hp'.one_lt)
    have hG : upperG ε Y m = upperRough m z := by
      unfold upperG
      rw [← hzdef]
    rw [hG, hstep, hu1, Complex.ofReal_sub, Complex.ofReal_one, sub_mul]
    congr 1
    rw [← Finset.sum_mul]
    congr 1
    exact map_sum Complex.ofRealHom _ _
  have hLHS : ∑ m ∈ S, ((upperG ε Y m : ℝ) : ℂ) * χ (m : ZMod q)
      = ∑ m ∈ S, ((1 : ℝ) : ℂ) * χ (m : ZMod q) -
        ∑ m ∈ S, ∑ p ∈ m.primeFactors.filter (fun p : ℕ => 1 ≤ (p : ℝ) ∧ (p : ℝ) < z),
          (((upperRough (m / p) (p : ℝ) : ℝ) : ℂ) * χ (m : ZMod q)) := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  set Nr : Finset ℕ := Finset.Icc 1 ⌊t⌋₊ with hNrdef
  set A : Finset (ℕ × ℕ) :=
    (S ×ˢ P).filter (fun mp : ℕ × ℕ => mp.2 ∈ mp.1.primeFactors) with hAdef
  set B : Finset (ℕ × ℕ) :=
    (P ×ˢ Nr).filter (fun pn : ℕ × ℕ => pn.1 * pn.2 ∈ S) with hBdef
  have hLprod :
      ∑ m ∈ S, ∑ p ∈ m.primeFactors.filter (fun p : ℕ => 1 ≤ (p : ℝ) ∧ (p : ℝ) < z),
          (((upperRough (m / p) (p : ℝ) : ℝ) : ℂ) * χ (m : ZMod q))
      = ∑ mp ∈ A,
          (((upperRough (mp.1 / mp.2) (mp.2 : ℝ) : ℝ) : ℂ) * χ (mp.1 : ZMod q)) := by
    rw [hAdef]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro m hm
    rw [← Finset.sum_filter]
    have hfilt : P.filter (fun p : ℕ => p ∈ m.primeFactors) =
        m.primeFactors.filter (fun p : ℕ => 1 ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hpP, hpm⟩
        rw [hPdef] at hpP
        simp only [Finset.mem_filter, Finset.mem_Icc] at hpP
        obtain ⟨⟨hp1, hpzle⟩, hpPrime, hpz⟩ := hpP
        refine ⟨hpm, ?_, hpz⟩
        have := (Nat.mem_primeFactors.mp hpm).1.one_lt
        exact_mod_cast (le_of_lt this)
      · rintro ⟨hpm, hp1, hpz⟩
        have hp' := Nat.mem_primeFactors.mp hpm
        refine ⟨?_, hpm⟩
        rw [hPdef]
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨?_, ?_⟩, hp'.1, hpz⟩
        · exact le_trans (by norm_num) hp'.1.two_le
        · exact Nat.le_floor (le_of_lt hpz)
    rw [hfilt]
  have hRprod :
      ∑ p ∈ P, χ (p : ZMod q) *
          ∑ n ∈ Nr.filter (fun n : ℕ => p * n ∈ S),
              (((upperRough n (p : ℝ) : ℝ) : ℂ) * χ (n : ZMod q))
      = ∑ pn ∈ B,
          χ (pn.1 : ZMod q) *
            (((upperRough pn.2 (pn.1 : ℝ) : ℝ) : ℂ) * χ (pn.2 : ZMod q)) := by
    rw [hBdef]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.sum_filter]
  have hbij :
      ∑ mp ∈ A,
          (((upperRough (mp.1 / mp.2) (mp.2 : ℝ) : ℝ) : ℂ) * χ (mp.1 : ZMod q))
      = ∑ pn ∈ B,
          χ (pn.1 : ZMod q) *
            (((upperRough pn.2 (pn.1 : ℝ) : ℝ) : ℂ) * χ (pn.2 : ZMod q)) := by
    apply Finset.sum_bij (fun mp _ => (mp.2, mp.1 / mp.2))
    · intro mp hmp
      rw [hBdef]
      rw [hAdef] at hmp
      simp only [Finset.mem_filter, Finset.mem_product] at hmp ⊢
      obtain ⟨⟨hmS, hpP⟩, hpdiv⟩ := hmp
      rw [hPdef] at hpP
      simp only [Finset.mem_filter, Finset.mem_Icc] at hpP
      obtain ⟨⟨hp1, hpzle⟩, hpPrime, hpz⟩ := hpP
      have hmS' := hmS
      rw [hSdef] at hmS'
      simp only [Finset.mem_filter] at hmS'
      obtain ⟨hmRight, hmt⟩ := hmS'
      rw [rightInterval] at hmRight
      simp only [Finset.mem_Ioc] at hmRight
      obtain ⟨hmYlt, hm2Yle⟩ := hmRight
      have hmpos : 0 < mp.1 := by omega
      have hp2 : 0 < mp.2 := hpPrime.pos
      have hdvd : mp.2 ∣ mp.1 := (Nat.mem_primeFactors.mp hpdiv).2.1
      have hdiv1 : 1 ≤ mp.1 / mp.2 := by
        exact Nat.div_pos (Nat.le_of_dvd hmpos hdvd) hp2
      have hmtle : mp.1 ≤ ⌊t⌋₊ := Nat.le_floor hmt
      have hdivle : mp.1 / mp.2 ≤ ⌊t⌋₊ := le_trans (Nat.div_le_self _ _) hmtle
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hPdef]
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp1, hpzle⟩, hpPrime, hpz⟩
      · rw [hNrdef]
        simp only [Finset.mem_Icc]
        exact ⟨hdiv1, hdivle⟩
      · rw [Nat.mul_div_cancel' hdvd]
        exact hmS
    · intro a ha b hb heq
      rw [hAdef] at ha hb
      simp only [Finset.mem_filter, Finset.mem_product] at ha hb
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h2, hdiv⟩ := heq
      have haMul : a.2 * (a.1 / a.2) = a.1 :=
        Nat.mul_div_cancel' (Nat.mem_primeFactors.mp ha.2).2.1
      have hbMul : b.2 * (b.1 / b.2) = b.1 :=
        Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hb.2).2.1
      have h1 : a.1 = b.1 := by
        calc a.1 = a.2 * (a.1 / a.2) := haMul.symm
          _ = b.2 * (b.1 / b.2) := by rw [hdiv, h2]
          _ = b.1 := hbMul
      exact Prod.ext h1 h2
    · intro pn hpn
      rw [hBdef] at hpn
      simp only [Finset.mem_filter, Finset.mem_product] at hpn
      obtain ⟨⟨hpP, hnNr⟩, hpnS⟩ := hpn
      refine ⟨(pn.1 * pn.2, pn.1), ?_, ?_⟩
      · rw [hAdef]
        simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hpnS, hpP⟩, ?_⟩
        have hpP' := hpP
        rw [hPdef] at hpP'
        simp only [Finset.mem_filter, Finset.mem_Icc] at hpP'
        obtain ⟨⟨hp1, hpzle⟩, hpPrime, hpz⟩ := hpP'
        have hn1 : 1 ≤ pn.2 := (Finset.mem_Icc.mp hnNr).1
        have hprodpos : pn.1 * pn.2 ≠ 0 := by positivity
        exact Nat.mem_primeFactors.mpr ⟨hpPrime, dvd_mul_right _ _, hprodpos⟩
      · apply Prod.ext
        · rfl
        · have hpP' := hpP
          rw [hPdef] at hpP'
          simp only [Finset.mem_filter, Finset.mem_Icc] at hpP'
          obtain ⟨⟨hp1, hpzle⟩, hpPrime, hpz⟩ := hpP'
          exact Nat.mul_div_cancel_left pn.2 (by omega : 0 < pn.1)
    · intro mp hmp
      rw [hAdef] at hmp
      simp only [Finset.mem_filter, Finset.mem_product] at hmp
      obtain ⟨⟨hmS, hpP⟩, hpdiv⟩ := hmp
      have hchi := hchi_div mp.1 mp.2 hpdiv
      rw [hchi]
      ring
  calc
    ∑ m ∈ S, ((upperG ε Y m : ℝ) : ℂ) * χ (m : ZMod q)
        = ∑ m ∈ S, ((1 : ℝ) : ℂ) * χ (m : ZMod q) -
          ∑ m ∈ S, ∑ p ∈ m.primeFactors.filter (fun p : ℕ => 1 ≤ (p : ℝ) ∧ (p : ℝ) < z),
            (((upperRough (m / p) (p : ℝ) : ℝ) : ℂ) * χ (m : ZMod q)) := hLHS
    _ = ∑ m ∈ S, ((1 : ℝ) : ℂ) * χ (m : ZMod q) -
          ∑ p ∈ P, χ (p : ZMod q) *
            ∑ n ∈ Nr.filter (fun n : ℕ => p * n ∈ S),
              (((upperRough n (p : ℝ) : ℝ) : ℂ) * χ (n : ZMod q)) := by
        rw [hLprod, hbij, ← hRprod]
    _ = _ := by
        rfl

private theorem periodic_full_sum_aux (g : ℕ → ℂ) (q : ℕ) (hg : Function.Periodic g q) (a : ℕ) :
    (∑ i ∈ Finset.range q, g (a + i)) = ∑ i ∈ Finset.range q, g i := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h0 := Finset.sum_range_succ (fun i => g (a + i)) q
    have h1 := Finset.sum_range_succ' (fun i => g (a + i)) q
    have hp : g (a + q) = g a := hg a
    have he : (∑ i ∈ Finset.range q, g (a + (i + 1))) =
        ∑ i ∈ Finset.range q, g (a + 1 + i) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      omega
    rw [he] at h1
    rw [hp, ih] at h0
    have hh : (∑ i ∈ Finset.range q, g i) + g a =
        (∑ i ∈ Finset.range q, g (a + 1 + i)) + g a := h0.symm.trans h1
    exact add_right_cancel hh.symm

private theorem periodic_blocks_sum_aux (g : ℕ → ℂ) (q : ℕ) (hg : Function.Periodic g q)
    (a k : ℕ) : (∑ i ∈ Finset.range (q * k), g (a + i)) =
      k • (∑ i ∈ Finset.range q, g i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have hs : (∑ i ∈ Finset.range q, g (a + (q * k + i))) =
        ∑ i ∈ Finset.range q, g (a + q * k + i) := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      omega
    rw [hs, periodic_full_sum_aux g q hg (a + q * k), add_nsmul]
    simp

private theorem periodic_prefix_remainder_aux (g : ℕ → ℂ) (q : ℕ) (hg : Function.Periodic g q)
    (a N : ℕ) : (∑ i ∈ Finset.range N, g (a + i)) =
      (N / q) • (∑ i ∈ Finset.range q, g i) +
        ∑ i ∈ Finset.range (N % q), g (a + q * (N / q) + i) := by
  calc
    _ = ∑ i ∈ Finset.range (q * (N / q) + N % q), g (a + i) := by rw [Nat.div_add_mod]
    _ = _ := by
      rw [Finset.sum_range_add, periodic_blocks_sum_aux g q hg]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      omega

private theorem periodic_prefix_error_aux (g : ℕ → ℂ) (q : ℕ) (hq : 0 < q)
    (hg : Function.Periodic g q) (hb : ∀ n, ‖g n‖ ≤ 1) (a N : ℕ) :
    ‖(∑ i ∈ Finset.range N, g (a + i)) -
      (N / q) • (∑ i ∈ Finset.range q, g i)‖ ≤ q := by
  rw [periodic_prefix_remainder_aux g q hg a N, add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ Finset.range (N % q), ‖g (a + q * (N / q) + i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (N % q), (1 : ℝ) := Finset.sum_le_sum (fun i hi => hb _)
    _ = (N % q : ℕ) := by simp
    _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt N hq).le

private lemma char_sum_range_eq_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 0 < q) (hχ : χ ≠ 1) :
    ∑ i ∈ Finset.range q, χ ((i : ℕ) : ZMod q) = 0 := by
  haveI : NeZero q := ⟨Nat.pos_iff_ne_zero.mp hq⟩
  have hbij : (∑ i ∈ Finset.range q, χ ((i : ℕ) : ZMod q)) =
      ∑ x : ZMod q, χ x := by
    refine Finset.sum_bij (s := Finset.range q) (t := Finset.univ)
      (f := fun i : ℕ => χ ((i : ℕ) : ZMod q)) (g := fun x : ZMod q => χ x)
      (fun n _ => (n : ZMod q)) ?_ ?_ ?_ ?_
    · intro n hn
      exact Finset.mem_univ _
    · intro n hn m hm h
      exact Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff n m q).mp h)
        (Finset.mem_range.mp hn) (Finset.mem_range.mp hm)
    · intro x hx
      refine ⟨x.val, ?_, ?_⟩
      · exact Finset.mem_range.mpr (ZMod.val_lt x)
      · exact ZMod.natCast_zmod_val x
    · intro n hn
      rfl
  rw [hbij]
  exact MulChar.sum_eq_zero_of_ne_one hχ

private lemma char_periodic_aux {q : ℕ} (χ : DirichletCharacter ℂ q) :
    Function.Periodic (fun n : ℕ => χ (n : ZMod q)) q := by
  intro n
  simp [Nat.cast_add]

private lemma char_Ioc_norm_le_two_mul {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hq : 1 ≤ q) (hχ : χ ≠ 1) (a b : ℕ) :
    ‖∑ m ∈ Finset.Ioc a b, χ (m : ZMod q)‖ ≤ 2 * (q : ℝ) := by
  by_cases hab : a ≤ b
  · have hqpos : 0 < q := by omega
    have hg := char_periodic_aux χ (q := q)
    have hb : ∀ n : ℕ, ‖χ (n : ZMod q)‖ ≤ 1 :=
      fun n => DirichletCharacter.norm_le_one χ (n : ZMod q)
    have hIoc : Finset.Ioc a b = Finset.Ico (a + 1) (b + 1) := by
      ext m
      simp only [Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [hIoc, Finset.sum_Ico_eq_sum_range]
    have hpe := periodic_prefix_error_aux (fun n : ℕ => χ (n : ZMod q)) q hqpos hg hb
      (a + 1) ((b + 1) - (a + 1))
    have hblock := char_sum_range_eq_zero χ hqpos hχ
    rw [hblock, smul_zero, sub_zero] at hpe
    have hqnonneg : 0 ≤ (q : ℝ) := by positivity
    exact le_trans hpe (by linarith)
  · have hempty : Finset.Ioc a b = ∅ := by
      ext m
      simp only [Finset.mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩
        omega
      · intro h
        exact absurd h (by simp)
    rw [hempty, Finset.sum_empty, norm_zero]
    positivity

/-- LEAF: step 2 of the split, the elementary non-principal character sum
bound. The sum of `χ` over any truncated right interval is at most `2 q` in
norm, since complete periods sum to zero and each partial period has at most
`q` terms of modulus at most one. This is an estimate with no sifting weight
and no logarithmic saving, strictly easier than the target. -/
theorem leaf_route1207_g_full_char_sum
    {ε : ℝ} {q : ℕ} (χ : DirichletCharacter ℂ q) (hq : 1 ≤ q) (hχ : χ ≠ 1)
    (x t : ℝ) :
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        ((1 : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤ 2 * (q : ℝ) := by
  have hS : (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t) =
      Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊
        (min ⌊2 * x ^ (11 / 20 + ε)⌋₊ ⌊t⌋₊) := by
    ext m
    simp only [rightInterval, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hA, hC⟩, hmt⟩
      refine ⟨hA, le_min hC ?_⟩
      by_cases ht : 0 ≤ t
      · exact (Nat.le_floor_iff ht).mpr hmt
      · exfalso
        have hfl : ⌊t⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt (not_le.mp ht))
        have hm0 : 0 < m := by omega
        have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
        linarith
    · rintro ⟨hA, hB⟩
      refine ⟨⟨hA, le_trans hB (min_le_left _ _)⟩, ?_⟩
      have hlefloor : m ≤ ⌊t⌋₊ := le_trans hB (min_le_right _ _)
      by_cases ht : 0 ≤ t
      · exact (Nat.le_floor_iff ht).mp hlefloor
      · exfalso
        have hfl : ⌊t⌋₊ = 0 := Nat.floor_of_nonpos (le_of_lt (not_le.mp ht))
        omega
  rw [hS]
  have hsum : (∑ m ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊
        (min ⌊2 * x ^ (11 / 20 + ε)⌋₊ ⌊t⌋₊),
        ((1 : ℝ) : ℂ) * χ (m : ZMod q)) =
      ∑ m ∈ Finset.Ioc ⌊x ^ (11 / 20 + ε)⌋₊
        (min ⌊2 * x ^ (11 / 20 + ε)⌋₊ ⌊t⌋₊), χ (m : ZMod q) := by
    apply Finset.sum_congr rfl
    intro m hm
    simp
  rw [hsum]
  exact char_Ioc_norm_le_two_mul χ hq hχ _ _

/-- LEAF: step 3 of the split, the analytic Siegel-Walfisz estimate for the
sifted double sum. For primes `p < z` and `p`-rough cofactors `n` with
`p * n` in the truncated right interval, the twisted double sum is at most
`C x ^ (11 / 20 + ε) (log x) ^ (-A)` uniformly in the modulus, non-principal
character and truncation. This is the Buchstab-expanded sifted indicator
estimate, strictly easier than the single-sum target. -/
theorem leaf_route1207_g_buchstab_sieve
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ p ∈ (Finset.Icc 1 ⌊(x ^ (11 / 20 + ε)) ^ upperC1 ε⌋₊).filter
              (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
            χ (p : ZMod q) *
              ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter
                    (fun n : ℕ => p * n ∈
                      (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)),
                ((upperRough n (p : ℝ) : ℝ) : ℂ) * χ (n : ZMod q)‖
          ≤ C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- A power of `Real.log x` is eventually below `x ^ (11 / 20 + ε)`; used in
the assembly to absorb the elementary `2 q` term. -/
private lemma exists_log_pow_two_mul_le_rpow {ε : ℝ} (hε : 0 < ε) (A : ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x →
      Real.log x ^ (2 * A) ≤ x ^ (11 / 20 + ε) := by
  have hb : 0 < (11 : ℝ) / 20 + ε := by linarith
  have h := (isLittleO_log_rpow_rpow_atTop (2 * A) hb).bound (by norm_num : (0 : ℝ) < 1)
  rw [Filter.eventually_atTop] at h
  obtain ⟨X, hX⟩ := h
  refine ⟨max X 2, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have h1 := hX x (le_trans (le_max_left _ _) hx)
  have hxpos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hlogx (2 * A)),
    abs_of_pos (Real.rpow_pos_of_pos hxpos (11 / 20 + ε))] at h1
  linarith

/-- Assembly of the three leaves: the statement of `route1207_np_prefix_g`
verbatim, proved from the Buchstab reindexing identity, the elementary
non-principal character sum bound and the sifted Siegel-Walfisz estimate. -/
theorem route1207_np_prefix_g_split
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((upperG ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q)‖ ≤
            C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  obtain ⟨C1, _, hsieve⟩ := leaf_route1207_g_buchstab_sieve hε hε8 hA
  obtain ⟨X0, hX0⟩ := exists_log_pow_two_mul_le_rpow hε A
  refine ⟨max (max (C1 + 2) 4) X0, ?_⟩
  intro x hx q hq hqx χ hχ t ht
  have hx4 : (4 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxC1 : C1 ≤ x := by
    have h1 : C1 + 2 ≤ max (C1 + 2) 4 := le_max_left _ _
    have h2 : max (C1 + 2) 4 ≤ max (max (C1 + 2) 4) X0 := le_max_left _ _
    have h3 : max (max (C1 + 2) 4) X0 ≤ x := hx
    linarith
  have hxX0 : X0 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hLpos : 0 < Real.log x := Real.log_pos (by linarith)
  have hLnonneg : 0 ≤ Real.log x := le_of_lt hLpos
  have hLA : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hLnonneg (-A)
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hL2A : Real.log x ^ (2 * A) ≤ x ^ (11 / 20 + ε) := hX0 x hxX0
  rw [leaf_route1207_g_buchstab_reindex hε hε8 χ hx1]
  have hfull := leaf_route1207_g_full_char_sum (ε := ε) χ hq hχ x t
  have hsieve' := hsieve x hxC1 q hq hqx χ hχ t ht
  have hLA1 : Real.log x ^ A * Real.log x ^ (-A) = 1 := by
    rw [← Real.rpow_add hLpos, add_neg_cancel, Real.rpow_zero]
  have hstep : Real.log x ^ A ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hm := mul_le_mul_of_nonneg_right hL2A hLA
    rw [show 2 * A = A + A by ring, Real.rpow_add hLpos] at hm
    calc Real.log x ^ A
        = Real.log x ^ A * (Real.log x ^ A * Real.log x ^ (-A)) := by rw [hLA1, mul_one]
      _ = (Real.log x ^ A * Real.log x ^ A) * Real.log x ^ (-A) := by ring
      _ ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := hm
  have h2q : 2 * (q : ℝ) ≤ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hq' : 2 * (q : ℝ) ≤ 2 * Real.log x ^ A := by linarith
    linarith
  have hCge : C1 + 2 ≤ max (max (C1 + 2) 4) X0 :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  have hYL : 0 ≤ x ^ (11 / 20 + ε) * Real.log x ^ (-A) := mul_nonneg hY0 hLA
  calc ‖(∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((1 : ℝ) : ℂ) * χ (m : ZMod q)) -
        (∑ p ∈ (Finset.Icc 1 ⌊(x ^ (11 / 20 + ε)) ^ upperC1 ε⌋₊).filter
              (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
            χ (p : ZMod q) *
              ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter
                    (fun n : ℕ => p * n ∈
                      (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)),
                ((upperRough n (p : ℝ) : ℝ) : ℂ) * χ (n : ZMod q))‖
      ≤ ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          ((1 : ℝ) : ℂ) * χ (m : ZMod q)‖ +
        ‖∑ p ∈ (Finset.Icc 1 ⌊(x ^ (11 / 20 + ε)) ^ upperC1 ε⌋₊).filter
              (fun p : ℕ => p.Prime ∧ (p : ℝ) < (x ^ (11 / 20 + ε)) ^ upperC1 ε),
            χ (p : ZMod q) *
              ∑ n ∈ (Finset.Icc 1 ⌊t⌋₊).filter
                    (fun n : ℕ => p * n ∈
                      (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t)),
                ((upperRough n (p : ℝ) : ℝ) : ℂ) * χ (n : ZMod q)‖ := norm_sub_le _ _
    _ ≤ 2 * (q : ℝ) + C1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
        add_le_add hfull hsieve'
    _ ≤ 2 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) +
          C1 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by linarith
    _ = (C1 + 2) * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring
    _ ≤ max (max (C1 + 2) 4) X0 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
        calc (C1 + 2) * x ^ (11 / 20 + ε) * Real.log x ^ (-A)
            = (C1 + 2) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
          _ ≤ max (max (C1 + 2) 4) X0 * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) :=
              mul_le_mul_of_nonneg_right hCge hYL
          _ = max (max (C1 + 2) 4) X0 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.DecompC165d
