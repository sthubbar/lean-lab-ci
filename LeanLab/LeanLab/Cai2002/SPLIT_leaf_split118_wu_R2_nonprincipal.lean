import LeanLab.Cai2002.Split118WuChar

open Filter Finset Real
open scoped ComplexConjugate
noncomputable section
namespace LeanLab.Cai2002

private lemma r2_small_cutoff_floor_eq_one (x : ℝ) : ⌊x ^ (1 / 2)⌋₊ = 1 := by
  norm_num

open Classical in
private lemma r2_small_sum_char_cutoff_one_zero (q : ℕ) (hq : 1 ≤ q) (x : ℝ)
    (F : DirichletCharacter ℂ q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else F χ)) = 0 := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  refine Finset.sum_eq_zero (fun χ _ => ?_)
  by_cases hχ : χ = 1
  · simp [hχ]
  · have hne : χ.conductor ≠ 1 := by
      intro h
      exact hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr h)
    have hpos : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
    have hlt : (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor := by
      rw [r2_small_cutoff_floor_eq_one x]
      omega
    split_ifs with h
    · rfl
    · exact absurd (Or.inr hlt) h

open Classical in
/-- LEAF: pointwise bound for the part of the nonprincipal character sum whose character
conductor is at most the square-root cutoff, uniformly in q with the reciprocal totient
weight and a summable reciprocal square modulus factor. -/
theorem leaf_r2_small_conductor :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B0 : ℝ, 0 < B0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
        ∀ B : ℝ, B0 ≤ B → ∀ x : ℝ, x0 ≤ x →
        ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
          (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∀ q : ℕ, 1 ≤ q →
            q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊ →
            (1 / (q.totient : ℝ)) *
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  intro θ ε A hε hθ hθ1 hA
  refine ⟨1, by norm_num, 1, by norm_num, 3, le_rfl, ?_⟩
  intro B hB x hx g hg a h z ha hh hz q hq hqQ
  have hsum : (∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
      (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ (⌊x ^ (1 / 2)⌋₊ : ℕ) < χ.conductor then 0 else
            conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                  z q < ((l * n : ℕ) : ℝ) ∧
                    ((l * n : ℕ) : ℝ) ≤ z q + h q),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) = 0 := by
    refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [r2_small_sum_char_cutoff_one_zero q hq x
      (fun χ => conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
            z q < ((l * n : ℕ) : ℝ) ∧
              ((l * n : ℕ) : ℝ) ≤ z q + h q),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))]
    simp
  rw [hsum, norm_zero, mul_zero]
  have hxpos : 0 < x := by linarith
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_one_lt_three.le
  have hlog : (1 : ℝ) ≤ Real.log x :=
    hlog3.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx)
  have hlogpos : 0 < Real.log x := by linarith
  have hxpow : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hlogpow : 0 < Real.log x ^ (A + 1) := Real.rpow_pos_of_pos hlogpos (A + 1)
  have hqpos : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq2 : 0 < (q : ℝ) ^ 2 := by positivity
  positivity

private lemma r2_exists_two_pow_squeeze (Y : ℝ) (hY : 1 ≤ Y) :
    ∃ m : ℕ, ((2 ^ m : ℕ) : ℝ) ≤ Y ∧ Y < 2 * ((2 ^ m : ℕ) : ℝ) := by
  classical
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt Y (by norm_num : (1 : ℝ) < 2)
  let E : ∃ n : ℕ, Y < (2 : ℝ) ^ n := ⟨n, hn⟩
  let N := Nat.find E
  have hN : Y < (2 : ℝ) ^ N := Nat.find_spec E
  have hNpos : 0 < N := by
    by_contra h
    have hN0 : N = 0 := by omega
    rw [hN0] at hN
    norm_num at hN
    linarith
  obtain ⟨m, hmN⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hNpos)
  refine ⟨m, ?_, ?_⟩
  · have hm : ¬ Y < (2 : ℝ) ^ m := Nat.find_min E (show m < N by omega)
    have hm' : (2 : ℝ) ^ m ≤ Y := le_of_not_gt hm
    exact_mod_cast hm'
  · rw [hmN] at hN
    simpa [pow_succ, Nat.cast_pow, Nat.cast_ofNat, mul_comm] using hN

private lemma r2_totient_two_pow (m : ℕ) (hm : 0 < m) :
    ((2 ^ m : ℕ).totient : ℝ) = ((2 ^ m : ℕ) : ℝ) / 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Nat.totient_prime_pow_succ Nat.prime_two]
  simp only [pow_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.sub_self, mul_one]
  ring

private lemma r2_coprime_three_two (k m : ℕ) : (3 ^ k).Coprime (2 ^ m) := by
  exact Nat.coprime_pow_primes k m Nat.prime_three Nat.prime_two (by norm_num)

private lemma r2_exists_inverse_residue {q n0 : ℕ} (hq : 0 < q) (hc : n0.Coprime q) :
    ∃ l0 : ℕ, l0 < q ∧ l0 * n0 ≡ 1 [MOD q] := by
  letI : NeZero q := ⟨hq.ne'⟩
  refine ⟨((n0 : ZMod q)⁻¹).val, ZMod.val_lt _, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).1
  simpa only [Nat.cast_mul, Nat.cast_one] using
    (ZMod.val_inv_mul (m := n0) (n := q) hc)

private lemma r2_progression_modEq {q n0 l0 t : ℕ}
    (h : l0 * n0 ≡ 1 [MOD q]) : (l0 + q * t) * n0 ≡ 1 [MOD q] := by
  have hfac : q * t * n0 ≡ 0 [MOD q] := by
    rw [Nat.modEq_zero_iff_dvd]
    exact ⟨t * n0, by ring⟩
  convert h.add hfac using 1 <;> ring

private lemma r2_nat_power_rpow (b e : ℕ) (s : ℝ) (hb : 0 ≤ (b : ℝ)) :
    ((b ^ e : ℕ) : ℝ) ^ s = (b : ℝ) ^ ((e : ℝ) * s) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hb]

private lemma r2_special_rpow_quarter (k : ℕ) :
    ((3 ^ (4 * k) : ℕ) : ℝ) ^ (1 / 4 : ℝ) = ((3 ^ k : ℕ) : ℝ) := by
  rw [r2_nat_power_rpow _ _ _ (by norm_num : (0 : ℝ) ≤ 3)]
  rw [show ((4 * k : ℕ) : ℝ) * (1 / 4 : ℝ) = (k : ℝ) by push_cast; ring]
  simpa only [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_mul] using (Real.rpow_natCast (3 : ℝ) k)

private lemma r2_special_rpow_half (k : ℕ) :
    ((3 ^ (4 * k) : ℕ) : ℝ) ^ (1 / 2 : ℝ) = ((3 ^ (2 * k) : ℕ) : ℝ) := by
  rw [r2_nat_power_rpow _ _ _ (by norm_num : (0 : ℝ) ≤ 3)]
  rw [show ((4 * k : ℕ) : ℝ) * (1 / 2 : ℝ) = (2 * k : ℝ) by push_cast; ring]
  simpa only [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_mul] using (Real.rpow_natCast (3 : ℝ) (2 * k))

private lemma r2_special_rpow_three_quarters (k : ℕ) :
    ((3 ^ (4 * k) : ℕ) : ℝ) ^ (3 / 4 : ℝ) = ((3 ^ (3 * k) : ℕ) : ℝ) := by
  rw [r2_nat_power_rpow _ _ _ (by norm_num : (0 : ℝ) ≤ 3)]
  rw [show ((4 * k : ℕ) : ℝ) * (3 / 4 : ℝ) = (3 * k : ℝ) by push_cast; ring]
  simpa only [Nat.cast_ofNat, Nat.cast_pow, Nat.cast_mul] using (Real.rpow_natCast (3 : ℝ) (3 * k))

private lemma r2_special_log (k : ℕ) :
    Real.log ((3 ^ (4 * k) : ℕ) : ℝ) = (4 * k : ℝ) * Real.log 3 := by
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  ring

private lemma r2_vonMangoldt_three_pow (k : ℕ) (hk : k ≠ 0) :
    (ArithmeticFunction.vonMangoldt (3 ^ k) : ℝ) = Real.log 3 := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk,
    ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three]
  norm_num

open Classical in
private lemma r2_re_identity_aux
    (z h : ℝ) (q a l : ℕ) [NeZero q] (hh : 0 ≤ h) (ha : a.Coprime q)
    (hl : l.Coprime q) (hl1 : 1 ≤ l) :
    ((∑ χ : DirichletCharacter ℂ q,
    (if χ = 1 then 0 else
      conj (χ (a : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))).re =
      (q.totient : ℝ) *
          (∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter (fun n => l * n ≡ a [MOD q]),
            (ArithmeticFunction.vonMangoldt n : ℝ)) -
        (∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter (fun n => n.Coprime q),
            (ArithmeticFunction.vonMangoldt n : ℝ)) := by
  have hk := wu_key_identity z h q a l hh ha hl hl1
  let S : ℂ := ∑ χ : DirichletCharacter ℂ q,
      (if χ = 1 then 0 else
        conj (χ (a : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))
  have hS : S = (((q.totient : ℝ) * wuPsiH z h q a l - wuE0 z h q l : ℝ) : ℂ) := by
    dsimp [S]
    push_cast at hk ⊢
    rw [eq_sub_iff_add_eq]
    rw [add_comm]
    exact hk.symm
  change S.re = _
  rw [hS, Complex.ofReal_re]
  have hA := wuPsiH_eq_filter z h q a l hh hl1
  unfold wuE0
  rw [hA]
  have hφ0 : (q.totient : ℝ) ≠ 0 := by
    have := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  have hl0 : (l : ℝ) ≠ 0 := by exact_mod_cast (by omega : l ≠ 0)
  have hfil : (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h ∧ n.Coprime q) =
      ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter (fun n => n.Coprime q) := by
    ext n
    simp [and_assoc]
  rw [hfil]
  have hAPeq : (∑ x ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
        z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) with l * x ≡ a [MOD q],
        (ArithmeticFunction.vonMangoldt x : ℝ)) =
      ∑ x ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter (fun x => l * x ≡ a [MOD q]),
        (ArithmeticFunction.vonMangoldt x : ℝ) := by
    congr 1
  rw [hAPeq]
  field_simp [hφ0, hl0]
  ring

open Classical in
private lemma r2_re_nonprincipal_ge_aux
    (z h : ℝ) (q l n0 : ℕ) [NeZero q] (hh : 0 ≤ h) (hl : l.Coprime q) (hl1 : 1 ≤ l)
    (hn0mem : n0 ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h))
    (hn0cong : l * n0 ≡ 1 [MOD q]) :
    ((q.totient : ℝ) * (ArithmeticFunction.vonMangoldt n0 : ℝ) -
      (∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h), (ArithmeticFunction.vonMangoldt n : ℝ)))
      ≤ ((∑ χ : DirichletCharacter ℂ q,
    (if χ = 1 then 0 else
      conj (χ ((1 : ℕ) : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))).re := by
  have ha1 : (1 : ℕ).Coprime q := by simp [Nat.Coprime]
  rw [r2_re_identity_aux z h q 1 l hh ha1 hl hl1]
  have hAP : (ArithmeticFunction.vonMangoldt n0 : ℝ) ≤
      ∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter (fun n => l * n ≡ 1 [MOD q]),
        (ArithmeticFunction.vonMangoldt n : ℝ) := by
    have hmem : n0 ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter (fun n => l * n ≡ 1 [MOD q]) := by
      rw [Finset.mem_filter]
      exact ⟨hn0mem, hn0cong⟩
    exact Finset.single_le_sum (f := fun n => (ArithmeticFunction.vonMangoldt n : ℝ))
      (fun n _ => ArithmeticFunction.vonMangoldt_nonneg) hmem
  have hφnonneg : 0 ≤ (q.totient : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hAP hφnonneg
  have hcop : (∑ n ∈ ((range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).filter (fun n => n.Coprime q),
        (ArithmeticFunction.vonMangoldt n : ℝ)) ≤
      ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h), (ArithmeticFunction.vonMangoldt n : ℝ) := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  linarith


private lemma r2_sum_interval_le_aux
    (z h X : ℝ) (l : ℕ) (hl : 1 ≤ l) (hz : 0 < z) (hX : 1 ≤ X)
    (hzh : z + h ≤ X) :
    (∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤
      ((⌊X / l⌋₊ + 1 : ℕ) : ℝ) * Real.log X := by
  have hlpos : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hterm : ∀ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
      (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log X := by
    intro n hn
    have hnI := Finset.mem_filter.mp hn
    have hinterval := hnI.2
    have hnpos : 0 < n := by
      by_contra h0
      push_neg at h0
      have hn0 : n = 0 := by omega
      subst hn0
      simp at hinterval
      linarith
    have hln : (l : ℝ) * (n : ℝ) ≤ X := by
      have hnat : ((l * n : ℕ) : ℝ) ≤ X := le_trans hinterval.2 hzh
      simpa [Nat.cast_mul] using hnat
    have hn_le_div : (n : ℝ) ≤ X / (l : ℝ) := by
      rw [le_div_iff₀ hlpos]
      simpa [mul_comm] using hln
    have hlog_le : (n : ℝ) ≤ X := by
      have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
      have hdiv_le : X / (l : ℝ) ≤ X := by
        rw [div_le_iff₀ hlpos]
        nlinarith
      exact hn_le_div.trans hdiv_le
    exact (ArithmeticFunction.vonMangoldt_le_log).trans
      (Real.log_le_log (by exact_mod_cast hnpos) hlog_le)
  have hsum1 : (∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h), (ArithmeticFunction.vonMangoldt n : ℝ)) ≤
      ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h), Real.log X := Finset.sum_le_sum hterm
  have hsum2 : (∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h), Real.log X) =
      (((range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℝ) * Real.log X := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hsub : (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h) ⊆ range (⌊X / l⌋₊ + 1) := by
    intro n hn
    have hnI := Finset.mem_filter.mp hn
    have hinterval := hnI.2
    have hln : (l : ℝ) * (n : ℝ) ≤ X := by
      have hnat : ((l * n : ℕ) : ℝ) ≤ X := le_trans hinterval.2 hzh
      simpa [Nat.cast_mul] using hnat
    have hn_le_div : (n : ℝ) ≤ X / (l : ℝ) := by
      rw [le_div_iff₀ hlpos]
      simpa [mul_comm] using hln
    exact Finset.mem_range.mpr (by
      have hle : n ≤ ⌊X / l⌋₊ := Nat.le_floor hn_le_div
      omega)
  have hcard : (((range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℝ) ≤ ((⌊X / l⌋₊ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  calc (∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h), (ArithmeticFunction.vonMangoldt n : ℝ))
      ≤ ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h), Real.log X := hsum1
    _ = (((range (⌊z + h⌋₊ + 1)).filter (fun n =>
    z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h)).card : ℝ) * Real.log X := hsum2
    _ ≤ ((⌊X / l⌋₊ + 1 : ℕ) : ℝ) * Real.log X :=
        mul_le_mul_of_nonneg_right hcard hlogX

open Classical in
private lemma r2_norm_lower_aux (z h X : ℝ) (q n0 L : ℕ) (J : Finset ℕ)
    (S : ℕ → ℂ) (hq : 0 < q) (hh : 0 ≤ h)
    (hS : ∀ l, S l = ∑ χ : DirichletCharacter ℂ q,
      (if χ = 1 then 0 else
        conj (χ ((1 : ℕ) : ZMod q)) * χ (l : ZMod q) *
          ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
              z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
            (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))
    (hJsub : ∀ l ∈ J, l ∈ (Icc 1 L).filter (fun l => l.Coprime q))
    (hn0mem : ∀ l ∈ J, n0 ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h))
    (hn0cong : ∀ l ∈ J, l * n0 ≡ 1 [MOD q])
    (hsum : ∀ l ∈ J,
      (∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
          z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
        (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ 8 * (n0 : ℝ) * Real.log X) :
    (J.card : ℝ) * ((q.totient : ℝ) * (ArithmeticFunction.vonMangoldt n0 : ℝ) -
        8 * (n0 : ℝ) * Real.log X) ≤
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (if l ∈ J then (1 : ℂ) else 0) * S l‖ := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hpoint : ∀ l ∈ J,
      (q.totient : ℝ) * (ArithmeticFunction.vonMangoldt n0 : ℝ) -
          8 * (n0 : ℝ) * Real.log X ≤ (S l).re := by
    intro l hl
    have hmem := hJsub l hl
    rw [Finset.mem_filter, Finset.mem_Icc] at hmem
    have hp := r2_re_nonprincipal_ge_aux z h q l n0 hh hmem.2 hmem.1.1
      (hn0mem l hl) (hn0cong l hl)
    have hs := hsum l hl
    rw [hS l]
    convert (sub_le_sub_left hs _).trans hp using 1 <;> simp
  have hfull : (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (if l ∈ J then (1 : ℂ) else 0) * S l) = ∑ l ∈ J, S l := by
    have heq := Finset.sum_subset (f := fun l => (if l ∈ J then (1 : ℂ) else 0) * S l)
      hJsub (fun l hl hlJ => by simp [hlJ])
    calc
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
          (if l ∈ J then (1 : ℂ) else 0) * S l) =
          ∑ l ∈ J, (if l ∈ J then (1 : ℂ) else 0) * S l := heq.symm
      _ = ∑ l ∈ J, S l := by
        apply Finset.sum_congr rfl
        intro l hl
        simp [hl]
  calc
    (J.card : ℝ) * ((q.totient : ℝ) * (ArithmeticFunction.vonMangoldt n0 : ℝ) -
          8 * (n0 : ℝ) * Real.log X) =
        ∑ l ∈ J, ((q.totient : ℝ) * (ArithmeticFunction.vonMangoldt n0 : ℝ) -
          8 * (n0 : ℝ) * Real.log X) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ l ∈ J, (S l).re := Finset.sum_le_sum hpoint
    _ = (∑ l ∈ J, S l).re := (Complex.re_sum (s := J) S).symm
    _ ≤ ‖∑ l ∈ J, S l‖ := Complex.re_le_norm _
    _ = ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (if l ∈ J then (1 : ℂ) else 0) * S l‖ := by rw [hfull]

open Classical in
private lemma r2_progression_basic_aux
    (q n0 l0 t0 N L : ℕ) (hq : 0 < q) (hn0 : 0 < n0) (hL : L = n0 ^ 3)
    (hl0 : l0 < q) (hinv : l0 * n0 ≡ 1 [MOD q])
    (ht0 : t0 = ⌈((4 * (L : ℝ) / 5) / (q : ℝ))⌉₊)
    (hN : N = ⌊(L : ℝ) / (20 * (q : ℝ))⌋₊)
    (hqL : 40 * (q : ℝ) ≤ 3 * (L : ℝ)) :
    ∃ J : Finset ℕ, J.card = N ∧ ∀ l ∈ J,
      l ∈ (Icc 1 L).filter (fun l => l.Coprime q) ∧ l * n0 ≡ 1 [MOD q] ∧
      4 * (L : ℝ) / 5 ≤ (l : ℝ) ∧ l ≤ L := by
  let J : Finset ℕ := (range N).image (fun t => l0 + q * (t0 + t))
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have ht0lo : ((4 * (L : ℝ) / 5) / (q : ℝ)) ≤ (t0 : ℝ) := by
    rw [ht0]
    exact Nat.le_ceil _
  have hqt0lo : 4 * (L : ℝ) / 5 ≤ (q : ℝ) * (t0 : ℝ) := by
    simpa [mul_comm] using (div_le_iff₀ hqR).1 ht0lo
  have ht0hi : (t0 : ℝ) < ((4 * (L : ℝ) / 5) / (q : ℝ)) + 1 := by
    rw [ht0]
    exact Nat.ceil_lt_add_one (by positivity)
  have hqt0hi : (q : ℝ) * (t0 : ℝ) < 4 * (L : ℝ) / 5 + (q : ℝ) := by
    calc
      (q : ℝ) * (t0 : ℝ) < (q : ℝ) * (((4 * (L : ℝ) / 5) / (q : ℝ)) + 1) :=
        mul_lt_mul_of_pos_left ht0hi hqR
      _ = 4 * (L : ℝ) / 5 + (q : ℝ) := by field_simp
  have hNle : (N : ℝ) ≤ (L : ℝ) / (20 * (q : ℝ)) := by
    rw [hN]
    exact Nat.floor_le (by positivity)
  have hqN : (q : ℝ) * (N : ℝ) ≤ (L : ℝ) / 20 := by
    calc
      (q : ℝ) * (N : ℝ) ≤ (q : ℝ) * ((L : ℝ) / (20 * (q : ℝ))) :=
        mul_le_mul_of_nonneg_left hNle hqR.le
      _ = (L : ℝ) / 20 := by field_simp
  have hinj : Function.Injective (fun t => l0 + q * (t0 + t)) := by
    intro a b hab
    dsimp at hab
    have hmul : q * (t0 + a) = q * (t0 + b) := Nat.add_left_cancel hab
    have ht : t0 + a = t0 + b := Nat.eq_of_mul_eq_mul_left hq hmul
    omega
  refine ⟨J, ?_, ?_⟩
  · dsimp [J]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro l hl
    simp only [J, Finset.mem_image, Finset.mem_range] at hl
    obtain ⟨t, ht, rfl⟩ := hl
    have htN : (t : ℝ) < (N : ℝ) := by exact_mod_cast ht
    have hLpos : 0 < L := by rw [hL]; positivity
    have ht0pos : 0 < t0 := by
      rw [ht0]
      exact Nat.ceil_pos.2 (div_pos (by positivity) hqR)
    have hpos : 0 < l0 + q * (t0 + t) := by positivity
    have hlower : 4 * (L : ℝ) / 5 ≤ ((l0 + q * (t0 + t) : ℕ) : ℝ) := by
      push_cast
      have hqtn : 0 ≤ (q : ℝ) * (t : ℝ) := by positivity
      linarith
    have hupper : ((l0 + q * (t0 + t) : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast
      have hl0R : (l0 : ℝ) < (q : ℝ) := by exact_mod_cast hl0
      nlinarith
    have hcong : (l0 + q * (t0 + t)) * n0 ≡ 1 [MOD q] :=
      r2_progression_modEq hinv
    have hcop : (l0 + q * (t0 + t)).Coprime q :=
      Nat.coprime_of_mul_modEq_one n0 hcong
    have hupperNat : l0 + q * (t0 + t) ≤ L := by exact_mod_cast hupper
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hupperNat⟩, hcop⟩,
      hcong, hlower, hupperNat⟩

private lemma r2_progression_interval_aux (x : ℝ) (n0 L l : ℕ)
    (hn0 : 0 < n0) (hx : x = ((n0 ^ 4 : ℕ) : ℝ)) (hL : L = n0 ^ 3)
    (hl1 : 1 ≤ l) (hlower : 4 * (L : ℝ) / 5 ≤ (l : ℝ)) (hupper : l ≤ L) :
    n0 ∈ (range (⌊3 * x / 4 + x⌋₊ + 1)).filter (fun n =>
        3 * x / 4 < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ 3 * x / 4 + x) ∧
      (∑ n ∈ (range (⌊3 * x / 4 + x⌋₊ + 1)).filter (fun n =>
          3 * x / 4 < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ 3 * x / 4 + x),
        (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ 8 * (n0 : ℝ) * Real.log (2 * x) := by
  have hn0R : (0 : ℝ) < n0 := by exact_mod_cast hn0
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl1
  have hpow : n0 ^ 4 = L * n0 := by rw [hL]; ring
  have hxLN : x = (L : ℝ) * (n0 : ℝ) := by rw [hx, hpow, Nat.cast_mul]
  have hxone : 1 ≤ x := by
    rw [hx]
    exact_mod_cast Nat.one_le_pow 4 n0 hn0
  have hxpos : 0 < x := by linarith
  have hmul := mul_le_mul_of_nonneg_right hlower hn0R.le
  have hlowprod : 4 * x / 5 ≤ ((l * n0 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have huprod : ((l * n0 : ℕ) : ℝ) ≤ x := by
    have hnat : l * n0 ≤ L * n0 := Nat.mul_le_mul_right n0 hupper
    rw [hxLN]
    exact_mod_cast hnat
  have hn0le : n0 ≤ ⌊3 * x / 4 + x⌋₊ := by
    apply Nat.le_floor
    have hnle : n0 ≤ l * n0 := Nat.le_mul_of_pos_left n0 hl1
    have hnleR : (n0 : ℝ) ≤ ((l * n0 : ℕ) : ℝ) := by exact_mod_cast hnle
    linarith
  have hinterval : 3 * x / 4 < ((l * n0 : ℕ) : ℝ) ∧
      ((l * n0 : ℕ) : ℝ) ≤ 3 * x / 4 + x := by
    constructor <;> linarith
  have hmem : n0 ∈ (range (⌊3 * x / 4 + x⌋₊ + 1)).filter (fun n =>
      3 * x / 4 < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ 3 * x / 4 + x) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hinterval⟩
  refine ⟨hmem, ?_⟩
  have hsum0 := r2_sum_interval_le_aux (3 * x / 4) x (2 * x) l hl1
    (by nlinarith) (by nlinarith [hxone]) (by nlinarith)
  have hratio : 2 * x / (l : ℝ) ≤ 5 * (n0 : ℝ) / 2 := by
    rw [div_le_iff₀ hlR]
    nlinarith
  have hfloor : ((⌊2 * x / (l : ℝ)⌋₊ : ℕ) : ℝ) ≤ 5 * (n0 : ℝ) / 2 :=
    (Nat.floor_le (by positivity)).trans hratio
  have hfactor : ((⌊2 * x / (l : ℝ)⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * (n0 : ℝ) + 1 := by
    push_cast
    linarith
  have hlog : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by nlinarith [hxone])
  have hsum1 := hsum0.trans (mul_le_mul_of_nonneg_right hfactor hlog)
  have hfinal : (3 * (n0 : ℝ) + 1) * Real.log (2 * x) ≤
      8 * (n0 : ℝ) * Real.log (2 * x) := by
    apply mul_le_mul_of_nonneg_right _ hlog
    have hn0one : (1 : ℝ) ≤ n0 := by exact_mod_cast hn0
    nlinarith
  exact hsum1.trans hfinal

private lemma r2_exists_counterexample_scale_aux (B C x0 : ℝ) (hB : 0 < B) (hC : 0 < C) :
    ∃ k : ℕ, k ≠ 0 ∧ max x0 3 ≤ ((3 ^ (4 * k) : ℕ) : ℝ) ∧
      128 * Real.log ((3 ^ (4 * k) : ℕ) : ℝ) ^ (B + 1) ≤
        ((3 ^ k : ℕ) : ℝ) * Real.log 3 ∧
      40 ≤ ((3 ^ k : ℕ) : ℝ) ∧
      40 ≤ ((3 ^ k : ℕ) : ℝ) * Real.log ((3 ^ (4 * k) : ℕ) : ℝ) ^ B ∧
      320 * C * Real.log ((3 ^ (4 * k) : ℕ) : ℝ) ^ (B - 2) <
        ((3 ^ k : ℕ) : ℝ) * Real.log 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hevE : ∀ᶠ X : ℝ in atTop,
      128 * Real.log X ^ (B + 1) ≤ X ^ (1 / 4 : ℝ) * Real.log 3 := by
    filter_upwards [
      (isLittleO_log_rpow_rpow_atTop (B + 1) (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (show 0 < Real.log 3 / 128 by positivity),
      Real.tendsto_log_atTop.eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℝ)] with X hs hlog hX
    have hpos : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX _
    have hlogpow : 0 < Real.log X ^ (B + 1) := Real.rpow_pos_of_pos hlog _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos hlogpow] at hs
    calc
      128 * Real.log X ^ (B + 1) ≤ 128 * ((Real.log 3 / 128) * X ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = X ^ (1 / 4 : ℝ) * Real.log 3 := by ring
  have hevN : ∀ᶠ X : ℝ in atTop,
      40 ≤ X ^ (1 / 4 : ℝ) ∧ 40 ≤ X ^ (1 / 4 : ℝ) * Real.log X ^ B := by
    filter_upwards [
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually_ge_atTop 40,
      Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hN hlog
    have hNpos : 0 < X ^ (1 / 4 : ℝ) := by linarith
    have hPB : 1 ≤ Real.log X ^ B := Real.one_le_rpow hlog hB.le
    refine ⟨hN, ?_⟩
    calc
      40 ≤ X ^ (1 / 4 : ℝ) * 1 := by rw [mul_one]; exact hN
      _ ≤ X ^ (1 / 4 : ℝ) * Real.log X ^ B := mul_le_mul_of_nonneg_left hPB hNpos.le
  have hevF : ∀ᶠ X : ℝ in atTop,
      640 * C * Real.log X ^ (B - 2) ≤ X ^ (1 / 4 : ℝ) * Real.log 3 := by
    filter_upwards [
      (isLittleO_log_rpow_rpow_atTop (B - 2) (by norm_num : (0 : ℝ) < 1 / 4)).bound
        (show 0 < Real.log 3 / (640 * C) by positivity),
      Real.tendsto_log_atTop.eventually_gt_atTop 0,
      eventually_gt_atTop (0 : ℝ)] with X hs hlog hX
    have hpos : 0 < X ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hX _
    have hlogpow : 0 < Real.log X ^ (B - 2) := Real.rpow_pos_of_pos hlog _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos, abs_of_pos hlogpow] at hs
    calc
      640 * C * Real.log X ^ (B - 2) ≤
          640 * C * ((Real.log 3 / (640 * C)) * X ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = X ^ (1 / 4 : ℝ) * Real.log 3 := by field_simp
  have hev : ∀ᶠ X : ℝ in atTop,
      max (max x0 3) (Real.exp 3) ≤ X ∧
      128 * Real.log X ^ (B + 1) ≤ X ^ (1 / 4 : ℝ) * Real.log 3 ∧
      (40 ≤ X ^ (1 / 4 : ℝ) ∧ 40 ≤ X ^ (1 / 4 : ℝ) * Real.log X ^ B) ∧
      640 * C * Real.log X ^ (B - 2) ≤ X ^ (1 / 4 : ℝ) * Real.log 3 := by
    filter_upwards [hevE, hevN, hevF, eventually_ge_atTop (max (max x0 3) (Real.exp 3))]
      with X hE hN hF hX
    exact ⟨hX, hE, hN, hF⟩
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 3)
  let k := m + 1
  have hpow : (3 : ℕ) ^ m ≤ 3 ^ (4 * k) := by
    apply Nat.pow_le_pow_right (by omega)
    dsimp [k]
    omega
  have hpowR : (3 : ℝ) ^ m ≤ ((3 ^ (4 * k) : ℕ) : ℝ) := by exact_mod_cast hpow
  have hxT : T ≤ ((3 ^ (4 * k) : ℕ) : ℝ) := hm.le.trans hpowR
  obtain ⟨hX, hE, ⟨hN0, hN⟩, hF⟩ := hT ((3 ^ (4 * k) : ℕ) : ℝ) hxT
  have hXK : max x0 3 ≤ ((3 ^ (4 * k) : ℕ) : ℝ) :=
    (le_max_left (max x0 3) (Real.exp 3)).trans hX
  have hXe : Real.exp 3 ≤ ((3 ^ (4 * k) : ℕ) : ℝ) :=
    (le_max_right (max x0 3) (Real.exp 3)).trans hX
  have hXpos : 0 < ((3 ^ (4 * k) : ℕ) : ℝ) := by positivity
  have hlogX3 : 3 ≤ Real.log ((3 ^ (4 * k) : ℕ) : ℝ) :=
    (Real.le_log_iff_exp_le hXpos).2 hXe
  have hlogX1 : 1 < Real.log ((3 ^ (4 * k) : ℕ) : ℝ) := by linarith
  rw [r2_special_rpow_quarter] at hE hN hF
  rw [r2_special_rpow_quarter] at hN0
  refine ⟨k, by dsimp [k]; omega, hXK, hE, hN0, hN, ?_⟩
  have hNpos : 0 < ((3 ^ k : ℕ) : ℝ) := by positivity
  have hpowpos : 0 < Real.log ((3 ^ (4 * k) : ℕ) : ℝ) ^ (B - 2) :=
    Real.rpow_pos_of_pos (by linarith) _
  calc
    320 * C * Real.log ((3 ^ (4 * k) : ℕ) : ℝ) ^ (B - 2) <
        640 * C * Real.log ((3 ^ (4 * k) : ℕ) : ℝ) ^ (B - 2) := by
      nlinarith [mul_pos hC hpowpos]
    _ ≤ ((3 ^ k : ℕ) : ℝ) * Real.log 3 := hF

open Classical in
private lemma r2_large_char_sum_eq_aux (q : ℕ) (hq : 1 ≤ q) (x : ℝ)
    (F : DirichletCharacter ℂ q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q,
      (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else F χ)) =
      ∑ χ : DirichletCharacter ℂ q, if χ = 1 then 0 else F χ := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  rw [r2_small_cutoff_floor_eq_one]
  refine Finset.sum_congr rfl ?_
  intro χ _
  by_cases hχ : χ = 1
  · simp [hχ]
  · have hc : ¬ χ.conductor ≤ (1 : ℕ) := by
      intro hle
      have hpos : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
      have heq : χ.conductor = 1 := by omega
      exact hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mpr heq)
    simp [hχ, hc]

open Classical in
private lemma r2_large_conductor_false_aux : ¬ (∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B0 : ℝ, 0 < B0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
        ∀ B : ℝ, B0 ≤ B → ∀ x : ℝ, x0 ≤ x →
        ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
          (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∀ q : ℕ, 1 ≤ q →
            q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊ →
            (1 / (q.totient : ℝ)) *
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) ) := by
  intro H
  obtain ⟨B0, hB0, C, hC, x0, hx0, Hbound⟩ :=
    H 1 (1 / 4) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨k, hk, hX0, hE, hN0, hN, hF⟩ :=
    r2_exists_counterexample_scale_aux B0 C x0 hB0 hC
  let X : ℝ := ((3 ^ (4 * k) : ℕ) : ℝ)
  let n : ℕ := 3 ^ k
  let N : ℝ := (n : ℝ)
  let P : ℝ := Real.log X
  let U : ℝ := P ^ B0
  let Q : ℝ := X ^ (1 / 2 : ℝ) / U
  let L : ℕ := 3 ^ (3 * k)
  have hn0pos : 0 < n := by dsimp [n]; positivity
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast hn0pos
  have hXdef : X = ((n ^ 4 : ℕ) : ℝ) := by
    dsimp [X, n]
    rw [show 4 * k = k * 4 by ring, pow_mul]
  have hLnat : L = n ^ 3 := by
    dsimp [L, n]
    rw [show 3 * k = k * 3 by omega, pow_mul]
  have hXhalf : X ^ (1 / 2 : ℝ) = N * N := by
    calc
      X ^ (1 / 2 : ℝ) = ((3 ^ (2 * k) : ℕ) : ℝ) := by
        dsimp [X]
        exact r2_special_rpow_half k
      _ = (((3 ^ k) * (3 ^ k) : ℕ) : ℝ) := by
        rw [show 2 * k = k + k by omega, pow_add]
      _ = N * N := by dsimp [N, n]; push_cast; ring
  have hXfour : X = N ^ 4 := by
    rw [hXdef]
    dsimp [N]
    push_cast
    ring
  have hLreal : (L : ℝ) = N ^ 3 := by
    rw [hLnat]
    dsimp [N]
    push_cast
    ring
  have hX3 : 3 ≤ X := by
    have h := (le_max_right x0 3).trans hX0
    exact h
  have hXpos : 0 < X := by linarith
  have hPone : 1 ≤ P := by
    have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
      exact Real.exp_one_lt_three.le
    exact hlog3.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hX3)
  have hPpos : 0 < P := by linarith
  have hUone : 1 ≤ U := by
    dsimp [U]
    exact Real.one_le_rpow hPone hB0.le
  have hUpos : 0 < U := by linarith
  have hNscale : 40 ≤ N * U := by
    change 40 ≤ (n : ℝ) * (Real.log X) ^ B0
    exact hN
  have hNzero : 40 ≤ N := by
    change 40 ≤ (n : ℝ)
    exact hN0
  have hFscale : 320 * C * P ^ (B0 - 2) < N * Real.log 3 := by
    change 320 * C * (Real.log X) ^ (B0 - 2) < (n : ℝ) * Real.log 3
    exact hF
  have hEsc : 128 * P ^ (B0 + 1) ≤ N * Real.log 3 := by
    change 128 * (Real.log X) ^ (B0 + 1) ≤ (n : ℝ) * Real.log 3
    exact hE
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hQnonneg : 0 ≤ Q := by
    dsimp [Q]
    positivity
  have hQn0sq : Q ≤ N * N := by
    dsimp [Q]
    rw [hXhalf]
    exact div_le_self (by positivity) hUone
  have hPP : P ^ (B0 + 1) = P ^ B0 * P := by
    rw [Real.rpow_add hPpos, Real.rpow_one]
  have hNPQ : 128 * N * P ≤ Q * Real.log 3 := by
    have hm := mul_le_mul_of_nonneg_left hEsc hNpos.le
    have hQU : Q * Real.log 3 = (N * N * Real.log 3) / U := by
      dsimp [Q]
      rw [hXhalf]
      dsimp [U]
      ring
    rw [hQU, le_div_iff₀ hUpos]
    calc
      128 * N * P * U = N * (128 * P ^ (B0 + 1)) := by
        dsimp [U]
        rw [hPP]
        ring
      _ ≤ N * (N * Real.log 3) := hm
      _ = N * N * Real.log 3 := by ring
  have hNP : 40 ≤ N * P := by
    calc
      40 ≤ N * 1 := by nlinarith only [hNzero]
      _ ≤ N * P := mul_le_mul_of_nonneg_left hPone hNpos.le
  have hlog3le : Real.log 3 ≤ 2 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    linarith
  have hQ4 : 4 ≤ Q := by
    have hbig : 128 * 40 ≤ Q * Real.log 3 := by
      calc
        128 * 40 ≤ 128 * N * P := by nlinarith only [hNP]
        _ ≤ Q * Real.log 3 := hNPQ
    have hQ2 := mul_le_mul_of_nonneg_left hlog3le hQnonneg
    nlinarith only [hbig, hQ2]
  obtain ⟨m, hqm, hQlt⟩ := r2_exists_two_pow_squeeze Q (by linarith)
  let q : ℕ := 2 ^ m
  have hqQ : (q : ℝ) ≤ Q := by simpa [q] using hqm
  have hQq : Q < 2 * (q : ℝ) := by simpa [q] using hQlt
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hq2 : 2 < q := by
    have hh : (2 : ℝ) < q := by nlinarith only [hQ4, hQq]
    exact_mod_cast hh
  have hq1 : 1 ≤ q := by omega
  have hm : 0 < m := by
    by_contra hh
    have hm0 : m = 0 := by omega
    subst m
    simp [q] at hq2
  have hφq : (q.totient : ℝ) = (q : ℝ) / 2 := by
    simpa [q] using r2_totient_two_pow m hm
  have hncop : n.Coprime q := by
    dsimp [n, q]
    exact r2_coprime_three_two k m
  obtain ⟨l0, hl0, hinv⟩ := r2_exists_inverse_residue hqpos hncop
  have hqL : 40 * (q : ℝ) ≤ 3 * (L : ℝ) := by
    have hqle : (q : ℝ) ≤ N * N := hqQ.trans hQn0sq
    rw [hLreal]
    nlinarith only [hqle, hNzero]
  let t0 : ℕ := ⌈((4 * (L : ℝ) / 5) / (q : ℝ))⌉₊
  let M : ℕ := ⌊(L : ℝ) / (20 * (q : ℝ))⌋₊
  obtain ⟨J, hJcard, hJprop⟩ := r2_progression_basic_aux q n l0 t0 M L
    hqpos hn0pos hLnat hl0 hinv rfl rfl hqL
  have hJi : ∀ l ∈ J,
      n ∈ (range (⌊3 * X / 4 + X⌋₊ + 1)).filter (fun n =>
          3 * X / 4 < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ 3 * X / 4 + X) ∧
        (∑ n ∈ (range (⌊3 * X / 4 + X⌋₊ + 1)).filter (fun n =>
            3 * X / 4 < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ 3 * X / 4 + X),
          (ArithmeticFunction.vonMangoldt n : ℝ)) ≤ 8 * (n : ℝ) * Real.log (2 * X) := by
    intro l hl
    obtain ⟨hmem, hcong, hlower, hupper⟩ := hJprop l hl
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
    exact r2_progression_interval_aux X n L l hn0pos hXdef hLnat hl1 hlower hupper
  let S : ℕ → ℂ := fun l => ∑ χ : DirichletCharacter ℂ q,
    (if χ = 1 then 0 else
      conj (χ ((1 : ℕ) : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ (range (⌊3 * X / 4 + X⌋₊ + 1)).filter (fun n =>
            3 * X / 4 < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ 3 * X / 4 + X),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))
  have hnorm := r2_norm_lower_aux (3 * X / 4) X (2 * X) q n L J S hqpos hXpos.le
    (fun l => by dsimp [S]; convert rfl <;> simp) (fun l hl => (hJprop l hl).1) (fun l hl => (hJi l hl).1)
    (fun l hl => (hJprop l hl).2.1) (fun l hl => (hJi l hl).2)
  rw [hJcard] at hnorm
  have hΛ : (ArithmeticFunction.vonMangoldt n : ℝ) = Real.log 3 := by
    dsimp [n]
    exact r2_vonMangoldt_three_pow k hk
  have hlog2X : Real.log (2 * X) ≤ 2 * P := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (ne_of_gt hXpos)]
    have hlog2le : Real.log 2 ≤ 1 := by
      have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    dsimp [P]
    linarith only [hlog2le, hPone]
  have h64 : 64 * N * P ≤ (q : ℝ) * Real.log 3 := by
    have hmul := mul_lt_mul_of_pos_right hQq hlog3
    linarith only [hNPQ, hmul]
  have herr : 8 * N * Real.log (2 * X) ≤ (q : ℝ) * Real.log 3 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hlog2X (by positivity : (0 : ℝ) ≤ 8 * N)
    nlinarith only [hmul, h64]
  have hD : (q.totient : ℝ) * Real.log 3 / 2 ≤
      (q.totient : ℝ) * (ArithmeticFunction.vonMangoldt n : ℝ) - 8 * N * Real.log (2 * X) := by
    rw [hΛ, hφq]
    linarith only [herr]
  have hφpos : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hqpos
  have hweighted : (M : ℝ) * Real.log 3 / 2 ≤
      1 / (q.totient : ℝ) * ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (if l ∈ J then (1 : ℂ) else 0) * S l‖ := by
    have hw := mul_le_mul_of_nonneg_left hnorm
      (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))
    calc
      (M : ℝ) * Real.log 3 / 2 =
          1 / (q.totient : ℝ) * ((M : ℝ) * ((q.totient : ℝ) * Real.log 3 / 2)) := by
        field_simp
      _ ≤ 1 / (q.totient : ℝ) * ((M : ℝ) *
          ((q.totient : ℝ) * (ArithmeticFunction.vonMangoldt n : ℝ) -
            8 * N * Real.log (2 * X))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ 1 / (q.totient : ℝ) * ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
          (if l ∈ J then (1 : ℂ) else 0) * S l‖ := hw
  have hLQ : (L : ℝ) / (20 * Q) = N * U / 20 := by
    rw [hLreal]
    dsimp [Q]
    rw [hXhalf]
    dsimp [U]
    field_simp
  have hratio : N * U / 20 ≤ (L : ℝ) / (20 * (q : ℝ)) := by
    rw [← hLQ]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith [hqQ])
  have hMgt : (L : ℝ) / (20 * (q : ℝ)) - 1 < (M : ℝ) := by
    dsimp [M]
    exact Nat.sub_one_lt_floor _
  have hMlower : N * U / 40 ≤ (M : ℝ) := by
    have hr : N * U / 20 ≤ (L : ℝ) / (20 * (q : ℝ)) := hratio
    nlinarith only [hMgt, hr, hNscale]
  have hmainlower : N * U * Real.log 3 / 80 ≤
      1 / (q.totient : ℝ) * ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (if l ∈ J then (1 : ℂ) else 0) * S l‖ := by
    have hmul := mul_le_mul_of_nonneg_right hMlower (by positivity : (0 : ℝ) ≤ Real.log 3 / 2)
    calc
      N * U * Real.log 3 / 80 = (N * U / 40) * (Real.log 3 / 2) := by ring
      _ ≤ (M : ℝ) * Real.log 3 / 2 := by simpa [mul_div_assoc] using hmul
      _ ≤ _ := hweighted
  let g : ℕ → ℝ := fun l => if l ∈ J then 1 else 0
  let af : ℕ → ℕ := fun _ => 1
  let hf : ℕ → ℝ := fun _ => X
  let zf : ℕ → ℝ := fun _ => 3 * X / 4
  have hg : ∀ n, |g n| ≤ 1 := by
    intro n
    dsimp [g]
    split_ifs <;> simp
  have ha : ∀ q, (af q).Coprime q := by intro q; simp [af]
  have hh : ∀ q, 0 ≤ hf q ∧ hf q ≤ X ^ (1 : ℝ) := by
    intro q
    simp [hf, Real.rpow_one, hXpos.le]
  have hz : ∀ q, X / 2 < zf q ∧ zf q ≤ X := by
    intro q
    dsimp [zf]
    constructor <;> linarith
  have hqfloor : q ≤ ⌊X ^ ((1 : ℝ) - 1 / 2) / Real.log X ^ B0⌋₊ := by
    apply Nat.le_floor
    convert hqQ using 1 <;> norm_num [Q, U, P]
  have hbad := Hbound B0 le_rfl X ((le_max_left x0 3).trans hX0) g hg af hf zf ha hh hz
    q hq1 (by simpa using hqfloor)
  simp only [r2_large_char_sum_eq_aux q hq1 X] at hbad
  rw [show (5 * (1 : ℝ) - 3) / 2 - 1 / 4 = 3 / 4 by norm_num,
    r2_special_rpow_three_quarters, Nat.floor_natCast] at hbad
  rw [Real.rpow_one] at hbad
  norm_num only [show (1 : ℝ) + 1 = 2 by norm_num] at hbad
  simp only [af, hf, zf, g] at hbad
  simp only [apply_ite] at hbad
  push_cast at hbad
  have hbadSimple : 1 / (q.totient : ℝ) * ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
      (if l ∈ J then (1 : ℂ) else 0) * S l‖ ≤ C * X / P ^ (2 : ℝ) * (1 / (q : ℝ) ^ 2) := by
    simpa only [S, L, P, Nat.cast_one, Nat.cast_mul] using hbad
  have hqR : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hQpos : 0 < Q := by positivity
  have hqLower : Q / 2 ≤ (q : ℝ) := by linarith
  have hsq : (Q / 2) ^ 2 ≤ (q : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hqLower 2
  have hinvq : 1 / (q : ℝ) ^ 2 ≤ 4 / Q ^ 2 := by
    have hi := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (Q / 2) ^ 2) hsq
    calc
      1 / (q : ℝ) ^ 2 ≤ 1 / (Q / 2) ^ 2 := hi
      _ = 4 / Q ^ 2 := by field_simp; ring
  have hQ2 : Q ^ 2 = N ^ 4 / U ^ 2 := by
    dsimp [Q]
    rw [hXhalf]
    ring
  have hU2 : U ^ 2 = P ^ (2 * B0) := by
    dsimp [U]
    rw [show 2 * B0 = B0 + B0 by ring, Real.rpow_add hPpos]
    ring
  have hPsub : P ^ (2 * B0 - 2) = P ^ (2 * B0) / P ^ (2 : ℝ) := by
    rw [Real.rpow_sub hPpos]
  have hRupper : C * X / P ^ (2 : ℝ) * (1 / (q : ℝ) ^ 2) ≤ 4 * C * P ^ (2 * B0 - 2) := by
    calc
      C * X / P ^ (2 : ℝ) * (1 / (q : ℝ) ^ 2) ≤ C * X / P ^ (2 : ℝ) * (4 / Q ^ 2) := by
        apply mul_le_mul_of_nonneg_left hinvq
        positivity
      _ = 4 * C * P ^ (2 * B0 - 2) := by
        rw [hPsub, hXfour, hQ2, hU2]
        field_simp
  have hcontr : 4 * C * P ^ (2 * B0 - 2) < N * U * Real.log 3 / 80 := by
    have hmul := mul_lt_mul_of_pos_right hFscale hUpos
    have hpow : P ^ (B0 - 2) * U = P ^ (2 * B0 - 2) := by
      dsimp [U]
      rw [← Real.rpow_add hPpos]
      congr 1
      ring
    have hmul' : 320 * C * P ^ (2 * B0 - 2) < N * U * Real.log 3 := by
      calc
        320 * C * P ^ (2 * B0 - 2) = 320 * C * (P ^ (B0 - 2) * U) := by rw [hpow]
        _ < N * Real.log 3 * U := by simpa only [mul_assoc] using hmul
        _ = N * U * Real.log 3 := by ring
    nlinarith only [hmul']
  have hlhs := hmainlower.trans (hbadSimple.trans hRupper)
  exact (not_lt_of_ge hlhs) hcontr

open Classical in
/-- LEAF: pointwise bound for the part of the nonprincipal character sum whose character
conductor exceeds the square-root cutoff, uniformly in q with the reciprocal totient
weight and a summable reciprocal square modulus factor. -/
theorem leaf_r2_large_conductor :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B0 : ℝ, 0 < B0 ∧ ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧
        ∀ B : ℝ, B0 ≤ B → ∀ x : ℝ, x0 ≤ x →
        ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
        ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
          (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
          ∀ q : ℕ, 1 ≤ q →
            q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊ →
            (1 / (q.totient : ℝ)) *
              ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter
                    (fun l => l.Coprime q),
                  (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
                    (if χ = 1 ∨ χ.conductor ≤ (⌊x ^ (1 / 2)⌋₊ : ℕ) then 0 else
                      conj (χ (a q : ZMod q)) * χ (l : ZMod q) *
                        ∑ n ∈ (range (⌊z q + h q⌋₊ + 1)).filter (fun n =>
                            z q < ((l * n : ℕ) : ℝ) ∧
                              ((l * n : ℕ) : ℝ) ≤ z q + h q),
                          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ ≤
              C * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
  sorry

open Classical in
/-- unfold the definition of the nonprincipal character norm for a positive modulus
into an explicit norm of the filtered sum over l and over all Dirichlet characters. -/
private theorem r2_inner_unfold_aux (g : ℕ → ℝ) (L : ℕ) (z h : ℝ) (q a : ℕ) (hq : 1 ≤ q) :
    wuR2Inner g L z h q a =
      ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := by
  unfold wuR2Inner
  split_ifs with hq0
  · omega
  congr 1
  refine Finset.sum_congr rfl ?_
  intro l _
  congr 1
  refine Finset.sum_congr rfl ?_
  intro χ _
  by_cases h : χ = 1 <;> simp [h]

open Classical in
/-- split a sum over all Dirichlet characters into the conductor-at-most-R part
and the conductor-greater-than-R part, with the principal character discarded from both. -/
private theorem r2_inner_char_split_aux (q R : ℕ) (F : DirichletCharacter ℂ q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q, (if χ = 1 then 0 else F χ)) =
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ R < χ.conductor then 0 else F χ)) +
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ R then 0 else F χ)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro χ _
  by_cases h1 : χ = 1
  · simp [h1]
  · by_cases hR : R < χ.conductor
    · have hle : ¬ χ.conductor ≤ R := not_le.mpr hR
      simp [h1, hR, hle]
    · have hle : χ.conductor ≤ R := not_lt.mp hR
      simp [h1, hle]

/-- distribute the scalar weight and split the sum over l into two sums, one for
each side of the character partition. -/
private theorem r2_inner_outer_split_aux (L q : ℕ) (g : ℕ → ℝ) (A B : ℕ → ℂ) :
    (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * (A l + B l)) =
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * A l) +
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q), (g l : ℂ) * B l) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro l _
  rw [mul_add]

/-- the triangle inequality for the norm of a sum of two complex numbers. -/
private theorem r2_inner_norm_triangle_aux (A B : ℂ) : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := by
  exact norm_add_le A B

open Classical in
/-- LEAF: the nonprincipal character norm is at most the sum of the two conductor-cutoff
norms, by splitting the character sum at a natural-number cutoff and applying the
triangle inequality. -/
theorem leaf_r2_inner_decomp :
    ∀ (g : ℕ → ℝ) (L : ℕ) (z h : ℝ) (q a R : ℕ), 1 ≤ q →
      wuR2Inner g L z h q a ≤
        ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
            (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
              (if χ = 1 ∨ R < χ.conductor then 0 else
                conj (χ (a : ZMod q)) * χ (l : ZMod q) *
                  ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ +
        ‖∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
            (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
              (if χ = 1 ∨ χ.conductor ≤ R then 0 else
                conj (χ (a : ZMod q)) * χ (l : ZMod q) *
                  ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                      z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                    (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))‖ := by
  intro g L z h q a R hq
  rw [r2_inner_unfold_aux g L z h q a hq]
  have hchar : ∀ l : ℕ,
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) =
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ R < χ.conductor then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) +
      (∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ R then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) := by
    intro l
    exact r2_inner_char_split_aux q R
      (fun χ => conj (χ (a : ZMod q)) * χ (l : ZMod q) *
        ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
            z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))
  have hsum :
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) =
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ R < χ.conductor then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) +
      (∑ l ∈ (Icc 1 L).filter (fun l => l.Coprime q),
        (g l : ℂ) * ∑ χ : DirichletCharacter ℂ q,
          (if χ = 1 ∨ χ.conductor ≤ R then 0 else
            conj (χ (a : ZMod q)) * χ (l : ZMod q) *
              ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                  z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
                (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q))) := by
    rw [← r2_inner_outer_split_aux L q g
      (fun l => ∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ R < χ.conductor then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))
      (fun l => ∑ χ : DirichletCharacter ℂ q,
        (if χ = 1 ∨ χ.conductor ≤ R then 0 else
          conj (χ (a : ZMod q)) * χ (l : ZMod q) *
            ∑ n ∈ (range (⌊z + h⌋₊ + 1)).filter (fun n =>
                z < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ z + h),
              (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q)))]
    refine Finset.sum_congr rfl ?_
    intro l hl
    rw [hchar l]
  rw [hsum]
  exact r2_inner_norm_triangle_aux _ _

/-- factor the constant weight M out of the finite sum over q = 1, ..., Q. -/
private theorem r2_weighted_sum_factor_aux (Q : ℕ) (M : ℝ) :
    ∑ q ∈ Icc 1 Q, M * (1 / (q : ℝ) ^ 2) =
      M * ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2) := by
  rw [Finset.mul_sum]

/-- for every positive integer q, the reciprocal square 1/q^2 is at most twice
the telescoping difference 1/q - 1/(q+1). -/
private theorem r2_inv_sq_le_telescope_aux (q : ℕ) (hq : 1 ≤ q) :
    1 / (q : ℝ) ^ 2 ≤ 2 * (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) := by
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq1pos : (0 : ℝ) < (q : ℝ) + 1 := by linarith
  field_simp [ne_of_gt hqpos, ne_of_gt hq1pos]
  nlinarith

/-- the sum over q = 1, ..., Q of the telescoping difference 1/q - 1/(q+1)
equals 1 - 1/(Q+1). -/
private theorem r2_telescope_sum_aux (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) = 1 - 1 / ((Q : ℝ) + 1) := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ Q + 1), ih]
    push_cast
    have hQ : (Q : ℝ) + 1 > 0 := by positivity
    field_simp
    ring

/-- the remainder 1/(Q+1) is nonnegative, so 1 - 1/(Q+1) is at most 1. -/
private theorem r2_telescope_le_one_aux (Q : ℕ) :
    1 - 1 / ((Q : ℝ) + 1) ≤ 1 := by
  have hnonneg : (0 : ℝ) ≤ 1 / ((Q : ℝ) + 1) := by positivity
  linarith

/-- LEAF: the finite sum over q up to Q of M divided by q squared is at most two times M
for every nonnegative M and every Q, by comparison with a telescoping or zeta sum. -/
theorem leaf_r2_weighted_inv_sq_sum (Q : ℕ) (M : ℝ) (hM : 0 ≤ M) :
    ∑ q ∈ Icc 1 Q, M * (1 / (q : ℝ) ^ 2) ≤ 2 * M := by
  rw [r2_weighted_sum_factor_aux Q M]
  have hsum : ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2) ≤ 2 := by
    calc ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2)
        ≤ ∑ q ∈ Icc 1 Q, 2 * (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) := by
          refine Finset.sum_le_sum ?_
          intro q hq
          exact r2_inv_sq_le_telescope_aux q (Finset.mem_Icc.mp hq).1
      _ = 2 * ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) - 1 / ((q : ℝ) + 1)) := by
          rw [Finset.mul_sum]
      _ = 2 * (1 - 1 / ((Q : ℝ) + 1)) := by
          rw [r2_telescope_sum_aux Q]
      _ ≤ 2 * 1 := by
          exact mul_le_mul_of_nonneg_left (r2_telescope_le_one_aux Q) (by norm_num)
      _ = 2 := by norm_num
  calc M * ∑ q ∈ Icc 1 Q, (1 / (q : ℝ) ^ 2) ≤ M * 2 :=
        mul_le_mul_of_nonneg_left hsum hM
    _ = 2 * M := by ring

/-- Auxiliary logarithm bound on the allowed range. -/
private theorem r2_log_absorb_log_ge_one_aux (x : ℝ) (hx : 3 ≤ x) :
    1 ≤ log x := by
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_one_lt_three.le
  exact h3.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx)

/-- Auxiliary monotonicity step for real powers. -/
private theorem r2_log_absorb_rpow_step_aux (u A : ℝ) (hu : 1 ≤ u) (hA : 0 < A) :
    u ^ A ≤ u ^ (A + 1) := by
  exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)

/-- Auxiliary comparison of quotients with positive denominators. -/
private theorem r2_log_absorb_div_step_aux (P u v : ℝ) (hP : 0 ≤ P) (hu : 0 < u)
    (huv : u ≤ v) :
    P / v ≤ P / u := by
  exact div_le_div_of_nonneg_left hP hu huv

/-- LEAF: for x at least 3, positive A and positive C, the factor with one extra power of
log x in the denominator is at most the same expression with the exponent A, so the extra
log power required by summing the reciprocal square majorant can be absorbed. -/
theorem leaf_r2_log_absorb (x θ A C : ℝ) (hx : 3 ≤ x) (hA : 0 < A) (hC : 0 < C) :
    2 * (C * x ^ θ / log x ^ (A + 1)) ≤ 2 * (C * x ^ θ / log x ^ A) := by
  have hxpos : 0 < x := by linarith
  have hlog : 1 ≤ log x := r2_log_absorb_log_ge_one_aux x hx
  have hlogpos : 0 < log x := lt_of_lt_of_le zero_lt_one hlog
  have hpow : log x ^ A ≤ log x ^ (A + 1) :=
    r2_log_absorb_rpow_step_aux (log x) A hlog hA
  have hnum : 0 ≤ C * x ^ θ :=
    mul_nonneg hC.le (Real.rpow_pos_of_pos hxpos θ).le
  have hden : 0 < log x ^ A := Real.rpow_pos_of_pos hlogpos A
  have hdiv : C * x ^ θ / log x ^ (A + 1) ≤ C * x ^ θ / log x ^ A :=
    r2_log_absorb_div_step_aux (C * x ^ θ) (log x ^ A)
      (log x ^ (A + 1)) hnum hden hpow
  exact mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 2)

open Classical in
/-- The target estimate assembled from the five leaves: split each nonprincipal character sum
at the square-root conductor cutoff, apply the two pointwise conductor bounds, sum the
resulting reciprocal square majorant, and absorb the extra log power. -/
theorem leaf_split118_wu_R2_nonprincipal_split :
    ∀ θ ε A : ℝ, 0 < ε → 3 / 5 + ε ≤ θ → θ ≤ 1 → 0 < A →
      ∃ B : ℝ, 0 < B ∧ ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x →
      ∀ g : ℕ → ℝ, (∀ n, |g n| ≤ 1) →
      ∀ (a : ℕ → ℕ) (h z : ℕ → ℝ), (∀ q, (a q).Coprime q) →
        (∀ q, 0 ≤ h q ∧ h q ≤ x ^ θ) → (∀ q, x / 2 < z q ∧ z q ≤ x) →
        ∑ q ∈ Icc 1 ⌊x ^ (θ - 1 / 2) / log x ^ B⌋₊, 1 / (q.totient : ℝ) *
          wuR2Inner g ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ (z q) (h q) q (a q) ≤
            K * x ^ θ / log x ^ A := by
  intro θ ε A hε hθ hθ1 hA
  obtain ⟨B1, hB1, C1, hC1, x01, hx01, H1⟩ :=
    leaf_r2_small_conductor θ ε A hε hθ hθ1 hA
  obtain ⟨B2, hB2, C2, hC2, x02, hx02, H2⟩ :=
    leaf_r2_large_conductor θ ε A hε hθ hθ1 hA
  have hB : 0 < max B1 B2 := lt_of_lt_of_le hB1 (le_max_left _ _)
  have hCsum : 0 < C1 + C2 := by linarith
  refine ⟨max B1 B2, hB, 2 * (C1 + C2), by positivity, max x01 x02, ?_⟩
  intro x hx g hg a h z ha hh hz
  have hx01x : x01 ≤ x := le_trans (le_max_left _ _) hx
  have hx02x : x02 ≤ x := le_trans (le_max_right _ _) hx
  have hx3 : 3 ≤ x := le_trans hx01 hx01x
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_one_lt_three.le
  have hlog : (1 : ℝ) ≤ Real.log x :=
    le_trans hlog3 (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx3)
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < log x := lt_of_lt_of_le zero_lt_one hlog
  have hxpowpos : 0 < x ^ θ := Real.rpow_pos_of_pos hxpos θ
  have hlogpowpos : 0 < log x ^ (A + 1) := Real.rpow_pos_of_pos hlogpos (A + 1)
  have hMnonneg : 0 ≤ (C1 + C2) * x ^ θ / log x ^ (A + 1) := by positivity
  let Q := ⌊x ^ (θ - 1 / 2) / log x ^ max B1 B2⌋₊
  let L := ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊
  let R := ⌊x ^ (1 / 2)⌋₊
  calc ∑ q ∈ Icc 1 Q,
        1 / (q.totient : ℝ) * wuR2Inner g L (z q) (h q) q (a q)
      ≤ ∑ q ∈ Icc 1 Q,
          ((C1 + C2) * x ^ θ / log x ^ (A + 1)) * (1 / (q : ℝ) ^ 2) := by
        refine Finset.sum_le_sum ?_
        intro q hqmem
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hqmem).1
        have hqQ : q ≤ Q := (Finset.mem_Icc.mp hqmem).2
        have hqQ' : q ≤ ⌊x ^ (θ - 1 / 2) / log x ^ max B1 B2⌋₊ := hqQ
        have hs := H1 (max B1 B2) (le_max_left _ _) x hx01x g hg a h z ha hh hz
          q hq1 hqQ'
        have hl := H2 (max B1 B2) (le_max_right _ _) x hx02x g hg a h z ha hh hz
          q hq1 hqQ'
        have hdec := leaf_r2_inner_decomp g L (z q) (h q) q (a q) R hq1
        have hqφ : (0 : ℝ) < (q.totient : ℝ) := by
          exact_mod_cast Nat.totient_pos.2 (by omega : 0 < q)
        have hweighted := mul_le_mul_of_nonneg_left hdec
          (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))
        have hsum := add_le_add hs hl
        have hcomb : 1 / (q.totient : ℝ) * wuR2Inner g L (z q) (h q) q (a q) ≤
            C1 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) +
              C2 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) := by
          linarith
        have hring : C1 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) +
              C2 * x ^ θ / log x ^ (A + 1) * (1 / (q : ℝ) ^ 2) =
            ((C1 + C2) * x ^ θ / log x ^ (A + 1)) * (1 / (q : ℝ) ^ 2) := by
          ring
        linarith
    _ ≤ 2 * ((C1 + C2) * x ^ θ / log x ^ (A + 1)) := by
        exact leaf_r2_weighted_inv_sq_sum Q
          ((C1 + C2) * x ^ θ / log x ^ (A + 1)) hMnonneg
    _ ≤ 2 * ((C1 + C2) * x ^ θ / log x ^ A) := by
        exact leaf_r2_log_absorb x θ A (C1 + C2) hx3 hA hCsum
    _ = (2 * (C1 + C2)) * x ^ θ / log x ^ A := by ring


end LeanLab.Cai2002
