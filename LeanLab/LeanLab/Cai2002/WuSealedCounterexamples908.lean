/-
Counterexamples to Wu split leaves.
AI wrote the Lean code. Binary Goldbach is open.
-/
import Mathlib

open Filter Finset Real
open scoped ComplexConjugate

namespace LeanLab.Cai2002

/-- The lab's Wu display 3.3 input has no lower bound on the interval length.
An integer left endpoint and width one half give an empty sum. -/
theorem not_wu_R1_huxley_short_interval908 :
    ¬ (∀ C : ℝ, 0 < C → ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, 0 < x0 ∧
      ∀ T Δ : ℝ, x0 ≤ T → 0 < Δ →
        |(∑ n ∈ Finset.Ioc ⌊T⌋₊ ⌊T + Δ⌋₊,
            (ArithmeticFunction.vonMangoldt n : ℝ)) - Δ| ≤
          K * Δ / (Real.log T) ^ C) := by
  intro h
  obtain ⟨K, hK, T0, _, hb⟩ := h 1 zero_lt_one
  let m : ℕ := ⌈max T0 (exp (K + 1))⌉₊
  have hm : max T0 (exp (K + 1)) ≤ (m : ℝ) := Nat.le_ceil _
  have hT : T0 ≤ (m : ℝ) := (le_max_left _ _).trans hm
  have he : exp (K + 1) ≤ (m : ℝ) := (le_max_right _ _).trans hm
  have hmpos : 0 < (m : ℝ) := (exp_pos _).trans_le he
  have hlog : K + 1 ≤ log (m : ℝ) := (Real.le_log_iff_exp_le hmpos).2 he
  have hlogpos : 0 < log (m : ℝ) := by linarith
  have hf : ⌊(m : ℝ) + 1 / 2⌋₊ = m := by
    refine (Nat.floor_eq_iff (by positivity)).2 ⟨?_, ?_⟩ <;> linarith
  have heq := hb m (1 / 2) hT (by norm_num)
  rw [Nat.floor_natCast, hf, Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty,
    zero_sub, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    Real.rpow_one, le_div_iff₀ hlogpos] at heq
  linarith

open Classical in
/-- The lab's split of the inner sum at Wu display 3.17 lacks an ordering
condition on the cutoffs. At x equal to sixteen the middle cutoff is four
and the top cutoff is two. A primitive character modulo three gives cancellation. -/
theorem not_wu_R2_ricci_tail_j1_n_cut908 :
    ¬ (∀ (θ ε : ℝ) (x : ℝ) (g : ℕ → ℝ)
    (M : (f : ℕ) → DirichletCharacter ℂ f → ℕ)
    (H Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ) (Q' : ℝ),
    ∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                      n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖ ≤
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                      n.Coprime (M f χ) ∧ (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 3 * ε / 2)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖) +
      (∑ f ∈ (Icc 2 ⌊2 * Q'⌋₊).filter (fun (f : ℕ) => Q' < (f : ℝ)),
          ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
            ‖∑ l ∈ (Icc 1 ⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊).filter (fun l => l.Coprime (M f χ)),
                (g l : ℂ) * χ (l : ZMod f) *
                ∑ n ∈ (range (⌊Z f χ + H f χ⌋₊ + 1)).filter (fun n =>
                    Z f χ < ((l * n : ℕ) : ℝ) ∧ ((l * n : ℕ) : ℝ) ≤ Z f χ + H f χ ∧
                      n.Coprime (M f χ) ∧
                      x ^ ((5 - 5 * θ) / 2 + 3 * ε / 2) < (n : ℝ) ∧
                      (n : ℝ) ≤ x ^ ((5 - 5 * θ) / 2 + 2 * ε)),
                  (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod f)‖)) := by
  classical
  intro h
  let g : ℕ → ℝ := fun l => if l = 1 then 1 else 0
  let M : (f : ℕ) → DirichletCharacter ℂ f → ℕ := fun _ _ => 1
  let Z : (f : ℕ) → DirichletCharacter ℂ f → ℝ := fun _ _ => 1
  let H : (f : ℕ) → DirichletCharacter ℂ f → ℝ := fun f _ => if f = 3 then 3 else 0
  specialize h (1 / 2) (-1 / 2) 16 g M H Z 2
  have h2 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h4 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hL : ⌊(16 : ℝ) ^ ((5 * (1 / 2 : ℝ) - 3) / 2 - (-1 / 2 : ℝ))⌋₊ = 2 := by
    rw [show (5 * (1 / 2 : ℝ) - 3) / 2 - (-1 / 2 : ℝ) = 1 / 4 by norm_num, h2]
    norm_num
  have htop : (16 : ℝ) ^ ((5 - 5 * (1 / 2 : ℝ)) / 2 + 2 * (-1 / 2 : ℝ)) = 2 := by
    rw [show (5 - 5 * (1 / 2 : ℝ)) / 2 + 2 * (-1 / 2 : ℝ) = 1 / 4 by norm_num, h2]
  have hmid : (16 : ℝ) ^ ((5 - 5 * (1 / 2 : ℝ)) / 2 + 3 * (-1 / 2 : ℝ) / 2) = 4 := by
    rw [show (5 - 5 * (1 / 2 : ℝ)) / 2 + 3 * (-1 / 2 : ℝ) / 2 = 1 / 2 by norm_num, h4]
  have hfins : (Icc 2 ⌊2 * (2 : ℝ)⌋₊).filter (fun f : ℕ => (2 : ℝ) < (f : ℝ)) =
      ({3, 4} : Finset ℕ) := by
    ext f
    have hfloor : ⌊2 * (2 : ℝ)⌋₊ = 4 := by norm_num
    simp only [hfloor, mem_filter, mem_Icc, Nat.ofNat_lt_cast, mem_insert, mem_singleton]
    omega
  have hl (f : ℕ) (χ : DirichletCharacter ℂ f) (F : ℕ → ℂ) :
      ∑ l ∈ (Icc 1 2).filter (fun l => l.Coprime (M f χ)),
        (g l : ℂ) * χ (l : ZMod f) * F l = F 1 := by
    rw [Finset.sum_eq_single (1 : ℕ)]
    · simp [g]
    · intro b _ hb
      simp [g, hb]
    · intro hm
      exact (hm (by simp [M])).elim
  have hpowΛ : ArithmeticFunction.vonMangoldt 4 = log 2 := by
    change ArithmeticFunction.vonMangoldt (2 ^ 2) = log 2
    rw [ArithmeticFunction.vonMangoldt_apply_pow (by decide : (2 : ℕ) ≠ 0),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
    norm_num
  have htχ (χ : DirichletCharacter ℂ 3) (hχ : χ.IsPrimitive) : χ 2 = -1 := by
    have hsquare : χ (2 : ZMod 3) ^ 2 = 1 := by
      rw [pow_two, ← map_mul, show (2 : ZMod 3) * 2 = 1 by decide, map_one]
    rcases sq_eq_one_iff.mp hsquare with hpos | hneg
    · have hone : χ = 1 := by
        apply DFunLike.ext
        intro z
        fin_cases z
        · change χ (0 : ZMod 3) = (1 : DirichletCharacter ℂ 3) 0
          simp [MulChar.map_zero]
        · change χ (1 : ZMod 3) = (1 : DirichletCharacter ℂ 3) 1
          simp
        · change χ (2 : ZMod 3) = (1 : DirichletCharacter ℂ 3) 2
          rw [hpos, MulChar.one_apply (by decide : IsUnit (2 : ZMod 3))]
      have hc := DirichletCharacter.eq_one_iff_conductor_eq_one.mp hone
      change χ.conductor = 3 at hχ
      omega
    · exact hneg
  have hex : ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive := by
    have hcard : Fintype.card (DirichletCharacter ℂ 3) = 2 := by
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      decide
    have _ : Nontrivial (DirichletCharacter ℂ 3) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨χ, hχ⟩ := exists_ne (1 : DirichletCharacter ℂ 3)
    have hdiv := χ.conductor_dvd_level
    have hcases := (Nat.dvd_prime Nat.prime_three).mp hdiv
    exact ⟨χ, hcases.resolve_left (fun he => hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr he))⟩
  simp only [hL, htop, hmid, hfins] at h
  simp only [hl] at h
  simp only [Nat.one_mul, M] at h
  simp only [sum_pair (by decide : (3 : ℕ) ≠ 4)] at h
  norm_num [H, Z] at h
  have htSet : (range 5).filter (fun n : ℕ => 1 < n ∧ n ≤ 4 ∧ n ≤ 2) =
      {2} := by decide
  have hmSet : (range 5).filter (fun n : ℕ => 1 < n ∧ n ≤ 4) =
      {2, 3, 4} := by decide
  have he1 : (range 2).filter (fun n : ℕ => 1 < n ∧ n ≤ 1 ∧ n ≤ 2) =
      ∅ := by decide
  have he2 : (range 2).filter (fun n : ℕ => 1 < n ∧ n ≤ 1 ∧ n ≤ 4) =
      ∅ := by decide
  have he3 : (range 5).filter (fun n : ℕ => 1 < n ∧ n ≤ 4 ∧ 4 < n ∧ n ≤ 2) =
      ∅ := by decide
  have he4 : (range 2).filter (fun n : ℕ => 1 < n ∧ n ≤ 1 ∧ 4 < n ∧ n ≤ 2) =
      ∅ := by decide
  simp only [htSet, hmSet, he1, he2, he3, he4, sum_empty, sum_singleton,
    norm_zero, sum_const_zero, add_zero] at h
  have hsum :
      (∑ χ ∈ (univ : Finset (DirichletCharacter ℂ 3)).filter (fun χ => χ.IsPrimitive),
        ‖∑ n ∈ ({2, 3, 4} : Finset ℕ),
          (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod 3)‖) = 0 := by
    refine Finset.sum_eq_zero fun χ hc => ?_
    have hprim := (Finset.mem_filter.mp hc).2
    have hz3 : χ ((3 : ℕ) : ZMod 3) = 0 := by
      change χ 0 = 0
      exact χ.map_zero
    have hz4 : χ ((4 : ℕ) : ZMod 3) = 1 := by
      change χ 1 = 1
      exact map_one χ
    have hz2 : χ ((2 : ℕ) : ZMod 3) = -1 := htχ χ hprim
    rw [sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      sum_pair (by decide : (3 : ℕ) ≠ 4),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, hpowΛ, hz2, hz3, hz4]
    simp
  rw [hsum] at h
  obtain ⟨χ, hχ⟩ := hex
  have hc : χ ∈ (univ : Finset (DirichletCharacter ℂ 3)).filter (fun χ => χ.IsPrimitive) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩
  have hsingle := Finset.single_le_sum (f := fun ψ : DirichletCharacter ℂ 3 =>
    ‖(ArithmeticFunction.vonMangoldt 2 : ℂ) * ψ ((2 : ℕ) : ZMod 3)‖)
    (fun _ _ => norm_nonneg _) hc
  have hz2 : χ ((2 : ℕ) : ZMod 3) = -1 := htχ χ hχ
  have hpos : 0 < ‖(ArithmeticFunction.vonMangoldt 2 : ℂ) * χ ((2 : ℕ) : ZMod 3)‖ := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two, hz2]
    simp only [Nat.cast_ofNat]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2)), norm_neg, norm_one, mul_one]
    exact Real.log_pos (by norm_num)
  exact hpos.not_ge (hsingle.trans h)

/-- The two lab coprime-removal budgets express the same bound.
At theta one and epsilon one tenth, the moduli at the block ceiling
make its left side too large by a positive power of x. -/
theorem not_wu_R2_coprime_removal_error_algebra908 :
    ¬ (∀ (θ ε A C B : ℝ) (_hε : 0 < ε) (_hθ1 : 3 / 5 + ε ≤ θ) (_hθ2 : θ ≤ 1)
    (_hA : 0 < A) (_hC : 0 < C) (_hB : 0 < B),
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → ∀ Q' : ℝ, 1 ≤ Q' →
      Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
      4 * Q' ^ 2 * (C * Real.log x ^ 3 *
          (x ^ θ * ((⌊x ^ ((5 * θ - 3) / 2 - ε)⌋₊ : ℕ) : ℝ) / x + 1)) ≤
        K * Q' * x ^ θ / Real.log x ^ (A + 5)) := by
  intro hb
  obtain ⟨K, hK, x0, H⟩ :=
    hb 1 (1 / 10) 1 1 1 (by norm_num) (by norm_num) le_rfl one_pos one_pos one_pos
  obtain ⟨x1, H1⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos)
  let x := max (max x0 x1) (max (exp 1) ((K + 1) ^ (5 / 2 : ℝ)))
  have hx0 : x0 ≤ x := (le_max_left _ _).trans (le_max_left _ _)
  have hx1 : x1 ≤ x := (le_max_right _ _).trans (le_max_left _ _)
  have hxL : exp 1 ≤ x := (le_max_left _ _).trans (le_max_right _ _)
  have hxK : (K + 1) ^ (5 / 2 : ℝ) ≤ x := (le_max_right _ _).trans (le_max_right _ _)
  have hxpos := (exp_pos _).trans_le hxL
  have hL : 1 ≤ log x := (Real.le_log_iff_exp_le hxpos).2 hxL
  have hLpos : 0 < log x := zero_lt_one.trans_le hL
  have hq1 : 1 ≤ x ^ (1 / 2 : ℝ) / log x := by
    have hh := H1 x hx1
    simp only [Real.rpow_one, Real.norm_of_nonneg hLpos.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le (1 / 2)), one_mul] at hh
    exact (one_le_div hLpos).2 hh
  let q := x ^ (1 / 2 : ℝ) / log x
  have hqpos : 0 < q := zero_lt_one.trans_le hq1
  have h := H x hx0 q hq1 (by norm_num [q, Real.rpow_one])
  norm_num [Real.rpow_one] at h
  let u := x ^ (9 / 10 : ℝ)
  have hu : u ≤ (⌊u⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one u).le
  have hu0 : 0 ≤ u := Real.rpow_nonneg hxpos.le _
  have hL6 : 1 ≤ log x ^ (6 : ℕ) := one_le_pow₀ hL
  have hpow : K + 1 ≤ x ^ (2 / 5 : ℝ) := by
    have hh := Real.rpow_le_rpow (Real.rpow_nonneg (show 0 ≤ K + 1 by linarith) _) hxK
      (show (0 : ℝ) ≤ 2 / 5 by norm_num)
    rwa [← Real.rpow_mul (by linarith : 0 ≤ K + 1),
      show (5 / 2 : ℝ) * (2 / 5) = 1 by norm_num, Real.rpow_one] at hh
  have hpowerEq : x ^ (1 / 2 : ℝ) * u = x * x ^ (2 / 5 : ℝ) := by
    calc
      _ = x ^ ((1 / 2 : ℝ) + 9 / 10) := by rw [Real.rpow_add hxpos]
      _ = x ^ (1 + (2 / 5 : ℝ)) := by congr 1; norm_num
      _ = _ := by rw [Real.rpow_add hxpos, Real.rpow_one]
  have hcancel : 4 * q * log x ^ (3 : ℕ) * ((⌊u⌋₊ : ℝ) + 1) ≤ K * x := by
    apply (mul_le_mul_iff_of_pos_left hqpos).1
    change 4 * q ^ 2 * (log x ^ (3 : ℕ) * (x * (⌊u⌋₊ : ℝ) / x + 1)) ≤
      K * q * x / log x ^ (6 : ℕ) at h
    have hfloor : x * (⌊u⌋₊ : ℝ) / x = ⌊u⌋₊ := by field_simp
    rw [hfloor] at h
    calc
      q * (4 * q * log x ^ (3 : ℕ) * ((⌊u⌋₊ : ℝ) + 1))
          = 4 * q ^ 2 * log x ^ (3 : ℕ) * ((⌊u⌋₊ : ℝ) + 1) := by ring
      _ ≤ K * q * x / log x ^ (6 : ℕ) := by
        simpa only [mul_assoc] using h
      _ ≤ K * q * x := div_le_self (by positivity) hL6
      _ = _ := by ring
  have hleft : x ^ (1 / 2 : ℝ) * u ≤
      4 * q * log x ^ (3 : ℕ) * ((⌊u⌋₊ : ℝ) + 1) := by
    have hlog2 : 1 ≤ log x ^ (2 : ℕ) := one_le_pow₀ hL
    have hfactor : x ^ (1 / 2 : ℝ) ≤ 4 * q * log x ^ (3 : ℕ) := by
      dsimp [q]
      have ht : x ^ (1 / 2 : ℝ) * 1 ≤ x ^ (1 / 2 : ℝ) * (4 * log x ^ (2 : ℕ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      convert ht using 1 <;> field_simp
    exact mul_le_mul hfactor hu hu0 (by positivity)
  rw [hpowerEq] at hleft
  have hbound := (mul_le_mul_iff_of_pos_left hxpos).1
    (hleft.trans (by simpa only [mul_comm K x] using hcancel))
  linarith

end LeanLab.Cai2002
