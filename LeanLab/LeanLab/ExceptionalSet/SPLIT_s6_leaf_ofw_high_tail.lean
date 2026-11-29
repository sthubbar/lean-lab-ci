import LeanLab.ExceptionalSet.SPLIT_feed1122_leaf_arc_energy_offwindow

/-!
Split of `LeanLab.ExceptionalSet.BG2026.Decomp522a.leaf_ofw_high_tail`, the frequencies beyond the
truncation point `X ^ 2` of `F_X` in the off window energy of P0029 Bhowmik and Grimmelt 2026 with
the arc model of P0083 Pintz 2026.

At a frequency `n > X ^ 2` the coefficient of `F_{X,X²}² - V_X` is the coefficient of `F_{X,X²}²`
minus the model coefficient `v_X(n)`, and `‖a - b‖² ≤ 2‖a‖² + 2‖b‖²`.  The two pieces are the two
ingredients the leaf names:

* `leaf_ofw_tail_FX`: the partial convolution `Σ_{u+v=n, u,v ≤ X²} Λ(u)Λ(v) e^{-n/X}` at
  `n > X²`, damped by `e^{-X}`, has energy `O(X^{5/2})`; no zero free input.
* `leaf_ofw_tail_model`: the model coefficient `v_X(n)` at `n > X²`, whose arc truncation part
  decays like `q² X / n`, has energy `O(X^{5/2})`; no primes, no zero free input.

`leaf_ofw_high_tail_of_leaves` proves the statement of `leaf_ofw_high_tail` from them, since
`X^{5/2} ≤ X^{3/2 + 2Θ + ε}` for `X ≥ 1`, `Θ ≥ 1/2`, `ε > 0`.

AI wrote this Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail

open Finset Real MeasureTheory AddCircle
open LeanLab.ExceptionalSet.PintzAlthofer2026Bessel
open LeanLab.ExceptionalSet.PintzAlthofer2026Model
open LeanLab.ExceptionalSet.BG2026.Supply385

noncomputable section

/-- `‖a_F(m)‖ ≤ m e^{−m/X}`: the von Mangoldt weight is at most `log m ≤ m`, and the
damping factor is positive. -/
private lemma norm_aF_le (X : ℝ) (m : ℕ) :
    ‖aF X m‖ ≤ (m : ℝ) * Real.exp (-(m : ℝ) / X) := by
  have hΛ : ArithmeticFunction.vonMangoldt m ≤ Real.log (m : ℝ) :=
    ArithmeticFunction.vonMangoldt_le_log
  have hlog : Real.log (m : ℝ) ≤ (m : ℝ) := Real.log_le_self (Nat.cast_nonneg m)
  have hexp : (0 : ℝ) < Real.exp (-(m : ℝ) / X) := Real.exp_pos _
  have hnn : (0 : ℝ) ≤ ArithmeticFunction.vonMangoldt m * Real.exp (-(m : ℝ) / X) :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg hexp.le
  rw [aF, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_right (le_trans hΛ hlog) hexp.le

/-- The `n`-th coefficient of `F_{X,M}²` is at most `(M+1) n² e^{−n/X}`: it is a sum over the
at most `M + 1` splits `n = u + v` with `u, v ≤ M`, and each term is
`Λ(u)Λ(v)e^{−u/X}e^{−v/X} ≤ u v e^{−n/X} ≤ n² e^{−n/X}`. -/
private lemma FX_sq_coeff_norm_le (X M n : ℕ) :
    ‖fourierCoeff (fun t => FX (X : ℝ) M t ^ 2) (n : ℤ)‖ ≤
      ((M : ℝ) + 1) * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / (X : ℝ)) := by
  classical
  have hfun : (fun t => FX (X : ℝ) M t ^ 2) =
      fun t => ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        (aF (X : ℝ) p.1 * aF (X : ℝ) p.2) * fourier ((p.1 : ℤ) + (p.2 : ℤ)) t := by
    ext t; exact trig_sq (aF (X : ℝ)) M t
  rw [hfun, fourierCoeff_sum_monomial]
  set E : ℝ := Real.exp (-(n : ℝ) / (X : ℝ)) with hE
  have hEpos : (0 : ℝ) < E := Real.exp_pos _
  have hkey : ∀ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
      ‖if (n : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) then aF (X : ℝ) p.1 * aF (X : ℝ) p.2 else 0‖ ≤
        (if p.1 + p.2 = n then (n : ℝ) ^ 2 * E else 0) := by
    intro p hp
    by_cases hpn : p.1 + p.2 = n
    · have hz : (n : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) := by rw [← hpn]; push_cast; ring
      rw [if_pos hz, if_pos hpn, norm_mul]
      have h1 := norm_aF_le (X : ℝ) p.1
      have h2 := norm_aF_le (X : ℝ) p.2
      have hsum : (p.1 : ℝ) + (p.2 : ℝ) = (n : ℝ) := by rw [← hpn]; push_cast; ring
      have hexp : Real.exp (-(p.1 : ℝ) / (X : ℝ)) * Real.exp (-(p.2 : ℝ) / (X : ℝ)) = E := by
        rw [hE, ← Real.exp_add]
        congr 1
        rw [← hsum]; ring
      have hpp : (p.1 : ℝ) * (p.2 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have h1' : (0 : ℝ) ≤ (p.1 : ℝ) := by positivity
        have h2' : (0 : ℝ) ≤ (p.2 : ℝ) := by positivity
        nlinarith [mul_nonneg h1' h2']
      calc ‖aF (X : ℝ) p.1‖ * ‖aF (X : ℝ) p.2‖
          ≤ ((p.1 : ℝ) * Real.exp (-(p.1 : ℝ) / (X : ℝ))) *
              ((p.2 : ℝ) * Real.exp (-(p.2 : ℝ) / (X : ℝ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = ((p.1 : ℝ) * (p.2 : ℝ)) * E := by rw [← hexp]; ring
        _ ≤ (n : ℝ) ^ 2 * E := mul_le_mul_of_nonneg_right hpp hEpos.le
    · have hz : (n : ℤ) ≠ (p.1 : ℤ) + (p.2 : ℤ) := by
        intro h
        apply hpn
        have hcast : ((p.1 + p.2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; exact h.symm
        exact_mod_cast hcast
      rw [if_neg hz, if_neg hpn, norm_zero]
  have hcard : ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
      (fun p => p.1 + p.2 = n)).card ≤ M + 1 := by
    set s : Finset (ℕ × ℕ) := Finset.range (M + 1) ×ˢ Finset.range (M + 1) with hsdef
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1) ↑(s.filter (fun p => p.1 + p.2 = n)) := by
      intro p hp q hq hpq
      have hp' : p.1 + p.2 = n := (Finset.mem_filter.1 hp).2
      have hq' : q.1 + q.2 = n := (Finset.mem_filter.1 hq).2
      have h2 : p.2 = q.2 := by
        have hpq' : p.1 = q.1 := hpq
        have e : p.1 + p.2 = q.1 + q.2 := by rw [hp', hq']
        rw [hpq'] at e
        exact Nat.add_left_cancel e
      exact Prod.ext hpq h2
    have hsub : (s.filter (fun p => p.1 + p.2 = n)).image (fun p : ℕ × ℕ => p.1) ⊆
        Finset.range (M + 1) := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
      simp only [Finset.mem_filter, hsdef, Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_range]
      exact hp.1.1
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
  calc ‖∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        (if (n : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) then aF (X : ℝ) p.1 * aF (X : ℝ) p.2 else 0)‖
      ≤ ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          ‖if (n : ℤ) = (p.1 : ℤ) + (p.2 : ℤ) then aF (X : ℝ) p.1 * aF (X : ℝ) p.2 else 0‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
          (if p.1 + p.2 = n then (n : ℝ) ^ 2 * E else 0) := Finset.sum_le_sum hkey
    _ = ((Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter (fun p => p.1 + p.2 = n)).card *
          ((n : ℝ) ^ 2 * E) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((M : ℝ) + 1) * ((n : ℝ) ^ 2 * E) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard
    _ = ((M : ℝ) + 1) * (n : ℝ) ^ 2 * Real.exp (-(n : ℝ) / (X : ℝ)) := by
        rw [hE]; ring

/-- Above `2M` the coefficient of `F_{X,M}²` vanishes: the frequencies of the square are
`p₁ + p₂ ≤ 2M`. -/
private lemma FX_sq_coeff_zero_high (X : ℝ) (M : ℕ) (n : ℕ) (hn : 2 * M < n) :
    fourierCoeff (fun t => FX X M t ^ 2) (n : ℤ) = 0 := by
  classical
  have hfun : (fun t => FX X M t ^ 2) =
      fun t => ∑ p ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
        (aF X p.1 * aF X p.2) * fourier ((p.1 : ℤ) + (p.2 : ℤ)) t := by
    ext t; exact trig_sq (aF X) M t
  rw [hfun, fourierCoeff_sum_monomial]
  refine Finset.sum_eq_zero fun p hp => ?_
  simp only [Finset.mem_product, Finset.mem_range] at hp
  have hne : (n : ℤ) ≠ (p.1 : ℤ) + (p.2 : ℤ) := by
    intro h
    have hcast : ((p.1 + p.2 : ℕ) : ℤ) = (n : ℤ) := by push_cast; exact h.symm
    have hnat : p.1 + p.2 = n := by exact_mod_cast hcast
    omega
  simp [hne]

/-- `e^{2X} ≥ 192 X^{12}` for `X ≥ 40`, from the `X^{24}` term of the exponential series. -/
private lemma exp_two_mul_ge_twelve (X : ℝ) (hX : 40 ≤ X) :
    192 * X ^ 12 ≤ Real.exp (2 * X) := by
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hsum : ∀ i ∈ Finset.range 25, (0 : ℝ) ≤ (2 * X) ^ i / ((Nat.factorial i) : ℝ) := by
    intro i _; positivity
  have hmem : (24 : ℕ) ∈ Finset.range 25 := Finset.mem_range.2 (by norm_num)
  have h1 : (2 * X) ^ 24 / ((Nat.factorial 24) : ℝ) ≤ Real.exp (2 * X) :=
    le_trans (Finset.single_le_sum hsum hmem) (Real.sum_le_exp_of_nonneg (by linarith) 25)
  have h24 : ((Nat.factorial 24) : ℝ) = 620448401733239439360000 := by
    norm_num [Nat.factorial]
  have hY : (16777216000000000000 : ℝ) ≤ X ^ 12 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 40) hX 12)
  have hY0 : (0 : ℝ) ≤ X ^ 12 := by positivity
  have hCY : (16777216000000000000 : ℝ) * X ^ 12 ≤ X ^ 12 * X ^ 12 := by
    simpa [mul_comm] using mul_le_mul_of_nonneg_right hY hY0
  have key : 192 * X ^ 12 * ((Nat.factorial 24) : ℝ) ≤ (2 * X) ^ 24 := by
    rw [h24, show (2 * X) ^ 24 = 2 ^ 24 * (X ^ 12) ^ 2 from by ring]
    nlinarith [hCY]
  have h2 : 192 * X ^ 12 ≤ (2 * X) ^ 24 / ((Nat.factorial 24) : ℝ) := by
    rw [le_div_iff₀ (by rw [h24]; norm_num)]
    exact key
  linarith

/-- LEAF: the squared generating function beyond its truncation point.  For `n > X ^ 2` the
coefficient of `F_{X,X²}²` is the partial convolution `Σ_{u+v=n, u,v ≤ X²} Λ(u)Λ(v) e^{-n/X}`,
zero for `n > 2X²` and at most `n log² n · e^{-X}` otherwise, so its energy over `n > X²` is
`O(X^6 log⁴ X e^{-2X})`, far below `X^{5/2}`.  This is the damped tail the parent leaf names as a
trivial bound.  EASY: a bound on a finite convolution with exponential damping, no zero free input. -/
theorem leaf_ofw_tail_FX :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  refine ⟨192, by norm_num, 40, ?_⟩
  intro X hX
  classical
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX40 : (40 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  set s : Finset ℤ := Finset.Icc (((X ^ 2 : ℕ) : ℤ) + 1) (((2 * X ^ 2 : ℕ)) : ℤ) with hsdef
  have hzero : ∀ n : ℤ, n ∉ s →
      (if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0) = 0 := by
    intro n hn
    by_cases h : ((X ^ 2 : ℕ) : ℤ) < n
    · have hbig : (((2 * X ^ 2 : ℕ)) : ℤ) < n := by
        simp only [hsdef, Finset.mem_Icc, not_and_or, not_le] at hn
        rcases hn with h1 | h2
        · omega
        · omega
      have hpos : (0 : ℤ) ≤ n := by
        have h0 : (0 : ℤ) ≤ ((X ^ 2 : ℕ) : ℤ) := by positivity
        omega
      have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hpos
      have h2 : 2 * X ^ 2 < n.toNat := by
        have hbz : ((2 * X ^ 2 : ℕ) : ℤ) < ((n.toNat : ℕ) : ℤ) := by rw [hcast]; exact hbig
        exact_mod_cast hbz
      have hz : fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n = 0 := by
        have hcl := FX_sq_coeff_zero_high (X : ℝ) (X ^ 2) n.toNat h2
        rwa [hcast] at hcl
      simp [h, hz]
    · rw [if_neg h]
  have hpt : ∀ n ∈ s, ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 ≤
      (8 * (X : ℝ) ^ 6 * Real.exp (-(X : ℝ))) ^ 2 := by
    intro n hn
    simp only [hsdef, Finset.mem_Icc] at hn
    obtain ⟨hn1, hn2⟩ := hn
    have hpos : (0 : ℤ) ≤ n := by
      have h0 : (0 : ℤ) ≤ ((X ^ 2 : ℕ) : ℤ) := by positivity
      omega
    have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hpos
    have hn1' : X ^ 2 < n.toNat := by
      have hb : ((X ^ 2 : ℕ) : ℤ) < ((n.toNat : ℕ) : ℤ) := by rw [hcast]; omega
      exact_mod_cast hb
    have hn2' : n.toNat ≤ 2 * X ^ 2 := by
      have hb : ((n.toNat : ℕ) : ℤ) ≤ ((2 * X ^ 2 : ℕ) : ℤ) := by rw [hcast]; exact hn2
      exact_mod_cast hb
    have hb := FX_sq_coeff_norm_le X (X ^ 2) n.toNat
    rw [hcast] at hb
    have hcast2 : ((X ^ 2 : ℕ) : ℝ) = (X : ℝ) ^ 2 := by push_cast; ring
    rw [hcast2] at hb
    -- the crude per-coefficient bound
    have hstep : ((X : ℝ) ^ 2 + 1) * (n.toNat : ℝ) ^ 2 *
        Real.exp (-(n.toNat : ℝ) / (X : ℝ)) ≤ 8 * (X : ℝ) ^ 6 * Real.exp (-(X : ℝ)) := by
      have hb1 : ((X : ℝ) ^ 2 + 1) * (n.toNat : ℝ) ^ 2 ≤ 8 * (X : ℝ) ^ 6 := by
        have h2 : (n.toNat : ℝ) ≤ 2 * (X : ℝ) ^ 2 := by exact_mod_cast hn2'
        have h3 : (n.toNat : ℝ) ^ 2 ≤ (2 * (X : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        have h4 : (X : ℝ) ^ 2 + 1 ≤ 2 * (X : ℝ) ^ 2 := by nlinarith
        calc ((X : ℝ) ^ 2 + 1) * (n.toNat : ℝ) ^ 2
            ≤ ((X : ℝ) ^ 2 + 1) * (2 * (X : ℝ) ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ ≤ (2 * (X : ℝ) ^ 2) * (2 * (X : ℝ) ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = 8 * (X : ℝ) ^ 6 := by ring
      have hb2 : Real.exp (-(n.toNat : ℝ) / (X : ℝ)) ≤ Real.exp (-(X : ℝ)) := by
        have hge : (X : ℝ) ≤ (n.toNat : ℝ) / (X : ℝ) := by
          rw [le_div_iff₀ hXpos]
          have hg : (X : ℝ) ^ 2 < (n.toNat : ℝ) := by exact_mod_cast hn1'
          nlinarith
        refine Real.exp_le_exp.2 ?_
        calc -(n.toNat : ℝ) / (X : ℝ) = -((n.toNat : ℝ) / (X : ℝ)) := by ring
          _ ≤ -(X : ℝ) := by linarith
      calc ((X : ℝ) ^ 2 + 1) * (n.toNat : ℝ) ^ 2 * Real.exp (-(n.toNat : ℝ) / (X : ℝ))
          ≤ (8 * (X : ℝ) ^ 6) * Real.exp (-(X : ℝ)) :=
            mul_le_mul hb1 hb2 (Real.exp_pos _).le (by positivity)
        _ = 8 * (X : ℝ) ^ 6 * Real.exp (-(X : ℝ)) := rfl
    exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
      (pow_le_pow_left₀ (by positivity) hstep 2)
  have hcard : (s.card : ℝ) ≤ 3 * (X : ℝ) ^ 2 := by
    have hcinj : Set.InjOn (fun n : ℤ => n.toNat) ↑s := by
      intro a ha b hb hab
      simp only [hsdef, Finset.coe_Icc, Set.mem_Icc] at ha hb
      have ha0 : (0 : ℤ) ≤ a := by omega
      have hb0 : (0 : ℤ) ≤ b := by omega
      have h1 : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha0
      have h2 : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
      have hab' : a.toNat = b.toNat := hab
      rw [← h1, ← h2, hab']
    have hsub : s.image (fun n : ℤ => n.toNat) ⊆ Finset.range (2 * X ^ 2 + 1) := by
      intro u hu
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hu
      simp only [hsdef, Finset.mem_Icc] at hn
      simp only [Finset.mem_range]
      have hn0 : (0 : ℤ) ≤ n := by
        have h0 : (0 : ℤ) ≤ ((X ^ 2 : ℕ) : ℤ) := by positivity
        omega
      have h2 : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hn0
      have h3 : ((n.toNat : ℕ) : ℤ) ≤ ((2 * X ^ 2 : ℕ) : ℤ) := by rw [h2]; exact hn.2
      have h4 : n.toNat ≤ 2 * X ^ 2 := by exact_mod_cast h3
      omega
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hcinj] at h1
    have h2 : ((2 * X ^ 2 + 1 : ℕ) : ℝ) ≤ 3 * (X : ℝ) ^ 2 := by
      have h3 : (1 : ℝ) ≤ (X : ℝ) ^ 2 := by nlinarith
      push_cast
      nlinarith
    have h5 : (s.card : ℝ) ≤ ((2 * X ^ 2 + 1 : ℕ) : ℝ) := by
      have h6 : s.card ≤ 2 * X ^ 2 + 1 := by
        rw [← Finset.card_range (2 * X ^ 2 + 1)]
        exact h1
      exact_mod_cast h6
    linarith
  have key := exp_two_mul_ge_twelve X hX40
  calc (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0)
      = ∑ n ∈ s, (if ((X ^ 2 : ℕ) : ℤ) < n then
          ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n‖ ^ 2 else 0) :=
        tsum_eq_sum (s := s) hzero
    _ ≤ ∑ n ∈ s, (8 * (X : ℝ) ^ 6 * Real.exp (-(X : ℝ))) ^ 2 := by
        refine Finset.sum_le_sum fun n hn => ?_
        by_cases h : ((X ^ 2 : ℕ) : ℤ) < n
        · simp only [h, if_true]; exact hpt n hn
        · simp only [h, if_false]; positivity
    _ = (s.card : ℝ) * (8 * (X : ℝ) ^ 6 * Real.exp (-(X : ℝ))) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (X : ℝ) ^ 2) * (8 * (X : ℝ) ^ 6 * Real.exp (-(X : ℝ))) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ (X : ℝ) ^ 2 := by
        have hEsq : (Real.exp (-(X : ℝ))) ^ 2 = Real.exp (-(2 * (X : ℝ))) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        have hid : (8 * (X : ℝ) ^ 6 * Real.exp (-(X : ℝ))) ^ 2 =
            64 * (X : ℝ) ^ 12 * Real.exp (-(2 * (X : ℝ))) := by
          rw [mul_pow, mul_pow, hEsq]; ring
        rw [hid]
        have hexp2 : Real.exp (-(2 * (X : ℝ))) = (Real.exp (2 * (X : ℝ)))⁻¹ := Real.exp_neg _
        rw [hexp2]
        have hp : (0 : ℝ) < Real.exp (2 * (X : ℝ)) := Real.exp_pos _
        have hkey2 : 192 * (X : ℝ) ^ 12 * (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ)) := by
          have hm := mul_le_mul_of_nonneg_right key (by positivity : (0 : ℝ) ≤ (X : ℝ) ^ 2)
          linarith
        calc (3 * (X : ℝ) ^ 2) * (64 * (X : ℝ) ^ 12 * (Real.exp (2 * (X : ℝ)))⁻¹)
            = (192 * (X : ℝ) ^ 12 * (X : ℝ) ^ 2) * (Real.exp (2 * (X : ℝ)))⁻¹ := by ring
          _ ≤ ((X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ))) * (Real.exp (2 * (X : ℝ)))⁻¹ :=
              mul_le_mul_of_nonneg_right hkey2 (by positivity)
          _ = (X : ℝ) ^ 2 := by
              have hinv : Real.exp (2 * (X : ℝ)) * (Real.exp (2 * (X : ℝ)))⁻¹ = 1 :=
                mul_inv_cancel₀ hp.ne'
              calc ((X : ℝ) ^ 2 * Real.exp (2 * (X : ℝ))) * (Real.exp (2 * (X : ℝ)))⁻¹
                  = (X : ℝ) ^ 2 * (Real.exp (2 * (X : ℝ)) * (Real.exp (2 * (X : ℝ)))⁻¹) := by ring
                _ = (X : ℝ) ^ 2 := by rw [hinv, mul_one]
    _ ≤ (X : ℝ) ^ (5 / 2 : ℝ) := by
        have h2 : (X : ℝ) ^ (2 : ℝ) ≤ (X : ℝ) ^ (5 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
        rwa [Real.rpow_two] at h2
    _ ≤ 192 * (X : ℝ) ^ (5 / 2 : ℝ) := by
        have h0 : (0 : ℝ) ≤ (X : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_nonneg hXpos.le _
        linarith


/-- LEAF: the arc model beyond the truncation point of `F_X`.  For `n > X ^ 2` the model
coefficient is `v_X(n) = Σ_{q ≤ √X} μ(q)² c_q(n)/φ(q)² ∫_{|β| ≤ √X/(qX)} e(-nβ)(X⁻¹ − 2πiβ)⁻² dβ`;
the full line integral is `n e^{-n/X}`, negligible, and the cut tails are `O(q² X / n)` by one
integration by parts, so the energy over `n > X²` is `O(X²)`, below `X^{5/2}`.  This is the
`L²` tail of the cut arcs the parent leaf names.  MEDIUM: an integration by parts on each arc and a
crude sum over `q`, no primes and no zero free input. -/
theorem leaf_ofw_tail_model :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
        ≤ C * (X : ℝ) ^ (5 / 2 : ℝ) := by
  sorry

/-- The coefficient of the difference is the difference of the coefficients. -/
private lemma coeff_diff (X : ℕ) (hX : 0 < X) (n : ℤ) :
    fourierCoeff (fun t => FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t) n =
      fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n -
        fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  set W : AddCircle (1 : ℝ) → ℂ := Vfun X (Nat.sqrt X) (Nat.sqrt X) with hWdef
  have hW : MemLp W 2 haarAddCircle := memLp_Vfun hX0 _ _
  have hFX : MemLp (fun t => FX (X : ℝ) (X ^ 2) t ^ 2) 2 haarAddCircle :=
    memLp_FX_sq (X : ℝ) (X ^ 2)
  have hneg : fourierCoeff (-W) = -fourierCoeff W := by
    ext m
    have h := fourierCoeff.const_smul (T := (1 : ℝ)) W (-1) m
    simpa [neg_smul, one_smul] using h
  have hadd := fourierCoeff.add (T := (1 : ℝ))
    (f := fun t => FX X (X ^ 2) t ^ 2) (g := -W)
    (hFX.integrable one_le_two) (hW.integrable one_le_two).neg
  have heq : (fun t => FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t) =
      (fun t => FX X (X ^ 2) t ^ 2) + (-W) := by
    ext t
    simp [hWdef, sub_eq_add_neg]
  rw [heq, hadd, hneg, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg]

/-- Squared coefficients of an `L²` function on the circle are summable. -/
private lemma summable_coeff_sq (f : AddCircle (1 : ℝ) → ℂ) (hf : MemLp f 2 haarAddCircle) :
    Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ 2) := by
  have hh := hasSum_sq_fourierCoeff (hf.toLp f)
  have hcoef : fourierCoeff ((hf.toLp f : Lp ℂ 2 haarAddCircle) : AddCircle (1 : ℝ) → ℂ) =
      fourierCoeff f := fourierCoeff_congr_ae (MemLp.coeFn_toLp hf)
  rw [hcoef] at hh
  exact hh.summable

/-- Assembly: the statement of `leaf_ofw_high_tail` from the two tail leaves. -/
theorem leaf_ofw_high_tail_of_leaves (Θ : ℝ) (hΘ1 : 1 / 2 ≤ Θ) (hΘ2 : Θ < 3 / 4)
    (hZF : ZeroFreeBeyond Θ) (ε : ℝ) (hε : 0 < ε)
    (hsublinear : ε < 3 / 2 - 2 * Θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t) n‖ ^ 2
        else 0)
        ≤ C * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
  classical
  obtain ⟨C1, hC1, X1, h1⟩ := leaf_ofw_tail_FX
  obtain ⟨C2, hC2, X2, h2⟩ := leaf_ofw_tail_model
  refine ⟨2 * C1 + 2 * C2, by positivity, X1 + X2 + 1, ?_⟩
  intro X hX
  have hXpos : 0 < X := by omega
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hXpos
  set a : ℤ → ℂ := fun n => fourierCoeff (fun t => FX X (X ^ 2) t ^ 2) n with ha
  set b : ℤ → ℂ := fun n => fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n with hb
  have hsa : Summable (fun n : ℤ => if ((X ^ 2 : ℕ) : ℤ) < n then ‖a n‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> first | exact le_rfl | positivity)
      (summable_coeff_sq _ (memLp_FX_sq (X : ℝ) (X ^ 2)))
  have hsb : Summable (fun n : ℤ => if ((X ^ 2 : ℕ) : ℤ) < n then ‖b n‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by split_ifs <;> first | exact le_rfl | positivity)
      (summable_coeff_sq _ (memLp_Vfun (by exact_mod_cast hXpos) _ _))
  have hpt : ∀ n : ℤ, (if ((X ^ 2 : ℕ) : ℤ) < n then
      ‖fourierCoeff (fun t => FX X (X ^ 2) t ^ 2 - Vfun X (Nat.sqrt X) (Nat.sqrt X) t) n‖ ^ 2
      else 0) ≤
      2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖a n‖ ^ 2 else 0) +
        2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖b n‖ ^ 2 else 0) := by
    intro n
    split_ifs
    · rw [coeff_diff X hXpos n]
      have htri : ‖a n - b n‖ ≤ ‖a n‖ + ‖b n‖ := norm_sub_le _ _
      have h0 : 0 ≤ ‖a n - b n‖ := norm_nonneg _
      nlinarith [sq_nonneg (‖a n‖ - ‖b n‖), norm_nonneg (a n), norm_nonneg (b n)]
    · simp
  have hs : Summable (fun n : ℤ => 2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖a n‖ ^ 2 else 0) +
      2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖b n‖ ^ 2 else 0)) :=
    (hsa.mul_left 2).add (hsb.mul_left 2)
  have hl := Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hpt hs
  have hpow : (X : ℝ) ^ (5 / 2 : ℝ) ≤ (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have e1 := h1 X (by omega)
  have e2 := h2 X (by omega)
  calc _ ≤ ∑' n : ℤ, (2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖a n‖ ^ 2 else 0) +
        2 * (if ((X ^ 2 : ℕ) : ℤ) < n then ‖b n‖ ^ 2 else 0)) :=
        hl.tsum_le_tsum hpt hs
    _ = 2 * (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then ‖a n‖ ^ 2 else 0) +
        2 * (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then ‖b n‖ ^ 2 else 0) := by
        rw [(hsa.mul_left 2).tsum_add (hsb.mul_left 2), tsum_mul_left, tsum_mul_left]
    _ ≤ 2 * (C1 * (X : ℝ) ^ (5 / 2 : ℝ)) + 2 * (C2 * (X : ℝ) ^ (5 / 2 : ℝ)) := by
        gcongr
    _ ≤ (2 * C1 + 2 * C2) * (X : ℝ) ^ (3 / 2 + 2 * Θ + ε) := by
        have : 0 ≤ 2 * C1 + 2 * C2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hpow this]

end

end LeanLab.ExceptionalSet.BG2026.Decomp522a.OfwHighTail
