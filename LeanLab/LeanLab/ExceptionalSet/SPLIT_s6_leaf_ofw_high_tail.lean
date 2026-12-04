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


/-! ### The cut integral of the arc profile -/

open LeanLab.ExceptionalSet.PintzAlthofer2026Beta in
set_option maxHeartbeats 1200000 in
/-- **The cut integral decays like `1/|n|`, uniformly in `B`.**  For `X > 0`, `0 < B`, `B ≥ 1/X`
and `n ≠ 0`, `‖∫_{(−B,B]} e(−nβ)(X⁻¹ − 2πiβ)⁻² dβ‖ ≤ 2X²/|n|`.

One integration by parts with `u = (X⁻¹ − 2πiβ)⁻²` and `v = e(−nβ)/(−2πin)`: the boundary terms
are bounded by `‖X⁻¹ − 2πiβ‖ ≥ 2πB`, the remaining integral by the pointwise bound
`‖u'‖ = 4π‖X⁻¹ − 2πiβ‖⁻³ ≤ (4π/X)‖X⁻¹ − 2πiβ‖⁻²` and the closed form
`∫_{(−B,B]} (X⁻² + (2πβ)²)⁻¹ ≤ X/2`. -/
private lemma mInt_cut_bound {X B : ℝ} (hX : 0 < X) (hX1 : 1 ≤ X) (hB : 0 < B)
    (hBX : 1 / X ≤ B) {n : ℝ} (hn : n ≠ 0) :
    ‖∫ β in Set.Ioc (-B) B, mInt X n β‖ ≤ 2 * X ^ 2 / |n| := by
  have hpi : 0 < π := Real.pi_pos
  have hnpos : (0 : ℝ) < |n| := abs_pos.mpr hn
  set A : ℝ := 1 / X with hAdef
  have hApos : 0 < A := by rw [hAdef]; positivity
  set c : ℂ := (((-2 * π * n : ℝ)) : ℂ) * Complex.I with hcdef
  have hcnorm : ‖c‖ = 2 * π * |n| := by
    rw [hcdef, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      show -2 * π * n = -(2 * π * n) by ring, abs_neg, abs_mul, abs_mul,
      abs_of_pos hpi, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcpos : 0 < ‖c‖ := by rw [hcnorm]; positivity
  have hcne : c ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt hcpos)
  -- the functions
  set zf : ℝ → ℂ := fun β => ((A : ℝ) : ℂ) - ((2 * π * β : ℝ) : ℂ) * Complex.I with hzfdef
  set g : ℝ → ℂ := fun β => (zf β ^ 2)⁻¹ with hgdef
  set E : ℝ → ℂ := fun β => Complex.exp (c * (β : ℂ)) with hEdef
  set gg : ℝ → ℂ := fun β => (((4 * π : ℝ)) : ℂ) * Complex.I / (zf β) ^ 3 with hggdef
  have hzfne : ∀ β, zf β ≠ 0 := by
    intro β h
    have hre : (zf β).re = A := by simp [hzfdef]
    rw [h] at hre
    simp at hre
    linarith
  have hzfnormsq : ∀ β : ℝ, ‖zf β‖ ^ 2 = A ^ 2 + (2 * π * β) ^ 2 := by
    intro β
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [hzfdef]
    ring
  have hzf_re : ∀ β : ℝ, (zf β).re = A := fun β => by simp [hzfdef]
  have hzf_im : ∀ β : ℝ, (zf β).im = -(2 * π * β) := fun β => by simp [hzfdef]
  have hEderiv : ∀ β : ℝ, HasDerivAt E (E β * c) β := by
    intro β
    have h1 : HasDerivAt (fun β : ℝ => c * (β : ℂ)) (c * 1) β :=
      ((hasDerivAt_id β).ofReal_comp).const_mul c
    have h2 : HasDerivAt (fun β : ℝ => Complex.exp (c * (β : ℂ)))
        (Complex.exp (c * (β : ℂ)) * (c * 1)) β := h1.cexp
    rw [mul_one] at h2
    exact h2
  have hzderiv : ∀ β : ℝ, HasDerivAt zf (-(((2 * π : ℝ)) : ℂ) * Complex.I) β := by
    intro β
    have h1 : HasDerivAt (fun β : ℝ => ((2 * π * β : ℝ) : ℂ)) (((2 * π : ℝ)) : ℂ) β := by
      simpa using (((hasDerivAt_id β).const_mul (2 * π)).ofReal_comp)
    have h2 := (hasDerivAt_const β ((A : ℝ) : ℂ)).sub (h1.mul_const Complex.I)
    have h3 : ((fun x : ℝ => ((A : ℝ) : ℂ)) - fun y : ℝ => ((2 * π * y : ℝ) : ℂ) * Complex.I)
        = zf := by
      funext x; rw [hzfdef]; simp
    rw [h3] at h2
    have h4 : (0 : ℂ) - (((2 * π : ℝ)) : ℂ) * Complex.I
        = -(((2 * π : ℝ)) : ℂ) * Complex.I := by ring
    rw [h4] at h2
    exact h2
  have hgderiv : ∀ β : ℝ, HasDerivAt g (gg β) β := by
    intro β
    have hz : zf β ≠ 0 := hzfne β
    have hinv := ((hzderiv β).pow 2).inv (pow_ne_zero 2 hz)
    have h3 : ((zf ^ 2)⁻¹) = g := by
      rw [hgdef]
      funext x
      simp only [Pi.pow_apply, Pi.inv_apply]
    rw [h3] at hinv
    refine hinv.congr_deriv ?_
    rw [hggdef]
    simp only [Pi.pow_apply, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    push_cast
    field_simp
    ring
  have hcont_zf : Continuous zf := by rw [hzfdef]; fun_prop
  have hcont_g : Continuous g := by
    rw [hgdef]; exact (hcont_zf.pow 2).inv₀ (fun β => pow_ne_zero 2 (hzfne β))
  have hcont_gg : Continuous gg := by
    rw [hggdef]
    exact continuous_const.div (hcont_zf.pow 3) (fun β => pow_ne_zero 3 (hzfne β))
  have hcont_E : Continuous E := by rw [hEdef]; fun_prop
  have hEnum : ∀ β : ℝ, ‖E β‖ = 1 := by
    intro β
    have hexp : c * (β : ℂ) = (((-2 * π * n * β : ℝ)) : ℂ) * Complex.I := by
      rw [hcdef]; push_cast; ring
    show ‖Complex.exp (c * (β : ℂ))‖ = 1
    rw [hexp]
    exact Complex.norm_exp_ofReal_mul_I _
  have hmInt : ∀ β : ℝ, mInt X n β = E β * g β := by
    intro β
    have hexp : c * (β : ℂ) = (((-2 * π * n * β : ℝ)) : ℂ) * Complex.I := by
      rw [hcdef]; push_cast; ring
    have hzf' : ((X⁻¹ : ℝ) : ℂ) - ((2 * π * β : ℝ) : ℂ) * Complex.I = zf β := by
      rw [hzfdef, hAdef, one_div]
    simp only [mInt, hEdef, hgdef, hexp, hzf', one_div]
  -- integration by parts
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := -B) (b := B) (u := g) (v := fun β => E β / c) (u' := gg) (v' := E)
    (fun x _ => hgderiv x)
    (fun x _ => by
      have h := (hEderiv x).div_const c
      have hvc : E x * c / c = E x := by field_simp
      rw [hvc] at h
      exact h)
    (hcont_gg.intervalIntegrable (-B) B) (hcont_E.intervalIntegrable (-B) B)
  rw [← intervalIntegral.integral_of_le (by linarith : -B ≤ B)]
  have hrew : ∫ x in (-B)..B, mInt X n x = ∫ x in (-B)..B, g x * E x := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [hmInt x, mul_comm]
  rw [hrew, hIBP]
  -- the pointwise bound on gg
  have hggpt : ∀ x : ℝ, ‖gg x‖ ≤ (4 * π / A) * (A ^ 2 + (2 * π * x) ^ 2)⁻¹ := by
    intro x
    have hx : zf x ≠ 0 := hzfne x
    have hnum : ‖(((4 * π : ℝ)) : ℂ) * Complex.I‖ = 4 * π := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
    have h1 : ‖gg x‖ = 4 * π / ‖zf x‖ ^ 3 := by
      rw [hggdef, norm_div, norm_pow, hnum]
    have h2 : A ≤ ‖zf x‖ := by
      have := Complex.abs_re_le_norm (zf x)
      rw [hzf_re x, abs_of_pos hApos] at this
      exact this
    have h3 : A * (A ^ 2 + (2 * π * x) ^ 2) ≤ ‖zf x‖ ^ 3 := by
      have h4 : A * ‖zf x‖ ^ 2 ≤ ‖zf x‖ * ‖zf x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      calc A * (A ^ 2 + (2 * π * x) ^ 2) = A * ‖zf x‖ ^ 2 := by rw [hzfnormsq x]
        _ ≤ ‖zf x‖ * ‖zf x‖ ^ 2 := h4
        _ = ‖zf x‖ ^ 3 := by ring
    rw [h1]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h3).trans_eq ?_
    field_simp
  -- the closed form of the majorant integral
  have hc2 : A / (2 * π) ≠ 0 := by positivity
  have halg : ∀ x : ℝ, (A ^ 2 + (2 * π * x) ^ 2)⁻¹
      = (4 * π ^ 2)⁻¹ * ((A / (2 * π)) ^ 2 + x ^ 2)⁻¹ := by
    intro x
    have h : (A ^ 2 + (2 * π * x) ^ 2) = 4 * π ^ 2 * ((A / (2 * π)) ^ 2 + x ^ 2) := by
      field_simp; ring
    rw [h]; field_simp
  have hInt4 : ∫ x in (-B)..B, (A ^ 2 + (2 * π * x) ^ 2)⁻¹ ≤ 1 / (2 * A) := by
    simp only [halg]
    rw [intervalIntegral.integral_const_mul, integral_inv_sq_add_sq hc2]
    have hval : (A / (2 * π))⁻¹ = 2 * π / A := by field_simp
    rw [hval]
    have harct : Real.arctan (B / (A / (2 * π))) - Real.arctan (-B / (A / (2 * π))) ≤ π := by
      rw [show -B / (A / (2 * π)) = -(B / (A / (2 * π))) by ring, Real.arctan_neg]
      linarith [Real.arctan_lt_pi_div_two (B / (A / (2 * π)))]
    have hc0 : (0 : ℝ) ≤ (4 * π ^ 2)⁻¹ * (2 * π / A) := by positivity
    have hstep : (4 * π ^ 2)⁻¹ * ((2 * π / A) *
        (Real.arctan (B / (A / (2 * π))) - Real.arctan (-B / (A / (2 * π)))))
        ≤ (4 * π ^ 2)⁻¹ * ((2 * π / A) * π) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact mul_le_mul_of_nonneg_left harct (by positivity)
    refine hstep.trans (le_of_eq ?_)
    field_simp
    ring
  -- the norm of the remaining integral
  have hI3 : ‖∫ x in (-B)..B, gg x * (E x / c)‖ ≤ 2 * π / (A ^ 2 * ‖c‖) := by
    have hle : ∀ x ∈ Set.Ioc (-B) B,
        ‖gg x * (E x / c)‖ ≤ ((4 * π / A) / ‖c‖) * (A ^ 2 + (2 * π * x) ^ 2)⁻¹ := by
      intro x _
      have hx := hggpt x
      simp only [norm_mul, norm_div, hEnum x]
      calc ‖gg x‖ * (1 / ‖c‖)
          ≤ ((4 * π / A) * (A ^ 2 + (2 * π * x) ^ 2)⁻¹) * (1 / ‖c‖) :=
            mul_le_mul_of_nonneg_right hx (by positivity)
        _ = ((4 * π / A) / ‖c‖) * (A ^ 2 + (2 * π * x) ^ 2)⁻¹ := by field_simp
    have hmaj : IntervalIntegrable (fun x : ℝ =>
        ((4 * π / A) / ‖c‖) * (A ^ 2 + (2 * π * x) ^ 2)⁻¹) volume (-B) B := by
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_const.mul ((continuous_const.add
        ((continuous_const.mul continuous_id).pow 2)).inv₀
          (fun x => (by positivity : (0 : ℝ) < A ^ 2 + (2 * π * x) ^ 2).ne'))
    refine (intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun x : ℝ =>
      gg x * (E x / c)) (by linarith : -B ≤ B)
      (Filter.Eventually.of_forall hle) hmaj).trans ?_
    rw [intervalIntegral.integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hInt4 (by positivity)).trans_eq ?_
    field_simp
    ring
  -- the two boundary terms
  have hzB : (2 * π * B) ≤ ‖zf B‖ := by
    have h := Complex.abs_im_le_norm (zf B)
    rw [hzf_im B, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * B)] at h
    exact h
  have hzB' : (2 * π * B) ≤ ‖zf (-B)‖ := by
    have h := Complex.abs_im_le_norm (zf (-B))
    rw [hzf_im] at h
    have him : -(2 * π * -B) = 2 * π * B := by ring
    rw [him, abs_of_pos (by positivity : (0 : ℝ) < 2 * π * B)] at h
    exact h
  have hBt : ∀ y : ℝ, (2 * π * B) ≤ ‖zf y‖ → ‖g y * (E y / c)‖ ≤ 1 / (4 * π ^ 2 * B ^ 2 * ‖c‖) := by
    intro y hy
    have hgnorm : ‖g y‖ ≤ ((2 * π * B) ^ 2)⁻¹ := by
      rw [hgdef, norm_inv, norm_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hy 2)
    simp only [norm_mul, norm_div, hEnum y]
    calc ‖g y‖ * (1 / ‖c‖) ≤ ((2 * π * B) ^ 2)⁻¹ * (1 / ‖c‖) :=
          mul_le_mul_of_nonneg_right hgnorm (by positivity)
      _ = 1 / (4 * π ^ 2 * B ^ 2 * ‖c‖) := by field_simp; ring
  have hB1 := hBt B hzB
  have hB2 := hBt (-B) hzB'
  -- arithmetic
  have hBX2 : 1 ≤ B ^ 2 * X ^ 2 := by
    have hprod : 1 ≤ B * X := by
      have h := mul_le_mul_of_nonneg_right hBX (le_of_lt hX)
      simp only [hAdef] at h
      rw [one_div, inv_mul_cancel₀ (ne_of_gt hX)] at h
      exact h
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (B * X) * (B * X) := mul_le_mul hprod hprod (by norm_num) (by positivity)
      _ = B ^ 2 * X ^ 2 := by ring
  have hX1sq : (1 : ℝ) ≤ X ^ 2 := by nlinarith [hX1]
  have hA2X : A ^ 2 = 1 / X ^ 2 := by rw [hAdef]; field_simp
  -- term by term
  have hT1 : 2 * (1 / (4 * π ^ 2 * B ^ 2 * ‖c‖)) ≤ X ^ 2 / |n| := by
    rw [hcnorm]
    have he : 2 * (1 / (4 * π ^ 2 * B ^ 2 * (2 * π * |n|))) = 1 / (4 * π ^ 3 * B ^ 2 * |n|) := by
      field_simp
    rw [he]
    have h4 : 1 / (4 * π ^ 3 * B ^ 2) ≤ X ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : (1 : ℝ) ≤ (4 * π ^ 3) * (B ^ 2 * X ^ 2) := by
        have h1 : (1 : ℝ) ≤ 4 * π ^ 3 := by nlinarith [Real.pi_gt_three]
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ (4 * π ^ 3) * (B ^ 2 * X ^ 2) := mul_le_mul h1 hBX2 (by norm_num) (by positivity)
      nlinarith [hmul]
    calc 1 / (4 * π ^ 3 * B ^ 2 * |n|) = (1 / (4 * π ^ 3 * B ^ 2)) * (1 / |n|) := by field_simp
      _ ≤ X ^ 2 * (1 / |n|) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = X ^ 2 / |n| := by ring
  have hT3 : 2 * π / (A ^ 2 * ‖c‖) ≤ X ^ 2 / |n| := by
    rw [hcnorm, hA2X]
    have he : 2 * π / ((1 / X ^ 2) * (2 * π * |n|)) = X ^ 2 / |n| := by
      field_simp
    exact le_of_eq he
  calc ‖g B * (E B / c) - g (-B) * (E (-B) / c) - ∫ x in (-B)..B, gg x * (E x / c)‖
      ≤ ‖g B * (E B / c) - g (-B) * (E (-B) / c)‖ + ‖∫ x in (-B)..B, gg x * (E x / c)‖ :=
        norm_sub_le _ _
    _ ≤ (‖g B * (E B / c)‖ + ‖g (-B) * (E (-B) / c)‖) +
          ‖∫ x in (-B)..B, gg x * (E x / c)‖ := by
        gcongr 1
        exact norm_sub_le _ _
    _ ≤ (1 / (4 * π ^ 2 * B ^ 2 * ‖c‖) + 1 / (4 * π ^ 2 * B ^ 2 * ‖c‖)) +
          2 * π / (A ^ 2 * ‖c‖) := by gcongr
    _ ≤ 2 * X ^ 2 / |n| := by
        have he : 1 / (4 * π ^ 2 * B ^ 2 * ‖c‖) + 1 / (4 * π ^ 2 * B ^ 2 * ‖c‖)
            = 2 * (1 / (4 * π ^ 2 * B ^ 2 * ‖c‖)) := by ring
        rw [he]
        calc 2 * (1 / (4 * π ^ 2 * B ^ 2 * ‖c‖)) + 2 * π / (A ^ 2 * ‖c‖)
            ≤ X ^ 2 / |n| + X ^ 2 / |n| := add_le_add hT1 hT3
          _ = 2 * X ^ 2 / |n| := by ring


/-! ### The Ramanujan sum and the model weight -/

/-- `|c_q(n)| ≤ φ(q)`: the Ramanujan sum is a sum of `φ(q)` unit complex numbers. -/
private lemma ramanujan_abs_le_totient (q n : ℕ) (hq : 1 ≤ q) :
    |LeanLab.HeathBrown1985.ramanujan q n| ≤ (q.totient : ℝ) := by
  have h := LeanLab.ExceptionalSet.PintzAlthofer2026Model.ramanujan_neg hq n
  have hnorm : ‖(LeanLab.HeathBrown1985.ramanujan q n : ℂ)‖ ≤ (q.totient : ℝ) := by
    rw [← h]
    refine (norm_sum_le _ _).trans ?_
    have hone : ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
        ‖fourier (-(n : ℤ)) (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))‖ = 1 := by
      intro a _
      rw [fourier_apply, Circle.norm_coe]
    rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((range q).filter (fun a => Nat.Coprime a q)).card = q.totient := by
      rw [Nat.totient_eq_card_coprime]
      congr 1
      ext a
      simp [Nat.coprime_comm]
    rw [hcard]
  rwa [Complex.norm_real, Real.norm_eq_abs] at hnorm

/-- `|w_q| = |bS n q| ≤ 1/φ(q)`. -/
private lemma bS_abs_le (n q : ℕ) (hq : 1 ≤ q) :
    |LeanLab.Routes.R5060.bS n q| ≤ 1 / (q.totient : ℝ) := by
  have h1 := LeanLab.ExceptionalSet.PintzAlthofer2026Coef.abs_bS_le n q hq
  have h2 := ramanujan_abs_le_totient q n hq
  have hφ : (0 : ℝ) < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (by omega)
  have h3 : |LeanLab.HeathBrown1985.ramanujan q n| / (q.totient : ℝ) ^ 2
      ≤ (q.totient : ℝ) / (q.totient : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_right h2 (by positivity)
  calc |LeanLab.Routes.R5060.bS n q|
      ≤ |LeanLab.HeathBrown1985.ramanujan q n| / (q.totient : ℝ) ^ 2 := h1
    _ ≤ (q.totient : ℝ) / (q.totient : ℝ) ^ 2 := h3
    _ = 1 / (q.totient : ℝ) := by field_simp

/-- **The `1/φ` sum over `q ≤ Q`**: `Σ_{q ≤ Q} 1/φ(q) ≤ 4√Q`. -/
private lemma sum_inv_totient_le (Q : ℕ) :
    ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) ≤ 4 * Real.sqrt (Q : ℝ) := by
  classical
  have hsumf : ∑ q ∈ Icc 1 Q, LeanLab.ExceptionalSet.PintzAlthofer2026Tail.f q ≤ 3 := by
    rcases Nat.eq_zero_or_pos Q with hQ | hQ
    · simp [hQ]
    have hsplit : Icc 1 Q = insert 1 (Ioc 1 Q) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hf1 : LeanLab.ExceptionalSet.PintzAlthofer2026Tail.f 1 = 1 := by
      simp [LeanLab.ExceptionalSet.PintzAlthofer2026Tail.f]
    rw [hf1]
    have h2 := LeanLab.ExceptionalSet.PintzAlthofer2026Tail.tail_Ioc' 1 Q le_rfl
    have hsq1 : Real.sqrt ((1 : ℕ) : ℝ) = 1 := by simp
    rw [hsq1] at h2
    linarith
  have hsq2 : ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) ^ 2 ≤ 12 := by
    have hpt : ∀ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) ^ 2
        ≤ 4 * LeanLab.ExceptionalSet.PintzAlthofer2026Tail.f q := by
      intro q hq
      have hq0 : 0 < q := by have := (Finset.mem_Icc.1 hq).1; omega
      have h4 := LeanLab.ExceptionalSet.PintzAlthofer2026Tail.inv_totient_sq_le q hq0
      have hφ : (0 : ℝ) < (q.totient : ℝ) := by
        exact_mod_cast Nat.totient_pos.2 hq0
      calc (1 / (q.totient : ℝ)) ^ 2 = 1 / (q.totient : ℝ) ^ 2 := by field_simp
        _ ≤ 4 * LeanLab.ExceptionalSet.PintzAlthofer2026Tail.f q := h4
    calc ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) ^ 2
        ≤ ∑ q ∈ Icc 1 Q, 4 * LeanLab.ExceptionalSet.PintzAlthofer2026Tail.f q :=
          Finset.sum_le_sum hpt
      _ = 4 * ∑ q ∈ Icc 1 Q, LeanLab.ExceptionalSet.PintzAlthofer2026Tail.f q := by
          rw [Finset.mul_sum]
      _ ≤ 4 * 3 := by linarith
      _ = 12 := by norm_num
  have hsq : (∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ))) ^ 2
      ≤ (Q : ℝ) * ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq (s := Icc 1 Q)
      (f := fun q : ℕ => 1 / (q.totient : ℝ))
    rw [Nat.card_Icc] at h
    exact h
  have hnn : (0 : ℝ) ≤ ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ)) :=
    Finset.sum_nonneg fun q _ => by positivity
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := by positivity
  have h16 : (∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ))) ^ 2 ≤ 16 * (Q : ℝ) := by
    nlinarith [hsq, hsq2, hQ0]
  have h4 : (4 * Real.sqrt (Q : ℝ)) ^ 2 = 16 * (Q : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hQ0]
    norm_num
  calc ∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ))
      = Real.sqrt ((∑ q ∈ Icc 1 Q, (1 / (q.totient : ℝ))) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (16 * (Q : ℝ)) := Real.sqrt_le_sqrt h16
    _ = 4 * Real.sqrt (Q : ℝ) := by rw [← h4, Real.sqrt_sq (by positivity)]

/-- **The tail of `1/n²` over the integers**: summable, and `Σ_{n > N} 1/n² ≤ 2/N`. -/
private lemma int_inv_sq_tail (N : ℕ) (hN : 1 ≤ N) :
    Summable (fun n : ℤ => if ((N : ℕ) : ℤ) < n then (((n : ℝ) ^ 2)⁻¹) else 0) ∧
      (∑' n : ℤ, if ((N : ℕ) : ℤ) < n then (((n : ℝ) ^ 2)⁻¹) else 0) ≤ 2 / (N : ℝ) := by
  classical
  set F : ℤ → ℝ := fun n => if ((N : ℕ) : ℤ) < n then (((n : ℝ) ^ 2)⁻¹) else 0 with hF
  have hFnn : ∀ n : ℤ, 0 ≤ F n := by
    intro n
    simp only [hF]
    split_ifs with h
    · positivity
    · norm_num
  have hFzero : F 0 = 0 := by
    simp only [hF]
    rw [if_neg]
    have h1 : (1 : ℤ) ≤ ((N : ℕ) : ℤ) := by exact_mod_cast hN
    omega
  have hFneg : ∀ n : ℕ, F (-(n : ℤ)) = 0 := by
    intro n
    simp only [hF]
    rw [if_neg]
    have h0 : (0 : ℤ) ≤ ((N : ℕ) : ℤ) := by positivity
    omega
  have hbnd : ∀ M : ℕ, ∑ i ∈ Finset.range M, F (i : ℤ) ≤ 2 / (N : ℝ) := by
    intro M
    have hIoo : (Finset.range M).filter (fun i => N < i) = Finset.Ioo N M := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo]
      omega
    have h1 : ∑ i ∈ Finset.range M, F (i : ℤ)
        = ∑ i ∈ Finset.Ioo N M, (((i : ℝ) ^ 2)⁻¹) := by
      rw [← hIoo, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hF]
      have hiff : ((N : ℤ) < (i : ℤ)) ↔ N < i := Nat.cast_lt
      by_cases h : N < i
      · rw [if_pos (hiff.2 h), if_pos h]
        norm_num
      · rw [if_neg (hiff.not.2 h), if_neg h]
    rw [h1]
    have h2 := sum_Ioo_inv_sq_le (α := ℝ) N M
    have h3 : (2 : ℝ) / ((N : ℝ) + 1) ≤ 2 / (N : ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      · positivity
      · linarith [show (0 : ℝ) ≤ (N : ℝ) by positivity]
    linarith
  have hsum_nat : Summable (fun n : ℕ => F (n : ℤ)) :=
    summable_of_sum_range_le (fun n => hFnn _) hbnd
  have hsum_neg : Summable (fun n : ℕ => F (-(n : ℤ))) := by
    have hzero : (fun n : ℕ => F (-(n : ℤ))) = fun _ => 0 := funext hFneg
    rw [hzero]
    exact summable_zero
  have hsummable : Summable F := Summable.of_nat_of_neg hsum_nat hsum_neg
  refine ⟨hsummable, ?_⟩
  have hdecomp := Summable.tsum_of_nat_of_neg hsum_nat hsum_neg
  have hnegs : (∑' n : ℕ, F (-(n : ℤ))) = 0 := by
    have hzero : (fun n : ℕ => F (-(n : ℤ))) = fun _ => 0 := funext hFneg
    rw [hzero, tsum_zero]
  have hle := Real.tsum_le_of_sum_range_le (f := fun n : ℕ => F (n : ℤ))
    (fun n => hFnn _) hbnd
  rw [hdecomp, hnegs, hFzero]
  linarith


set_option maxHeartbeats 1600000 in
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
  refine ⟨2000, by norm_num, 100, ?_⟩
  intro X hX
  classical
  have hXpos : 0 < X := by omega
  have hx : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hXpos
  have hx1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hx100 : (100 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hQ1 : 1 ≤ Nat.sqrt X := Nat.le_sqrt.2 (by omega)
  have hQsq : 1 ≤ X ^ 2 := by nlinarith
  -- `√X ≤ X/2`, so `2·Nat.sqrt X ≤ X`
  have hPle : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
    have h2 : ((Nat.sqrt X : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) := by
      have h3 := Nat.sqrt_le' X
      exact_mod_cast h3
    have h0 : (0 : ℝ) ≤ (Nat.sqrt X : ℝ) := by positivity
    nlinarith [h2, h0, Real.sq_sqrt hx.le, Real.sqrt_nonneg (X : ℝ)]
  have h2P : 2 * (Nat.sqrt X : ℝ) ≤ (X : ℝ) := by
    have hsq : (2 : ℝ) ≤ Real.sqrt (X : ℝ) := by
      have h4 : Real.sqrt (4 : ℝ) ≤ Real.sqrt (X : ℝ) := Real.sqrt_le_sqrt (by linarith)
      have h4' : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rwa [h4'] at h4
    nlinarith [hPle, hsq, Real.sq_sqrt hx.le, Real.sqrt_nonneg (X : ℝ), hx]
  -- the coefficient bound
  set A : ℝ := 8 * (X : ℝ) ^ 2 * Real.sqrt (Nat.sqrt X : ℝ) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hcoef : ∀ n : ℤ, ((X ^ 2 : ℕ) : ℤ) < n →
      ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ≤ A / (n : ℝ) := by
    intro n hn
    have hnZ : (0 : ℤ) < n := by
      have h0 : (0 : ℤ) ≤ ((X ^ 2 : ℕ) : ℤ) := by positivity
      omega
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnZ
    have hcast : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hnZ.le
    have hcastR : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hcast
    have hidx : fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n
        = fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) (n.toNat) := by
      nth_rewrite 1 [← hcast]
      rfl
    rw [hidx, fourierCoeff_Vfun hx (Nat.cast_nonneg _) h2P (Nat.sqrt X) n.toNat]
    simp only [LeanLab.ExceptionalSet.PintzAlthofer2026Beta.vTrunc]
    have hterm : ∀ q ∈ Icc 1 (Nat.sqrt X),
        ‖((LeanLab.Routes.R5060.bS n.toNat q : ℝ) : ℂ) *
            ∫ β in Set.Ioc (-((Nat.sqrt X : ℝ) / (q * X)))
              ((Nat.sqrt X : ℝ) / (q * X)),
              LeanLab.ExceptionalSet.PintzAlthofer2026Beta.mInt (X : ℝ) (n.toNat : ℝ) β‖
          ≤ (1 / (q.totient : ℝ)) * (2 * (X : ℝ) ^ 2 / (n : ℝ)) := by
      intro q hq
      obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.1 hq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcastR]
      refine mul_le_mul (bS_abs_le n.toNat q hq1) ?_ (norm_nonneg _) (by positivity)
      -- the cut integral
      have hPq1 : (q : ℝ) ≤ (Nat.sqrt X : ℝ) := by exact_mod_cast hqQ
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hBpos : 0 < (Nat.sqrt X : ℝ) / ((q : ℝ) * (X : ℝ)) := by
        have h0 : (0 : ℝ) < (Nat.sqrt X : ℝ) := by
          exact_mod_cast (by omega : 0 < Nat.sqrt X)
        positivity
      have hB1 : 1 / (X : ℝ) ≤ (Nat.sqrt X : ℝ) / ((q : ℝ) * (X : ℝ)) := by
        rw [div_le_div_iff₀ hx (by positivity)]
        have h0 : (0 : ℝ) < (Nat.sqrt X : ℝ) := by
          exact_mod_cast (by omega : 0 < Nat.sqrt X)
        nlinarith [h0, hqR, hPq1, hx]
      have hnNat : (0 : ℝ) < (n.toNat : ℝ) := by
        rw [hcastR]; exact hnR
      have hInt := mInt_cut_bound hx hx1 hBpos hB1 (n := (n.toNat : ℝ)) hnNat.ne'
      rw [abs_of_pos hnNat, hcastR] at hInt
      exact hInt
    refine (norm_sum_le _ _).trans ?_
    calc ∑ q ∈ Icc 1 (Nat.sqrt X), ‖((LeanLab.Routes.R5060.bS n.toNat q : ℝ) : ℂ) *
            ∫ β in Set.Ioc (-((Nat.sqrt X : ℝ) / (q * X)))
              ((Nat.sqrt X : ℝ) / (q * X)),
              LeanLab.ExceptionalSet.PintzAlthofer2026Beta.mInt (X : ℝ) (n.toNat : ℝ) β‖
        ≤ ∑ q ∈ Icc 1 (Nat.sqrt X), (1 / (q.totient : ℝ)) * (2 * (X : ℝ) ^ 2 / (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (2 * (X : ℝ) ^ 2 / (n : ℝ)) * ∑ q ∈ Icc 1 (Nat.sqrt X), (1 / (q.totient : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          ring
      _ ≤ (2 * (X : ℝ) ^ 2 / (n : ℝ)) * (4 * Real.sqrt (Nat.sqrt X : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (sum_inv_totient_le (Nat.sqrt X)) (by positivity)
      _ = A / (n : ℝ) := by rw [hA]; ring
  -- the tail energy
  have hbase := int_inv_sq_tail (X ^ 2) (by omega)
  have hmaj : Summable (fun n : ℤ =>
      if ((X ^ 2 : ℕ) : ℤ) < n then A ^ 2 * ((n : ℝ) ^ 2)⁻¹ else 0) := by
    have h := hbase.1.mul_left (A ^ 2)
    refine h.congr (fun n => ?_)
    simp only [mul_ite, mul_zero]
  have hpt : ∀ n : ℤ, (if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
      ≤ (if ((X ^ 2 : ℕ) : ℤ) < n then A ^ 2 * ((n : ℝ) ^ 2)⁻¹ else 0) := by
    intro n
    by_cases h : ((X ^ 2 : ℕ) : ℤ) < n
    · rw [if_pos h, if_pos h]
      have hb := hcoef n h
      have hnZ : (0 : ℤ) < n := by
        have h0 : (0 : ℤ) ≤ ((X ^ 2 : ℕ) : ℤ) := by positivity
        omega
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnZ
      calc ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2
          ≤ (A / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = A ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by field_simp
    · rw [if_neg h, if_neg h]
  have hf : Summable (fun n : ℤ =>
      if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) hpt hmaj
  have hle := hf.tsum_le_tsum hpt hmaj
  -- evaluate the majorant
  have hval : (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then A ^ 2 * ((n : ℝ) ^ 2)⁻¹ else 0)
      = A ^ 2 * (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then ((n : ℝ) ^ 2)⁻¹ else 0) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n => ?_
    split_ifs <;> ring
  have hpow : (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) = (X : ℝ) ^ (5 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((X : ℝ)) 2, ← Real.rpow_add hx]
    norm_num
  have hfin : A ^ 2 * (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then ((n : ℝ) ^ 2)⁻¹ else 0)
      ≤ 2000 * (X : ℝ) ^ (5 / 2 : ℝ) := by
    have ht := hbase.2
    have hX2 : (0 : ℝ) < (X : ℝ) ^ 2 := by positivity
    have h1 : A ^ 2 = 64 * (X : ℝ) ^ 4 * (Nat.sqrt X : ℝ) := by
      have hq : (Real.sqrt (Nat.sqrt X : ℝ)) ^ 2 = (Nat.sqrt X : ℝ) :=
        Real.sq_sqrt (by positivity)
      rw [hA]
      calc (8 * (X : ℝ) ^ 2 * Real.sqrt (Nat.sqrt X : ℝ)) ^ 2
          = 64 * ((X : ℝ) ^ 2) ^ 2 * (Real.sqrt (Nat.sqrt X : ℝ)) ^ 2 := by ring
        _ = 64 * (X : ℝ) ^ 4 * (Nat.sqrt X : ℝ) := by rw [hq]; ring
    have hrpow : (0 : ℝ) ≤ (X : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have h2 : A ^ 2 * (2 / (X : ℝ) ^ 2) = 128 * ((X : ℝ) ^ 2 * (Nat.sqrt X : ℝ)) := by
      rw [h1]; field_simp; ring
    calc A ^ 2 * (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then ((n : ℝ) ^ 2)⁻¹ else 0)
        ≤ A ^ 2 * (2 / (X : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa using ht
      _ = 128 * ((X : ℝ) ^ 2 * (Nat.sqrt X : ℝ)) := h2
      _ ≤ 128 * ((X : ℝ) ^ 2 * Real.sqrt (X : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul_of_nonneg_left hPle (by positivity)
      _ = 128 * (X : ℝ) ^ (5 / 2 : ℝ) := by rw [hpow]
      _ ≤ 2000 * (X : ℝ) ^ (5 / 2 : ℝ) := by linarith [hrpow]
  calc (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then
        ‖fourierCoeff (Vfun X (Nat.sqrt X) (Nat.sqrt X)) n‖ ^ 2 else 0)
      ≤ ∑' n : ℤ, (if ((X ^ 2 : ℕ) : ℤ) < n then A ^ 2 * ((n : ℝ) ^ 2)⁻¹ else 0) := hle
    _ = A ^ 2 * (∑' n : ℤ, if ((X ^ 2 : ℕ) : ℤ) < n then ((n : ℝ) ^ 2)⁻¹ else 0) := hval
    _ ≤ 2000 * (X : ℝ) ^ (5 / 2 : ℝ) := hfin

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
