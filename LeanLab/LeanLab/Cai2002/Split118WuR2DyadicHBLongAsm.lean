/-
The sum over f and chi of the pointwise bound.
Split of the MEDIUM LEAF `leaf_wu_hb_S_long_variable`, Split118WuR2DyadicHBS.lean, J. Wu,
Quart. J. Math. Oxford 44 (1993), 109 to 128, page 121, the case "il existe au moins un k' tel
que N_k' at least y log^(-6A - lambda - 68) x". ROUTE BURST burst-20261212, session S2, KEEP GOING
on target Cai2002, branch claude/Cai2002-S2-b1212-p2, stacked on claude/Cai2002-S2-b1212. See
notes/burst-20261212/Cai2002-S2-b1212-p2.md.

* `wu_hb_long_assembly`: the sum over Q' < f at most 2Q' and the primitive chi mod f of a quantity
  at most C f^(1/2) log f log^2 (2x) x / T, T = x^theta / log^c x, is O(Q' y log^(-A-14) x) for
  Q' at most x^(theta - 1/2), the exponent count of Wu page 121,
  Q'^(1/2) x y^(-1) log^(3A + lam + 2) x times Q'^2 at most Q' y log^(-A-14) x.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/
import LeanLab.Cai2002.Split118WuR2DyadicHBDefs
import LeanLab.Cai2002.Split118WuR2Removal

open Filter Finset Real
noncomputable section
namespace LeanLab.Cai2002


/-- Exponent arithmetic of the last display of page 121: with R = x^(theta - 1/2) at least Q',
4 Q'^2 C sqrt(2Q') log(2x)^3 x log^c x / x^theta is at most 64 C Q' x^theta / log^(A+14) x
as soon as log^(3 + c) x log^(A+14) x is at most x^(1/20) and theta is at least 3/5. -/
theorem wu_hb_long_arith (x θ A lam C Q' : ℝ) (hC : 0 < C) (hx : 3 ≤ x) (hL : 1 ≤ Real.log x)
    (hθ : 3 / 5 ≤ θ) (hQ1 : 1 ≤ Q') (hQR : Q' ≤ x ^ (θ - 1 / 2))
    (hbig : Real.log x ^ (3 + (6 * A + lam + 68)) * Real.log x ^ (A + 14) ≤ x ^ ((1 : ℝ) / 20)) :
    4 * Q' ^ 2 * (C * Real.sqrt (2 * Q') * Real.log (2 * x) ^ 3 *
        (x / (x ^ θ / Real.log x ^ (6 * A + lam + 68)))) ≤
      64 * C * Q' * x ^ θ / Real.log x ^ (A + 14) := by
  have hx0 : 0 < x := by linarith
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  have hQ0 : 0 < Q' := by linarith
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 _
  set e := θ - 1 / 2 with he
  set R := x ^ e with hR
  have hR0 : 0 < R := Real.rpow_pos_of_pos hx0 _
  have hsq : Real.sqrt (2 * Q') ≤ 2 * Real.sqrt R := by
    calc Real.sqrt (2 * Q') ≤ Real.sqrt (4 * R) := Real.sqrt_le_sqrt (by linarith)
      _ = 2 * Real.sqrt R := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
  have hS : R * Real.sqrt R = x ^ (e + e / 2) := by
    rw [Real.sqrt_eq_rpow, hR, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    congr 1
    ring
  have hlg0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have hlg : Real.log (2 * x) ≤ 2 * L := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    have : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
    linarith
  have hlg3 : Real.log (2 * x) ^ 3 ≤ 8 * L ^ 3 := by
    calc Real.log (2 * x) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ hlg0 hlg 3
      _ = 8 * L ^ 3 := by ring
  have hxS : x * x ^ (e + e / 2) / x ^ θ ≤ x ^ θ / x ^ ((1 : ℝ) / 20) := by
    have h1 : x * x ^ (e + e / 2) / x ^ θ = x ^ (1 + (e + e / 2) - θ) := by
      rw [Real.rpow_sub hx0 (1 + (e + e / 2)) θ, Real.rpow_add hx0 1 (e + e / 2), Real.rpow_one]
    have h2 : x ^ θ / x ^ ((1 : ℝ) / 20) = x ^ (θ - 1 / 20) := by
      rw [Real.rpow_sub hx0]
    rw [h1, h2]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    rw [he]
    linarith
  have hrw : x / (x ^ θ / L ^ (6 * A + lam + 68)) = L ^ (6 * A + lam + 68) * (x / x ^ θ) := by
    have : 0 < L ^ (6 * A + lam + 68) := Real.rpow_pos_of_pos hL0 _
    field_simp
  have hL3 : L ^ 3 * L ^ (6 * A + lam + 68) = L ^ (3 + (6 * A + lam + 68)) := by
    have h3 : L ^ (3 : ℝ) = L ^ 3 := by exact_mod_cast Real.rpow_natCast L 3
    rw [Real.rpow_add hL0 3 (6 * A + lam + 68), h3]
  have hsx : 4 * Q' ^ 2 * Real.sqrt (2 * Q') ≤ 8 * Q' * x ^ (e + e / 2) := by
    calc 4 * Q' ^ 2 * Real.sqrt (2 * Q') ≤ 4 * Q' ^ 2 * (2 * Real.sqrt R) := by gcongr
      _ = 8 * Q' * (Q' * Real.sqrt R) := by ring
      _ ≤ 8 * Q' * (R * Real.sqrt R) := by gcongr
      _ = 8 * Q' * x ^ (e + e / 2) := by rw [hS]
  have hP : 0 < L ^ (6 * A + lam + 68) := Real.rpow_pos_of_pos hL0 _
  have hx1 : 0 < x ^ (e + e / 2) := Real.rpow_pos_of_pos hx0 _
  have hxx : 0 < x / x ^ θ := div_pos hx0 hxθ
  have hLA : 0 < L ^ (A + 14) := Real.rpow_pos_of_pos hL0 _
  have hxe : 0 < x ^ ((1 : ℝ) / 20) := Real.rpow_pos_of_pos hx0 _
  calc 4 * Q' ^ 2 * (C * Real.sqrt (2 * Q') * Real.log (2 * x) ^ 3 *
        (x / (x ^ θ / L ^ (6 * A + lam + 68))))
      = (4 * Q' ^ 2 * Real.sqrt (2 * Q')) * C * Real.log (2 * x) ^ 3 *
        (L ^ (6 * A + lam + 68) * (x / x ^ θ)) := by rw [hrw]; ring
    _ ≤ (8 * Q' * x ^ (e + e / 2)) * C * (8 * L ^ 3) *
        (L ^ (6 * A + lam + 68) * (x / x ^ θ)) := by gcongr
    _ = 64 * C * Q' * L ^ (3 + (6 * A + lam + 68)) * (x * x ^ (e + e / 2) / x ^ θ) := by
        rw [← hL3]; ring
    _ ≤ 64 * C * Q' * L ^ (3 + (6 * A + lam + 68)) * (x ^ θ / x ^ ((1 : ℝ) / 20)) := by
        gcongr
    _ ≤ 64 * C * Q' * x ^ θ / L ^ (A + 14) := by
        rw [← mul_div_assoc, div_le_div_iff₀ hxe hLA]
        have h64 : 0 ≤ 64 * C * Q' * x ^ θ := by positivity
        calc 64 * C * Q' * L ^ (3 + (6 * A + lam + 68)) * x ^ θ * L ^ (A + 14)
            = (64 * C * Q' * x ^ θ) * (L ^ (3 + (6 * A + lam + 68)) * L ^ (A + 14)) := by ring
          _ ≤ (64 * C * Q' * x ^ θ) * x ^ ((1 : ℝ) / 20) :=
              mul_le_mul_of_nonneg_left hbig h64

open Classical in
/-- PROVED: Wu 1993 page 121, last display of the case of a long variable. Any nonnegative F with
F(f, chi) at most C sqrt f log f log(2x)^2 x / T on the block Q' < f at most 2Q', chi primitive,
T = x^theta / log^(6A + lam + 68) x, theta at least 3/5, has the double sum at most
K Q' x^theta / log^(A+14) x. Uses at most 2Q' values of f and at most f characters mod f. -/
theorem wu_hb_long_assembly (θ ε A lam C : ℝ) (hε : 0 < ε) (hθ : 3 / 5 + ε ≤ θ) (hθ1 : θ ≤ 1)
    (hA : 0 < A) (hlam : 0 ≤ lam) (hC : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∃ x0 : ℝ, 3 ≤ x0 ∧ ∀ x : ℝ, x0 ≤ x → ∀ B : ℝ, 0 ≤ B →
      ∀ Q' : ℝ, 1 ≤ Q' → Q' ≤ x ^ (θ - 1 / 2) / Real.log x ^ B →
      ∀ F : (f : ℕ) → DirichletCharacter ℂ f → ℝ, (∀ f χ, 0 ≤ F f χ) →
      (∀ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊).filter
            (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
        ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          F f χ ≤ C * Real.sqrt f * Real.log f * Real.log (2 * x) ^ 2 *
            (x / (x ^ θ / Real.log x ^ (6 * A + lam + 68)))) →
      ∑ f ∈ (Icc 2 ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊).filter
            (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q'),
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter (fun χ => χ.IsPrimitive),
          F f χ ≤ K * Q' * x ^ θ / Real.log x ^ (A + 14) := by
  set c : ℝ := 6 * A + lam + 68 with hc
  -- large x: the log power is at most x^(1/20)
  have hlit := isLittleO_log_rpow_rpow_atTop (3 + c + (A + 14)) (s := (1 : ℝ) / 20)
    (by norm_num)
  have hev := hlit.bound (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨64 * C, by positivity, max 3 x1, le_max_left _ _, ?_⟩
  intro x hx B hB Q' hQ1 hQ F F0 hF
  have hx3 : 3 ≤ x := (le_max_left _ _).trans hx
  have hxx1 : x1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hL : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]
    exact (Real.exp_one_lt_d9.trans (by norm_num)).le.trans hx3
  have hL0 : 0 < Real.log x := by linarith
  have hθ0 : 3 / 5 ≤ θ := by linarith
  have hbig : Real.log x ^ (3 + c) * Real.log x ^ (A + 14) ≤ x ^ ((1 : ℝ) / 20) := by
    rw [← Real.rpow_add hL0]
    have := hx1 x hxx1
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] at this
  have hQR : Q' ≤ x ^ (θ - 1 / 2) := by
    refine hQ.trans (div_le_self (Real.rpow_nonneg hx0.le _) ?_)
    exact Real.one_le_rpow hL hB
  have hQx : Q' ≤ x := hQR.trans (by
    calc x ^ (θ - 1 / 2) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = x := Real.rpow_one x)
  have hQ0 : 0 < Q' := by linarith
  set Blk := (Icc 2 ⌊x ^ (θ - 1 / 2) / Real.log x ^ B⌋₊).filter
            (fun (f : ℕ) => Q' < (f : ℝ) ∧ (f : ℝ) ≤ 2 * Q') with hBlk
  set D : ℝ := C * Real.sqrt (2 * Q') * Real.log (2 * x) ^ 3 *
        (x / (x ^ θ / Real.log x ^ c)) with hD
  have hxθ : 0 < x ^ θ := Real.rpow_pos_of_pos hx0 _
  have hD0 : 0 ≤ D := by
    have : 0 < Real.log x ^ c := Real.rpow_pos_of_pos hL0 _
    have : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    positivity
  have hterm : ∀ f ∈ Blk, ∀ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
      (fun χ => χ.IsPrimitive), F f χ ≤ D := by
    intro f hf χ hχ
    have hf' := hf
    rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf'
    have hf2 : (f : ℝ) ≤ 2 * Q' := hf'.2.2
    have hf1 : (1 : ℝ) ≤ f := by exact_mod_cast (by omega : 1 ≤ f)
    refine (hF f hf χ hχ).trans ?_
    have hlf : Real.log f ≤ Real.log (2 * x) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlf0 : 0 ≤ Real.log f := Real.log_nonneg hf1
    have hsf : Real.sqrt f ≤ Real.sqrt (2 * Q') := Real.sqrt_le_sqrt hf2
    have hW : 0 ≤ x / (x ^ θ / Real.log x ^ c) := by
      have : 0 < Real.log x ^ c := Real.rpow_pos_of_pos hL0 _
      positivity
    have hl2 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
    rw [hD, show C * Real.sqrt (2 * Q') * Real.log (2 * x) ^ 3 *
        (x / (x ^ θ / Real.log x ^ c)) = C * Real.sqrt (2 * Q') * Real.log (2 * x) *
        Real.log (2 * x) ^ 2 * (x / (x ^ θ / Real.log x ^ c)) by ring]
    have hsf0 : 0 ≤ Real.sqrt f := Real.sqrt_nonneg _
    have hs0 : 0 ≤ Real.sqrt (2 * Q') := Real.sqrt_nonneg _
    gcongr
  -- the number of f in the block
  have hsub : Blk ⊆ Icc 1 ⌊2 * Q'⌋₊ := by
    intro f hf
    rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
    rw [Finset.mem_Icc]
    exact ⟨by omega, Nat.le_floor hf.2.2⟩
  have hcard : (Blk.card : ℝ) ≤ 2 * Q' := by
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.floor_le (by linarith)
  have hpc : ∀ f ∈ Blk, (((univ : Finset (DirichletCharacter ℂ f)).filter
      (fun χ => χ.IsPrimitive)).card : ℝ) ≤ 2 * Q' := by
    intro f hf
    rw [hBlk, Finset.mem_filter, Finset.mem_Icc] at hf
    refine (wu_char_card_le f (by omega) _).trans ?_
    exact (Nat.cast_le.mpr (Nat.totient_le f)).trans hf.2.2
  calc ∑ f ∈ Blk, ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
          (fun χ => χ.IsPrimitive), F f χ
      ≤ ∑ f ∈ Blk, (2 * Q') * D := by
        refine Finset.sum_le_sum (fun f hf => ?_)
        calc ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
              (fun χ => χ.IsPrimitive), F f χ
            ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ f)).filter
              (fun χ => χ.IsPrimitive), D :=
              Finset.sum_le_sum (fun χ hχ => hterm f hf χ hχ)
          _ = (((univ : Finset (DirichletCharacter ℂ f)).filter
              (fun χ => χ.IsPrimitive)).card : ℝ) * D := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * Q') * D := mul_le_mul_of_nonneg_right (hpc f hf) hD0
    _ = Blk.card * ((2 * Q') * D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * Q') * ((2 * Q') * D) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 4 * Q' ^ 2 * D := by ring
    _ ≤ 64 * C * Q' * x ^ θ / Real.log x ^ (A + 14) :=
        wu_hb_long_arith x θ A lam C Q' hC hx3 hL hθ0 hQ1 hQR hbig
    _ = 64 * C * Q' * x ^ θ / Real.log x ^ (A + 14) := rfl

end LeanLab.Cai2002

#print axioms LeanLab.Cai2002.wu_hb_long_assembly
