import LeanLab.ExceptionalSet.SPLIT_feed1122_leaf_karW_display8

/-!
Split of `leaf_karW_display7` of `LeanLab.ExceptionalSet.SPLIT_feed1122_leaf_karW_display8`,
burst-20261122 wave 13, session S132. A. A. Karacuba, Trudy Mat. Inst. Steklov 112 (1971),
p. 246 bottom to p. 247, displays (6) and (7).

Pieces, with `M = P2 = karP2 c1 n P`, `B_s = f^{(s)}(a)/s!`, `ρ = min(c1/3, c3, c4)`.
* `karW_eC_norm`, `‖e(x)‖ = 1`, proved.
* `karW_frak_trivial`, the trivial bound `𝔖_s ≤ (2kM^s+1)²` used on p. 247 for `s ∉ T`, proved.
* `leaf_karW_display7_factor`, display (6) and Lemma 3 for one `s ∈ T`:
  `𝔖_s ≤ 2^{8k} 30k² 9n log P (M+1)^{2s} P^{-ρ s}`. LEAF, HARD.
* `leaf_karW_display7_of_leaves`, the exact statement of `leaf_karW_display7`, proved from the
  pieces: the product over `s ∈ [1, n]` of the per factor bounds, `Σ_{s ≤ n} 2s = n(n+1)` and
  `2^{8kn} ≤ 2^{8k²}` since `n ≤ k`.

AI wrote the Lean code. Binary Goldbach is OPEN.
-/

namespace LeanLab.ExceptionalSet.U1539.KaracubaSplit

open LeanLab.ExceptionalSet.U1539

/-- `‖e(x)‖ = 1`. -/
theorem karW_eC_norm (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The trivial bound for `𝔖_s`, Karacuba p. 247, used for `s ∉ T`: each inner sum has at most
`2K+1` terms of modulus one. -/
theorem karW_frak_trivial (K : ℕ) (b : ℝ) :
    ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (b * (t : ℝ) * (μ : ℝ))‖
      ≤ ((2 * K + 1 : ℕ) : ℝ) ^ 2 := by
  have hcard : ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) = ((2 * K + 1 : ℕ) : ℝ) := by
    rw [Int.card_Icc]
    congr 1
    omega
  calc ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (b * (t : ℝ) * (μ : ℝ))‖
      ≤ ∑ _μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), ((Finset.Icc (-(K : ℤ)) (K : ℤ)).card : ℝ) := by
        apply Finset.sum_le_sum
        intro μ _
        refine (norm_sum_le _ _).trans ?_
        simp [karW_eC_norm]
    _ = ((2 * K + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]; ring

set_option maxHeartbeats 8000000 in
/-- `e(x + y) = e(x) e(y)`. -/
private theorem karW7_eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

set_option maxHeartbeats 8000000 in
/-- The centred geometric sum over `[-(K:ℤ), K]` has the same norm as the sum over `[1, 2K+1]`. -/
private theorem karW7_inner_norm (K : ℕ) (β : ℝ) :
    ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (β * (t : ℝ))‖ =
      ‖∑ x ∈ Finset.Icc 1 (2 * K + 1), eC (β * (x : ℝ))‖ := by
  have h₁ : ∑ x ∈ Finset.Icc 1 (2 * K + 1), eC (β * ((x : ℝ) - ((K : ℝ) + 1))) =
      ∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (β * (t : ℝ)) := by
    apply Finset.sum_bij (fun (x : ℕ) _ => (x : ℤ) - ((K : ℤ) + 1))
    · intro x hx
      simp only [Finset.mem_Icc] at hx ⊢
      omega
    · intro x _ y _ hxy
      omega
    · intro t ht
      refine ⟨(t + ((K : ℤ) + 1)).toNat, ?_, ?_⟩
      · simp only [Finset.mem_Icc] at ht ⊢
        omega
      · simp only [Finset.mem_Icc] at ht
        omega
    · intro x _
      congr 1
      push_cast
      ring
  have h₂ : ∑ x ∈ Finset.Icc 1 (2 * K + 1), eC (β * ((x : ℝ) - ((K : ℝ) + 1))) =
      eC (-(β * ((K : ℝ) + 1))) * ∑ x ∈ Finset.Icc 1 (2 * K + 1), eC (β * (x : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← karW7_eC_add]
    congr 1
    ring
  have h₃ : ∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (β * (t : ℝ)) =
      eC (-(β * ((K : ℝ) + 1))) * ∑ x ∈ Finset.Icc 1 (2 * K + 1), eC (β * (x : ℝ)) :=
    h₁.symm.trans h₂
  rw [h₃, norm_mul, karW_eC_norm, one_mul]

set_option maxHeartbeats 4000000 in
/-- LEAF: display (6) and Lemma 3 for one index `s ∈ T`, Karacuba p. 246 bottom to p. 247, class
HARD. With `M = P2`, `B_s = f^{(s)}(a)/s!`, `ρ = min(c1/3, c3, c4)` and `k ≥ n(n+1)/4`:
`𝔖_s ≤ 2^{8k} 30k² 9n log P (P2+1)^{2s} P^{-ρ s}`. Steps: the geometric sum bound
`≤ min(2kP2^s+1, 1/(2⟨B_s μ⟩))`; the approximation `B_s = 1/Q_s + θ_s/Q_s²` with
`P^{c2 s} - 1 ≤ Q_s ≤ P^{c2 s}` from `KarHyp` and Lemma 3; the bounds `Q_s^{-1} ≤ 2P^{-c3 s}`,
`P2^{-1} ≤ 2P^{-c1/3}`, `P2^{-2s}Q_s ≤ 2^{2s}P^{-c4 s}` from `n ≥ karN0`. The factor `2^{8k}`
covers the powers of `2` the paper drops. -/
theorem leaf_karW_display7_factor (h3 : KarLemma3) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ cc0 : ℝ, 0 < cc0 ∧
        ∀ (N P n : ℕ) (f : ℝ → ℝ) (T : Finset ℕ) (a k : ℕ), 0 < P → 2 ≤ n →
          karN0 c1 c2 c4 ≤ n → Real.exp (cc0 * (n : ℝ) ^ 2) ≤ P →
          KarHyp c0 c1 c2 c3 N P n f T → N ≤ a → a + karP2 c1 n P ^ 2 ≤ N + P →
          n * (n + 1) ≤ 4 * k → ∀ s ∈ T,
              ∑ μ ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖
            ≤ 2 ^ (8 * k) * (30 * (k : ℝ) ^ 2) * (9 * (n : ℝ)) *
              Real.log (P : ℝ) * ((karP2 c1 n P : ℝ) + 1) ^ (2 * s) *
              (P : ℝ) ^ (-(min (c1 / 3) (min c3 c4) * (s : ℝ))) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  refine ⟨1 + 100 / c1, by positivity, ?_⟩
  intro N P n f T a k hP hn hn0 hbig hH ha haP hnk s hsT
  have hPr : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnr : (0 : ℝ) < (n : ℝ) := by linarith
  have hn12 : 12 ≤ n := by
    have h : (12 : ℝ) ≤ (n : ℝ) := le_trans (le_max_left _ _) hn0
    exact_mod_cast h
  have hn12R : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
  have hlogP : (1 + 100 / c1) * (n : ℝ) ^ 2 ≤ Real.log (P : ℝ) := by
    have hpos : (0 : ℝ) < Real.exp ((1 + 100 / c1) * (n : ℝ) ^ 2) := Real.exp_pos _
    have h := Real.log_le_log hpos hbig
    rwa [Real.log_exp] at h
  have h0n : karN0 c1 c2 c4 ≤ (n : ℝ) := hn0
  have hsqrt : 1 / Real.sqrt c1 ≤ (n : ℝ) := by
    refine le_trans ?_ h0n
    rw [karN0]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hbrt : 1 / (c1 - (c2 + c4)) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) := by
    refine le_trans ?_ h0n
    rw [karN0]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hscale : 1 ≤ c1 * (n : ℝ) ^ 2 := LeanLab.ExceptionalSet.Decomp538a.karacuba_large_order_scale c1 n hc1 hsqrt
  have hcpos : 0 < c1 - (c2 + c4) := by linarith
  have hn3pos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
  have hcd : 1 / (n : ℝ) ^ 3 ≤ c1 - (c2 + c4) := by
    have hx : 0 < (c1 - (c2 + c4)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hcpos _
    have h1 : 1 ≤ (n : ℝ) * (c1 - (c2 + c4)) ^ ((1 : ℝ) / 3) := by
      rw [div_le_iff₀ hx] at hbrt
      linarith
    have h3c : ((c1 - (c2 + c4)) ^ ((1 : ℝ) / 3)) ^ 3 = c1 - (c2 + c4) := by
      rw [← Real.rpow_mul_natCast hcpos.le,
        show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have h4 : 1 ≤ ((n : ℝ) * (c1 - (c2 + c4)) ^ ((1 : ℝ) / 3)) ^ 3 := by
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h1 3
      simpa using h
    have h5 : ((n : ℝ) * (c1 - (c2 + c4)) ^ ((1 : ℝ) / 3)) ^ 3
        = (n : ℝ) ^ 3 * (c1 - (c2 + c4)) := by
      rw [mul_pow, h3c]
    rw [h5] at h4
    rw [div_le_iff₀ hn3pos]
    linarith
  have hkey : c2 + c4 + 1 / ((n : ℝ) ^ 2 * (n + 1)) ≤ c1 := by
    have hle : 1 / ((n : ℝ) ^ 2 * (n + 1)) ≤ 1 / (n : ℝ) ^ 3 := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith [sq_nonneg (n : ℝ), hnr.le]
    linarith
  have hsI := Finset.mem_Icc.1 (hH.2.2.1 hsT)
  have hs2 : 2 ≤ s := hsI.1
  have hsn : s ≤ n := hsI.2
  have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hsnR : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
  have hnkR : (n : ℝ) ≤ (k : ℝ) := by
    have h : ((n * (n + 1) : ℕ) : ℝ) ≤ ((4 * k : ℕ) : ℝ) := by exact_mod_cast hnk
    push_cast at h
    nlinarith [hnr.le, h]
  have hnkNat : n ≤ k := by exact_mod_cast hnkR
  have hk7 : (7 : ℝ) ≤ (k : ℝ) := by
    have h : (12 : ℝ) ≤ (k : ℝ) := le_trans hn12R hnkR
    linarith
  have hs8k : s ≤ 8 * k := by omega
  set M : ℕ := karP2 c1 n P with hM
  set e : ℝ := c1 / 2 - 1 / (2 * ((n : ℝ) ^ 2 * (n + 1))) with he
  have hMval : M = ⌊(P : ℝ) ^ e⌋₊ := by simp only [hM, karP2, he]
  have he_ge : c1 / 3 ≤ e := by
    have hd : 0 < 2 * ((n : ℝ) ^ 2 * (n + 1)) := by positivity
    have h3 : (3 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hnn0 : (0 : ℝ) ≤ c1 * (n : ℝ) ^ 2 := by positivity
    have hmul : (1 : ℝ) * 3 ≤ (c1 * (n : ℝ) ^ 2) * ((n : ℝ) + 1) :=
      mul_le_mul hscale h3 (by norm_num) hnn0
    have hi : 1 / (2 * ((n : ℝ) ^ 2 * (n + 1))) ≤ c1 / 6 := by
      rw [div_le_iff₀ hd]
      linarith [hmul]
    simp only [he]
    linarith
  have hlog2 : Real.log 2 ≤ e * Real.log (P : ℝ) := by
    have hnn0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
    have h1 : (c1 / 3) * ((1 + 100 / c1) * (n : ℝ) ^ 2) ≤ e * Real.log (P : ℝ) :=
      mul_le_mul he_ge hlogP (by positivity) (by linarith)
    have h2 : (c1 / 3) * ((1 + 100 / c1) * (n : ℝ) ^ 2)
        = (c1 / 3 + 100 / 3) * (n : ℝ) ^ 2 := by
      field_simp
    have h3 : (33 : ℝ) ≤ c1 / 3 + 100 / 3 := by linarith
    have h4 : (144 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h5 : (4752 : ℝ) ≤ (c1 / 3 + 100 / 3) * (n : ℝ) ^ 2 := by nlinarith [h3, h4]
    have h6 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    rw [h2] at h1
    linarith
  have hPe2 : (2 : ℝ) ≤ (P : ℝ) ^ e := by
    rw [Real.rpow_def_of_pos hPr]
    have h1 : Real.log 2 ≤ Real.log (P : ℝ) * e := by rw [mul_comm]; exact hlog2
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (P : ℝ) * e) := Real.exp_le_exp.2 h1
  have hMgt : (P : ℝ) ^ e - 1 < (M : ℝ) := by
    have h := Nat.lt_floor_add_one ((P : ℝ) ^ e)
    rw [hMval]
    linarith
  have hMge : (P : ℝ) ^ e / 2 ≤ (M : ℝ) := by linarith
  have hMinv : (1 : ℝ) / (M : ℝ) ≤ 2 * (P : ℝ) ^ (-e) := by
    have h2 : (0 : ℝ) < (P : ℝ) ^ e / 2 := by linarith
    have h3 := one_div_le_one_div_of_le h2 hMge
    refine h3.trans_eq ?_
    rw [Real.rpow_neg hPr.le]
    field_simp
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
    have h : (1 : ℝ) ≤ (P : ℝ) ^ e / 2 := by linarith
    linarith
  set X : ℝ := (M : ℝ) ^ s with hX
  have hX1 : (1 : ℝ) ≤ X := by rw [hX]; exact one_le_pow₀ hM1
  have hXpos : (0 : ℝ) < X := by linarith
  have hX2le : X ^ 2 ≤ ((M : ℝ) + 1) ^ (2 * s) := by
    have hbase : (M : ℝ) ^ s ≤ ((M : ℝ) + 1) ^ s :=
      pow_le_pow_left₀ (by positivity) (by linarith) s
    calc X ^ 2 = ((M : ℝ) ^ s) ^ 2 := by rw [hX]
      _ ≤ (((M : ℝ) + 1) ^ s) ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
      _ = ((M : ℝ) + 1) ^ (2 * s) := by rw [← pow_mul, mul_comm]
  have haI : (a : ℝ) ∈ Set.Icc (N : ℝ) ((N : ℝ) + (P : ℝ)) := by
    refine ⟨by exact_mod_cast ha, ?_⟩
    have h : a ≤ N + P := le_trans (Nat.le_add_right a (M ^ 2)) haP
    exact_mod_cast h
  obtain ⟨hBlo, hBhi⟩ := hH.2.2.2.2 s hsT (a : ℝ) haI
  set B : ℝ := iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) with hB
  have hBlo' : (P : ℝ) ^ (-(c2 * (s : ℝ))) ≤ |B| := by rw [hB]; exact hBlo
  have hBhi' : |B| ≤ (P : ℝ) ^ (-(c3 * (s : ℝ))) := by rw [hB]; exact hBhi
  have hBabs1 : |B| ≤ 1 := by
    refine hBhi'.trans ?_
    calc (P : ℝ) ^ (-(c3 * (s : ℝ))) ≤ (P : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP1 (by nlinarith [hc3, hs2R])
      _ = 1 := Real.rpow_zero _
  have hBne : B ≠ 0 := by
    intro h0
    have h1 : |B| = 0 := by rw [h0]; simp
    have h2 : (0 : ℝ) < (P : ℝ) ^ (-(c2 * (s : ℝ))) := Real.rpow_pos_of_pos hPr _
    rw [h1] at hBlo'
    linarith
  set q : ℕ := ⌊|B|⁻¹⌋₊ with hq
  have happrox := LeanLab.ExceptionalSet.Decomp538a.signed_reciprocal_floor_approx B hBne hBabs1
  simp only [← hq] at happrox
  obtain ⟨hq1, -, -, a', θ, hgcd, hθ, hBeq⟩ := happrox
  have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hden := LeanLab.ExceptionalSet.Decomp538a.coefficient_denominator_bounds (P : ℝ) (c2 * (s : ℝ)) (c3 * (s : ℝ)) |B| hPr
    (abs_pos.mpr hBne) hBabs1 hBlo' hBhi'
  have hqinv : (1 : ℝ) / (q : ℝ) ≤ 2 * (P : ℝ) ^ (-(c3 * (s : ℝ))) := by
    have h := hden.1
    simp only [← hq] at h
    exact h
  have hqle : (q : ℝ) ≤ (P : ℝ) ^ (c2 * (s : ℝ)) := by
    have h := hden.2
    simp only [← hq] at h
    exact h
  have hlogq0 : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1R
  have hlogq : Real.log (q : ℝ) ≤ c2 * (s : ℝ) * Real.log (P : ℝ) := by
    have h := Real.log_le_log hqpos hqle
    rw [Real.log_rpow hPr] at h
    exact h
  set K : ℕ := k * M ^ s with hK
  have hKR : ((K : ℕ) : ℝ) = (k : ℝ) * X := by
    rw [hK, hX]
    push_cast
    ring
  have hUeq : ((2 * K + 1 : ℕ) : ℝ) = 2 * (k : ℝ) * X + 1 := by
    have h : ((2 * K + 1 : ℕ) : ℝ) = 2 * (K : ℝ) + 1 := by push_cast; ring
    rw [h, hKR]
    ring
  have hUpos : (0 : ℝ) < ((2 * K + 1 : ℕ) : ℝ) := by positivity
  have hpoint : ∀ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
      ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (B * (t : ℝ) * (μ : ℝ))‖ ≤
        (if Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)) = 0
            then ((2 * K + 1 : ℕ) : ℝ)
          else min ((2 * K + 1 : ℕ) : ℝ)
            (1 / min (Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)))
              (1 - Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ))))) := by
    intro μ _
    have hα : B * (μ : ℝ) = (a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ) := by rw [hBeq]
    have h1 : ∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (B * (t : ℝ) * (μ : ℝ)) =
        ∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC ((B * (μ : ℝ)) * (t : ℝ)) :=
      Finset.sum_congr rfl (fun t _ => by
        rw [show B * (t : ℝ) * (μ : ℝ) = (B * (μ : ℝ)) * (t : ℝ) by ring])
    rw [h1, karW7_inner_norm K (B * (μ : ℝ)), ← hα]
    exact LeanLab.ExceptionalSet.Decomp538a.geometric_sum_bound (2 * K + 1) (B * (μ : ℝ))
  have hsum1 : ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (B * (t : ℝ) * (μ : ℝ))‖ ≤
      ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (if Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)) = 0
            then ((2 * K + 1 : ℕ) : ℝ)
          else min ((2 * K + 1 : ℕ) : ℝ)
            (1 / min (Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)))
              (1 - Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ))))) :=
    Finset.sum_le_sum hpoint
  have hsum2 : ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        (if Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)) = 0
            then ((2 * K + 1 : ℕ) : ℝ)
          else min ((2 * K + 1 : ℕ) : ℝ)
            (1 / min (Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)))
              (1 - Int.fract ((a' / q + θ / (q : ℝ) ^ 2) * (μ : ℝ)))))
      ≤ 6 * (((2 * K + 1 : ℕ) : ℝ) + (q : ℝ) * Real.log (q : ℝ)) *
          ((((2 * K + 1 : ℕ) : ℝ)) / (q : ℝ) + 1) := by
    have h := LeanLab.ExceptionalSet.Decomp538a.signed_interval_reciprocal_bound ((2 * K + 1 : ℕ) : ℝ) K a' q θ 0 hUpos hq1 hgcd hθ
    simpa only [add_zero] using h
  have hsum := hsum1.trans hsum2
  have hstep3 : 6 * (((2 * K + 1 : ℕ) : ℝ) + (q : ℝ) * Real.log (q : ℝ)) *
        ((((2 * K + 1 : ℕ) : ℝ)) / (q : ℝ) + 1)
      ≤ 30 * (k : ℝ) ^ 2 * X ^ 2 *
          ((1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
            + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ)) := by
    have h := LeanLab.ExceptionalSet.Decomp538a.karacuba_factor_thirty (k : ℝ) X q hk7 hX1 hq1
    rw [hUeq]
    exact h
  set ρ : ℝ := min (c1 / 3) (min c3 c4) with hρ
  have hρc1 : ρ ≤ c1 / 3 := by rw [hρ]; exact min_le_left _ _
  have hρc3 : ρ ≤ c3 := by
    rw [hρ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hρc4 : ρ ≤ c4 := by
    rw [hρ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hρe : ρ ≤ e := le_trans hρc1 he_ge
  have hpow_e : ∀ y : ℝ, ((P : ℝ) ^ y) ^ s = (P : ℝ) ^ (y * (s : ℝ)) := fun y =>
    (Real.rpow_mul_natCast hPr.le y s).symm
  have hXinv_e : X⁻¹ ≤ (2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ)) := by
    have h1 : X⁻¹ = ((1 : ℝ) / (M : ℝ)) ^ s := by
      rw [hX, ← inv_pow, one_div]
    rw [h1]
    calc ((1 : ℝ) / (M : ℝ)) ^ s ≤ (2 * (P : ℝ) ^ (-e)) ^ s :=
          pow_le_pow_left₀ (by positivity) hMinv s
      _ = (2 : ℝ) ^ s * ((P : ℝ) ^ (-e)) ^ s := mul_pow _ _ _
      _ = (2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ)) := by rw [hpow_e]
  have hlogP0 : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP1
  have hlog1 : (1 : ℝ) ≤ Real.log (P : ℝ) := by
    have hcc : (1 : ℝ) ≤ 1 + 100 / c1 := by
      have h : (0 : ℝ) < 100 / c1 := by positivity
      linarith
    have hnn : (144 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hmul : (144 : ℝ) ≤ (1 + 100 / c1) * (n : ℝ) ^ 2 := by
      calc (144 : ℝ) ≤ (n : ℝ) ^ 2 := hnn
        _ ≤ (1 + 100 / c1) * (n : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) hcc
    linarith
  have hnlogP : (0 : ℝ) ≤ (n : ℝ) * Real.log (P : ℝ) := mul_nonneg (by positivity) hlogP0
  have h1nlogP : (1 : ℝ) ≤ (n : ℝ) * Real.log (P : ℝ) := by nlinarith
  set Pp : ℝ := (P : ℝ) ^ (-(ρ * (s : ℝ))) with hPp
  set L : ℝ := c2 * (s : ℝ) * Real.log (P : ℝ) with hL
  set R : ℝ := 2 ^ (8 * k) * 9 * (n : ℝ) * Real.log (P : ℝ) * Pp with hR
  have hPp0 : 0 ≤ Pp := by rw [hPp]; positivity
  have hL0 : 0 ≤ L := by
    rw [hL]
    exact mul_nonneg (by positivity) hlogP0
  have hp8k : (0 : ℝ) < 2 ^ (8 * k) := by positivity
  have hp8k9 : (0 : ℝ) ≤ 2 ^ (8 * k) * (9 * ((n : ℝ) * Real.log (P : ℝ))) :=
    mul_nonneg hp8k.le (mul_nonneg (by norm_num) hnlogP)
  have h4s : (4 : ℝ) ^ s ≤ 2 ^ (8 * k) := by
    have h : (4 : ℝ) ^ s = (2 : ℝ) ^ (2 * s) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h2s4s : (2 : ℝ) ^ s ≤ (4 : ℝ) ^ s :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) s
  have ht1 : (1 : ℝ) / (q : ℝ) ≤ 2 * Pp := by
    have h : -(c3 * (s : ℝ)) ≤ -(ρ * (s : ℝ)) := by
      have h' : ρ * (s : ℝ) ≤ c3 * (s : ℝ) := mul_le_mul_of_nonneg_right hρc3 (by positivity)
      linarith
    have h1 := Real.rpow_le_rpow_of_exponent_le hP1 h
    have h2 : 2 * (P : ℝ) ^ (-(c3 * (s : ℝ))) ≤ 2 * Pp := by
      rw [hPp]
      linarith
    exact hqinv.trans h2
  have ht2 : X⁻¹ * Real.log (q : ℝ) ≤ ((4 : ℝ) ^ s * L) * Pp := by
    have hlogqL : Real.log (q : ℝ) ≤ L := by rw [hL]; exact hlogq
    have h1 : X⁻¹ * Real.log (q : ℝ) ≤ ((2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ))) * L :=
      mul_le_mul hXinv_e hlogqL hlogq0 (by
        apply mul_nonneg (by positivity)
        exact Real.rpow_nonneg hPr.le _)
    have hPe : (P : ℝ) ^ (-e * (s : ℝ)) ≤ Pp := by
      rw [hPp]
      apply Real.rpow_le_rpow_of_exponent_le hP1
      have h' : ρ * (s : ℝ) ≤ e * (s : ℝ) := mul_le_mul_of_nonneg_right hρe (by positivity)
      linarith
    have h2 : ((2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ))) * L ≤ ((4 : ℝ) ^ s * L) * Pp := by
      have hmul : (2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ)) ≤ (4 : ℝ) ^ s * Pp :=
        mul_le_mul h2s4s hPe (Real.rpow_nonneg hPr.le _) (by positivity)
      calc ((2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ))) * L ≤ ((4 : ℝ) ^ s * Pp) * L :=
            mul_le_mul_of_nonneg_right hmul hL0
        _ = ((4 : ℝ) ^ s * L) * Pp := by ring
    exact h1.trans h2
  have ht3 : (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ) ≤ ((4 : ℝ) ^ s * L) * Pp := by
    have hXs : (X ^ 2)⁻¹ ≤ (4 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ) * 2) := by
      have h1 : (X ^ 2)⁻¹ = (X⁻¹) ^ 2 := (inv_pow X 2).symm
      rw [h1]
      have hA2 : ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [h4, ← pow_mul, ← pow_mul, mul_comm]
      have hB2 : ((P : ℝ) ^ (-e * (s : ℝ))) ^ 2 = (P : ℝ) ^ (-e * (s : ℝ) * 2) := by
        rw [← Real.rpow_mul_natCast hPr.le]
        norm_num
      calc (X⁻¹) ^ 2 ≤ ((2 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hXinv_e 2
        _ = ((2 : ℝ) ^ s) ^ 2 * ((P : ℝ) ^ (-e * (s : ℝ))) ^ 2 := mul_pow _ _ _
        _ = (4 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ) * 2) := by rw [hA2, hB2]
    have hpowc : (P : ℝ) ^ (-e * (s : ℝ) * 2) * (P : ℝ) ^ (c2 * (s : ℝ)) ≤ Pp := by
      rw [hPp, ← Real.rpow_add hPr]
      apply Real.rpow_le_rpow_of_exponent_le hP1
      have heq2 : e = c1 / 2 - (1 / 2) * (1 / ((n : ℝ) ^ 2 * (n + 1))) := by
        simp only [he]
        field_simp
      have h' : c2 + c4 ≤ 2 * e := by
        rw [heq2]
        linarith [hkey]
      have h2' : (c2 + c4) * (s : ℝ) ≤ 2 * e * (s : ℝ) :=
        mul_le_mul_of_nonneg_right h' (by positivity)
      have h3' : c2 * (s : ℝ) + c4 * (s : ℝ) = (c2 + c4) * (s : ℝ) := by ring
      have h4' : ρ * (s : ℝ) ≤ c4 * (s : ℝ) :=
        mul_le_mul_of_nonneg_right hρc4 (by positivity)
      nlinarith [h2', h3', h4']
    have hql : (q : ℝ) * Real.log (q : ℝ) ≤ (P : ℝ) ^ (c2 * (s : ℝ)) * L :=
      mul_le_mul hqle (by rw [hL]; exact hlogq) hlogq0 (Real.rpow_nonneg hPr.le _)
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := le_trans zero_le_one hq1R
    calc (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ)
        = (X ^ 2)⁻¹ * ((q : ℝ) * Real.log (q : ℝ)) := by ring
      _ ≤ ((4 : ℝ) ^ s * (P : ℝ) ^ (-e * (s : ℝ) * 2)) *
            ((P : ℝ) ^ (c2 * (s : ℝ)) * L) :=
          mul_le_mul hXs hql (mul_nonneg hq0 hlogq0) (by
            apply mul_nonneg (by positivity)
            exact Real.rpow_nonneg hPr.le _)
      _ = ((4 : ℝ) ^ s * L) * ((P : ℝ) ^ (-e * (s : ℝ) * 2) * (P : ℝ) ^ (c2 * (s : ℝ))) := by
          ring
      _ ≤ ((4 : ℝ) ^ s * L) * Pp := mul_le_mul_of_nonneg_left hpowc (by positivity)
  have hmain : (1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
      + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ) ≤ (2 + 2 * ((4 : ℝ) ^ s * L)) * Pp := by
    have hb : X⁻¹ * Real.log (q : ℝ) + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ)
        ≤ 2 * (((4 : ℝ) ^ s * L) * Pp) := by linarith [ht2, ht3]
    nlinarith [ht1, hb]
  have hLn : L ≤ (n : ℝ) * Real.log (P : ℝ) := by
    rw [hL]
    have h1 : c2 * (s : ℝ) ≤ (n : ℝ) := by nlinarith [hc2, hsnR]
    exact mul_le_mul_of_nonneg_right h1 hlogP0
  have hkey2 : 2 + 2 * ((4 : ℝ) ^ s * L) ≤ 2 ^ (8 * k) * 9 * (n : ℝ) * Real.log (P : ℝ) := by
    have h4sL : (4 : ℝ) ^ s * L ≤ 2 ^ (8 * k) * ((n : ℝ) * Real.log (P : ℝ)) :=
      mul_le_mul h4s hLn hL0 hp8k.le
    have h2r : 2 * ((4 : ℝ) ^ s * L) ≤ 2 * (2 ^ (8 * k) * ((n : ℝ) * Real.log (P : ℝ))) :=
      mul_le_mul_of_nonneg_left h4sL (by norm_num)
    have hX1 : (1 : ℝ) ≤ 2 ^ (8 * k) * ((n : ℝ) * Real.log (P : ℝ)) :=
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ 2 ^ (8 * k) * ((n : ℝ) * Real.log (P : ℝ)) :=
            mul_le_mul (one_le_pow₀ (by norm_num)) h1nlogP (by norm_num) hp8k.le
    have hstep : 2 ^ (8 * k) * 9 * (n : ℝ) * Real.log (P : ℝ)
        = 9 * (2 ^ (8 * k) * ((n : ℝ) * Real.log (P : ℝ))) := by ring
    rw [hstep]
    linarith
  have hcoef : (2 + 2 * ((4 : ℝ) ^ s * L)) * Pp ≤ R := by
    calc (2 + 2 * ((4 : ℝ) ^ s * L)) * Pp ≤
          (2 ^ (8 * k) * 9 * (n : ℝ) * Real.log (P : ℝ)) * Pp :=
          mul_le_mul_of_nonneg_right hkey2 hPp0
      _ = R := by rw [hR]
  have hfinal : (1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
      + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ) ≤ R := hmain.trans hcoef
  have hT0 : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
      + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ) := by
    have h1 : (0 : ℝ) ≤ (1 : ℝ) / (q : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ X⁻¹ * Real.log (q : ℝ) := by
      have h3 : (0 : ℝ) ≤ X⁻¹ := by positivity
      exact mul_nonneg h3 hlogq0
    have h3 : (0 : ℝ) ≤ (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ) := by
      have h4 : (0 : ℝ) ≤ (X ^ 2)⁻¹ := by positivity
      have h5 : (0 : ℝ) ≤ (q : ℝ) := le_trans zero_le_one hq1R
      exact mul_nonneg (mul_nonneg h4 h5) hlogq0
    linarith
  calc ∑ μ ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        ‖∑ t ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), eC (B * (t : ℝ) * (μ : ℝ))‖
      ≤ 30 * (k : ℝ) ^ 2 * X ^ 2 *
          ((1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
            + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ)) := hsum.trans hstep3
    _ ≤ 30 * (k : ℝ) ^ 2 * ((M : ℝ) + 1) ^ (2 * s) *
          ((1 : ℝ) / (q : ℝ) + X⁻¹ * Real.log (q : ℝ)
            + (X ^ 2)⁻¹ * (q : ℝ) * Real.log (q : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ hT0
        exact mul_le_mul_of_nonneg_left hX2le (by positivity)
    _ ≤ 30 * (k : ℝ) ^ 2 * ((M : ℝ) + 1) ^ (2 * s) * R :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = 2 ^ (8 * k) * (30 * (k : ℝ) ^ 2) * (9 * (n : ℝ)) * Real.log (P : ℝ) *
          ((M : ℝ) + 1) ^ (2 * s) *
          (P : ℝ) ^ (-(min (c1 / 3) (min c3 c4) * (s : ℝ))) := by
        rw [← hρ, hR, hPp]
        ring


/-- `Σ_{s=1}^n 2s = n(n+1)`. -/
theorem karW_sum_two_s (n : ℕ) : ∑ s ∈ Finset.Icc 1 n, 2 * s = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    ring

/-- The exact statement of `leaf_karW_display7`, from the pieces. -/
theorem leaf_karW_display7_of_leaves (h3 : KarLemma3) :
    ∀ c0 c1 c2 c3 c4 : ℝ, 0 < c0 → 0 < c1 → 0 < c2 → 0 < c3 → 0 < c4 →
      c0 < 1 → c1 < 1 → c2 + c4 < c1 →
      ∃ cc0 : ℝ, 0 < cc0 ∧
        ∀ (N P n : ℕ) (f : ℝ → ℝ) (T : Finset ℕ) (a k : ℕ), 0 < P → 2 ≤ n →
          karN0 c1 c2 c4 ≤ n → Real.exp (cc0 * (n : ℝ) ^ 2) ≤ P →
          KarHyp c0 c1 c2 c3 N P n f T → N ≤ a → a + karP2 c1 n P ^ 2 ≤ N + P →
          n * (n + 1) ≤ 4 * k →
          ∏ s ∈ Finset.Icc 1 n,
              ∑ μ ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * karP2 c1 n P ^ s : ℕ) : ℤ)) ((k * karP2 c1 n P ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖
            ≤ 2 ^ (8 * k ^ 2) * (30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
              (Real.log (P : ℝ)) ^ n * ((karP2 c1 n P : ℝ) + 1) ^ (n * (n + 1)) *
              (P : ℝ) ^ (-(min (c1 / 3) (min c3 c4) * (∑ s ∈ T, (s : ℝ)))) := by
  intro c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  obtain ⟨cc1, hcc1, H⟩ :=
    leaf_karW_display7_factor h3 c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 hc01 hc11 hc241
  refine ⟨max cc1 1, by positivity, ?_⟩
  intro N P n f T a k hP hn hn0 hbig hH ha haP hnk
  have hbig1 : Real.exp (cc1 * (n : ℝ) ^ 2) ≤ P :=
    le_trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      hbig
  have hlogP : (n : ℝ) ^ 2 ≤ Real.log P := by
    have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
    rw [Real.le_log_iff_exp_le hP0]
    refine le_trans (Real.exp_le_exp.2 ?_) hbig
    have : (1 : ℝ) ≤ max cc1 1 := le_max_right _ _
    nlinarith [sq_nonneg (n : ℝ)]
  have hT : T ⊆ Finset.Icc 2 n := hH.2.2.1
  set M : ℕ := karP2 c1 n P with hM
  set ρ : ℝ := min (c1 / 3) (min c3 c4) with hρ
  set A : ℝ := 2 ^ (8 * k) * (30 * (k : ℝ) ^ 2) * (9 * (n : ℝ)) * Real.log (P : ℝ) with hA
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1 : 1 ≤ k := by nlinarith
  have hA1 : 9 * (k : ℝ) ^ 2 ≤ A := by
    have h2 : (1 : ℝ) ≤ 2 ^ (8 * k) := one_le_pow₀ (by norm_num)
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hL : 1 ≤ 9 * (n : ℝ) * Real.log P := by nlinarith
    have : 30 * (k : ℝ) ^ 2 ≤ A := by
      rw [hA]
      have h0 : 0 ≤ 30 * (k : ℝ) ^ 2 := by positivity
      calc 30 * (k : ℝ) ^ 2 = 1 * (30 * (k : ℝ) ^ 2) * 1 := by ring
        _ ≤ 2 ^ (8 * k) * (30 * (k : ℝ) ^ 2) * (9 * (n : ℝ) * Real.log P) := by gcongr
        _ = _ := by ring
    nlinarith [sq_nonneg (k : ℝ)]
  set g : ℕ → ℝ := fun s => A * ((M : ℝ) + 1) ^ (2 * s) *
    (if s ∈ T then (P : ℝ) ^ (-(ρ * (s : ℝ))) else 1) with hg
  have hfac : ∀ s ∈ Finset.Icc 1 n,
      0 ≤ ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖ :=
    fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hle : ∀ s ∈ Finset.Icc 1 n,
      ∑ μ ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                ‖∑ t ∈ Finset.Icc (-((k * M ^ s : ℕ) : ℤ)) ((k * M ^ s : ℕ) : ℤ),
                  eC (iteratedDeriv s f (a : ℝ) / (s.factorial : ℝ) * (t : ℝ) * (μ : ℝ))‖
        ≤ g s := by
    intro s hs
    by_cases hsT : s ∈ T
    · have := H N P n f T a k hP hn hn0 hbig1 hH ha haP hnk s hsT
      simp only [hg, if_pos hsT]
      rw [hA]; simpa [hM, hρ, mul_assoc] using this
    · simp only [hg, if_neg hsT, mul_one]
      refine (karW_frak_trivial _ _).trans ?_
      have hb : ((2 * (k * M ^ s) + 1 : ℕ) : ℝ) ≤ 3 * (k : ℝ) * ((M : ℝ) + 1) ^ s := by
        push_cast
        have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have hMs : (M : ℝ) ^ s ≤ ((M : ℝ) + 1) ^ s := pow_le_pow_left₀ (by positivity) (by linarith) s
        have hMs1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ s := one_le_pow₀ (by linarith [M.cast_nonneg (α := ℝ)])
        nlinarith
      calc ((2 * (k * M ^ s) + 1 : ℕ) : ℝ) ^ 2 ≤ (3 * (k : ℝ) * ((M : ℝ) + 1) ^ s) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hb 2
        _ = 9 * (k : ℝ) ^ 2 * ((M : ℝ) + 1) ^ (2 * s) := by ring
        _ ≤ A * ((M : ℝ) + 1) ^ (2 * s) := by gcongr
  have hprod := Finset.prod_le_prod₀ hfac hle
  refine hprod.trans ?_
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hTI : Finset.Icc 1 n ∩ T = T := by
    apply Finset.inter_eq_right.2
    intro x hx
    have := hT hx
    simp only [Finset.mem_Icc] at this ⊢
    omega
  have hite : ∏ s ∈ Finset.Icc 1 n, (if s ∈ T then (P : ℝ) ^ (-(ρ * (s : ℝ))) else 1)
      = (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ)))) := by
    rw [Finset.prod_ite_mem, hTI, ← Real.rpow_sum_of_pos hP0, Finset.mul_sum,
      Finset.sum_neg_distrib]
  have hpowsum : ∏ s ∈ Finset.Icc 1 n, ((M : ℝ) + 1) ^ (2 * s) = ((M : ℝ) + 1) ^ (n * (n + 1)) := by
    rw [Finset.prod_pow_eq_pow_sum, karW_sum_two_s]
  have hprodg : ∏ s ∈ Finset.Icc 1 n, g s
      = A ^ n * ((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ)))) := by
    simp only [hg]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hite, hpowsum, Finset.prod_const,
      Nat.card_Icc, Nat.add_sub_cancel]
  rw [hprodg]
  have hnk' : n ≤ k := by nlinarith
  have h2 : ((2 : ℝ) ^ (8 * k)) ^ n ≤ 2 ^ (8 * k ^ 2) := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ (by norm_num)
    nlinarith
  have hAn : A ^ n = ((2 : ℝ) ^ (8 * k)) ^ n * ((30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
      (Real.log (P : ℝ)) ^ n) := by
    rw [hA]; simp only [mul_pow]; ring
  have hlog0 : 0 ≤ Real.log (P : ℝ) := le_trans (by positivity) hlogP
  have hR0 : 0 ≤ (30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n * (Real.log (P : ℝ)) ^ n := by
    positivity
  have hQ0 : 0 ≤ ((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ)))) := by
    have := Real.rpow_nonneg hP0.le (-(ρ * (∑ s ∈ T, (s : ℝ))))
    positivity
  calc A ^ n * ((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ))))
      = ((2 : ℝ) ^ (8 * k)) ^ n * ((30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
          (Real.log (P : ℝ)) ^ n) *
          (((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ))))) := by
        rw [hAn]; ring
    _ ≤ 2 ^ (8 * k ^ 2) * ((30 * (k : ℝ) ^ 2) ^ n * (9 * (n : ℝ)) ^ n *
          (Real.log (P : ℝ)) ^ n) *
          (((M : ℝ) + 1) ^ (n * (n + 1)) * (P : ℝ) ^ (-(ρ * (∑ s ∈ T, (s : ℝ))))) := by
        gcongr
    _ = _ := by ring

end LeanLab.ExceptionalSet.U1539.KaracubaSplit
