/-
Split of `lemma10_small_L_338` in LeanLab.BakerHarmanPintz1997.DecompJ381 into leaves.
P0069 page 24, proof of Lemma 10, the case L <= qT under (3.38). The sealed statement is
unchanged and is restated verbatim in `lemma10_small_L_338_split`.

The paper writes ||MNL||_1 <= ||M||_2 ||N||_4 ||L||_4, bounds ||L||_4 by Lemma 9 and the other two
norms by Lemma 1, the second applied to N^2, then counts exponents with (3.37) and (3.38).
Step 1, Hoelder with exponents 2, 4, 4 on the finite set S, PROVED here as `leaf_338_holder`.
Leaf 2, ||M||_2 << L^B (qT + M)^(1/2), Lemma 1 with (3.1). HARD.
Leaf 3, ||N||_4 << L^B (qT + N^2)^(1/4), Lemma 1 for N^2 with (3.1). HARD.
Leaf 4, ||L||_4 << L^B (qT)^(1/4) for L <= qT, from Lemma 9 through the proved
`Reflection425.interval_fourth_moment_of_lemma9` and `Reflection425.principal_polar_fourth_sum_le`,
and the count |S| << qT of a well spaced set. MEDIUM, CONDITIONAL ON the cited Lemma 9.
Leaf 5, the exponent count from T <= T1 and (3.38). MEDIUM.
Leaf 4 is reused by the split of `lemma10_small_L_339`.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BakerHarmanPintz1997.SPLIT_lemma10_small_L_338_p2_square

namespace LeanLab.BakerHarmanPintz1997
open Finset
open scoped Real

/-- A sampled norm is nonnegative. Proved, used by the assembly below. -/
theorem split338_pnorm_nonneg (P : DP) (c : Cfg) (p : ℝ) : 0 ≤ pnorm P c p :=
  Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _

/-- PROVED, formerly planned as a leaf: page 24, the Hoelder step
||MNL||_1 <= ||M||_2 ||N||_4 ||L||_4 on the finite set S, exponents 1/2 + 1/4 + 1/4 = 1,
by Cauchy Schwarz twice.
Non-vacuity: holds for every triple of Dirichlet polynomials and every configuration. -/
theorem leaf_338_holder :
  ∀ (M N P : DP) (c : Cfg), norm1prod [M, N, P] c ≤ pnorm M c 2 * pnorm N c 4 * pnorm P c 4 := by
  intro M N P c
  set a : ℝ × DirichletCharacter ℂ c.q → ℝ := fun e => ‖M.eval e.2 (half e.1)‖ with ha
  set b : ℝ × DirichletCharacter ℂ c.q → ℝ := fun e => ‖N.eval e.2 (half e.1)‖ with hb
  set d : ℝ × DirichletCharacter ℂ c.q → ℝ := fun e => ‖P.eval e.2 (half e.1)‖ with hd
  have hnorm : norm1prod [M, N, P] c = ∑ e ∈ c.S, a e * (b e * d e) := by
    simp [norm1prod, ha, hb, hd]
  have hq4 : ∀ X : ℝ, 0 ≤ X → X ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt X) := by
    intro X hX
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hX]
    norm_num
  have hpM : pnorm M c 2 = Real.sqrt (∑ e ∈ c.S, a e ^ 2) := by
    simp only [pnorm, Real.sqrt_eq_rpow, ha]
    norm_num only [Real.rpow_ofNat]
  have hpN : pnorm N c 4 = Real.sqrt (Real.sqrt (∑ e ∈ c.S, b e ^ 4)) := by
    rw [← hq4 _ (sum_nonneg fun _ _ => by positivity)]
    simp only [pnorm, hb]
    norm_num only [Real.rpow_ofNat]
  have hpP : pnorm P c 4 = Real.sqrt (Real.sqrt (∑ e ∈ c.S, d e ^ 4)) := by
    rw [← hq4 _ (sum_nonneg fun _ _ => by positivity)]
    simp only [pnorm, hd]
    norm_num only [Real.rpow_ofNat]
  have h1 := Real.sum_mul_le_sqrt_mul_sqrt c.S a (fun e => b e * d e)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt c.S (fun e => b e ^ 2) (fun e => d e ^ 2)
  have h2' : ∑ e ∈ c.S, (b e * d e) ^ 2 ≤
      Real.sqrt (∑ e ∈ c.S, b e ^ 4) * Real.sqrt (∑ e ∈ c.S, d e ^ 4) := by
    have hh : ∀ e, (b e * d e) ^ 2 = b e ^ 2 * d e ^ 2 := fun e => by ring
    have hh2 : ∀ e, (b e ^ 2) ^ 2 = b e ^ 4 := fun e => by ring
    have hh3 : ∀ e, (d e ^ 2) ^ 2 = d e ^ 4 := fun e => by ring
    simp only [hh, hh2, hh3] at h2 ⊢
    exact h2
  have h3 : Real.sqrt (∑ e ∈ c.S, (b e * d e) ^ 2) ≤
      Real.sqrt (Real.sqrt (∑ e ∈ c.S, b e ^ 4)) * Real.sqrt (Real.sqrt (∑ e ∈ c.S, d e ^ 4)) := by
    rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt h2'
  rw [hnorm, hpM, hpN, hpP, mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _))

/-- LEAF: page 24, ||M||_2 << L^B' (qT + M)^(1/2), by Lemma 1, (3.3), with (3.1) giving
G(M) << L^B''. HARD, it rests on the cited Lemma 1 and a divisor sum bound. Under (3.38)
M <= x^(0.55 + eps/8), so log M << L. If M <= 0 the support is empty and the norm is 0.
Non-vacuity: M of length x^(0.5), N of length x^(0.2), q = 1, T = x^(0.1). -/
theorem leaf_338_mean_M :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0) →
    (∀ x, ∀ c ∈ 𝒮 x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8)) →
    ∃ B' K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      pnorm (M x) c 2 ≤ K * (L x ^ B' * (c.q * c.T + max (Ml x) 0) ^ (1 / 2 : ℝ)) := by
  -- PROVED in burst-20261122 from `meanSquare_of_lemma1_P2`, CONDITIONAL ON the cited `lemma1`.
  intro ε hε hε0 A0 B c1 c2 M N Ml Nl 𝒮 hc1 hc2 hfam hcase h338
  obtain ⟨E, K, X0, hK, hb⟩ := meanSquare_of_lemma1_P2 lemma1 B c1 c2 1 hc1 hc2 le_rfl
  refine ⟨E, K, max X0 1, hK, ?_⟩
  intro x hx c hc
  have hX0 : X0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  obtain ⟨-, hget⟩ := hfam x
  have hM := hget 0 (by simp) (by simp)
  have hMx : Ml x ≤ 1 * x := by
    have h := h338 x c hc
    have ha : Ml x ≤ max (Ml x) (x ^ (0.45 : ℝ)) := le_max_left _ _
    have hb1 : 1 ≤ max (Nl x) (x ^ (0.225 : ℝ)) :=
      (Real.one_le_rpow hx1 (by norm_num)).trans (le_max_right _ _)
    have hpos : 0 ≤ max (Ml x) (x ^ (0.45 : ℝ)) :=
      (Real.rpow_nonneg (by linarith) _).trans (le_max_right _ _)
    have hprod : max (Ml x) (x ^ (0.45 : ℝ)) ≤
        max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) :=
      le_mul_of_one_le_right hpos hb1
    have he : (0.775 : ℝ) + ε / 8 ≤ 1 := by
      have : (0.775 : ℝ) = 775 / 1000 := by norm_num
      rw [this]
      linarith
    have hx775 : x ^ (0.775 + ε / 8) ≤ x := by
      calc x ^ (0.775 + ε / 8) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 he
        _ = x := Real.rpow_one x
    rw [one_mul]
    linarith
  exact hb x hX0 (Ml x) (M x) c hM.1 hM.2 (hcase x c hc).1 hMx

/-- LEAF: page 24, ||N||_4 = ||N^2||_2^(1/2) << L^B' (qT + N^2)^(1/4), by Lemma 1, (3.3), for the
polynomial N^2 of length N^2, whose coefficients satisfy (3.1) with a larger B. HARD. Under (3.38)
N <= x^(0.325 + eps/8). If N <= 0 the support is empty and the norm is 0.
Non-vacuity: as for `leaf_338_mean_M`. -/
theorem leaf_338_fourth_N :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0) →
    (∀ x, ∀ c ∈ 𝒮 x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8)) →
    ∃ B' K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      pnorm (N x) c 4 ≤ K * (L x ^ B' * (c.q * c.T + max (Nl x) 0 ^ 2) ^ (1 / 4 : ℝ)) := by
  -- PROVED in burst-20261122 from `meanSquare_of_lemma1_P2` applied to `DP.sqP2`,
  -- CONDITIONAL ON the cited `lemma1`.
  intro ε hε hε0 A0 B c1 c2 M N Ml Nl 𝒮 hc1 hc2 hfam hcase h338
  have hc2p : 0 < c2 := by linarith
  have hc12 : c1 ^ 2 < c2 ^ 2 := by nlinarith
  obtain ⟨E, K, X0, hK, hb⟩ :=
    meanSquare_of_lemma1_P2 lemma1 (1 + 2 * max B 0) (c1 ^ 2) (c2 ^ 2) 1 (by positivity) hc12 le_rfl
  refine ⟨E * (1 / 2), K ^ (1 / 2 : ℝ), max X0 1, Real.rpow_nonneg hK _, ?_⟩
  intro x hx c hc
  have hX0 : X0 ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hL0 : 0 ≤ L x := Real.log_nonneg hx1
  obtain ⟨-, hget⟩ := hfam x
  have hN := hget 1 (by simp) (by simp)
  have hstd := (hcase x c hc).1
  obtain ⟨-, hq1, -, hT2, -⟩ := hstd
  have hq1' : (1 : ℝ) ≤ c.q := by exact_mod_cast hq1
  have hqT : 0 ≤ (c.q : ℝ) * c.T := by nlinarith
  rcases le_or_gt (Nl x) 0 with hneg | hNpos
  · have hempty : (N x).supp = ∅ := by
      ext n
      simp only [Finset.notMem_empty, iff_false]
      intro hn
      have h2 : (n : ℝ) < c2 * Nl x := (hN.1 n hn).2
      have : c2 * Nl x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc2p.le hneg
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have h0 : pnorm (N x) c 4 = 0 := by
      unfold pnorm DP.eval
      simp [hempty]
    rw [h0]
    exact mul_nonneg (Real.rpow_nonneg hK _) (mul_nonneg (Real.rpow_nonneg hL0 _)
      (Real.rpow_nonneg (by positivity) _))
  · have hN2x : Nl x ^ 2 ≤ 1 * x := by
      have h := h338 x c hc
      have hp45 : 0 < x ^ (0.45 : ℝ) := Real.rpow_pos_of_pos hx0 _
      have hA : x ^ (0.45 : ℝ) * Nl x ≤ x ^ (0.775 + ε / 8) :=
        le_trans (mul_le_mul (le_max_right _ _) (le_max_left _ _) hNpos.le
          (hp45.le.trans (le_max_right _ _))) h
      have hB : (x ^ (0.45 : ℝ) * Nl x) ^ 2 ≤ (x ^ (0.775 + ε / 8)) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hp45.le hNpos.le) hA 2
      have hC : (x ^ (0.775 + ε / 8)) ^ 2 ≤ x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) * x := by
        have he : x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) * x = x ^ ((0.45 : ℝ) + 0.45 + 1) := by
          rw [Real.rpow_add hx0, Real.rpow_add hx0, Real.rpow_one]
        rw [he, sq, ← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num <;> linarith)
      have hD : x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) * Nl x ^ 2 ≤ x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) * x := by
        have : (x ^ (0.45 : ℝ) * Nl x) ^ 2 = x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) * Nl x ^ 2 := by ring
        linarith
      rw [one_mul]
      exact le_of_mul_le_mul_left hD (mul_pos hp45 hp45)
    have hsq := hb x hX0 (Nl x ^ 2) (N x).sqP2 c (sqP2_hasLen _ _ _ _ hc1 hc2p hN.1)
      (sqP2_coef _ _ _ _ _ hc1 hc2p hN.1 hN.2) (hcase x c hc).1 hN2x
    rw [max_eq_left (sq_nonneg _)] at hsq
    rw [pnorm4_eq_sqP2, max_eq_left hNpos.le]
    have hw : 0 ≤ (c.q : ℝ) * c.T + Nl x ^ 2 := by positivity
    have hp0 : 0 ≤ pnorm (N x).sqP2 c 2 :=
      Real.rpow_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
    calc pnorm (N x).sqP2 c 2 ^ (1 / 2 : ℝ)
        ≤ (K * (L x ^ E * ((c.q : ℝ) * c.T + Nl x ^ 2) ^ (1 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow hp0 hsq (by norm_num)
      _ = K ^ (1 / 2 : ℝ) * (L x ^ (E * (1 / 2)) *
            ((c.q : ℝ) * c.T + Nl x ^ 2) ^ (1 / 4 : ℝ)) := by
          rw [Real.mul_rpow hK (mul_nonneg (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hw _)),
            Real.mul_rpow (Real.rpow_nonneg hL0 _) (Real.rpow_nonneg hw _),
            ← Real.rpow_mul hL0, ← Real.rpow_mul hw]
          norm_num

/-- Port of `LeanLab.BakerHarmanPintz1997.WellSpaced.wellSpaced_card_le`, which is not in this
file's imports. Pack each character's ordinates into distinct unit intervals. -/
private theorem lfm_wsCardLe (c : Cfg) (hT : 0 ≤ c.T) (hq : 0 < c.q) (h : c.WellSpaced) :
    c.S.card ≤ Nat.totient c.q * (⌊2 * c.T⌋₊ + 1) := by
  classical
  letI : NeZero c.q := ⟨by omega⟩
  let encode : (ℝ × DirichletCharacter ℂ c.q) → (DirichletCharacter ℂ c.q × ℕ) :=
    fun e => (e.2, ⌊e.1 + c.T⌋₊)
  have hinj : Set.InjOn encode c.S := by
    intro e he f hf heq
    have hχ : e.2 = f.2 := congrArg Prod.fst heq
    have hfloor : ⌊e.1 + c.T⌋₊ = ⌊f.1 + c.T⌋₊ := congrArg Prod.snd heq
    have heT := (abs_le.mp (h e he).1)
    have hfT := (abs_le.mp (h f hf).1)
    have helo : (⌊e.1 + c.T⌋₊ : ℝ) ≤ e.1 + c.T := Nat.floor_le (by linarith)
    have hflo : (⌊f.1 + c.T⌋₊ : ℝ) ≤ f.1 + c.T := Nat.floor_le (by linarith)
    have hehi := Nat.lt_floor_add_one (e.1 + c.T)
    have hfhi := Nat.lt_floor_add_one (f.1 + c.T)
    by_contra hne
    have hsep := (h e he).2 f hf hχ hne
    rw [hfloor] at helo hehi
    have hclose : |e.1 - f.1| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hsub : c.S.image encode ⊆
      (univ : Finset (DirichletCharacter ℂ c.q)) ×ˢ range (⌊2 * c.T⌋₊ + 1) := by
    intro e he
    obtain ⟨f, hf, rfl⟩ := mem_image.mp he
    simp only [mem_product, mem_univ, true_and, mem_range]
    have hbound : ⌊f.1 + c.T⌋₊ ≤ ⌊2 * c.T⌋₊ :=
      Nat.floor_mono (by have := (abs_le.mp (h f hf).1).2; linarith)
    exact Nat.lt_succ_of_le hbound
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj, card_product, card_univ, card_range] at hcard
  have hchars : Fintype.card (DirichletCharacter ℂ c.q) = Nat.totient c.q := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ c.q
  rwa [hchars] at hcard

/-- Port of `WellSpaced.wellSpaced_card_le_real`. -/
private theorem lfm_wsCardLeReal (c : Cfg) (hT : 0 ≤ c.T) (hq : 0 < c.q) (h : c.WellSpaced) :
    (c.S.card : ℝ) ≤ (c.q : ℝ) * (2 * c.T + 1) := by
  have hcard : (c.S.card : ℝ) ≤ (Nat.totient c.q : ℝ) * (⌊2 * c.T⌋₊ + 1) := by
    exact_mod_cast lfm_wsCardLe c hT hq h
  have hphi : (Nat.totient c.q : ℝ) ≤ c.q := by exact_mod_cast Nat.totient_le c.q
  have hfloor : (⌊2 * c.T⌋₊ : ℝ) ≤ 2 * c.T := Nat.floor_le (by positivity)
  refine hcard.trans ?_
  exact mul_le_mul hphi (by linarith) (by positivity) (by positivity)

/-- The window of a `longDP` is the interval that `Ioc` describes. -/
private theorem lfm_ioo_eq (a b : ℕ) (hb : 1 ≤ b) : Ioo a b = Ioc a (b - 1) := by
  ext n
  simp only [mem_Ioo, mem_Ioc]
  omega

/-- `R` of Lemma 9 is monotone in the length. -/
private theorem lfm_R_mono {x : ℝ} {c : Cfg} (B : ℝ) (hL0 : 0 ≤ L x) (hT0 : 0 < c.T)
    {m n : ℕ} (hmn : m ≤ n) :
    c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
        (m : ℝ) ^ 2 / c.T ^ 4) + (m : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
      c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
        (n : ℝ) ^ 2 / c.T ^ 4) + (n : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
  have hδ0 : 0 ≤ (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
    apply sum_nonneg
    intro e he
    unfold delta
    split_ifs <;> positivity
  have hmnR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hsq : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmnR 2
  have hstep : (m : ℝ) ^ 2 / c.T ^ 4 ≤ (n : ℝ) ^ 2 / c.T ^ 4 :=
    div_le_div_of_nonneg_right hsq (by positivity)
  have h1 : (c.q : ℝ) ^ 2 / c.T ^ 2 + (m : ℝ) ^ 2 / c.T ^ 4 ≤
      (c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4 := by linarith
  have h2 : L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 + (m : ℝ) ^ 2 / c.T ^ 4) ≤
      L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : (m : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
      (n : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) :=
    mul_le_mul_of_nonneg_right hsq hδ0
  linarith

/-- The three terms of the cited Lemma 9 are dominated by `L^Bg` times `qT`, with
`Bg = max B 0 + 2 max A0 0 + 8`. -/
private theorem lfm_R_le (A0 c1 c2 B : ℝ) (hc1 : 0 < c1) (hc2 : c1 < c2)
    {x F : ℝ} {c : Cfg}
    (hx2 : 2 ≤ x) (hL1 : 1 ≤ L x) (hq1 : 1 ≤ c.q) (hws : c.WellSpaced) (hT2 : 2 ≤ c.T)
    (hqA : (c.q : ℝ) ≤ L x ^ A0) (hF0 : 0 < F) (hF : F ≤ (c.q : ℝ) * c.T)
    (hheight : ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1|) :
    c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
        (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
        (⌈c2 * F⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
      (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) * ((c.q : ℝ) * c.T) *
        L x ^ (max B 0 + 2 * max A0 0 + 8) := by
  classical
  have hq0 : (0 : ℝ) ≤ (c.q : ℝ) := Nat.cast_nonneg _
  have hq0' : 0 < c.q := by omega
  have hT0 : 0 < c.T := by linarith
  have hL0 : 0 < L x := by linarith
  have hT1 : (1 : ℝ) ≤ c.T := by linarith
  have hT2sq : (1 : ℝ) ≤ c.T ^ 2 := by nlinarith
  have hT4 : (1 : ℝ) ≤ c.T ^ 4 := by nlinarith
  have hQ0 : 0 ≤ (c.q : ℝ) * c.T := mul_nonneg hq0 hT0.le
  have hq1R : (1 : ℝ) ≤ (c.q : ℝ) := by exact_mod_cast hq1
  have hQ1 : 1 ≤ (c.q : ℝ) * c.T := one_le_mul_of_one_le_of_one_le hq1R hT1
  have hc2pos : 0 < c2 := lt_trans hc1 hc2
  have hc2n : (0 : ℝ) ≤ c2 + 1 := by linarith
  have hcard : (c.S.card : ℝ) ≤ (c.q : ℝ) * (2 * c.T + 1) :=
    lfm_wsCardLeReal c hT0.le hq0' hws
  have hcard3 : (c.S.card : ℝ) ≤ 3 * ((c.q : ℝ) * c.T) := by
    refine hcard.trans ?_
    have h2 : (c.q : ℝ) * (2 * c.T + 1) ≤ (c.q : ℝ) * (3 * c.T) := by
      apply mul_le_mul_of_nonneg_left _ hq0
      linarith
    calc (c.q : ℝ) * (2 * c.T + 1) ≤ (c.q : ℝ) * (3 * c.T) := h2
      _ = 3 * ((c.q : ℝ) * c.T) := by ring
  have hdelta : (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
      16 * (c.S.card : ℝ) / c.T ^ 4 :=
    Reflection425.principal_polar_fourth_sum_le c hT0 hheight
  have hdelta0 : 0 ≤ (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
    apply sum_nonneg
    intro e he
    unfold delta
    split_ifs <;> positivity
  have hqmax : (c.q : ℝ) ≤ L x ^ max A0 0 :=
    le_trans hqA (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
  have hqsq : (c.q : ℝ) ^ 2 ≤ L x ^ (2 * max A0 0) := by
    have h1 : (c.q : ℝ) ^ 2 ≤ (L x ^ max A0 0) ^ 2 := pow_le_pow_left₀ hq0 hqmax 2
    have h2 : (L x ^ max A0 0) ^ 2 = L x ^ (2 * max A0 0) := by
      rw [← Real.rpow_natCast (L x ^ max A0 0) 2, ← Real.rpow_mul hL0.le]
      congr 1
      push_cast
      ring
    rwa [h2] at h1
  -- the window length
  have hF2 : 0 < c2 * F := mul_pos hc2pos hF0
  have hbpos : 0 < ⌈c2 * F⌉₊ := Nat.ceil_pos.mpr hF2
  have hb0 : (0 : ℝ) ≤ (⌈c2 * F⌉₊ : ℝ) := Nat.cast_nonneg _
  have hbQ : (⌈c2 * F⌉₊ : ℝ) ≤ (c2 + 1) * ((c.q : ℝ) * c.T) := by
    have h1 : (⌈c2 * F⌉₊ : ℝ) ≤ c2 * F + 1 := (Nat.ceil_lt_add_one hF2.le).le
    have h2 : c2 * F ≤ c2 * ((c.q : ℝ) * c.T) := mul_le_mul_of_nonneg_left hF hc2pos.le
    have h3 : c2 * ((c.q : ℝ) * c.T) + 1 ≤ (c2 + 1) * ((c.q : ℝ) * c.T) := by
      nlinarith [hQ1]
    linarith
  have hb2 : (⌈c2 * F⌉₊ : ℝ) ^ 2 ≤ ((c2 + 1) * ((c.q : ℝ) * c.T)) ^ 2 * c.T ^ 2 := by
    have h1 : (⌈c2 * F⌉₊ : ℝ) ^ 2 ≤ ((c2 + 1) * ((c.q : ℝ) * c.T)) ^ 2 :=
      pow_le_pow_left₀ hb0 hbQ 2
    exact h1.trans (le_mul_of_one_le_right (sq_nonneg _) hT2sq)
  have hb4 : (⌈c2 * F⌉₊ : ℝ) ^ 2 ≤ (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 := by
    refine hb2.trans (le_of_eq ?_)
    ring
  have hbQ0 : (0 : ℝ) ≤ (c.q : ℝ) * c.T := hQ0
  have hbr1 : (c.q : ℝ) ^ 2 / c.T ^ 2 ≤ (c.q : ℝ) ^ 2 := div_le_self (sq_nonneg _) hT2sq
  have hbr2 : (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4 ≤ (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < c.T ^ 4)]
    exact hb4
  have hbracket : ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4) ≤
      (1 + (c2 + 1) ^ 2) * (c.q : ℝ) ^ 2 := by
    have := add_le_add hbr1 hbr2
    nlinarith [this]
  -- term bounds
  have hBle : B ≤ max B 0 + 2 * max A0 0 + 8 := by
    have := le_max_left B 0
    have := le_max_right A0 0
    linarith
  have hA0le : 4 + 2 * max A0 0 ≤ max B 0 + 2 * max A0 0 + 8 := by
    have h1 := le_max_right B 0
    linarith
  have hterm1 : c.q * c.T * L x ^ B ≤
      1 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by
    have h1 : L x ^ B ≤ L x ^ (max B 0 + 2 * max A0 0 + 8) :=
      Real.rpow_le_rpow_of_exponent_le hL1 hBle
    have := mul_le_mul_of_nonneg_left h1 hQ0
    calc c.q * c.T * L x ^ B = ((c.q : ℝ) * c.T) * L x ^ B := rfl
      _ ≤ ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8) := this
      _ = 1 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by ring
  have hterm2 : L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
      (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4) ≤
      3 * (1 + (c2 + 1) ^ 2) * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by
    have hbr0 : 0 ≤ (c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4 := by positivity
    have h1 : L x ^ 4 * (c.S.card : ℝ) ≤ L x ^ 4 * (3 * ((c.q : ℝ) * c.T)) :=
      mul_le_mul_of_nonneg_left hcard3 (by positivity)
    have h2 : L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
        (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4) ≤
        L x ^ 4 * (3 * ((c.q : ℝ) * c.T)) * ((1 + (c2 + 1) ^ 2) * (c.q : ℝ) ^ 2) := by
      exact (mul_le_mul_of_nonneg_right h1 hbr0).trans
        (mul_le_mul_of_nonneg_left hbracket (by positivity))
    refine h2.trans ?_
    have hLq : L x ^ 4 * (c.q : ℝ) ^ 2 ≤ L x ^ (max B 0 + 2 * max A0 0 + 8) := by
      have h1 : L x ^ 4 * (c.q : ℝ) ^ 2 ≤ L x ^ 4 * L x ^ (2 * max A0 0) :=
        mul_le_mul_of_nonneg_left hqsq (by positivity)
      have h2 : L x ^ 4 * L x ^ (2 * max A0 0) = L x ^ (4 + 2 * max A0 0) := by
        rw [← Real.rpow_natCast (L x) 4, ← Real.rpow_add hL0]
        norm_num
      rw [h2] at h1
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le hL1 hA0le)
    have heq : L x ^ 4 * (3 * ((c.q : ℝ) * c.T)) * ((1 + (c2 + 1) ^ 2) * (c.q : ℝ) ^ 2) =
        3 * (1 + (c2 + 1) ^ 2) * (((c.q : ℝ) * c.T) * (L x ^ 4 * (c.q : ℝ) ^ 2)) := by ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left hLq hQ0
  have hterm3 : (⌈c2 * F⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
      48 * (c2 + 1) ^ 2 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by
    have h1 : (⌈c2 * F⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
        (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (16 * (c.S.card : ℝ) / c.T ^ 4) :=
      mul_le_mul hb4 hdelta hdelta0 (by positivity)
    have h2 : 16 * (c.S.card : ℝ) / c.T ^ 4 ≤ 48 * ((c.q : ℝ) * c.T) / c.T ^ 4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [hcard3]
    have h3 : (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (16 * (c.S.card : ℝ) / c.T ^ 4) ≤
        (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (48 * ((c.q : ℝ) * c.T) / c.T ^ 4) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (48 * ((c.q : ℝ) * c.T) / c.T ^ 4) =
        48 * (c2 + 1) ^ 2 * ((c.q : ℝ) ^ 2 * ((c.q : ℝ) * c.T)) := by
      field_simp
    have hc2nn : (0 : ℝ) ≤ 48 * (c2 + 1) ^ 2 := by positivity
    have hqQ : (c.q : ℝ) ^ 2 * ((c.q : ℝ) * c.T) ≤ L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T) :=
      mul_le_mul_of_nonneg_right hqsq hQ0
    have h5 : 48 * (c2 + 1) ^ 2 * ((c.q : ℝ) ^ 2 * ((c.q : ℝ) * c.T)) ≤
        48 * (c2 + 1) ^ 2 * (L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T)) :=
      mul_le_mul_of_nonneg_left hqQ hc2nn
    have h6 : 48 * (c2 + 1) ^ 2 * (L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T)) ≤
        48 * (c2 + 1) ^ 2 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by
      have h7 : L x ^ (2 * max A0 0) ≤ L x ^ (max B 0 + 2 * max A0 0 + 8) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by
          have := le_max_left B 0
          linarith)
      have h8 : L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T) ≤
          ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8) := by
        calc L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T) ≤
              L x ^ (max B 0 + 2 * max A0 0 + 8) * ((c.q : ℝ) * c.T) :=
              mul_le_mul_of_nonneg_right h7 hQ0
          _ = ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8) := by ring
      exact mul_le_mul_of_nonneg_left h8 (by positivity)
    calc (⌈c2 * F⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)
        ≤ (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (16 * (c.S.card : ℝ) / c.T ^ 4) := h1
      _ ≤ (c2 + 1) ^ 2 * (c.q : ℝ) ^ 2 * c.T ^ 4 * (48 * ((c.q : ℝ) * c.T) / c.T ^ 4) := h3
      _ = 48 * (c2 + 1) ^ 2 * ((c.q : ℝ) ^ 2 * ((c.q : ℝ) * c.T)) := h4
      _ ≤ 48 * (c2 + 1) ^ 2 * (L x ^ (2 * max A0 0) * ((c.q : ℝ) * c.T)) := h5
      _ ≤ 48 * (c2 + 1) ^ 2 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := h6
  have hsum := add_le_add (add_le_add hterm1 hterm2) hterm3
  calc c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) * ((c.q : ℝ) ^ 2 / c.T ^ 2 +
        (⌈c2 * F⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
        (⌈c2 * F⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)
      ≤ 1 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) +
        3 * (1 + (c2 + 1) ^ 2) * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) +
        48 * (c2 + 1) ^ 2 * (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := hsum
    _ = (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) * ((c.q : ℝ) * c.T) *
        L x ^ (max B 0 + 2 * max A0 0 + 8) := by ring

/-- LEAF: page 24, ||L||_4^4 << L^B' qT when L <= qT, the paper's ||L||_4^4 << L^(3A) qT, from
Lemma 9 for the interval L, the principal height condition |t| >= T/2 and |S| << qT. MEDIUM,
CONDITIONAL ON the cited Lemma 9, through `Reflection425.interval_fourth_moment_of_lemma9` and
`Reflection425.principal_polar_fourth_sum_le`. The bound c2 qT <= x needed by Lemma 9 holds
eventually from q <= L^A0 and T <= T1.
Non-vacuity: q = 1, T = x^(0.1), L = x^(0.05) and S the principal points t = T/2 + k. -/
theorem leaf_long_fourth_moment :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 c1 c2 : ℝ) (Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, Ll x ≤ (c.q : ℝ) * c.T) →
    ∃ B' K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      pnorm (longDP c1 c2 (Ll x)) c 4 ≤ K * (L x ^ B' * (c.q * c.T) ^ (1 / 4 : ℝ)) := by
  intro ε hε hε0 A0 c1 c2 Ll 𝒮 hc1 hc2 hcase hsmall
  obtain ⟨B, K, h9⟩ := Reflection425.interval_fourth_moment_of_lemma9 lemma9
  -- eventual facts
  have hev1 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ max A0 0 ≤ x ^ (1 / 100 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (max A0 0) (by norm_num : (0:ℝ) < 1/100)).bound
      (c := 1) one_pos
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _), one_mul] at hx
    exact hx
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop, c2 * x ^ (0.46 : ℝ) + 1 ≤ x := by
    refine Filter.eventually_atTop.2 ⟨max 2 ((2 * c2 + 2) ^ (1 / 0.54 : ℝ)), ?_⟩
    intro x hx
    have hx2 : 2 ≤ x := le_trans (le_max_left _ _) hx
    have hxpos : 0 < x := by linarith
    have hbase : (0 : ℝ) ≤ 2 * c2 + 2 := by linarith
    have h1 : (2 * c2 + 2) ^ (1 / 0.54 : ℝ) ≤ x := le_trans (le_max_right _ _) hx
    have h2 : 2 * c2 + 2 ≤ x ^ (0.54 : ℝ) := by
      have h := Real.rpow_le_rpow (Real.rpow_nonneg hbase _) h1 (by norm_num : (0:ℝ) ≤ 0.54)
      rwa [← Real.rpow_mul hbase, show (1 / 0.54 : ℝ) * 0.54 = 1 by norm_num,
        Real.rpow_one] at h
    have hxsplit : x ^ (0.46 : ℝ) * x ^ (0.54 : ℝ) = x := by
      rw [← Real.rpow_add hxpos, show (0.46 : ℝ) + 0.54 = 1 by norm_num, Real.rpow_one]
    have hp46 : 0 < x ^ (0.46 : ℝ) := Real.rpow_pos_of_pos hxpos _
    have hp54 : 0 < x ^ (0.54 : ℝ) := Real.rpow_pos_of_pos hxpos _
    nlinarith [h2, hxsplit, hp46, hp54, hx2]
  have hev3 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ L x := by
    filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with x hx
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have h := (Real.le_log_iff_exp_le hxpos).2 hx
    simpa [L] using h
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.1 hev1
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.1 hev2
  obtain ⟨X3, hX3⟩ := Filter.eventually_atTop.1 hev3
  refine ⟨(max B 0 + 2 * max A0 0 + 8) / 4,
    (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ),
    max (max X1 X2) (max 2 X3), Real.rpow_nonneg (by positivity) _, ?_⟩
  intro x hx c hc
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : 2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : X3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxpos : 0 < x := by linarith
  have hL1 : 1 ≤ L x := hX3 x hx4
  have hL0 : 0 < L x := by linarith
  have hlogpow : L x ^ max A0 0 ≤ x ^ (1 / 100 : ℝ) := by
    have := hX1 x hx1
    simpa [L] using this
  have hbx2 : c2 * x ^ (0.46 : ℝ) + 1 ≤ x := hX2 x hx2
  -- the standing ranges
  have hstd : c.Std x := (hcase x c hc).1
  have hqA : (c.q : ℝ) ≤ L x ^ A0 := (hcase x c hc).2.1
  have hT1le : c.T ≤ T1 ε x := (hcase x c hc).2.2.2.1
  have hheight : ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| :=
    fun e he h1 => ((hcase x c hc).2.2.2.2 e he h1).1
  have hws : c.WellSpaced := hstd.1
  have hq1N : 1 ≤ c.q := hstd.2.1
  have hq1 : (1 : ℝ) ≤ (c.q : ℝ) := by exact_mod_cast hq1N
  have hq0 : (0 : ℝ) ≤ (c.q : ℝ) := by linarith
  have hqx : (c.q : ℝ) ≤ x := hstd.2.2.1
  have hT2 : 2 ≤ c.T := by linarith [hstd.2.2.2.1]
  have hT0 : 0 < c.T := by linarith
  have hTx : c.T ≤ x := by linarith [hstd.2.2.2.2]
  have hQ0 : 0 ≤ (c.q : ℝ) * c.T := mul_nonneg hq0 hT0.le
  -- `q T <= x^{0.46}`
  have hq100 : (c.q : ℝ) ≤ x ^ (1 / 100 : ℝ) :=
    le_trans hqA (le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)) hlogpow)
  have hTx45 : c.T ≤ x ^ (0.45 : ℝ) := by
    refine le_trans hT1le ?_
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ x)
      (by linarith : (0.45 - 2 * ε / 3 : ℝ) ≤ 0.45)
    simpa [T1] using h
  have hQ46 : (c.q : ℝ) * c.T ≤ x ^ (0.46 : ℝ) := by
    have h := mul_le_mul hq100 hTx45 hT0.le (Real.rpow_nonneg hxpos.le _)
    rwa [← Real.rpow_add hxpos, show (1 / 100 : ℝ) + 0.45 = 0.46 by norm_num] at h
  have hzero : Ll x ≤ 0 → pnorm (longDP c1 c2 (Ll x)) c 4 ≤
      (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ) *
        (L x ^ ((max B 0 + 2 * max A0 0 + 8) / 4) * ((c.q : ℝ) * c.T) ^ (1 / 4 : ℝ)) := by
    intro hFneg
    have hsupp : (longDP c1 c2 (Ll x)).supp = ∅ := by
      simp only [longDP]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      simp only [Finset.mem_Ioo] at hn
      have h1 : c1 * Ll x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc1.le hFneg
      have h2 : c2 * Ll x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hFneg
      have h3 : ⌊c1 * Ll x⌋₊ = 0 := by
        rw [Nat.floor_eq_zero]
        linarith
      have h4 : ⌈c2 * Ll x⌉₊ = 0 := by
        rw [Nat.ceil_eq_zero]
        exact h2
      rw [h3, h4] at hn
      omega
    have h0 : pnorm (longDP c1 c2 (Ll x)) c 4 = 0 := by
      unfold pnorm DP.eval
      simp [hsupp]
    rw [h0]
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hQ0 _))
  rcases lt_or_ge (Ll x) 0 with hneg | hge
  · exact hzero hneg.le
  · rcases eq_or_lt_of_le hge with hEq | hFpos
    · exact hzero (le_of_eq hEq.symm)
    · have hF : Ll x ≤ (c.q : ℝ) * c.T := hsmall x c hc
      have hF2 : 0 < c2 * Ll x := mul_pos (by linarith) hFpos
      have hb1 : 1 ≤ ⌈c2 * Ll x⌉₊ := Nat.ceil_pos.mpr hF2
      have hbx : (⌈c2 * Ll x⌉₊ : ℝ) ≤ x := by
        have h1 : (⌈c2 * Ll x⌉₊ : ℝ) ≤ c2 * Ll x + 1 := (Nat.ceil_lt_add_one hF2.le).le
        have h2 : c2 * Ll x ≤ c2 * ((c.q : ℝ) * c.T) := mul_le_mul_of_nonneg_left hF (by linarith)
        have h3 : c2 * ((c.q : ℝ) * c.T) ≤ c2 * x ^ (0.46 : ℝ) :=
          mul_le_mul_of_nonneg_left hQ46 (by linarith)
        linarith
      have hax : (⌊c1 * Ll x⌋₊ : ℝ) ≤ x := by
        have h1 : (⌊c1 * Ll x⌋₊ : ℝ) ≤ c1 * Ll x := Nat.floor_le (by positivity)
        have h2 : c1 * Ll x ≤ c2 * Ll x := by nlinarith [hc1, hc2, hFpos]
        have h3 : c2 * Ll x ≤ c2 * ((c.q : ℝ) * c.T) := mul_le_mul_of_nonneg_left hF (by linarith)
        have h4 : c2 * ((c.q : ℝ) * c.T) ≤ c2 * x ^ (0.46 : ℝ) :=
          mul_le_mul_of_nonneg_left hQ46 (by linarith)
        linarith
      have hlt : ⌊c1 * Ll x⌋₊ < ⌈c2 * Ll x⌉₊ := by
        have h1 : (⌊c1 * Ll x⌋₊ : ℝ) ≤ c1 * Ll x := Nat.floor_le (by positivity)
        have h2 : c1 * Ll x < c2 * Ll x := by nlinarith [hc1, hc2, hFpos]
        have h3 : c2 * Ll x ≤ (⌈c2 * Ll x⌉₊ : ℝ) := Nat.le_ceil _
        have h4 : (⌊c1 * Ll x⌋₊ : ℝ) < (⌈c2 * Ll x⌉₊ : ℝ) := by linarith
        exact_mod_cast h4
      have hb1le : ((⌈c2 * Ll x⌉₊ - 1 : ℕ) : ℝ) ≤ x := by
        have h1 : ((⌈c2 * Ll x⌉₊ - 1 : ℕ) : ℝ) ≤ (⌈c2 * Ll x⌉₊ : ℝ) := by
          exact_mod_cast Nat.sub_le (⌈c2 * Ll x⌉₊) 1
        linarith
      -- `R`, the right hand side of Lemma 9
      have hR0 : ∀ n : ℕ, 0 ≤ c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4) +
          (n : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
        intro n
        have h1 : 0 ≤ L x ^ B := Real.rpow_nonneg hL0.le _
        have h2 : 0 ≤ (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by
          apply sum_nonneg
          intro e he
          unfold delta
          split_ifs <;> positivity
        have h3 : 0 ≤ (c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4 := by positivity
        have h4 : 0 ≤ (c.S.card : ℝ) := Nat.cast_nonneg _
        have h5 : 0 ≤ (c.q : ℝ) * c.T * L x ^ B := by positivity
        have h6 : 0 ≤ L x ^ 4 * (c.S.card : ℝ) *
            ((c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4) := by positivity
        have h7 : 0 ≤ (n : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := by positivity
        linarith
      have hIcc : ∀ n : ℕ, (n : ℝ) ≤ x → pnorm ⟨fun _ => 1, Finset.Icc 1 n⟩ c 4 ^ 4 ≤
          |K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
            ((c.q : ℝ) ^ 2 / c.T ^ 2 + (n : ℝ) ^ 2 / c.T ^ 4) +
            (n : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)) := by
        intro n hn
        have h := h9 x hx3 0 n (Nat.zero_le n) hn c hws hq1N hqx hT2 hTx
        have hIoc0 : (⟨fun _ => 1, Finset.Ioc 0 n⟩ : DP) = ⟨fun _ => 1, Finset.Icc 1 n⟩ := by
          congr 1
        rw [hIoc0] at h
        exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self K) (hR0 n))
      -- monotonicity in the length
      have hmono_a : c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌊c1 * Ll x⌋₊ : ℝ) ^ 2 / c.T ^ 4) +
          (⌊c1 * Ll x⌋₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
          c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
          (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) :=
        lfm_R_mono B hL0.le hT0 hlt.le
      have hmono_b : c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + ((⌈c2 * Ll x⌉₊ - 1 : ℕ) : ℝ) ^ 2 / c.T ^ 4) +
          ((⌈c2 * Ll x⌉₊ - 1 : ℕ) : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
          c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
          (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) :=
        lfm_R_mono B hL0.le hT0 (Nat.sub_le _ _)
      -- the bound on `R` at the top index
      have hRb : c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
          (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
          (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) * ((c.q : ℝ) * c.T) *
            L x ^ (max B 0 + 2 * max A0 0 + 8) :=
        lfm_R_le A0 c1 c2 B hc1 hc2 hx3 hL1 hq1N hws hT2 hqA hFpos hF hheight
      have hIoT : (longDP c1 c2 (Ll x)) = (⟨fun _ => 1,
          Finset.Ioc ⌊c1 * Ll x⌋₊ (⌈c2 * Ll x⌉₊ - 1)⟩ : DP) := by
        simp only [longDP]
        rw [lfm_ioo_eq _ _ hb1]
      have hp4 : pnorm (longDP c1 c2 (Ll x)) c 4 ^ 4 ≤
          16 * |K| * ((1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) *
            ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) := by
        have hmain := Reflection425.interval_pnorm_fourth_le ⌊c1 * Ll x⌋₊
          (⌈c2 * Ll x⌉₊ - 1) (Nat.le_sub_one_of_lt hlt) c
        rw [hIoT]
        refine hmain.trans ?_
        have h2 : pnorm (⟨fun _ => 1, Finset.Icc 1 (⌈c2 * Ll x⌉₊ - 1)⟩ : DP) c 4 ^ 4 +
            pnorm (⟨fun _ => 1, Finset.Icc 1 ⌊c1 * Ll x⌋₊⟩ : DP) c 4 ^ 4 ≤
            |K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
              ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
              (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)) +
            |K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
              ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
              (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)) := by
          refine add_le_add ?_ ?_
          · exact (hIcc _ hb1le).trans (mul_le_mul_of_nonneg_left hmono_b (abs_nonneg K))
          · exact (hIcc _ hax).trans (mul_le_mul_of_nonneg_left hmono_a (abs_nonneg K))
        refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans ?_
        calc 8 * (|K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
                ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
                (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)) +
               |K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
                ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
                (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)))
            = 16 * |K| * (c.q * c.T * L x ^ B + L x ^ 4 * (c.S.card : ℝ) *
                ((c.q : ℝ) ^ 2 / c.T ^ 2 + (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 / c.T ^ 4) +
                (⌈c2 * Ll x⌉₊ : ℝ) ^ 2 * (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)) := by ring
          _ ≤ 16 * |K| * ((1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) *
                ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8)) :=
              mul_le_mul_of_nonneg_left hRb (by positivity)
      -- the fourth root
      have hp0 : 0 ≤ pnorm (longDP c1 c2 (Ll x)) c 4 :=
        Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _
      have hfin : pnorm (longDP c1 c2 (Ll x)) c 4 ≤
          (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ) *
            (L x ^ ((max B 0 + 2 * max A0 0 + 8) / 4) * ((c.q : ℝ) * c.T) ^ (1 / 4 : ℝ)) := by
        calc pnorm (longDP c1 c2 (Ll x)) c 4
            = (pnorm (longDP c1 c2 (Ll x)) c 4 ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
              norm_num
          _ ≤ (16 * |K| * ((1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) *
                ((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8))) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hp4 (by norm_num)
          _ = (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) *
                (((c.q : ℝ) * c.T) * L x ^ (max B 0 + 2 * max A0 0 + 8))) ^ (1 / 4 : ℝ) := by
              ring_nf
          _ = (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ) *
                ((((c.q : ℝ) * c.T)) ^ (1 / 4 : ℝ) *
                  (L x ^ (max B 0 + 2 * max A0 0 + 8)) ^ (1 / 4 : ℝ)) := by
              rw [Real.mul_rpow (by positivity) (mul_nonneg hQ0 (Real.rpow_nonneg hL0.le _)),
                Real.mul_rpow hQ0 (Real.rpow_nonneg hL0.le _)]
          _ = (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ) *
                ((((c.q : ℝ) * c.T)) ^ (1 / 4 : ℝ) *
                  L x ^ ((max B 0 + 2 * max A0 0 + 8) * (1 / 4 : ℝ))) := by
              rw [← Real.rpow_mul hL0.le]
          _ = (16 * |K| * (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2)) ^ (1 / 4 : ℝ) *
                (L x ^ ((max B 0 + 2 * max A0 0 + 8) / 4) * ((c.q : ℝ) * c.T) ^ (1 / 4 : ℝ)) := by
              rw [show (max B 0 + 2 * max A0 0 + 8) * (1 / 4 : ℝ) =
                (max B 0 + 2 * max A0 0 + 8) / 4 by ring]
              ring
      exact hfin

private lemma expo_A1 : (2:ℝ)^(1/2:ℝ) * 2^(1/4:ℝ) ≤ 2 := by
  have h1 : (2:ℝ)^(1/2:ℝ) * 2^(1/4:ℝ) = 2^(3/4:ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    norm_num
  rw [h1]
  calc (2:ℝ)^(3/4:ℝ) ≤ 2^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = 2 := Real.rpow_one 2

private lemma expo_prod_bound {ε A0 : ℝ} (hε : 0 < ε)
    {QQ MM NN SM SN Lx x : ℝ}
    (hx1 : 1 ≤ x) (hx0 : 0 < x) (hL0 : 0 < Lx)
    (hQ0 : 0 ≤ QQ) (hSM0 : 0 ≤ SM) (hSN0 : 0 ≤ SN)
    (hQQ : QQ ≤ Lx ^ max A0 0 * x ^ (0.45 - 2 * ε / 3))
    (hMM0 : 0 ≤ MM) (hNN0 : 0 ≤ NN)
    (hMM45 : x ^ (0.45 : ℝ) ≤ MM)
    (hNN45 : x ^ (0.45 : ℝ) ≤ NN ^ 2)
    (hMN : MM * NN ≤ x ^ (0.775 + ε / 8))
    (hSM : QQ + SM ≤ 2 * Lx ^ max A0 0 * MM)
    (hSN : QQ + SN ≤ 2 * Lx ^ max A0 0 * NN ^ 2) :
    (QQ + SM) ^ (1 / 2 : ℝ) * (QQ + SN) ^ (1 / 4 : ℝ) * QQ ^ (1 / 4 : ℝ) ≤
      2 * Lx ^ max A0 0 * x ^ (1 / 2 - 5 * ε / 48) := by
  have hLp : 0 ≤ Lx ^ max A0 0 := Real.rpow_nonneg hL0.le _
  have hSM0' : 0 ≤ QQ + SM := by linarith
  have hSN0' : 0 ≤ QQ + SN := by linarith
  have f1 : (QQ + SM) ^ (1/2:ℝ) ≤ 2^(1/2:ℝ) * Lx ^ (max A0 0 * (1/2)) * MM ^ (1/2:ℝ) := by
    have h := Real.rpow_le_rpow hSM0' hSM (by norm_num : (0:ℝ) ≤ 1/2)
    refine h.trans (le_of_eq ?_)
    rw [show 2 * Lx ^ max A0 0 * MM = 2 * (Lx ^ max A0 0 * MM) by ring]
    rw [Real.mul_rpow (by norm_num) (mul_nonneg hLp hMM0),
        Real.mul_rpow hLp hMM0, ← Real.rpow_mul hL0.le]
    ring
  have f2 : (QQ + SN) ^ (1/4:ℝ) ≤ 2^(1/4:ℝ) * Lx ^ (max A0 0 * (1/4)) * NN ^ (1/2:ℝ) := by
    have h := Real.rpow_le_rpow hSN0' hSN (by norm_num : (0:ℝ) ≤ 1/4)
    refine h.trans (le_of_eq ?_)
    rw [show 2 * Lx ^ max A0 0 * NN ^ 2 = 2 * (Lx ^ max A0 0 * NN ^ 2) by ring]
    rw [Real.mul_rpow (by norm_num) (mul_nonneg hLp (sq_nonneg NN)),
        Real.mul_rpow hLp (sq_nonneg NN), ← Real.rpow_mul hL0.le,
        ← Real.rpow_natCast NN 2, ← Real.rpow_mul hNN0]
    ring
  have f3 : QQ ^ (1/4:ℝ) ≤ Lx ^ (max A0 0 * (1/4)) * x ^ ((0.45 - 2*ε/3) * (1/4)) := by
    have h := Real.rpow_le_rpow hQ0 hQQ (by norm_num : (0:ℝ) ≤ 1/4)
    refine h.trans (le_of_eq ?_)
    rw [Real.mul_rpow hLp (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hL0.le,
      ← Real.rpow_mul hx0.le]
  have ha1 : 0 ≤ 2^(1/2:ℝ) * Lx ^ (max A0 0 * (1/2)) * MM ^ (1/2:ℝ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL0.le _))
      (Real.rpow_nonneg hMM0 _)
  have ha2 : 0 ≤ 2^(1/4:ℝ) * Lx ^ (max A0 0 * (1/4)) * NN ^ (1/2:ℝ) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hL0.le _))
      (Real.rpow_nonneg hNN0 _)
  have ha3 : 0 ≤ Lx ^ (max A0 0 * (1/4)) * x ^ ((0.45 - 2*ε/3) * (1/4)) :=
    mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hx0.le _)
  have step1 : (QQ + SM) ^ (1 / 2 : ℝ) * (QQ + SN) ^ (1 / 4 : ℝ) * QQ ^ (1 / 4 : ℝ) ≤
      (2^(1/2:ℝ) * Lx ^ (max A0 0 * (1/2)) * MM ^ (1/2:ℝ)) *
      (2^(1/4:ℝ) * Lx ^ (max A0 0 * (1/4)) * NN ^ (1/2:ℝ)) *
      (Lx ^ (max A0 0 * (1/4)) * x ^ ((0.45 - 2*ε/3) * (1/4))) :=
    mul_le_mul (mul_le_mul f1 f2 (Real.rpow_nonneg hSN0' _) ha1) f3
      (Real.rpow_nonneg hQ0 _) (mul_nonneg ha1 ha2)
  have eA : (2^(1/2:ℝ) * Lx ^ (max A0 0 * (1/2)) * MM ^ (1/2:ℝ)) *
      (2^(1/4:ℝ) * Lx ^ (max A0 0 * (1/4)) * NN ^ (1/2:ℝ)) *
      (Lx ^ (max A0 0 * (1/4)) * x ^ ((0.45 - 2*ε/3) * (1/4))) =
      (2^(1/2:ℝ) * 2^(1/4:ℝ)) * (Lx ^ (max A0 0 * (1/2)) * Lx ^ (max A0 0 * (1/4)) *
        Lx ^ (max A0 0 * (1/4))) * (MM ^ (1/2:ℝ) * NN ^ (1/2:ℝ)) *
        x ^ ((0.45 - 2*ε/3) * (1/4)) := by ring
  have e2 : Lx ^ (max A0 0 * (1/2)) * Lx ^ (max A0 0 * (1/4)) * Lx ^ (max A0 0 * (1/4))
      = Lx ^ (max A0 0) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
    congr 1
    ring
  have e3 : MM ^ (1/2:ℝ) * NN ^ (1/2:ℝ) = (MM * NN) ^ (1/2:ℝ) :=
    (Real.mul_rpow hMM0 hNN0).symm
  have e4 : (MM * NN) ^ (1/2:ℝ) ≤ x ^ ((0.775 + ε / 8) * (1/2)) := by
    have h := Real.rpow_le_rpow (mul_nonneg hMM0 hNN0) hMN (by norm_num : (0:ℝ) ≤ 1/2)
    rwa [← Real.rpow_mul hx0.le] at h
  have e5 : x ^ ((0.775 + ε / 8) * (1/2)) * x ^ ((0.45 - 2*ε/3) * (1/4))
      = x ^ (1 / 2 - 5 * ε / 48) := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hC0 : 0 ≤ (MM * NN) ^ (1/2:ℝ) := Real.rpow_nonneg (mul_nonneg hMM0 hNN0) _
  have hC'0 : 0 ≤ x ^ ((0.775 + ε / 8) * (1/2)) := Real.rpow_nonneg hx0.le _
  have hX0 : 0 ≤ x ^ ((0.45 - 2*ε/3) * (1/4)) := Real.rpow_nonneg hx0.le _
  have key : (2^(1/2:ℝ) * 2^(1/4:ℝ)) * Lx ^ max A0 0 * (MM * NN) ^ (1/2:ℝ) *
      x ^ ((0.45 - 2*ε/3) * (1/4)) ≤ 2 * Lx ^ max A0 0 * x ^ (1 / 2 - 5 * ε / 48) := by
    have hK0 : 0 ≤ Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) * x ^ ((0.45 - 2*ε/3) * (1/4))) :=
      mul_nonneg hLp (mul_nonneg hC0 hX0)
    have s1 : (2^(1/2:ℝ) * 2^(1/4:ℝ)) * (Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) *
        x ^ ((0.45 - 2*ε/3) * (1/4)))) ≤
        2 * (Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) * x ^ ((0.45 - 2*ε/3) * (1/4)))) :=
      mul_le_mul_of_nonneg_right expo_A1 hK0
    have s2 : (MM * NN) ^ (1/2:ℝ) * x ^ ((0.45 - 2*ε/3) * (1/4)) ≤
        x ^ ((0.775 + ε / 8) * (1/2)) * x ^ ((0.45 - 2*ε/3) * (1/4)) :=
      mul_le_mul_of_nonneg_right e4 hX0
    have s3 : Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) * x ^ ((0.45 - 2*ε/3) * (1/4))) ≤
        Lx ^ max A0 0 * (x ^ ((0.775 + ε / 8) * (1/2)) * x ^ ((0.45 - 2*ε/3) * (1/4))) :=
      mul_le_mul_of_nonneg_left s2 hLp
    have s4 := mul_le_mul_of_nonneg_left s3 (by norm_num : (0:ℝ) ≤ 2)
    have hfin : 2 * (Lx ^ max A0 0 * (x ^ ((0.775 + ε / 8) * (1/2)) *
        x ^ ((0.45 - 2*ε/3) * (1/4)))) = 2 * Lx ^ max A0 0 * x ^ (1 / 2 - 5 * ε / 48) := by
      rw [e5]; ring
    calc (2^(1/2:ℝ) * 2^(1/4:ℝ)) * Lx ^ max A0 0 * (MM * NN) ^ (1/2:ℝ) *
          x ^ ((0.45 - 2*ε/3) * (1/4))
        = (2^(1/2:ℝ) * 2^(1/4:ℝ)) * (Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) *
            x ^ ((0.45 - 2*ε/3) * (1/4)))) := by ring
      _ ≤ 2 * (Lx ^ max A0 0 * ((MM * NN) ^ (1/2:ℝ) * x ^ ((0.45 - 2*ε/3) * (1/4)))) := s1
      _ ≤ 2 * (Lx ^ max A0 0 * (x ^ ((0.775 + ε / 8) * (1/2)) *
            x ^ ((0.45 - 2*ε/3) * (1/4)))) := s4
      _ = 2 * Lx ^ max A0 0 * x ^ (1 / 2 - 5 * ε / 48) := hfin
  calc (QQ + SM) ^ (1 / 2 : ℝ) * (QQ + SN) ^ (1 / 4 : ℝ) * QQ ^ (1 / 4 : ℝ)
      ≤ (2^(1/2:ℝ) * Lx ^ (max A0 0 * (1/2)) * MM ^ (1/2:ℝ)) *
        (2^(1/4:ℝ) * Lx ^ (max A0 0 * (1/4)) * NN ^ (1/2:ℝ)) *
        (Lx ^ (max A0 0 * (1/4)) * x ^ ((0.45 - 2*ε/3) * (1/4))) := step1
    _ = (2^(1/2:ℝ) * 2^(1/4:ℝ)) * (Lx ^ (max A0 0 * (1/2)) * Lx ^ (max A0 0 * (1/4)) *
        Lx ^ (max A0 0 * (1/4))) * (MM ^ (1/2:ℝ) * NN ^ (1/2:ℝ)) *
        x ^ ((0.45 - 2*ε/3) * (1/4)) := eA
    _ = (2^(1/2:ℝ) * 2^(1/4:ℝ)) * Lx ^ max A0 0 * (MM * NN) ^ (1/2:ℝ) *
        x ^ ((0.45 - 2*ε/3) * (1/4)) := by rw [e2, e3]
    _ ≤ 2 * Lx ^ max A0 0 * x ^ (1 / 2 - 5 * ε / 48) := key

private lemma expo_final {B1 B2 B3 A0 A s Lx x : ℝ} (hx0 : 0 < x) (hx1 : 1 ≤ x)
    (hL0 : 0 < Lx) (hL1 : 1 ≤ Lx)
    (hlog : Lx ^ max (B1 + B2 + B3 + max A0 0 + A) 0 ≤ x ^ s) :
    Lx ^ (B1 + B2 + B3) * (2 * Lx ^ max A0 0 * x ^ (1 / 2 - s)) ≤
      2 * x ^ (1 / 2 : ℝ) / Lx ^ A := by
  set P : ℝ := B1 + B2 + B3 + max A0 0 + A with hP
  have hPle : Lx ^ P ≤ x ^ s :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left P 0)) hlog
  have h1 : Lx ^ (B1 + B2 + B3) * Lx ^ max A0 0 = Lx ^ (B1 + B2 + B3 + max A0 0) :=
    (Real.rpow_add hL0 _ _).symm
  have hPeq : Lx ^ (B1 + B2 + B3 + max A0 0) = Lx ^ P * Lx ^ (-A) := by
    rw [← Real.rpow_add hL0, show P + -A = B1 + B2 + B3 + max A0 0 by rw [hP]; ring]
  have h4 : Lx ^ (B1 + B2 + B3 + max A0 0) ≤ x ^ s * Lx ^ (-A) := by
    rw [hPeq]
    exact mul_le_mul_of_nonneg_right hPle (Real.rpow_pos_of_pos hL0 _).le
  have hxhalf : x ^ s * x ^ (1 / 2 - s) = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hx0, show s + (1 / 2 - s) = 1 / 2 by ring]
  have h5 : Lx ^ (B1 + B2 + B3 + max A0 0) * x ^ (1 / 2 - s) ≤ Lx ^ (-A) * x ^ (1 / 2 : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx0.le _)) (le_of_eq ?_)
    calc (x ^ s * Lx ^ (-A)) * x ^ (1 / 2 - s)
        = Lx ^ (-A) * (x ^ s * x ^ (1 / 2 - s)) := by ring
      _ = Lx ^ (-A) * x ^ (1 / 2 : ℝ) := by rw [hxhalf]
  have hneg : Lx ^ (-A) = (Lx ^ A)⁻¹ := Real.rpow_neg hL0.le A
  calc Lx ^ (B1 + B2 + B3) * (2 * Lx ^ max A0 0 * x ^ (1 / 2 - s))
      = 2 * (Lx ^ (B1 + B2 + B3) * Lx ^ max A0 0) * x ^ (1 / 2 - s) := by ring
    _ = 2 * Lx ^ (B1 + B2 + B3 + max A0 0) * x ^ (1 / 2 - s) := by rw [h1]
    _ = 2 * (Lx ^ (B1 + B2 + B3 + max A0 0) * x ^ (1 / 2 - s)) := by ring
    _ ≤ 2 * (Lx ^ (-A) * x ^ (1 / 2 : ℝ)) := by
        exact mul_le_mul_of_nonneg_left h5 (by norm_num)
    _ = 2 * x ^ (1 / 2 : ℝ) / Lx ^ A := by
        rw [hneg, div_eq_mul_inv]
        ring

private lemma expo_scale {B1 B2 B3 A0 A s Lx x f1 f2 f3 : ℝ}
    (hx0 : 0 < x) (hx1 : 1 ≤ x) (hL0 : 0 < Lx) (hL1 : 1 ≤ Lx)
    (hlog : Lx ^ max (B1 + B2 + B3 + max A0 0 + A) 0 ≤ x ^ s)
    (hb : f1 * f2 * f3 ≤ 2 * Lx ^ max A0 0 * x ^ (1 / 2 - s)) :
    (Lx ^ B1 * f1) * (Lx ^ B2 * f2) * (Lx ^ B3 * f3) ≤ 2 * x ^ (1 / 2 : ℝ) / Lx ^ A := by
  have hsum : Lx ^ B1 * Lx ^ B2 * Lx ^ B3 = Lx ^ (B1 + B2 + B3) := by
    rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
  calc (Lx ^ B1 * f1) * (Lx ^ B2 * f2) * (Lx ^ B3 * f3)
      = f1 * f2 * f3 * (Lx ^ B1 * Lx ^ B2 * Lx ^ B3) := by ring
    _ = f1 * f2 * f3 * Lx ^ (B1 + B2 + B3) := by rw [hsum]
    _ ≤ (2 * Lx ^ max A0 0 * x ^ (1 / 2 - s)) * Lx ^ (B1 + B2 + B3) :=
        mul_le_mul_of_nonneg_right hb (Real.rpow_nonneg hL0.le _)
    _ = Lx ^ (B1 + B2 + B3) * (2 * Lx ^ max A0 0 * x ^ (1 / 2 - s)) := by ring
    _ ≤ 2 * x ^ (1 / 2 : ℝ) / Lx ^ A := expo_final hx0 hx1 hL0 hL1 hlog

/-- LEAF: page 24, the exponent count under (3.38). MEDIUM.
(qT + M)^(1/2) (qT + N^2)^(1/4) << L^c max(M, x^0.45)^(1/2) max(N, x^0.225)^(1/2)
<= L^c x^(0.3875 + eps/16) by (3.38), and (qT)^(1/4) <= L^c x^(0.1125 - eps/6) by T <= T1, so
the product is at most L^c x^(1/2 - 5 eps/48), which beats x^(1/2) / L^A.
Non-vacuity: Ml = x^(0.5), Nl = x^(0.2), q = 1, T = x^(0.1) satisfy (3.38) and T <= T1. -/
theorem leaf_338_exponent :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 : ℝ) (Ml Nl : ℝ → ℝ) (𝒮 : ℝ → Set Cfg),
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ c.T ≤ T1 ε x) →
    (∀ x, ∀ c ∈ 𝒮 x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8)) →
    ∀ B1 B2 B3 A : ℝ, 0 < A → ∃ C X0 : ℝ, 0 ≤ C ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      (L x ^ B1 * (c.q * c.T + max (Ml x) 0) ^ (1 / 2 : ℝ)) *
        (L x ^ B2 * (c.q * c.T + max (Nl x) 0 ^ 2) ^ (1 / 4 : ℝ)) *
        (L x ^ B3 * (c.q * c.T) ^ (1 / 4 : ℝ)) ≤ C * x ^ (1 / 2 : ℝ) / L x ^ A := by
  intro ε hε hε0 A0 Ml Nl 𝒮 hcase h338 B1 B2 B3 A hA
  have hs : 0 < 5 * ε / 48 := by linarith
  have hlo : Asymptotics.IsLittleO Filter.atTop
      (fun x : ℝ => Real.log x ^ max (B1 + B2 + B3 + max A0 0 + A) 0)
      (fun x : ℝ => x ^ (5 * ε / 48)) :=
    isLittleO_log_rpow_rpow_atTop _ hs
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x ^ max (B1 + B2 + B3 + max A0 0 + A) 0 ≤ x ^ (5 * ε / 48) := by
    have h := hlo.bound (c := 1) one_pos
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ x) _), one_mul] at hx
    exact hx
  obtain ⟨Xlog, hXlog⟩ := Filter.eventually_atTop.1 hev
  refine ⟨2, max Xlog (max 1 (Real.exp 1)), by norm_num, ?_⟩
  intro x hx c hc
  have hX0 : Xlog ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x :=
    le_trans (le_trans (le_max_left 1 (Real.exp 1)) (le_max_right Xlog (max 1 (Real.exp 1)))) hx
  have hxe : Real.exp 1 ≤ x :=
    le_trans (le_trans (le_max_right 1 (Real.exp 1)) (le_max_right Xlog (max 1 (Real.exp 1)))) hx
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log x ^ max (B1 + B2 + B3 + max A0 0 + A) 0 ≤ x ^ (5 * ε / 48) :=
    hXlog x hX0
  have hL1 : 1 ≤ L x := by
    have h := (Real.le_log_iff_exp_le hx0).2 hxe
    simpa [L] using h
  have hL0 : 0 < L x := by linarith
  have hLnn : 0 ≤ L x := hL0.le
  -- standing ranges
  have hstd := (hcase x c hc).1
  have hqA : (c.q : ℝ) ≤ L x ^ A0 := (hcase x c hc).2.1
  have hTa : c.T ≤ x ^ (0.45 - 2 * ε / 3) := by
    have h := (hcase x c hc).2.2
    simpa [T1] using h
  have hq1 : (1 : ℝ) ≤ (c.q : ℝ) := by
    have h := hstd.2.1
    exact_mod_cast h
  have hq0 : (0 : ℝ) ≤ (c.q : ℝ) := Nat.cast_nonneg _
  have hT2 : 2 < c.T := hstd.2.2.2.1
  have hT0 : 0 < c.T := by linarith
  have hTnn : 0 ≤ c.T := hT0.le
  have hQ0 : 0 ≤ (c.q : ℝ) * c.T := mul_nonneg hq0 hTnn
  -- bound on qT
  have hQA : (c.q : ℝ) * c.T ≤ L x ^ A0 * x ^ (0.45 - 2 * ε / 3) :=
    mul_le_mul hqA hTa hTnn (Real.rpow_nonneg hLnn A0)
  have hQQ : (c.q : ℝ) * c.T ≤ L x ^ max A0 0 * x ^ (0.45 - 2 * ε / 3) := by
    have h1 : L x ^ A0 ≤ L x ^ max A0 0 :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx0.le (0.45 - 2 * ε / 3))
    linarith
  -- the two lengths
  have hp45 : 0 < x ^ (0.45 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hp225 : 0 < x ^ (0.225 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hMM0 : 0 ≤ max (Ml x) (x ^ (0.45 : ℝ)) := le_trans hp45.le (le_max_right _ _)
  have hNN0 : 0 ≤ max (Nl x) (x ^ (0.225 : ℝ)) := le_trans hp225.le (le_max_right _ _)
  have hMM45 : x ^ (0.45 : ℝ) ≤ max (Ml x) (x ^ (0.45 : ℝ)) := le_max_right _ _
  have hsq45 : (x ^ (0.225 : ℝ)) ^ 2 = x ^ (0.45 : ℝ) := by
    rw [← Real.rpow_natCast (x ^ (0.225 : ℝ)) 2, ← Real.rpow_mul hx0.le]
    norm_num
  have hNN45 : x ^ (0.45 : ℝ) ≤ (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by
    rw [← hsq45]
    exact pow_le_pow_left₀ hp225.le (le_max_right _ _) 2
  have hMN : max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8) :=
    h338 x c hc
  -- the (3.38) consequence for the two maxima
  have hxshift : x ^ (0.45 - 2 * ε / 3) ≤ max (Ml x) (x ^ (0.45 : ℝ)) :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) hMM45
  have hQQM : (c.q : ℝ) * c.T ≤ L x ^ max A0 0 * max (Ml x) (x ^ (0.45 : ℝ)) :=
    le_trans hQQ (mul_le_mul_of_nonneg_left hxshift (Real.rpow_nonneg hLnn _))
  have hSM : (c.q : ℝ) * c.T + max (Ml x) 0 ≤
      2 * L x ^ max A0 0 * max (Ml x) (x ^ (0.45 : ℝ)) := by
    have hmaxM : max (Ml x) 0 ≤ max (Ml x) (x ^ (0.45 : ℝ)) :=
      max_le (le_max_left _ _) hMM0
    have hLm1 : 1 ≤ L x ^ max A0 0 := Real.one_le_rpow hL1 (le_max_right _ _)
    calc (c.q : ℝ) * c.T + max (Ml x) 0
        ≤ L x ^ max A0 0 * max (Ml x) (x ^ (0.45 : ℝ)) + max (Ml x) (x ^ (0.45 : ℝ)) := by
          linarith
      _ = (L x ^ max A0 0 + 1) * max (Ml x) (x ^ (0.45 : ℝ)) := by ring
      _ ≤ (2 * L x ^ max A0 0) * max (Ml x) (x ^ (0.45 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ hMM0
          linarith
      _ = 2 * L x ^ max A0 0 * max (Ml x) (x ^ (0.45 : ℝ)) := by ring
  have hQQN : (c.q : ℝ) * c.T ≤ L x ^ max A0 0 * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by
    have h1 : x ^ (0.45 - 2 * ε / 3) ≤ x ^ (0.45 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have h2 : x ^ (0.45 : ℝ) ≤ (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := hNN45
    exact le_trans hQQ (mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.rpow_nonneg hLnn _))
  have hSN : (c.q : ℝ) * c.T + max (Nl x) 0 ^ 2 ≤
      2 * L x ^ max A0 0 * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by
    have hmaxN : max (Nl x) 0 ^ 2 ≤ (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (le_max_right _ _) (max_le (le_max_left _ _) hNN0) 2
    have hLm1 : 1 ≤ L x ^ max A0 0 := Real.one_le_rpow hL1 (le_max_right _ _)
    calc (c.q : ℝ) * c.T + max (Nl x) 0 ^ 2
        ≤ L x ^ max A0 0 * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 +
            (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by linarith
      _ = (L x ^ max A0 0 + 1) * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by ring
      _ ≤ (2 * L x ^ max A0 0) * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          linarith
      _ = 2 * L x ^ max A0 0 * (max (Nl x) (x ^ (0.225 : ℝ))) ^ 2 := by ring
  -- the product bound
  have hprov := expo_prod_bound (ε := ε) (A0 := A0) (QQ := (c.q : ℝ) * c.T)
    (MM := max (Ml x) (x ^ (0.45 : ℝ))) (NN := max (Nl x) (x ^ (0.225 : ℝ)))
    (SM := max (Ml x) 0) (SN := max (Nl x) 0 ^ 2) (Lx := L x) (x := x)
    hε hx1 hx0 hL0 hQ0 (le_max_right _ _) (sq_nonneg _) hQQ hMM0 hNN0 hMM45 hNN45 hMN hSM hSN
  exact expo_scale hx0 hx1 hL0 hL1 hlogx hprov

/-- `lemma10_small_L_338`, verbatim. CONDITIONAL ON `leaf_338_mean_M`, `leaf_338_fourth_N`,
`leaf_long_fourth_moment` and `leaf_338_exponent`; `leaf_338_holder` is proved. -/
theorem lemma10_small_L_338_split :
  ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ ε : ℝ, 0 < ε → ε < ε0 →
  ∀ (A0 B c1 c2 : ℝ) (M N : ℝ → DP) (Ml Nl Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    FamOK (fun x => [M x, N x]) [Ml, Nl] B c1 c2 →
    (∀ x, Ml x * Nl x * Ll x = x) →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, max (Ml x) (x ^ (0.45 : ℝ)) * max (Nl x) (x ^ (0.225 : ℝ)) ≤ x ^ (0.775 + ε / 8)) →
    (∀ x, ∀ c ∈ 𝒮 x, Ll x ≤ (c.q : ℝ) * c.T) →
    Concl39 (fun x => [M x, N x, (⟨fun _ => 1, Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP)]) 𝒮 := by
  refine ⟨1 / 100, by norm_num, ?_⟩
  intro ε hε hε0 A0 B c1 c2 M N Ml Nl Ll 𝒮 hc1 hc2 hfam hprod hcase h338 hsmall A hA
  have hcase2 : ∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 :=
    fun x c hc => ⟨(hcase x c hc).1, (hcase x c hc).2.1⟩
  obtain ⟨B1, K1, X1, hK1, hM⟩ :=
    leaf_338_mean_M ε hε hε0 A0 B c1 c2 M N Ml Nl 𝒮 hc1 hc2 hfam hcase2 h338
  obtain ⟨B2, K2, X2, hK2, hN⟩ :=
    leaf_338_fourth_N ε hε hε0 A0 B c1 c2 M N Ml Nl 𝒮 hc1 hc2 hfam hcase2 h338
  obtain ⟨B3, K3, X3, hK3, hP⟩ :=
    leaf_long_fourth_moment ε hε hε0 A0 c1 c2 Ll 𝒮 hc1 hc2 hcase hsmall
  obtain ⟨C, X4, hC, hexp⟩ := leaf_338_exponent ε hε hε0 A0 Ml Nl 𝒮
    (fun x c hc => ⟨(hcase x c hc).1, (hcase x c hc).2.1, (hcase x c hc).2.2.2.1⟩) h338
    B1 B2 B3 A hA
  refine ⟨K1 * K2 * K3 * C, max (max X1 X2) (max X3 X4), ?_⟩
  intro x hx c hc
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : X3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : X4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have h1 := hM x hx1 c hc
  have h2 := hN x hx2 c hc
  have h3 := hP x hx3 c hc
  have h4 := hexp x hx4 c hc
  have hpM := split338_pnorm_nonneg (M x) c 2
  have hpN := split338_pnorm_nonneg (N x) c 4
  have hpP := split338_pnorm_nonneg (longDP c1 c2 (Ll x)) c 4
  have hb1 : 0 ≤ K1 * (L x ^ B1 * (c.q * c.T + max (Ml x) 0) ^ (1 / 2 : ℝ)) := hpM.trans h1
  have hb2 : 0 ≤ K2 * (L x ^ B2 * (c.q * c.T + max (Nl x) 0 ^ 2) ^ (1 / 4 : ℝ)) := hpN.trans h2
  show norm1prod [M x, N x, longDP c1 c2 (Ll x)] c ≤ K1 * K2 * K3 * C * x ^ (1 / 2 : ℝ) / L x ^ A
  calc norm1prod [M x, N x, longDP c1 c2 (Ll x)] c
      ≤ pnorm (M x) c 2 * pnorm (N x) c 4 * pnorm (longDP c1 c2 (Ll x)) c 4 :=
        leaf_338_holder _ _ _ c
    _ ≤ K1 * (L x ^ B1 * (c.q * c.T + max (Ml x) 0) ^ (1 / 2 : ℝ)) *
          (K2 * (L x ^ B2 * (c.q * c.T + max (Nl x) 0 ^ 2) ^ (1 / 4 : ℝ))) *
          (K3 * (L x ^ B3 * (c.q * c.T) ^ (1 / 4 : ℝ))) :=
        mul_le_mul (mul_le_mul h1 h2 hpN hb1) h3 hpP (mul_nonneg hb1 hb2)
    _ = K1 * K2 * K3 * ((L x ^ B1 * (c.q * c.T + max (Ml x) 0) ^ (1 / 2 : ℝ)) *
          (L x ^ B2 * (c.q * c.T + max (Nl x) 0 ^ 2) ^ (1 / 4 : ℝ)) *
          (L x ^ B3 * (c.q * c.T) ^ (1 / 4 : ℝ))) := by ring
    _ ≤ K1 * K2 * K3 * (C * x ^ (1 / 2 : ℝ) / L x ^ A) :=
        mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg hK1 hK2) hK3)
    _ = K1 * K2 * K3 * C * x ^ (1 / 2 : ℝ) / L x ^ A := by ring

#print axioms split338_pnorm_nonneg
#print axioms leaf_338_holder
#print axioms leaf_338_mean_M
#print axioms leaf_338_fourth_N
#print axioms lemma10_small_L_338_split

end LeanLab.BakerHarmanPintz1997
