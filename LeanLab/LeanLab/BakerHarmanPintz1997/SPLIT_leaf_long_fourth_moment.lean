/-
Split of `leaf_long_fourth_moment` in LeanLab.BakerHarmanPintz1997.SPLIT_lemma10_small_L_338.
P0069 page 24, ||L||_4^4 << L^(3A) qT for L <= qT, from Lemma 9.
Leaf 1, the fourth power bound, CONDITIONAL ON Lemma 9. MEDIUM.
The assembly takes the fourth root, PROVED here from the leaf.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.BakerHarmanPintz1997.SPLIT_lemma10_small_L_338

namespace LeanLab.BakerHarmanPintz1997
open Finset
open scoped Real

set_option maxHeartbeats 2000000

/-- The elementary packing bound for a well spaced set, `Nat` form. -/
private theorem lfm_wellSpaced_card_le (c : Cfg) (hT : 0 ≤ c.T) (hq : 0 < c.q)
    (h : c.WellSpaced) :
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

/-- The packing bound in real form: `|S| ≤ q (2T + 1)`. -/
private theorem lfm_wellSpaced_card_le_real (c : Cfg) (hT : 0 ≤ c.T) (hq : 0 < c.q)
    (h : c.WellSpaced) :
    (c.S.card : ℝ) ≤ (c.q : ℝ) * (2 * c.T + 1) := by
  have hcard : (c.S.card : ℝ) ≤ (Nat.totient c.q : ℝ) * (⌊2 * c.T⌋₊ + 1) := by
    exact_mod_cast lfm_wellSpaced_card_le c hT hq h
  have hphi : (Nat.totient c.q : ℝ) ≤ c.q := by exact_mod_cast Nat.totient_le c.q
  have hfloor : (⌊2 * c.T⌋₊ : ℝ) ≤ 2 * c.T := Nat.floor_le (by positivity)
  refine hcard.trans ?_
  exact mul_le_mul hphi (by linarith) (by positivity) (by positivity)

/-- `Ioo a b` is an interval `Ioc a (b-1)` when it is nonempty. -/
private theorem lfm_Ioo_eq_Ioc (a b : ℕ) (h : a < b) : Finset.Ioo a b = Finset.Ioc a (b - 1) := by
  ext n
  simp only [Finset.mem_Ioo, Finset.mem_Ioc]
  omega

/-- A Dirichlet polynomial with empty support has vanishing norm. -/
private theorem lfm_pnorm_four_empty {P : DP} {c : Cfg} (h : P.supp = ∅) :
    pnorm P c 4 = 0 := by
  unfold pnorm DP.eval
  simp [h]

/-- Monotonicity of the right hand side of Lemma 9 in the truncation. -/
private theorem lfm_R_mono {B : ℝ} {Lx q T card S n m : ℝ}
    (hcard : 0 ≤ card) (hS : 0 ≤ S) (hn : 0 ≤ n) (hnm : n ≤ m) :
    q * T * Lx ^ B + Lx ^ 4 * card * (q ^ 2 / T ^ 2 + n ^ 2 / T ^ 4) + n ^ 2 * S ≤
      q * T * Lx ^ B + Lx ^ 4 * card * (q ^ 2 / T ^ 2 + m ^ 2 / T ^ 4) + m ^ 2 * S := by
  have hnm2 : n ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hn hnm 2
  have hd : n ^ 2 / T ^ 4 ≤ m ^ 2 / T ^ 4 :=
    div_le_div_of_nonneg_right hnm2 (by positivity)
  have h1 : q ^ 2 / T ^ 2 + n ^ 2 / T ^ 4 ≤ q ^ 2 / T ^ 2 + m ^ 2 / T ^ 4 := by linarith
  have h2 : Lx ^ 4 * card * (q ^ 2 / T ^ 2 + n ^ 2 / T ^ 4) ≤
      Lx ^ 4 * card * (q ^ 2 / T ^ 2 + m ^ 2 / T ^ 4) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : n ^ 2 * S ≤ m ^ 2 * S := mul_le_mul_of_nonneg_right hnm2 hS
  linarith

/-- The exponent count: the Lemma 9 right hand side is `≪ 𝓛^B qT`. -/
private theorem lfm_arith_core {B0 A0 c2 Lx q T N card S : ℝ}
    (hL1 : 1 ≤ Lx) (hT2 : 2 ≤ T) (hq1 : 1 ≤ q) (hqL : q ≤ Lx ^ A0)
    (hcard : card ≤ q * (2 * T + 1)) (hcard0 : 0 ≤ card)
    (hN0 : 0 ≤ N) (hN : N ≤ (c2 + 1) * (q * T))
    (hS : S ≤ 16 * card / T ^ 4) (hS0 : 0 ≤ S) :
    q * T * Lx ^ B0 + Lx ^ 4 * card * (q ^ 2 / T ^ 2 + N ^ 2 / T ^ 4) + N ^ 2 * S ≤
      (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) *
        (Lx ^ (max B0 0 + 4 + 2 * max A0 0) * (q * T)) := by
  have hL0 : (0 : ℝ) < Lx := by linarith
  have hLnn : 0 ≤ Lx := hL0.le
  have hT0 : (0 : ℝ) < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hM0 : 0 ≤ max A0 0 := le_max_right _ _
  -- the bound on `q`
  have hqM : q ≤ Lx ^ max A0 0 :=
    le_trans hqL (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
  have hq2 : q ^ 2 ≤ Lx ^ (2 * max A0 0) := by
    have h := pow_le_pow_left₀ hq0.le hqM 2
    have h2 : (Lx ^ max A0 0) ^ 2 = Lx ^ (2 * max A0 0) := by
      rw [← Real.rpow_natCast (Lx ^ max A0 0) 2, ← Real.rpow_mul hLnn]
      ring_nf
    calc q ^ 2 ≤ (Lx ^ max A0 0) ^ 2 := h
      _ = Lx ^ (2 * max A0 0) := h2
  -- `card` bounds
  have hcard3 : card ≤ 3 * (q * T) := by
    have h2T : 2 * T + 1 ≤ 3 * T := by linarith
    have := mul_le_mul_of_nonneg_left h2T hq0.le
    calc card ≤ q * (2 * T + 1) := hcard
      _ ≤ q * (3 * T) := this
      _ = 3 * (q * T) := by ring
  -- monotone powers of `Lx`
  have hB0le : Lx ^ B0 ≤ Lx ^ (max B0 0 + 4 + 2 * max A0 0) :=
    Real.rpow_le_rpow_of_exponent_le hL1
      (by linarith [le_max_left B0 0, le_max_right A0 0, le_max_right B0 0])
  have hB4 : Lx ^ (4 + 2 * max A0 0) ≤ Lx ^ (max B0 0 + 4 + 2 * max A0 0) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_max_left B0 0, le_max_right A0 0, le_max_right B0 0])
  have hB2M : Lx ^ (2 * max A0 0) ≤ Lx ^ (max B0 0 + 4 + 2 * max A0 0) :=
    Real.rpow_le_rpow_of_exponent_le hL1
      (by linarith [le_max_left B0 0, le_max_right A0 0, le_max_right B0 0])
  have h4M : Lx ^ 4 * Lx ^ (2 * max A0 0) = Lx ^ ((4 : ℝ) + 2 * max A0 0) := by
    rw [← Real.rpow_natCast Lx 4, ← Real.rpow_add hL0]
    norm_num
  -- piece 1
  have h1 : q * T * Lx ^ B0 ≤ Lx ^ (max B0 0 + 4 + 2 * max A0 0) * (q * T) := by
    calc q * T * Lx ^ B0 = Lx ^ B0 * (q * T) := by ring
      _ ≤ Lx ^ (max B0 0 + 4 + 2 * max A0 0) * (q * T) :=
        mul_le_mul_of_nonneg_right hB0le (by positivity)
  -- piece 2
  have hq2T : q ^ 2 / T ^ 2 ≤ Lx ^ (2 * max A0 0) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < T ^ 2)]
    calc q ^ 2 ≤ Lx ^ (2 * max A0 0) := hq2
      _ = Lx ^ (2 * max A0 0) * 1 := by ring
      _ ≤ Lx ^ (2 * max A0 0) * T ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (Real.rpow_nonneg hLnn _)
  have hN2 : N ^ 2 ≤ (c2 + 1) ^ 2 * (q * T) ^ 2 := by
    calc N ^ 2 ≤ ((c2 + 1) * (q * T)) ^ 2 := pow_le_pow_left₀ hN0 hN 2
      _ = (c2 + 1) ^ 2 * (q * T) ^ 2 := by ring
  have hNT : N ^ 2 / T ^ 4 ≤ (c2 + 1) ^ 2 * Lx ^ (2 * max A0 0) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < T ^ 4)]
    have hTsq : (1 : ℝ) ≤ T ^ 2 := by nlinarith
    have hT24 : T ^ 2 ≤ T ^ 4 := by
      have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ T ^ 2) hTsq
      simpa [pow_succ, mul_comm, mul_assoc] using this
    calc N ^ 2 ≤ (c2 + 1) ^ 2 * (q * T) ^ 2 := hN2
      _ = (c2 + 1) ^ 2 * q ^ 2 * T ^ 2 := by ring
      _ ≤ (c2 + 1) ^ 2 * Lx ^ (2 * max A0 0) * T ^ 2 := by gcongr
      _ ≤ (c2 + 1) ^ 2 * Lx ^ (2 * max A0 0) * T ^ 4 := by
        apply mul_le_mul_of_nonneg_left hT24
        positivity
  have hsum2 : q ^ 2 / T ^ 2 + N ^ 2 / T ^ 4 ≤
      (1 + (c2 + 1) ^ 2) * Lx ^ (2 * max A0 0) := by linarith
  have h2 : Lx ^ 4 * card * (q ^ 2 / T ^ 2 + N ^ 2 / T ^ 4) ≤
      (3 * (1 + (c2 + 1) ^ 2)) * (Lx ^ (max B0 0 + 4 + 2 * max A0 0) * (q * T)) := by
    have hs1 : Lx ^ 4 * card ≤ Lx ^ 4 * (3 * (q * T)) :=
      mul_le_mul_of_nonneg_left hcard3 (by positivity)
    have hs2 : Lx ^ 4 * card * (q ^ 2 / T ^ 2 + N ^ 2 / T ^ 4) ≤
        (Lx ^ 4 * (3 * (q * T))) * ((1 + (c2 + 1) ^ 2) * Lx ^ (2 * max A0 0)) :=
      mul_le_mul hs1 hsum2 (by positivity) (by positivity)
    have heq : (Lx ^ 4 * (3 * (q * T))) * ((1 + (c2 + 1) ^ 2) * Lx ^ (2 * max A0 0))
        = (3 * (1 + (c2 + 1) ^ 2)) * (Lx ^ (4 + 2 * max A0 0) * (q * T)) := by
      rw [← h4M]; ring
    refine hs2.trans (le_of_eq heq) |>.trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hB4 (by positivity)) (by positivity)
  -- piece 3
  have hS3 : S ≤ 48 * q / T ^ 3 := by
    have hstep : 16 * card / T ^ 4 ≤ 16 * (3 * (q * T)) / T ^ 4 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have heq : 16 * (3 * (q * T)) / T ^ 4 = 48 * q / T ^ 3 := by
      field_simp
      ring
    linarith
  have h3 : N ^ 2 * S ≤ (48 * (c2 + 1) ^ 2) * (Lx ^ (max B0 0 + 4 + 2 * max A0 0) * (q * T)) := by
    have hstep : N ^ 2 * S ≤ ((c2 + 1) ^ 2 * (q * T) ^ 2) * (48 * q / T ^ 3) :=
      mul_le_mul hN2 hS3 hS0 (by positivity)
    have heq : ((c2 + 1) ^ 2 * (q * T) ^ 2) * (48 * q / T ^ 3)
        = 48 * (c2 + 1) ^ 2 * (q * T) * (q ^ 2 / T ^ 2) := by
      field_simp
    refine hstep.trans (le_of_eq heq) |>.trans ?_
    have hfac : 0 ≤ 48 * (c2 + 1) ^ 2 * (q * T) := by positivity
    calc 48 * (c2 + 1) ^ 2 * (q * T) * (q ^ 2 / T ^ 2)
        ≤ 48 * (c2 + 1) ^ 2 * (q * T) * Lx ^ (max B0 0 + 4 + 2 * max A0 0) :=
          mul_le_mul_of_nonneg_left (le_trans hq2T hB2M) hfac
      _ = (48 * (c2 + 1) ^ 2) * (Lx ^ (max B0 0 + 4 + 2 * max A0 0) * (q * T)) := by ring
  linarith

/-- LEAF: page 24, ||L||_4^4 << L^B qT for the interval L <= qT, from Lemma 9 via
`Reflection425.interval_fourth_moment_of_lemma9`, `principal_polar_fourth_sum_le` and
|S| <= q (2T + 1) for a well spaced set. MEDIUM, CONDITIONAL ON Lemma 9 as hypothesis.
Non-vacuity: q = 1, T = x^(0.1), L = x^(0.05), S the points t = T/2 + k. -/
theorem leaf_lfm_fourth_power (h9 : Lemma9) :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 c1 c2 : ℝ) (Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, Ll x ≤ (c.q : ℝ) * c.T) →
    ∃ B K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      pnorm (longDP c1 c2 (Ll x)) c 4 ^ 4 ≤ K * (L x ^ B * (c.q * c.T)) := by
  intro ε hε hε0 A0 c1 c2 Ll 𝒮 hc1 hc2 hcase hsmall
  obtain ⟨B0, K0, h9b⟩ := Reflection425.interval_fourth_moment_of_lemma9 h9
  -- the eventual bound `𝓛^A0 ≪ x^{1/20}`
  have hlo : Asymptotics.IsLittleO Filter.atTop
      (fun x : ℝ => Real.log x ^ max A0 0) (fun x : ℝ => x ^ (1 / 20 : ℝ)) :=
    isLittleO_log_rpow_rpow_atTop _ (by norm_num)
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x ^ max A0 0 ≤ x ^ (1 / 20 : ℝ) := by
    have h := hlo.bound (c := 1) one_pos
    filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1) _),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ x) _), one_mul] at hx
    exact hx
  obtain ⟨Xlog, hXlog⟩ := Filter.eventually_atTop.1 hev
  refine ⟨max B0 0 + 4 + 2 * max A0 0,
    (1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) * |K0|,
    max Xlog (max (Real.exp 1) (max 2 (max ((2 * c2) ^ 2) 1))),
    mul_nonneg (by positivity) (abs_nonneg K0), ?_⟩
  intro x hx c hc
  -- remove the thresholds
  have hXlogx : Xlog ≤ x := le_trans (le_max_left _ _) hx
  have hXa : Real.exp 1 ≤ x :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hx)
  have hX2 : 2 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) hx)
  have hXsq : (2 * c2) ^ 2 ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) hx)
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_max_right _ _))) (le_trans (le_max_right _ _) hx)
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ L x := by
    have h := (Real.le_log_iff_exp_le hx0).2 hXa
    simpa [L] using h
  have hL0 : 0 < L x := by linarith
  have hLlog : L x ^ max A0 0 ≤ x ^ (1 / 20 : ℝ) := by
    have h := hXlog x hXlogx
    simpa [L] using h
  -- unpack the standing ranges
  have hstd : c.Std x := (hcase x c hc).1
  obtain ⟨hws, hq1, hqx, hT2, hTx4⟩ := hstd
  have hq1r : (1 : ℝ) ≤ (c.q : ℝ) := by exact_mod_cast hq1
  have hqpos : 0 < c.q := hq1
  have hTan : 0 ≤ c.T := by linarith
  have hTpos : 0 < c.T := by linarith
  have hT2r : (2 : ℝ) ≤ c.T := by linarith
  have hTle : c.T ≤ x := by linarith
  have hqA : (c.q : ℝ) ≤ L x ^ A0 := (hcase x c hc).2.1
  have hTb : c.T ≤ x ^ (0.45 - 2 * ε / 3) := by
    have h := (hcase x c hc).2.2.2.1
    simpa [T1] using h
  have hheight : ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| :=
    fun e he hχ => ((hcase x c hc).2.2.2.2 e he hχ).1
  -- the bound on `q * T`
  have hqT0 : 0 ≤ (c.q : ℝ) * c.T := by positivity
  have hQle : (c.q : ℝ) * c.T ≤ L x ^ max A0 0 * x ^ (0.45 : ℝ) := by
    have h1 : (c.q : ℝ) * c.T ≤ L x ^ A0 * x ^ (0.45 - 2 * ε / 3) :=
      mul_le_mul hqA hTb hTan (by positivity)
    have h2 : L x ^ A0 ≤ L x ^ max A0 0 :=
      Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _)
    have h3 : x ^ (0.45 - 2 * ε / 3) ≤ x ^ (0.45 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc (c.q : ℝ) * c.T ≤ L x ^ A0 * x ^ (0.45 - 2 * ε / 3) := h1
      _ ≤ L x ^ max A0 0 * x ^ (0.45 : ℝ) :=
        mul_le_mul h2 h3 (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hL0.le _)
  -- `c2 * (qT)` is at most `x`
  have hFbig : c2 * ((c.q : ℝ) * c.T) ≤ x / 2 := by
    have hx045 : 0 ≤ x ^ (0.45 : ℝ) := Real.rpow_nonneg hx0.le _
    have hLp : 0 ≤ L x ^ max A0 0 := Real.rpow_nonneg hL0.le _
    have h1 : c2 * ((c.q : ℝ) * c.T) ≤ c2 * (L x ^ max A0 0 * x ^ (0.45 : ℝ)) :=
      mul_le_mul_of_nonneg_left hQle (by linarith : (0 : ℝ) ≤ c2)
    have h2 : L x ^ max A0 0 * x ^ (0.45 : ℝ) ≤ x ^ (1 / 20 : ℝ) * x ^ (0.45 : ℝ) :=
      mul_le_mul_of_nonneg_right hLlog hx045
    have h3 : x ^ (1 / 20 : ℝ) * x ^ (0.45 : ℝ) = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx0]
      norm_num
    have hsqrt : 2 * c2 ≤ Real.sqrt x := by
      have hs : Real.sqrt ((2 * c2) ^ 2) = 2 * c2 := by
        rw [Real.sqrt_sq]
        linarith
      calc 2 * c2 = Real.sqrt ((2 * c2) ^ 2) := hs.symm
        _ ≤ Real.sqrt x := Real.sqrt_le_sqrt hXsq
    have hmul : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hsn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have h4 : c2 * x ^ (1 / 2 : ℝ) ≤ x / 2 := by
      have hs : x ^ (1 / 2 : ℝ) = Real.sqrt x := (Real.sqrt_eq_rpow x).symm
      rw [hs]
      nlinarith [hsqrt, hmul, hsn]
    calc c2 * ((c.q : ℝ) * c.T) ≤ c2 * (L x ^ max A0 0 * x ^ (0.45 : ℝ)) := h1
      _ ≤ c2 * (x ^ (1 / 20 : ℝ) * x ^ (0.45 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ c2)
      _ = c2 * x ^ (1 / 2 : ℝ) := by rw [h3]
      _ ≤ x / 2 := h4
  by_cases hF : Ll x ≤ 0
  · -- degenerate: the support is empty
    have hsupp : (longDP c1 c2 (Ll x)).supp = ∅ := by
      have h1 : ⌊c1 * Ll x⌋₊ = 0 := Nat.floor_eq_zero.2 (by nlinarith)
      have h2 : ⌈c2 * Ll x⌉₊ = 0 := Nat.ceil_eq_zero.2 (by nlinarith)
      simp only [longDP]
      rw [h1, h2]
      ext n
      simp
    have hp : pnorm (longDP c1 c2 (Ll x)) c 4 = 0 := lfm_pnorm_four_empty hsupp
    rw [hp, zero_pow (by norm_num : (4 : ℕ) ≠ 0)]
    exact mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg hL0.le _) hqT0)
  · -- main case: the interval is nonempty
    have hFpos : 0 < Ll x := not_le.1 hF
    set a : ℕ := ⌊c1 * Ll x⌋₊ with ha
    set bb : ℕ := ⌈c2 * Ll x⌉₊ with hbb
    have ha_le : (a : ℝ) ≤ c1 * Ll x := Nat.floor_le (by nlinarith)
    have hbb_ge : c2 * Ll x ≤ (bb : ℝ) := Nat.le_ceil _
    have ha_lt : a < bb := by
      have h : (a : ℝ) < (bb : ℝ) := by nlinarith
      exact_mod_cast h
    have hb1 : 1 ≤ bb := by omega
    have hsupp : (longDP c1 c2 (Ll x)).supp = Finset.Ioc a (bb - 1) := by
      simp only [longDP]
      rw [← ha, ← hbb, lfm_Ioo_eq_Ioc a bb ha_lt]
    have hDP : (longDP c1 c2 (Ll x)) = (⟨fun _ : ℕ => (1 : ℂ), Finset.Ioc a (bb - 1)⟩ : DP) := by
      show (⟨fun _ : ℕ => (1 : ℂ), Finset.Ioo ⌊c1 * Ll x⌋₊ ⌈c2 * Ll x⌉₊⟩ : DP) = _
      rw [← ha, ← hbb, lfm_Ioo_eq_Ioc a bb ha_lt]
    -- the interval length is at most `x`
    have hble : (bb : ℝ) ≤ x := by
      have h1 : (bb : ℝ) < c2 * Ll x + 1 := Nat.ceil_lt_add_one (by nlinarith)
      have h2 : c2 * Ll x ≤ c2 * ((c.q : ℝ) * c.T) := by nlinarith [hsmall x c hc, hc2]
      linarith
    have hbsub : ((bb - 1 : ℕ) : ℝ) ≤ x := by
      have h : ((bb - 1 : ℕ) : ℝ) ≤ (bb : ℝ) := by
        exact_mod_cast Nat.sub_le bb 1
      linarith
    have habe : a ≤ bb - 1 := by omega
    -- Lemma 9 on the interval
    have h9x := h9b x hX2 a (bb - 1) habe hbsub c hws hq1 hqx hT2r hTle
    -- the polar sum
    have hS : (∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) ≤
        16 * (c.S.card : ℝ) / c.T ^ 4 :=
      Reflection425.principal_polar_fourth_sum_le c hTpos hheight
    have hS0 : 0 ≤ ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4 := by
      apply sum_nonneg
      intro e he
      unfold delta
      split_ifs <;> positivity
    have hcard : (c.S.card : ℝ) ≤ (c.q : ℝ) * (2 * c.T + 1) :=
      lfm_wellSpaced_card_le_real c hTan hqpos hws
    have hN0 : (0 : ℝ) ≤ (bb : ℝ) := Nat.cast_nonneg bb
    have hN : (bb : ℝ) ≤ (c2 + 1) * ((c.q : ℝ) * c.T) := by
      have h1 : (bb : ℝ) < c2 * Ll x + 1 := Nat.ceil_lt_add_one (by nlinarith)
      have h2 : c2 * Ll x ≤ c2 * ((c.q : ℝ) * c.T) := by nlinarith [hsmall x c hc, hc2]
      have h3 : (1 : ℝ) ≤ (c.q : ℝ) * c.T := by nlinarith
      nlinarith
    have hmono := lfm_R_mono (B := B0) (Lx := L x) (q := (c.q : ℝ)) (T := c.T)
      (card := (c.S.card : ℝ)) (S := ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)
      (n := ((bb - 1 : ℕ) : ℝ)) (m := (bb : ℝ))
      (Nat.cast_nonneg _) hS0 (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le bb 1)
    have harith := lfm_arith_core (B0 := B0) (A0 := A0) (c2 := c2) (Lx := L x)
      (q := (c.q : ℝ)) (T := c.T) (N := (bb : ℝ)) (card := (c.S.card : ℝ))
      (S := ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4)
      hL1 hT2r hq1r hqA hcard (Nat.cast_nonneg _) hN0 hN hS hS0
    have hsum0 : 0 ≤ ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4 := hS0
    have hR0 : 0 ≤ (c.q : ℝ) * c.T * L x ^ B0 + L x ^ 4 * (c.S.card : ℝ) *
        ((c.q : ℝ) ^ 2 / c.T ^ 2 + ((bb - 1 : ℕ) : ℝ) ^ 2 / c.T ^ 4) +
        ((bb - 1 : ℕ) : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4 := by
      have h1 : 0 ≤ (c.q : ℝ) * c.T * L x ^ B0 := by positivity
      have h2 : 0 ≤ L x ^ 4 * (c.S.card : ℝ) *
          ((c.q : ℝ) ^ 2 / c.T ^ 2 + ((bb - 1 : ℕ) : ℝ) ^ 2 / c.T ^ 4) := by positivity
      have h3 : 0 ≤ ((bb - 1 : ℕ) : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4 :=
        mul_nonneg (sq_nonneg _) hsum0
      linarith
    have hK0le : K0 ≤ |K0| := le_abs_self K0
    calc pnorm (longDP c1 c2 (Ll x)) c 4 ^ 4
        = pnorm (⟨fun _ : ℕ => (1 : ℂ), Finset.Ioc a (bb - 1)⟩ : DP) c 4 ^ 4 := by rw [hDP]
      _ ≤ K0 * ((c.q : ℝ) * c.T * L x ^ B0 + L x ^ 4 * (c.S.card : ℝ) *
            ((c.q : ℝ) ^ 2 / c.T ^ 2 + ((bb - 1 : ℕ) : ℝ) ^ 2 / c.T ^ 4) +
            ((bb - 1 : ℕ) : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) := h9x
      _ ≤ |K0| * ((c.q : ℝ) * c.T * L x ^ B0 + L x ^ 4 * (c.S.card : ℝ) *
            ((c.q : ℝ) ^ 2 / c.T ^ 2 + ((bb - 1 : ℕ) : ℝ) ^ 2 / c.T ^ 4) +
            ((bb - 1 : ℕ) : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) :=
          mul_le_mul_of_nonneg_right hK0le hR0
      _ ≤ |K0| * ((c.q : ℝ) * c.T * L x ^ B0 + L x ^ 4 * (c.S.card : ℝ) *
            ((c.q : ℝ) ^ 2 / c.T ^ 2 + (bb : ℝ) ^ 2 / c.T ^ 4) +
            (bb : ℝ) ^ 2 * ∑ e ∈ c.S, delta e.2 / (1 + |e.1|) ^ 4) :=
          mul_le_mul_of_nonneg_left hmono (abs_nonneg K0)
      _ ≤ |K0| * ((1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) *
            (L x ^ (max B0 0 + 4 + 2 * max A0 0) * ((c.q : ℝ) * c.T))) :=
          mul_le_mul_of_nonneg_left harith (abs_nonneg K0)
      _ = ((1 + 3 * (1 + (c2 + 1) ^ 2) + 48 * (c2 + 1) ^ 2) * |K0|) *
            (L x ^ (max B0 0 + 4 + 2 * max A0 0) * ((c.q : ℝ) * c.T)) := by ring

/-- `leaf_long_fourth_moment`, verbatim, CONDITIONAL ON `leaf_lfm_fourth_power`
with the cited `lemma9`. -/
theorem leaf_long_fourth_moment_split :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 c1 c2 : ℝ) (Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, Ll x ≤ (c.q : ℝ) * c.T) →
    ∃ B' K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      pnorm (longDP c1 c2 (Ll x)) c 4 ≤ K * (L x ^ B' * (c.q * c.T) ^ (1 / 4 : ℝ)) := by
  intro ε hε hε0 A0 c1 c2 Ll 𝒮 hc1 hc2 hcase hsmall
  obtain ⟨B, K, X0, hK, h⟩ :=
    leaf_lfm_fourth_power lemma9 ε hε hε0 A0 c1 c2 Ll 𝒮 hc1 hc2 hcase hsmall
  refine ⟨B / 4, K ^ (1 / 4 : ℝ), max X0 1, Real.rpow_nonneg hK _, ?_⟩
  intro x hx c hc
  have hx0 : X0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hLx : 0 ≤ L x := Real.log_nonneg hx1
  have hstd := (hcase x c hc).1
  have hq : (0 : ℝ) ≤ c.q := Nat.cast_nonneg _
  have hT : 0 ≤ c.T := by linarith [hstd.2.2.2.1]
  have hp := split338_pnorm_nonneg (longDP c1 c2 (Ll x)) c 4
  have h4 := h x hx0 c hc
  have hLB : 0 ≤ L x ^ B := Real.rpow_nonneg hLx _
  have hqT : 0 ≤ (c.q : ℝ) * c.T := mul_nonneg hq hT
  calc pnorm (longDP c1 c2 (Ll x)) c 4
      = (pnorm (longDP c1 c2 (Ll x)) c 4 ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hp]; norm_num
    _ ≤ (K * (L x ^ B * (c.q * c.T))) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h4 (by norm_num)
    _ = K ^ (1 / 4 : ℝ) * (L x ^ (B / 4) * (c.q * c.T) ^ (1 / 4 : ℝ)) := by
        rw [Real.mul_rpow hK (mul_nonneg hLB hqT), Real.mul_rpow hLB hqT,
          ← Real.rpow_mul hLx]
        ring_nf

/-- `leaf_long_fourth_moment`, verbatim, as `leaf_long_fourth_moment_proof`.
Same content as `leaf_long_fourth_moment_split`. -/
theorem leaf_long_fourth_moment_proof :
  ∀ ε : ℝ, 0 < ε → ε < 1 / 100 →
  ∀ (A0 c1 c2 : ℝ) (Ll : ℝ → ℝ) (𝒮 : ℝ → Set Cfg), 0 < c1 → c1 < c2 →
    (∀ x, ∀ c ∈ 𝒮 x, c.Std x ∧ (c.q : ℝ) ≤ L x ^ A0 ∧ T0 x ≤ c.T ∧ c.T ≤ T1 ε x ∧
      ∀ e ∈ c.S, e.2 = 1 → c.T / 2 ≤ |e.1| ∧ |e.1| ≤ c.T) →
    (∀ x, ∀ c ∈ 𝒮 x, Ll x ≤ (c.q : ℝ) * c.T) →
    ∃ B' K X0 : ℝ, 0 ≤ K ∧ ∀ x, X0 ≤ x → ∀ c ∈ 𝒮 x,
      pnorm (longDP c1 c2 (Ll x)) c 4 ≤ K * (L x ^ B' * (c.q * c.T) ^ (1 / 4 : ℝ)) :=
  leaf_long_fourth_moment_split

end LeanLab.BakerHarmanPintz1997

#print axioms LeanLab.BakerHarmanPintz1997.leaf_long_fourth_moment_split
#print axioms LeanLab.BakerHarmanPintz1997.leaf_long_fourth_moment_proof
