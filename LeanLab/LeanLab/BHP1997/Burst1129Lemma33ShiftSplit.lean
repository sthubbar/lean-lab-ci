/-
P0069 Baker Harman Pintz 1997, pages 12 and 48, read from papers/P0069-original.pdf.
Burst burst-20261129, unit S2-05 part 2, on the two LEAFs kept52_lemma33_R and
kept52_lemma33_P1 of Burst1129Lemma33BlockSplit.lean.

Page 48 ends the proof of Lemma 33 with "if t is in [T, T + T2]": the bound is for a block of
length T2 at any height, while Theorem 4 on page 12 has its well-spaced set inside [-T, T]. This
file carries out that step once for both regions. Each LEAF is split into
1. its centred form, a LEAF, HARD, CONDITIONAL on Theorem 4: the same bound for a well-spaced set
   inside [-h, h] with 2h at most T2 = Y / (q Q). This is the shape Theorem 4 has, with T2 in
   place of T as the paper says.
2. the move of the block, PROVED here: the set is translated by the midpoint of the block and
   the coefficients are twisted by n^(-i T0), by kept52_dirPoly_shift and
   kept52_coeffBound_shift of Prep1122KeptLemma33Pieces52. The twist keeps (3.1) and (3.2) and
   the modulus of the product.
kept52_lemma33_R_of_centred and kept52_lemma33_P1_of_centred have the exact statements of
kept52_lemma33_R and kept52_lemma33_P1.

New file, no new definition, no existing statement changed. AI wrote the Lean code.
Goldbach is open.
-/
import LeanLab.BHP1997.Burst1129Lemma33BlockSplit
import LeanLab.BHP1997.Prep1122KeptLemma33Pieces52

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
open MeasureTheory

/-- P0069 page 48, "if t is in [T, T + T2]": a set inside the block [a, b], translated by the
midpoint, lies inside [-(b - a)/2, (b - a)/2]. PROVED. -/
theorem shift_image_abs {a b T0 : ℝ} {S : Finset ℝ} (hS : ∀ t ∈ S, a ≤ t ∧ t ≤ b)
    (hT0 : T0 = (a + b) / 2) : ∀ s ∈ S.image (fun t => t - T0), |s| ≤ (b - a) / 2 := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  rw [abs_le]
  constructor <;> linarith [(hS t ht).1, (hS t ht).2]

/-- P0069 page 11, a translate of a well-spaced set is well-spaced. PROVED. -/
theorem shift_image_spaced (T0 : ℝ) {S : Finset ℝ}
    (hsp : ∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) :
    ∀ s ∈ S.image (fun t => t - T0), ∀ s' ∈ S.image (fun t => t - T0), s ≠ s' →
      1 ≤ |s - s'| := by
  intro s hs s' hs' hne
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hs'
  have h := hsp t ht t' ht' (fun h => hne (by rw [h]))
  have e : t - T0 - (t' - T0) = t - t' := by ring
  rw [e]
  exact h

/-- P0069 page 48, "if t is in [T, T + T2]": the mean square of a product LMN over a set S
equals the mean square of the product of the twisted polynomials over the translate of S, by
kept52_dirPoly_shift for each factor. PROVED. -/
theorem shift_sum {q : ℕ} (S : Finset ℝ) (T0 : ℝ) (eL eM eN : ℕ → ℂ)
    (c₁ c₂ FL FM FN : ℝ) (χ : DirichletCharacter ℂ q) :
    ∑ s ∈ S.image (fun t => t - T0),
      ‖Thm4.dirPoly (fun n => eL n * (n : ℂ) ^ (-((T0 : ℂ) * I))) c₁ c₂ FL χ (Thm4.half s) *
        Thm4.dirPoly (fun n => eM n * (n : ℂ) ^ (-((T0 : ℂ) * I))) c₁ c₂ FM χ (Thm4.half s) *
        Thm4.dirPoly (fun n => eN n * (n : ℂ) ^ (-((T0 : ℂ) * I))) c₁ c₂ FN χ (Thm4.half s)‖ ^ 2 =
    ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ FL χ (Thm4.half t) * Thm4.dirPoly eM c₁ c₂ FM χ (Thm4.half t) *
        Thm4.dirPoly eN c₁ c₂ FN χ (Thm4.half t)‖ ^ 2 := by
  rw [Finset.sum_image (fun x _ y _ h => sub_left_injective h)]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [← kept52_dirPoly_shift eL, ← kept52_dirPoly_shift eM, ← kept52_dirPoly_shift eN,
    sub_add_cancel]

/-- P0069 page 48, proof of Lemma 33, the choice of theta: with theta2 = 2(1/16 - 1/10^5) and
theta = 1/2 + theta2/4 - eps/16, the range 1/2 + eps' < theta < 7/12 of Theorem 4 holds for
eps' = eps/16. PROVED. -/
private theorem lemma33c_theta_range {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    1 / 2 + ε / 16 < 1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16 ∧
    1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16 < 7 / 12 := by
  norm_num at hε8 ⊢
  refine ⟨by linarith, by linarith⟩

/-- P0069 page 48, proof of Lemma 33, the region R: with alpha1 = (1 + beta2 - beta1)/2 and
alpha2 = (1 - beta2)/2, display (3.6) follows from (5.14) and display (3.7) from beta1 <= c2,
in the strict form of Thm4.Theorem4 with theta = 1/2 + theta2/4 - eps/16 and eps' = eps/16.
PROVED. -/
private theorem lemma33c_R_exponents {ε β₁ β₂ : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (_h1 : β₂ ≤ β₁) (h2 : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂)
    (h3 : 2*β₂-(2*(1/16-1/10^5))+ε ≤ β₁) (h4 : β₁ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε) :
    |(1 + β₂ - β₁) / 2 - (1 - β₂) / 2| <
        2 * (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) - 1 - ε / 16 ∧
    1 - ((1 + β₂ - β₁) / 2 + (1 - β₂) / 2) <
        Thm4.gam (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) - ε / 16 := by
  unfold Thm4.gam
  norm_num at hε8 h2 h3 h4 ⊢
  refine ⟨?_, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith
  · rw [lt_sub_iff_add_lt, lt_min_iff, lt_min_iff]
    refine ⟨by linarith, by linarith, by linarith⟩

/-- P0069 page 48, "N^2 L ... in place of M", "X = Y^2": the length of N^2 L is X^alpha1 with
alpha1 = (1 + beta2 - beta1)/2. PROVED. -/
private theorem lemma33c_len_NNL {Y : ℝ} (hY : 0 < Y) (β₁ β₂ : ℝ) :
    (Y ^ 2) ^ ((1 + β₂ - β₁) / 2) = (Y ^ β₂) ^ 2 * Y ^ (1 - β₁ - β₂) := by
  rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY.le, ← Real.rpow_natCast (Y ^ β₂) 2,
    ← Real.rpow_mul hY.le, ← Real.rpow_add hY]
  congr 1
  push_cast
  ring

/-- P0069 page 48, "LM ... in place of N", "X = Y^2": the length of LM is X^alpha2 with
alpha2 = (1 - beta2)/2. PROVED. -/
private theorem lemma33c_len_LM {Y : ℝ} (hY : 0 < Y) (β₁ β₂ : ℝ) :
    (Y ^ 2) ^ ((1 - β₂) / 2) = Y ^ (1 - β₁ - β₂) * Y ^ β₁ := by
  rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY.le, ← Real.rpow_add hY]
  congr 1
  push_cast
  ring

/-- P0069 page 48, "M ... in place of L", "X = Y^2": the length of M is X^(1 - alpha1 - alpha2).
PROVED. -/
private theorem lemma33c_len_M {Y : ℝ} (hY : 0 < Y) (β₁ β₂ : ℝ) :
    (Y ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2) = Y ^ β₁ := by
  rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY.le]
  congr 1
  push_cast
  ring

/-- P0069 page 11, n ≍ F: a Dirichlet polynomial is unchanged when its window is widened and its
coefficients are cut off to the old window, that is extended by zero. This is the third claim
of the LEAFs lemma33c_R_window and lemma33c_P1_window, for M and for N. PROVED. -/
private theorem lemma33c_dirPoly_widen {q : ℕ} (a : ℕ → ℂ) {c₁ c₂ c₁' c₂' F : ℝ} (hF : 0 ≤ F)
    (h1 : c₁' ≤ c₁) (h2 : c₂ ≤ c₂') (χ : DirichletCharacter ℂ q) (s : ℂ) :
    Thm4.dirPoly (fun n => if c₁ * F < n ∧ (n : ℝ) < c₂ * F then a n else 0) c₁' c₂' F χ s =
      Thm4.dirPoly a c₁ c₂ F χ s := by
  unfold Thm4.dirPoly
  simp only [ite_mul, zero_mul, ite_div, zero_div]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, _⟩, h⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.le), h⟩
  · rintro ⟨_, h⟩
    have h3 : c₂ * F ≤ c₂' * F := mul_le_mul_of_nonneg_right h2 hF
    have h4 : c₁' * F ≤ c₁ * F := mul_le_mul_of_nonneg_right h1 hF
    exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor (h.2.le.trans h3)), lt_of_le_of_lt h4 h.1,
      lt_of_lt_of_le h.2 h3⟩, h⟩

/-- P0069 page 11, display (3.1): coefficients bounded by tau(n)^B, cut off to a set of positive
integers and extended by zero, are bounded by tau(n)^B' for every B' at least B. PROVED. -/
private theorem lemma33c_coeffBound_cut {a : ℕ → ℂ} {B B' : ℝ} (h : Thm4.CoeffBound a B) (hBB : B ≤ B')
    (P : ℕ → Prop) (hP0 : ¬ P 0) :
    Thm4.CoeffBound (fun n => if P n then a n else 0) B' := by
  intro n
  by_cases hn : P n
  · simp only [hn, ite_true]
    have hn0 : n ≠ 0 := fun h0 => hP0 (h0 ▸ hn)
    have hcard : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn0)
    exact (h n).trans (Real.rpow_le_rpow_of_exponent_le hcard hBB)
  · simp only [hn, ite_false, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- P0069 page 48, "we apply Theorem 4 with N^2 L, LM, M": the product of two finite Dirichlet
sums over sets A and B is the Dirichlet sum, over any set W holding all products, of the
convolution coefficient. A tool for the LEAFs lemma33c_R_window and lemma33c_P1_window.
PROVED. -/
private theorem lemma33c_sum_mul_conv {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (f g : ℕ → ℂ)
    (A B W : Finset ℕ) (hW : ∀ p ∈ A ×ˢ B, p.1 * p.2 ∈ W) :
    (∑ n ∈ W, (∑ p ∈ (A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n), f p.1 * g p.2) *
        χ (n : ZMod q) / (n : ℂ) ^ s) =
      (∑ d ∈ A, f d * χ (d : ZMod q) / (d : ℂ) ^ s) *
        (∑ e ∈ B, g e * χ (e : ZMod q) / (e : ℂ) ^ s) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2) hW]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hn : p.1 * p.2 = n := (Finset.mem_filter.mp hp).2
  subst hn
  rw [Nat.cast_mul, Nat.cast_mul, map_mul, Complex.natCast_mul_natCast_cpow]
  ring

/-- P0069 page 11, display (3.1), for a product: the convolution coefficient at n of
coefficients bounded by tau^Bf and tau^Bg is at most tau(n)^(Bf + Bg + 1), since the pairs with
product n inject into the divisors of n and tau(d) <= tau(n) for d dividing n. A tool for the
LEAFs lemma33c_R_window and lemma33c_P1_window. PROVED. -/
private theorem lemma33c_conv_bound {f g : ℕ → ℂ} {Bf Bg : ℝ} (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : Thm4.CoeffBound f Bf) (hg : Thm4.CoeffBound g Bg) (A B : Finset ℕ) {n : ℕ}
    (hn : n ≠ 0) :
    ‖∑ p ∈ (A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n), f p.1 * g p.2‖ ≤
      ((n.divisors.card : ℕ) : ℝ) ^ (Bf + Bg + 1) := by
  have hτ1 : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
  have hτ0 : (0 : ℝ) < ((n.divisors.card : ℕ) : ℝ) := by linarith
  have hterm : ∀ p ∈ (A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n),
      ‖f p.1 * g p.2‖ ≤
        ((n.divisors.card : ℕ) : ℝ) ^ Bf * ((n.divisors.card : ℕ) : ℝ) ^ Bg := by
    intro p hp
    have hpn : p.1 * p.2 = n := (Finset.mem_filter.mp hp).2
    have h1 : ((p.1.divisors.card : ℕ) : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn (Dvd.intro _ hpn))
    have h2 : ((p.2.divisors.card : ℕ) : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hn (Dvd.intro_left _ hpn))
    rw [norm_mul]
    exact mul_le_mul ((hf p.1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hBf))
      ((hg p.2).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) h2 hBg)) (norm_nonneg _)
      (Real.rpow_nonneg hτ0.le _)
  have hcard : ((((A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)).card : ℕ) : ℝ) ≤
      ((n.divisors.card : ℕ) : ℝ) := by
    have : ((A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)).card ≤ n.divisors.card := by
      refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
        exact ⟨Dvd.intro _ hp.2, hn⟩
      · intro p hp p' hp' h
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hp'
        have h1 : p.1 = p'.1 := h
        have hp10 : p.1 ≠ 0 := by
          intro h0
          have := hp.2
          rw [h0, zero_mul] at this
          exact hn this.symm
        have h2 : p.2 = p'.2 := by
          apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp10)
          rw [hp.2, h1, hp'.2]
        exact Prod.ext h1 h2
    exact_mod_cast this
  calc ‖∑ p ∈ (A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n), f p.1 * g p.2‖
      ≤ ∑ p ∈ (A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n), ‖f p.1 * g p.2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _p ∈ (A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n),
          ((n.divisors.card : ℕ) : ℝ) ^ Bf * ((n.divisors.card : ℕ) : ℝ) ^ Bg :=
        Finset.sum_le_sum hterm
    _ = ((((A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 = n)).card : ℕ) : ℝ) *
          (((n.divisors.card : ℕ) : ℝ) ^ Bf * ((n.divisors.card : ℕ) : ℝ) ^ Bg) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((n.divisors.card : ℕ) : ℝ) *
          (((n.divisors.card : ℕ) : ℝ) ^ Bf * ((n.divisors.card : ℕ) : ℝ) ^ Bg) :=
        mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (Real.rpow_nonneg hτ0.le _) (Real.rpow_nonneg hτ0.le _))
    _ = ((n.divisors.card : ℕ) : ℝ) ^ (Bf + Bg + 1) := by
        rw [Real.rpow_add hτ0, Real.rpow_add hτ0, Real.rpow_one]
        ring

/-- P0069 page 11, display (3.1): for a positive exponent the bound tau(n)^B implies the bound
tau(n)^B' for B' at least B. PROVED. -/
private theorem lemma33c_coeffBound_mono {a : ℕ → ℂ} {B B' : ℝ} (hB : 0 < B) (hBB : B ≤ B')
    (h : Thm4.CoeffBound a B) : Thm4.CoeffBound a B' := by
  intro n
  by_cases hn : n = 0
  · subst hn
    have h0 := h 0
    simp only [Nat.divisors_zero, Finset.card_empty, Nat.cast_zero] at h0 ⊢
    rw [Real.zero_rpow hB.ne'] at h0
    rw [Real.zero_rpow (by linarith : B' ≠ 0)]
    exact h0
  · have hcard : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn)
    exact (h n).trans (Real.rpow_le_rpow_of_exponent_le hcard hBB)

/-- P0069 page 11, display (3.1): lemma33c_coeffBound_cut for any decidability instance of the
cut off set. PROVED. -/
private theorem lemma33c_coeffBound_cutD {a : ℕ → ℂ} {B B' : ℝ} (h : Thm4.CoeffBound a B) (hBB : B ≤ B')
    (P : ℕ → Prop) [DecidablePred P] (hP0 : ¬ P 0) :
    Thm4.CoeffBound (fun n => if P n then a n else 0) B' := by
  intro n
  by_cases hn : P n
  · simp only [hn, ite_true]
    have hn0 : n ≠ 0 := fun h0 => hP0 (h0 ▸ hn)
    have hcard : (1 : ℝ) ≤ ((n.divisors.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Nat.nonempty_divisors.mpr hn0)
    exact (h n).trans (Real.rpow_le_rpow_of_exponent_le hcard hBB)
  · simp only [hn, ite_false, norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- P0069 page 48, "we apply Theorem 4 with N^2 L, LM, M": the product of two Dirichlet
polynomials with windows (c1, c2, Fa) and (d1, d2, Fb) is a Dirichlet polynomial over any window
(e1, e2, F) that holds c1 d1 Fa Fb < n < c2 d2 Fa Fb, with the convolution coefficient, bounded
by tau(n)^(Bf + Bg + 1). PROVED. -/
private theorem lemma33c_two_window {f g : ℕ → ℂ} {Bf Bg c₁ c₂ d₁ d₂ e₁ e₂ Fa Fb F : ℝ}
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg) (hf : Thm4.CoeffBound f Bf) (hg : Thm4.CoeffBound g Bg)
    (hc₁ : 0 < c₁) (hd₁ : 0 < d₁) (hFa : 0 < Fa) (hFb : 0 < Fb)
    (he₁ : e₁ * F ≤ c₁ * Fa * (d₁ * Fb)) (he₂ : c₂ * Fa * (d₂ * Fb) ≤ e₂ * F) :
    ∃ h : ℕ → ℂ, Thm4.CoeffBound h (Bf + Bg + 1) ∧
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
        Thm4.dirPoly h e₁ e₂ F χ s =
          Thm4.dirPoly f c₁ c₂ Fa χ s * Thm4.dirPoly g d₁ d₂ Fb χ s := by
  refine ⟨fun n => ∑ p ∈ ((Finset.range (⌊c₂ * Fa⌋₊ + 1)).filter
      (fun n : ℕ => c₁ * Fa < n ∧ (n : ℝ) < c₂ * Fa) ×ˢ
      (Finset.range (⌊d₂ * Fb⌋₊ + 1)).filter
      (fun n : ℕ => d₁ * Fb < n ∧ (n : ℝ) < d₂ * Fb)).filter
      (fun p : ℕ × ℕ => p.1 * p.2 = n), f p.1 * g p.2, ?_, ?_⟩
  · intro n
    by_cases hn : n = 0
    · subst hn
      dsimp only
      rw [Finset.sum_eq_zero, norm_zero]
      · exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      · intro p hp
        exfalso
        obtain ⟨hp1, hp0⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpa, hpb⟩ := Finset.mem_product.mp hp1
        have ha := (Finset.mem_filter.mp hpa).2.1
        have hb := (Finset.mem_filter.mp hpb).2.1
        have ha' : (0 : ℝ) < p.1 := lt_trans (mul_pos hc₁ hFa) ha
        have hb' : (0 : ℝ) < p.2 := lt_trans (mul_pos hd₁ hFb) hb
        have h1 : 0 < p.1 := by exact_mod_cast ha'
        have h2 : 0 < p.2 := by exact_mod_cast hb'
        exact absurd hp0 (Nat.mul_pos h1 h2).ne'
    · exact lemma33c_conv_bound hBf hBg hf hg _ _ hn
  · intro q χ s
    unfold Thm4.dirPoly
    refine lemma33c_sum_mul_conv χ s f g _ _ _ ?_
    intro p hp
    obtain ⟨hpa, hpb⟩ := Finset.mem_product.mp hp
    obtain ⟨ha1, ha2⟩ := (Finset.mem_filter.mp hpa).2
    obtain ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hpb).2
    have l1 : c₁ * Fa * (d₁ * Fb) < (p.1 : ℝ) * p.2 :=
      mul_lt_mul'' ha1 hb1 (mul_pos hc₁ hFa).le (mul_pos hd₁ hFb).le
    have l2 : (p.1 : ℝ) * p.2 < c₂ * Fa * (d₂ * Fb) :=
      mul_lt_mul'' ha2 hb2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have l3 : e₁ * F < ((p.1 * p.2 : ℕ) : ℝ) := by push_cast; linarith
    have l4 : ((p.1 * p.2 : ℕ) : ℝ) < e₂ * F := by push_cast; linarith
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor l4.le)), l3, l4⟩

/-- P0069 page 48, proof of Lemma 33, region R, "we apply Theorem 4 with N^2 L, LM, M",
the coefficient step with displays (3.1) and the definition of n ≍ F on page 11. The three
products N^2 L, LM and M are Dirichlet polynomials over one common window c1' F < n < c2' F,
with c1' at most c1^3 and c2' at least c2^3, coefficients the Dirichlet convolutions cut off to
the old windows and extended by zero, and bounded by tau(n)^B' with B' about 3 max(B, 0) + 2.
PROVED from
lemma33c_two_window, lemma33c_dirPoly_widen and the cut off of the coefficients. -/
private theorem lemma33c_R_window (B c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ < c₂) :
    ∃ B' c₁' c₂' : ℝ, 0 < c₁' ∧ c₁' < c₂' ∧
      ∀ FL FM FN : ℝ, 0 < FL → 0 < FM → 0 < FN →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
      ∃ a b e : ℕ → ℂ, Thm4.CoeffBound a B' ∧ Thm4.CoeffBound b B' ∧ Thm4.CoeffBound e B' ∧
        ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
          Thm4.dirPoly a c₁' c₂' (FN ^ 2 * FL) χ s =
            Thm4.dirPoly eN c₁ c₂ FN χ s ^ 2 * Thm4.dirPoly eL c₁ c₂ FL χ s ∧
          Thm4.dirPoly b c₁' c₂' (FL * FM) χ s =
            Thm4.dirPoly eL c₁ c₂ FL χ s * Thm4.dirPoly eM c₁ c₂ FM χ s ∧
          Thm4.dirPoly e c₁' c₂' FM χ s = Thm4.dirPoly eM c₁ c₂ FM χ s := by
  have hc₂0 : 0 < c₂ := hc₁.trans hc₂
  have hm : 0 ≤ max B 0 := le_max_right _ _
  have k1 : min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁)) ≤ c₁ := min_le_left _ _
  have k2 : min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁)) ≤ c₁ * c₁ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have k3 : min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁)) ≤ c₁ * c₁ * c₁ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have m1 : c₂ ≤ max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)) := le_max_left _ _
  have m2 : c₂ * c₂ ≤ max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have m3 : c₂ * c₂ * c₂ ≤ max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max B 0 + max B 0 + 1 + max B 0 + 1, min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁)),
    max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)),
    lt_min hc₁ (lt_min (mul_pos hc₁ hc₁) (mul_pos (mul_pos hc₁ hc₁) hc₁)),
    lt_of_le_of_lt k1 (lt_of_lt_of_le hc₂ m1), ?_⟩
  intro FL FM FN hFL hFM hFN eL eM eN hL hM hN
  have cutB : ∀ {u : ℕ → ℂ} {F : ℝ}, 0 < F → Thm4.CoeffBound u B → ∀ B' : ℝ, B ≤ B' →
      Thm4.CoeffBound (fun n => if c₁ * F < n ∧ (n : ℝ) < c₂ * F then u n else 0) B' := by
    intro u F hF hu B' hBB
    refine lemma33c_coeffBound_cutD hu hBB (fun n : ℕ => c₁ * F < n ∧ (n : ℝ) < c₂ * F) ?_
    intro h0
    have := h0.1
    push_cast at this
    linarith [mul_pos hc₁ hF]
  have same : ∀ (u : ℕ → ℂ) {F : ℝ}, 0 < F → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
      Thm4.dirPoly (fun n => if c₁ * F < n ∧ (n : ℝ) < c₂ * F then u n else 0) c₁ c₂ F χ s =
        Thm4.dirPoly u c₁ c₂ F χ s :=
    fun u F hF q χ s => lemma33c_dirPoly_widen u hF.le le_rfl le_rfl χ s
  have hLc := cutB hFL hL (max B 0) (le_max_left _ _)
  have hMc := cutB hFM hM (max B 0) (le_max_left _ _)
  have hNc := cutB hFN hN (max B 0) (le_max_left _ _)
  obtain ⟨h1, hh1, hh1e⟩ := lemma33c_two_window (c₁ := c₁) (c₂ := c₂) (d₁ := c₁) (d₂ := c₂) (Fa := FN) (Fb := FN)
    (e₁ := c₁ * c₁) (e₂ := c₂ * c₂) (F := FN * FN)
    hm hm hNc hNc hc₁ hc₁ hFN hFN (le_of_eq (by ring)) (le_of_eq (by ring))
  have hFNN : 0 < FN * FN := mul_pos hFN hFN
  have hF1 : 0 ≤ FN ^ 2 * FL := by positivity
  have hF2 : 0 ≤ FL * FM := by positivity
  obtain ⟨a, ha, hae⟩ := lemma33c_two_window
    (e₁ := min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁))) (e₂ := max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)))
    (c₁ := c₁ * c₁) (c₂ := c₂ * c₂) (d₁ := c₁) (d₂ := c₂) (Fa := FN * FN) (Fb := FL)
    (F := FN ^ 2 * FL) (by linarith : (0 : ℝ) ≤ max B 0 + max B 0 + 1) hm hh1 hLc
    (mul_pos hc₁ hc₁) hc₁ hFNN hFL
    (by
      have := mul_le_mul_of_nonneg_right k3 hF1
      calc _ ≤ c₁ * c₁ * c₁ * (FN ^ 2 * FL) := this
        _ = _ := by ring)
    (by
      have := mul_le_mul_of_nonneg_right m3 hF1
      calc c₂ * c₂ * (FN * FN) * (c₂ * FL) = c₂ * c₂ * c₂ * (FN ^ 2 * FL) := by ring
        _ ≤ _ := this)
  obtain ⟨b, hb, hbe⟩ := lemma33c_two_window
    (e₁ := min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁))) (e₂ := max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)))
    (c₁ := c₁) (c₂ := c₂) (d₁ := c₁) (d₂ := c₂) (Fa := FL) (Fb := FM)
    (F := FL * FM) hm hm hLc hMc hc₁ hc₁ hFL hFM
    (by
      have := mul_le_mul_of_nonneg_right k2 hF2
      calc _ ≤ c₁ * c₁ * (FL * FM) := this
        _ = _ := by ring)
    (by
      have := mul_le_mul_of_nonneg_right m2 hF2
      calc c₂ * FL * (c₂ * FM) = c₂ * c₂ * (FL * FM) := by ring
        _ ≤ _ := this)
  refine ⟨a, b, fun n => if c₁ * FM < n ∧ (n : ℝ) < c₂ * FM then eM n else 0, ha,
    lemma33c_coeffBound_mono (by linarith) (by linarith) hb,
    cutB hFM hM _ (by linarith [le_max_left B 0]), ?_⟩
  intro q χ s
  refine ⟨?_, ?_, lemma33c_dirPoly_widen eM hFM.le k1 m1 χ s⟩
  · rw [hae, hh1e, same eN hFN, same eL hFL]
    ring
  · rw [hbe, same eL hFL, same eM hFM]

/-- P0069 page 12, the size conditions of Theorem 4: for X at least 1 with X^(1/20) at least 2,
a length X^alpha with alpha between 1/20 and 1 lies between 2 and X. PROVED. -/
private theorem lemma33c_len_bounds {X α : ℝ} (hX1 : 1 ≤ X) (h2 : 2 ≤ X ^ (1 / 20 : ℝ))
    (hα : 1 / 20 ≤ α) (hα1 : α ≤ 1) : 2 ≤ X ^ α ∧ X ^ α ≤ X := by
  constructor
  · exact h2.trans (Real.rpow_le_rpow_of_exponent_le hX1 hα)
  · calc X ^ α ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 hα1
      _ = X := Real.rpow_one X

/-- P0069 page 48, proof of Lemma 33, "T2 in place of T" and "X = Y^2": the size conditions of
Theorem 4 that do not involve beta1, beta2, for x at least max(4^(16/eps), 2^20). With
a = Y^(theta2/2) and b = Y^(eps/8): X^(1 - theta) = Y b / a, Q is the floor of a/2, and
4 <= b <= a <= Y. PROVED. -/
private theorem lemma33c_sizes_core {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C₀ : ℝ, ∀ x : ℝ, C₀ ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      1 < x ∧ 0 < x ^ (11 / 20 + ε) ∧ 2 ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      (q : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      2 < ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q ≤
        (x ^ (11 / 20 + ε)) ^ 2 / 4 ∧
      x ^ (11 / 20 + ε) / (q * sieveQ ε x) ≤
        2 * (((x ^ (11 / 20 + ε)) ^ 2) ^
          (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q) ∧
      2 ≤ ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 / 20 : ℝ) ∧ 1 ≤ (x ^ (11 / 20 + ε)) ^ 2 := by
  refine ⟨max ((4 : ℝ) ^ (16 / ε)) (2 ^ 20), ?_⟩
  intro x hx q hq hqQ
  have hx20 : (2 : ℝ) ^ 20 ≤ x := le_trans (le_max_right _ _) hx
  have hx4 : (4 : ℝ) ^ (16 / ε) ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 < x := by norm_num at hx20; linarith
  have hx0 : 0 < x := by linarith
  have hQraw : (sieveQ ε x : ℝ) =
      ((⌊((x ^ (11 / 20 + ε)) ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) / 2⌋₊ : ℕ) : ℝ) :=
    rfl
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = x ^ (11 / 20 + ε) := ⟨_, rfl⟩
  rw [← hYdef] at hQraw ⊢
  have hY : 0 < Y := by rw [hYdef]; exact Real.rpow_pos_of_pos hx0 _
  have hYhalf : x ^ (1 / 2 : ℝ) ≤ Y := by
    rw [hYdef]; exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have h1024 : (1024 : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine (Real.le_sqrt' (by norm_num)).mpr ?_
    norm_num at hx20 ⊢
    linarith
  have hY1024 : (1024 : ℝ) ≤ Y := h1024.trans hYhalf
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = Y ^ ((1 : ℝ) / 16 - 1 / 10 ^ 5) := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = Y ^ (ε / 8) := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact Real.rpow_pos_of_pos hY _
  have hb4 : 4 ≤ b := by
    have e1 : (4 : ℝ) = ((4 : ℝ) ^ (16 / ε)) ^ (ε / 16) := by
      rw [← Real.rpow_mul (by norm_num), show 16 / ε * (ε / 16) = (1 : ℝ) by field_simp]
      simp
    have e2 : ((4 : ℝ) ^ (16 / ε)) ^ (ε / 16) ≤ x ^ (ε / 16) :=
      Real.rpow_le_rpow (by positivity) hx4 (by positivity)
    have e3 : x ^ (ε / 16) = (x ^ (1 / 2 : ℝ)) ^ (ε / 8) := by
      rw [← Real.rpow_mul hx0.le]; congr 1; ring
    have e4 : (x ^ (1 / 2 : ℝ)) ^ (ε / 8) ≤ Y ^ (ε / 8) :=
      Real.rpow_le_rpow (by positivity) hYhalf (by positivity)
    rw [hb_def]; linarith
  have hba : b ≤ a := by
    rw [ha_def, hb_def]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num at hε8 ⊢; linarith)
  have ha2 : a * a ≤ Y := by
    rw [ha_def, ← Real.rpow_add hY]
    calc Y ^ ((1 : ℝ) / 16 - 1 / 10 ^ 5 + (1 / 16 - 1 / 10 ^ 5)) ≤ Y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      _ = Y := Real.rpow_one Y
  have hQa : (Y ^ ((2 : ℝ) * (1 / 16 - 1 / 10 ^ 5))) ^ (1 / 2 : ℝ) = a := by
    rw [ha_def, ← Real.rpow_mul hY.le]; congr 1; ring
  rw [hQa] at hQraw
  have hQle : (sieveQ ε x : ℝ) ≤ a / 2 := by rw [hQraw]; exact Nat.floor_le (by positivity)
  have hQge : a / 2 - 1 < (sieveQ ε x : ℝ) := by
    rw [hQraw]; linarith [Nat.lt_floor_add_one (a / 2)]
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqQ' : (q : ℝ) ≤ (sieveQ ε x : ℝ) := by exact_mod_cast hqQ
  have hqpos : (0 : ℝ) < q := by linarith
  have hQpos : (0 : ℝ) < (sieveQ ε x : ℝ) := by linarith
  have hYb : Y * b = Y ^ (1 + ε / 8) := by rw [hb_def, Real.rpow_add hY, Real.rpow_one]
  have hXθ : (Y ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) = Y * b / a := by
    rw [eq_div_iff ha.ne', hYb, ha_def, ← Real.rpow_natCast Y 2, ← Real.rpow_mul hY.le,
      ← Real.rpow_add hY]
    congr 1
    push_cast
    ring
  rw [hXθ]
  have hYY : Y ≤ Y ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hY1 hY.le
    rw [mul_one] at h
    rw [sq]
    exact h
  have haY : a ≤ Y := by
    rw [ha_def]
    calc Y ^ ((1 : ℝ) / 16 - 1 / 10 ^ 5) ≤ Y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
      _ = Y := Real.rpow_one Y
  have h7 : a ≤ 2 * b * (sieveQ ε x : ℝ) := by
    have t1 : b * (a / 2 - 1) ≤ b * (sieveQ ε x : ℝ) :=
      mul_le_mul_of_nonneg_left hQge.le (by linarith)
    have t2 : b * (b - 1) ≤ a * (b - 1) := mul_le_mul_of_nonneg_right hba (by linarith)
    have t3 : 4 * (b - 1) ≤ b * (b - 1) := mul_le_mul_of_nonneg_right hb4 (by linarith)
    linarith
  refine ⟨hx1, hY, by linarith, by linarith, ?_, ?_, ?_, ?_, by linarith⟩
  · rw [lt_div_iff₀ hqpos, lt_div_iff₀ ha]
    have t1 : (q : ℝ) * a ≤ a / 2 * a :=
      mul_le_mul_of_nonneg_right (hqQ'.trans hQle) ha.le
    have t2 : Y * 4 ≤ Y * b := mul_le_mul_of_nonneg_left hb4 hY.le
    linarith
  · rw [div_le_iff₀ hqpos, div_le_iff₀ ha]
    have t1 : Y * b ≤ Y * a := mul_le_mul_of_nonneg_left hba hY.le
    have t2 : (1 : ℝ) ≤ Y / 4 * q := by
      have h := mul_le_mul (show (1 : ℝ) ≤ Y / 4 by linarith) hqR (by norm_num) (by linarith)
      linarith
    have t3 : Y * a * 1 ≤ Y * a * (Y / 4 * q) :=
      mul_le_mul_of_nonneg_left t2 (by positivity)
    calc Y * b ≤ Y * a := t1
      _ = Y * a * 1 := by ring
      _ ≤ Y * a * (Y / 4 * q) := t3
      _ = Y ^ 2 / 4 * q * a := by ring
  · rw [div_le_iff₀ (by positivity)]
    have e : 2 * (Y * b / a / q) * (q * (sieveQ ε x : ℝ)) =
        Y * (2 * b * (sieveQ ε x : ℝ) / a) := by
      field_simp
    rw [e]
    have t : (1 : ℝ) ≤ 2 * b * (sieveQ ε x : ℝ) / a := by rw [le_div_iff₀ ha]; linarith
    calc Y = Y * 1 := (mul_one Y).symm
      _ ≤ Y * (2 * b * (sieveQ ε x : ℝ) / a) := mul_le_mul_of_nonneg_left t hY.le
  · rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY.le]
    have e : (2 : ℝ) = ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have e2 : ((2 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) ≤ Y ^ (1 / 10 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
    have e3 : ((2 : ℕ) : ℝ) * (1 / 20 : ℝ) = 1 / 10 := by norm_num
    rw [e3]
    linarith

/-- P0069 page 48, proof of Lemma 33, region R, "T2 in place of T" and "X = Y^2", the
size conditions of Theorem 4 on page 12 for large x. With Y = x^(11/20 + eps), X = Y^2,
theta = 1/2 + theta2/4 - eps/16, alpha1 = (1 + beta2 - beta1)/2, alpha2 = (1 - beta2)/2 and
T = X^(1 - theta) / q, so that q T = X^(1 - theta) exactly: q <= X, 2 < T <= X/4, the three
lengths lie between 2 and X, and T2 = Y / (q Q) is at most 2 T. PROVED from
lemma33c_sizes_core and lemma33c_len_bounds. -/
private theorem lemma33c_R_sizes {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C₀ : ℝ, ∀ x : ℝ, C₀ ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ β₁ β₂ : ℝ, β₂ ≤ β₁ → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        2*β₂-(2*(1/16-1/10^5))+ε ≤ β₁ → β₁ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
      1 < x ∧ 0 < x ^ (11 / 20 + ε) ∧ 2 ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      (q : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      2 < ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q ≤
        (x ^ (11 / 20 + ε)) ^ 2 / 4 ∧
      2 ≤ ((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 + β₂ - β₁) / 2) ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 + β₂ - β₁) / 2) ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      2 ≤ ((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 - β₂) / 2) ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 - β₂) / 2) ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      2 ≤ ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2) ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2) ≤
        (x ^ (11 / 20 + ε)) ^ 2 ∧
      x ^ (11 / 20 + ε) / (q * sieveQ ε x) ≤
        2 * (((x ^ (11 / 20 + ε)) ^ 2) ^
          (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q) := by
  obtain ⟨C₀, hcore⟩ := lemma33c_sizes_core hε hε8
  refine ⟨C₀, ?_⟩
  intro x hx q hq hqQ β₁ β₂ h1 h2 h3 h5
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hcore x hx q hq hqQ
  norm_num at hε8 h2 h3 h5
  obtain ⟨l1, l1'⟩ := lemma33c_len_bounds (α := (1 + β₂ - β₁) / 2) c9 c8
    (by linarith) (by linarith)
  obtain ⟨l2, l2'⟩ := lemma33c_len_bounds (α := (1 - β₂) / 2) c9 c8 (by linarith) (by linarith)
  obtain ⟨l3, l3'⟩ := lemma33c_len_bounds (α := 1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2) c9 c8
    (by linarith) (by linarith)
  exact ⟨c1, c2, c3, c4, c5, c6, l1, l1', l2, l2', l3, l3', c7⟩
/-- P0069 page 48, proof of Lemma 33, the region P1: with alpha1 = (2 beta1 + beta2)/2 and
alpha2 = 1 - beta1 - beta2, "(3.6) becomes |4 beta1 + 3 beta2 - 2| <= theta2 - eps and (3.7)
becomes beta2 <= c2", in the strict form of Thm4.Theorem4 with
theta = 1/2 + theta2/4 - eps/16 and eps' = eps/16. PROVED. -/
private theorem lemma33c_P1_exponents {ε β₁ β₂ : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8)
    (h1 : (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂) (h2 : β₂ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε)
    (h3 : |4*β₁+3*β₂-2| ≤ 2*(1/16-1/10^5)-ε) :
    |(2 * β₁ + β₂) / 2 - (1 - β₁ - β₂)| <
        2 * (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) - 1 - ε / 16 ∧
    1 - ((2 * β₁ + β₂) / 2 + (1 - β₁ - β₂)) <
        Thm4.gam (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) - ε / 16 := by
  obtain ⟨h3a, h3b⟩ := abs_le.mp h3
  unfold Thm4.gam
  norm_num at hε8 h1 h2 h3a h3b ⊢
  refine ⟨?_, ?_⟩
  · rw [abs_lt]
    constructor <;> linarith
  · rw [lt_sub_iff_add_lt, lt_min_iff, lt_min_iff]
    refine ⟨by linarith, by linarith, by linarith⟩

/-- P0069 page 48, "M^2 N ... in place of M", "X = Y^2": the length of M^2 N is X^alpha1 with
alpha1 = (2 beta1 + beta2)/2. PROVED. -/
private theorem lemma33c_len_MMN {Y : ℝ} (hY : 0 < Y) (β₁ β₂ : ℝ) :
    (Y ^ 2) ^ ((2 * β₁ + β₂) / 2) = (Y ^ β₁) ^ 2 * Y ^ β₂ := by
  rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY.le, ← Real.rpow_natCast (Y ^ β₁) 2,
    ← Real.rpow_mul hY.le, ← Real.rpow_add hY]
  congr 1
  push_cast
  ring

/-- P0069 page 48, "L^2 ... in place of N", "X = Y^2": the length of L^2 is X^alpha2 with
alpha2 = 1 - beta1 - beta2. PROVED. -/
private theorem lemma33c_len_LL {Y : ℝ} (hY : 0 < Y) (β₁ β₂ : ℝ) :
    (Y ^ 2) ^ (1 - β₁ - β₂) = (Y ^ (1 - β₁ - β₂)) ^ 2 := by
  rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY.le,
    ← Real.rpow_natCast (Y ^ (1 - β₁ - β₂)) 2, ← Real.rpow_mul hY.le]
  congr 1
  push_cast
  ring

/-- P0069 page 48, "N ... in place of L", "X = Y^2": the length of N is X^(1 - alpha1 - alpha2).
PROVED. -/
private theorem lemma33c_len_N {Y : ℝ} (hY : 0 < Y) (β₁ β₂ : ℝ) :
    (Y ^ 2) ^ (1 - (2 * β₁ + β₂) / 2 - (1 - β₁ - β₂)) = Y ^ β₂ := by
  rw [← Real.rpow_natCast Y 2, ← Real.rpow_mul hY.le]
  congr 1
  push_cast
  ring

/-- P0069 page 48, proof of Lemma 33, region P1, "to get P1 we use M^2 N, L^2, N in place
of M, N, L", the coefficient step with display (3.1) and the definition of n ≍ F on page 11.
The three products M^2 N, L^2 and N are Dirichlet polynomials over one common window
c1' F < n < c2' F, with c1' at most c1^3 and c2' at least c2^3, coefficients the Dirichlet
convolutions cut off to the old windows and extended by zero, and bounded by tau(n)^B' with B'
about 3 max(B, 0) + 2. PROVED from
lemma33c_two_window, lemma33c_dirPoly_widen and the cut off of the coefficients. -/
private theorem lemma33c_P1_window (B c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : c₁ < c₂) :
    ∃ B' c₁' c₂' : ℝ, 0 < c₁' ∧ c₁' < c₂' ∧
      ∀ FL FM FN : ℝ, 0 < FL → 0 < FM → 0 < FN →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
      ∃ a b e : ℕ → ℂ, Thm4.CoeffBound a B' ∧ Thm4.CoeffBound b B' ∧ Thm4.CoeffBound e B' ∧
        ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
          Thm4.dirPoly a c₁' c₂' (FM ^ 2 * FN) χ s =
            Thm4.dirPoly eM c₁ c₂ FM χ s ^ 2 * Thm4.dirPoly eN c₁ c₂ FN χ s ∧
          Thm4.dirPoly b c₁' c₂' (FL ^ 2) χ s = Thm4.dirPoly eL c₁ c₂ FL χ s ^ 2 ∧
          Thm4.dirPoly e c₁' c₂' FN χ s = Thm4.dirPoly eN c₁ c₂ FN χ s := by
  have hc₂0 : 0 < c₂ := hc₁.trans hc₂
  have hm : 0 ≤ max B 0 := le_max_right _ _
  have k1 : min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁)) ≤ c₁ := min_le_left _ _
  have k2 : min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁)) ≤ c₁ * c₁ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have k3 : min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁)) ≤ c₁ * c₁ * c₁ :=
    (min_le_right _ _).trans (min_le_right _ _)
  have m1 : c₂ ≤ max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)) := le_max_left _ _
  have m2 : c₂ * c₂ ≤ max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have m3 : c₂ * c₂ * c₂ ≤ max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨max B 0 + max B 0 + 1 + max B 0 + 1, min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁)),
    max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)),
    lt_min hc₁ (lt_min (mul_pos hc₁ hc₁) (mul_pos (mul_pos hc₁ hc₁) hc₁)),
    lt_of_le_of_lt k1 (lt_of_lt_of_le hc₂ m1), ?_⟩
  intro FL FM FN hFL hFM hFN eL eM eN hL hM hN
  have cutB : ∀ {u : ℕ → ℂ} {F : ℝ}, 0 < F → Thm4.CoeffBound u B → ∀ B' : ℝ, B ≤ B' →
      Thm4.CoeffBound (fun n => if c₁ * F < n ∧ (n : ℝ) < c₂ * F then u n else 0) B' := by
    intro u F hF hu B' hBB
    refine lemma33c_coeffBound_cutD hu hBB (fun n : ℕ => c₁ * F < n ∧ (n : ℝ) < c₂ * F) ?_
    intro h0
    have := h0.1
    push_cast at this
    linarith [mul_pos hc₁ hF]
  have same : ∀ (u : ℕ → ℂ) {F : ℝ}, 0 < F → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
      Thm4.dirPoly (fun n => if c₁ * F < n ∧ (n : ℝ) < c₂ * F then u n else 0) c₁ c₂ F χ s =
        Thm4.dirPoly u c₁ c₂ F χ s :=
    fun u F hF q χ s => lemma33c_dirPoly_widen u hF.le le_rfl le_rfl χ s
  have hLc := cutB hFL hL (max B 0) (le_max_left _ _)
  have hMc := cutB hFM hM (max B 0) (le_max_left _ _)
  have hNc := cutB hFN hN (max B 0) (le_max_left _ _)
  obtain ⟨h1, hh1, hh1e⟩ := lemma33c_two_window (c₁ := c₁) (c₂ := c₂) (d₁ := c₁) (d₂ := c₂) (Fa := FM) (Fb := FM)
    (e₁ := c₁ * c₁) (e₂ := c₂ * c₂) (F := FM * FM)
    hm hm hMc hMc hc₁ hc₁ hFM hFM (le_of_eq (by ring)) (le_of_eq (by ring))
  have hFMM : 0 < FM * FM := mul_pos hFM hFM
  have hF1 : 0 ≤ FM ^ 2 * FN := by positivity
  have hF2 : 0 ≤ FL ^ 2 := by positivity
  obtain ⟨a, ha, hae⟩ := lemma33c_two_window
    (e₁ := min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁))) (e₂ := max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)))
    (c₁ := c₁ * c₁) (c₂ := c₂ * c₂) (d₁ := c₁) (d₂ := c₂) (Fa := FM * FM) (Fb := FN)
    (F := FM ^ 2 * FN) (by linarith : (0 : ℝ) ≤ max B 0 + max B 0 + 1) hm hh1 hNc
    (mul_pos hc₁ hc₁) hc₁ hFMM hFN
    (by
      have := mul_le_mul_of_nonneg_right k3 hF1
      calc _ ≤ c₁ * c₁ * c₁ * (FM ^ 2 * FN) := this
        _ = _ := by ring)
    (by
      have := mul_le_mul_of_nonneg_right m3 hF1
      calc c₂ * c₂ * (FM * FM) * (c₂ * FN) = c₂ * c₂ * c₂ * (FM ^ 2 * FN) := by ring
        _ ≤ _ := this)
  obtain ⟨b, hb, hbe⟩ := lemma33c_two_window
    (e₁ := min c₁ (min (c₁ * c₁) (c₁ * c₁ * c₁))) (e₂ := max c₂ (max (c₂ * c₂) (c₂ * c₂ * c₂)))
    (c₁ := c₁) (c₂ := c₂) (d₁ := c₁) (d₂ := c₂) (Fa := FL) (Fb := FL)
    (F := FL ^ 2) hm hm hLc hLc hc₁ hc₁ hFL hFL
    (by
      have := mul_le_mul_of_nonneg_right k2 hF2
      calc _ ≤ c₁ * c₁ * (FL ^ 2) := this
        _ = _ := by ring)
    (by
      have := mul_le_mul_of_nonneg_right m2 hF2
      calc c₂ * FL * (c₂ * FL) = c₂ * c₂ * (FL ^ 2) := by ring
        _ ≤ _ := this)
  refine ⟨a, b, fun n => if c₁ * FN < n ∧ (n : ℝ) < c₂ * FN then eN n else 0, ha,
    lemma33c_coeffBound_mono (by linarith) (by linarith) hb,
    cutB hFN hN _ (by linarith [le_max_left B 0]), ?_⟩
  intro q χ s
  refine ⟨?_, ?_, lemma33c_dirPoly_widen eN hFN.le k1 m1 χ s⟩
  · rw [hae, hh1e, same eM hFM, same eN hFN]
    ring
  · rw [hbe, same eL hFL]
    ring

/-- P0069 page 48, proof of Lemma 33, region P1, "T2 in place of T" and "X = Y^2", the
size conditions of Theorem 4 on page 12 for large x. With Y = x^(11/20 + eps), X = Y^2,
theta = 1/2 + theta2/4 - eps/16, alpha1 = (2 beta1 + beta2)/2, alpha2 = 1 - beta1 - beta2 and
T = X^(1 - theta) / q, so that q T = X^(1 - theta) exactly: q <= X, 2 < T <= X/4, the three
lengths lie between 2 and X, and T2 = Y / (q Q) is at most 2 T. PROVED from
lemma33c_sizes_core and lemma33c_len_bounds. -/
private theorem lemma33c_P1_sizes {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∃ C₀ : ℝ, ∀ x : ℝ, C₀ ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ β₁ β₂ : ℝ, (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        β₂ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
        |4*β₁+3*β₂-2| ≤ 2*(1/16-1/10^5)-ε →
      1 < x ∧ 0 < x ^ (11 / 20 + ε) ∧ 2 ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      (q : ℝ) ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      2 < ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q ≤
        (x ^ (11 / 20 + ε)) ^ 2 / 4 ∧
      2 ≤ ((x ^ (11 / 20 + ε)) ^ 2) ^ ((2 * β₁ + β₂) / 2) ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ ((2 * β₁ + β₂) / 2) ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      2 ≤ ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - β₁ - β₂) ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - β₁ - β₂) ≤ (x ^ (11 / 20 + ε)) ^ 2 ∧
      2 ≤ ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (2 * β₁ + β₂) / 2 - (1 - β₁ - β₂)) ∧
      ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (2 * β₁ + β₂) / 2 - (1 - β₁ - β₂)) ≤
        (x ^ (11 / 20 + ε)) ^ 2 ∧
      x ^ (11 / 20 + ε) / (q * sieveQ ε x) ≤
        2 * (((x ^ (11 / 20 + ε)) ^ 2) ^
          (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q) := by
  obtain ⟨C₀, hcore⟩ := lemma33c_sizes_core hε hε8
  refine ⟨C₀, ?_⟩
  intro x hx q hq hqQ β₁ β₂ h1 h2 h3
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hcore x hx q hq hqQ
  obtain ⟨h3a, h3b⟩ := abs_le.mp h3
  norm_num at hε8 h1 h2 h3a h3b
  obtain ⟨l1, l1'⟩ := lemma33c_len_bounds (α := (2 * β₁ + β₂) / 2) c9 c8
    (by linarith) (by linarith)
  obtain ⟨l2, l2'⟩ := lemma33c_len_bounds (α := 1 - β₁ - β₂) c9 c8 (by linarith) (by linarith)
  obtain ⟨l3, l3'⟩ := lemma33c_len_bounds (α := 1 - (2 * β₁ + β₂) / 2 - (1 - β₁ - β₂)) c9 c8
    (by linarith) (by linarith)
  exact ⟨c1, c2, c3, c4, c5, c6, l1, l1', l2, l2', l3, l3', c7⟩
/-- LEAF: P0069 page 48, proof of Lemma 33, the region R, centred: "for (beta1, beta2) in R we
apply Theorem 4 with N^2 L, LM, M, T2 in place of M, N, L, T. Thus (3.5) holds with X = Y^2",
for the principal character and a well-spaced set inside [-h, h] with 2h <= T2 = Y / (q Q), the
shape of Theorem 4 on page 12. Here alpha1 = (1 + beta2 - beta1)/2, alpha2 = (1 - beta2)/2;
(3.6) follows from (5.14) and (3.7) from beta1 <= c2, for theta just below 1/2 + theta2/4. Only
M needs (3.2). CONDITIONAL on Theorem 4. HARD. -/
theorem kept52_lemma33_R_centred (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ h : ℝ, 0 ≤ h → 2 * h ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ h) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, β₂ ≤ β₁ → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        2*β₂-(2*(1/16-1/10^5))+ε ≤ β₁ → β₁ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨B', c₁', c₂', hc₁', hc₂', hwin⟩ := lemma33c_R_window B c₁ c₂ hc₁ hc₂
  obtain ⟨ε₀, hε₀, h4'⟩ := h4 B'
  have hε'pos : 0 < min (ε / 16) (ε₀ / 2) := lt_min (by linarith) (by linarith)
  have hε'lt : min (ε / 16) (ε₀ / 2) < ε₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hε'le : min (ε / 16) (ε₀ / 2) ≤ ε / 16 := min_le_left _ _
  have hc1 : (1 : ℝ) ≤ 2 * (11 / 20 + ε) := by linarith
  have hcpos : (0 : ℝ) < 2 * (11 / 20 + ε) := by linarith
  obtain ⟨C, hC⟩ := h4' _ hε'pos hε'lt c₁' c₂' hc₁' hc₂'
    (fun A' => K A' * (2 * (11 / 20 + ε)) ^ A') A hA
  obtain ⟨C₀, hsz⟩ := lemma33c_R_sizes hε hε8
  refine ⟨max |C| C₀, ?_⟩
  intro x hx q hq hqQ h hh0 hh S hS hsp β₁ β₂ h1 h2 h3 h5 eL eM eN hL hM hN h32
  obtain ⟨hx1, hY, hX2, hqX, hT2, hTX, ha1, ha1', ha2, ha2', ha3, ha3', hhT⟩ :=
    hsz x (le_trans (le_max_right _ _) hx) q hq hqQ β₁ β₂ h1 h2 h3 h5
  obtain ⟨hθ1, hθ2⟩ := lemma33c_theta_range hε hε8
  obtain ⟨h36, h37⟩ := lemma33c_R_exponents hε hε8 h1 h2 h3 h5
  have hlog : Real.log ((x ^ (11 / 20 + ε)) ^ 2) = 2 * (11 / 20 + ε) * Real.log x := by
    rw [Real.log_pow, Real.log_rpow (by linarith)]
    push_cast
    ring
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  obtain ⟨a, b, e, hab, hbb, heb, hpoly⟩ :=
    hwin ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂)) ((x ^ (11 / 20 + ε)) ^ β₁)
      ((x ^ (11 / 20 + ε)) ^ β₂) (Real.rpow_pos_of_pos hY _) (Real.rpow_pos_of_pos hY _)
      (Real.rpow_pos_of_pos hY _) eL eM eN hL hM hN
  have h32' : ∀ A' : ℝ, 0 < A' → ∀ p ∈ S.map
      ⟨fun t : ℝ => (t, (1 : DirichletCharacter ℂ q)), fun _ _ h => (Prod.mk.inj h).1⟩,
      ‖Thm4.dirPoly e c₁' c₂'
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2)) p.2
          (Thm4.half p.1)‖ ≤
        (fun A' => K A' * (2 * (11 / 20 + ε)) ^ A') A' *
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2)) ^ (1 / 2 : ℝ) *
          Real.log ((x ^ (11 / 20 + ε)) ^ 2) ^ (-A') := by
    intro A' hA' p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp
    have h0 := h32 A' hA' t ht
    have hcc : (2 * (11 / 20 + ε)) ^ A' * (2 * (11 / 20 + ε)) ^ (-A') = 1 := by
      rw [← Real.rpow_add hcpos]
      simp
    show ‖Thm4.dirPoly e c₁' c₂'
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2))
          (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
        K A' * (2 * (11 / 20 + ε)) ^ A' *
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2)) ^ (1 / 2 : ℝ) *
          Real.log ((x ^ (11 / 20 + ε)) ^ 2) ^ (-A')
    rw [lemma33c_len_M hY, (hpoly q 1 _).2.2, hlog, Real.mul_rpow hcpos.le hlogx]
    refine h0.trans (le_of_eq ?_)
    linear_combination
      (-(K A' * ((x ^ (11 / 20 + ε)) ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))) * hcc
  have key := hC (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) ((1 + β₂ - β₁) / 2)
    ((1 - β₂) / 2) ((x ^ (11 / 20 + ε)) ^ 2) ((x ^ (11 / 20 + ε)) ^ 2)
    (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q) q
    (S.map ⟨fun t : ℝ => (t, (1 : DirichletCharacter ℂ q)), fun _ _ h => (Prod.mk.inj h).1⟩)
    a b e (by linarith) hθ2 (by linarith) (by linarith) hX2 (Or.inl rfl) hq hqX hT2 hTX
    (by field_simp) ha1 ha1' ha2 ha2' ha3 ha3'
    (by
      intro p hp p' hp' hne _
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp hp'
      exact hsp t ht t' ht' (fun h => hne (by rw [h])))
    (by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp
      have := hS t ht
      show |t| ≤ _
      linarith)
    hab hbb heb h32'
  rw [Finset.sum_map] at key
  have hsum : ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 =
      ∑ t ∈ S, ‖Thm4.dirPoly a c₁' c₂' (((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 + β₂ - β₁) / 2))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly b c₁' c₂' (((x ^ (11 / 20 + ε)) ^ 2) ^ ((1 - β₂) / 2))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly e c₁' c₂'
              (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 + β₂ - β₁) / 2 - (1 - β₂) / 2))
              (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [lemma33c_len_NNL hY, lemma33c_len_LM hY, lemma33c_len_M hY, (hpoly q 1 _).1,
      (hpoly q 1 _).2.1, (hpoly q 1 _).2.2, ← norm_pow]
    congr 1
    ring
  rw [hsum]
  refine le_trans key ?_
  have hsqrt : ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 / 2 : ℝ) = x ^ (11 / 20 + ε) := by
    rw [← Real.rpow_natCast (x ^ (11 / 20 + ε)) 2, ← Real.rpow_mul hY.le]
    norm_num
  rw [hsqrt, hlog, Real.mul_rpow hcpos.le hlogx]
  have hLg : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx _
  have hcA : (2 * (11 / 20 + ε)) ^ (-A) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith)
  have hcA0 : 0 ≤ (2 * (11 / 20 + ε)) ^ (-A) := Real.rpow_nonneg hcpos.le _
  have e1 : (2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A) ≤ Real.log x ^ (-A) :=
    mul_le_of_le_one_left hLg hcA
  have e0 : 0 ≤ (2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A) := mul_nonneg hcA0 hLg
  have hCle : C ≤ max |C| C₀ := le_trans (le_abs_self C) (le_max_left _ _)
  have hC0 : 0 ≤ max |C| C₀ := le_trans (abs_nonneg C) (le_max_left _ _)
  calc C * x ^ (11 / 20 + ε) * ((2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A))
      ≤ max |C| C₀ * x ^ (11 / 20 + ε) * ((2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hY.le) e0
    _ ≤ max |C| C₀ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_left e1 (mul_nonneg hC0 hY.le)

/-- LEAF: P0069 page 48, proof of Lemma 33, the region P1, centred: "to get P1 we use M^2 N,
L^2, N in place of M, N, L", with X = Y^2 and T2 in place of T, for the principal character and
a well-spaced set inside [-h, h] with 2h <= T2 = Y / (q Q), the shape of Theorem 4 on page 12.
Here alpha1 = (2 beta1 + beta2)/2, alpha2 = 1 - beta1 - beta2; (3.6) is the P1 inequality and
(3.7) follows from beta2 <= c2. Only N needs (3.2). CONDITIONAL on Theorem 4. HARD. -/
theorem kept52_lemma33_P1_centred (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ h : ℝ, 0 ≤ h → 2 * h ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, |t| ≤ h) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        β₂ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
        |4*β₁+3*β₂-2| ≤ 2*(1/16-1/10^5)-ε →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨B', c₁', c₂', hc₁', hc₂', hwin⟩ := lemma33c_P1_window B c₁ c₂ hc₁ hc₂
  obtain ⟨ε₀, hε₀, h4'⟩ := h4 B'
  have hε'pos : 0 < min (ε / 16) (ε₀ / 2) := lt_min (by linarith) (by linarith)
  have hε'lt : min (ε / 16) (ε₀ / 2) < ε₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hε'le : min (ε / 16) (ε₀ / 2) ≤ ε / 16 := min_le_left _ _
  have hc1 : (1 : ℝ) ≤ 2 * (11 / 20 + ε) := by linarith
  have hcpos : (0 : ℝ) < 2 * (11 / 20 + ε) := by linarith
  obtain ⟨C, hC⟩ := h4' _ hε'pos hε'lt c₁' c₂' hc₁' hc₂'
    (fun A' => K A' * (2 * (11 / 20 + ε)) ^ A') A hA
  obtain ⟨C₀, hsz⟩ := lemma33c_P1_sizes hε hε8
  refine ⟨max |C| C₀, ?_⟩
  intro x hx q hq hqQ h hh0 hh S hS hsp β₁ β₂ h1 h2 h3 eL eM eN hL hM hN h32
  obtain ⟨hx1, hY, hX2, hqX, hT2, hTX, ha1, ha1', ha2, ha2', ha3, ha3', hhT⟩ :=
    hsz x (le_trans (le_max_right _ _) hx) q hq hqQ β₁ β₂ h1 h2 h3
  obtain ⟨hθ1, hθ2⟩ := lemma33c_theta_range hε hε8
  obtain ⟨h36, h37⟩ := lemma33c_P1_exponents hε hε8 h1 h2 h3
  have hlog : Real.log ((x ^ (11 / 20 + ε)) ^ 2) = 2 * (11 / 20 + ε) * Real.log x := by
    rw [Real.log_pow, Real.log_rpow (by linarith)]
    push_cast
    ring
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hq0 : (q : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  obtain ⟨a, b, e, hab, hbb, heb, hpoly⟩ :=
    hwin ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂)) ((x ^ (11 / 20 + ε)) ^ β₁)
      ((x ^ (11 / 20 + ε)) ^ β₂) (Real.rpow_pos_of_pos hY _) (Real.rpow_pos_of_pos hY _)
      (Real.rpow_pos_of_pos hY _) eL eM eN hL hM hN
  have h32' : ∀ A' : ℝ, 0 < A' → ∀ p ∈ S.map
      ⟨fun t : ℝ => (t, (1 : DirichletCharacter ℂ q)), fun _ _ h => (Prod.mk.inj h).1⟩,
      ‖Thm4.dirPoly e c₁' c₂'
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (2 * β₁ + β₂) / 2 - (1 - β₁ - β₂))) p.2
          (Thm4.half p.1)‖ ≤
        (fun A' => K A' * (2 * (11 / 20 + ε)) ^ A') A' *
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (2 * β₁ + β₂) / 2 - (1 - β₁ - β₂))) ^ (1 / 2 : ℝ) *
          Real.log ((x ^ (11 / 20 + ε)) ^ 2) ^ (-A') := by
    intro A' hA' p hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp
    have h0 := h32 A' hA' t ht
    have hcc : (2 * (11 / 20 + ε)) ^ A' * (2 * (11 / 20 + ε)) ^ (-A') = 1 := by
      rw [← Real.rpow_add hcpos]
      simp
    show ‖Thm4.dirPoly e c₁' c₂'
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (2 * β₁ + β₂) / 2 - (1 - β₁ - β₂)))
          (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ ≤
        K A' * (2 * (11 / 20 + ε)) ^ A' *
          (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (2 * β₁ + β₂) / 2 - (1 - β₁ - β₂))) ^ (1 / 2 : ℝ) *
          Real.log ((x ^ (11 / 20 + ε)) ^ 2) ^ (-A')
    rw [lemma33c_len_N hY, (hpoly q 1 _).2.2, hlog, Real.mul_rpow hcpos.le hlogx]
    refine h0.trans (le_of_eq ?_)
    linear_combination
      (-(K A' * ((x ^ (11 / 20 + ε)) ^ β₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A'))) * hcc
  have key := hC (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16) ((2 * β₁ + β₂) / 2)
    (1 - β₁ - β₂) ((x ^ (11 / 20 + ε)) ^ 2) ((x ^ (11 / 20 + ε)) ^ 2)
    (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (1 / 2 + 2 * (1 / 16 - 1 / 10 ^ 5) / 4 - ε / 16)) / q) q
    (S.map ⟨fun t : ℝ => (t, (1 : DirichletCharacter ℂ q)), fun _ _ h => (Prod.mk.inj h).1⟩)
    a b e (by linarith) hθ2 (by linarith) (by linarith) hX2 (Or.inl rfl) hq hqX hT2 hTX
    (by field_simp) ha1 ha1' ha2 ha2' ha3 ha3'
    (by
      intro p hp p' hp' hne _
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨t', ht', rfl⟩ := Finset.mem_map.mp hp'
      exact hsp t ht t' ht' (fun h => hne (by rw [h])))
    (by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp hp
      have := hS t ht
      show |t| ≤ _
      linarith)
    hab hbb heb h32'
  rw [Finset.sum_map] at key
  have hsum : ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 =
      ∑ t ∈ S, ‖Thm4.dirPoly a c₁' c₂' (((x ^ (11 / 20 + ε)) ^ 2) ^ ((2 * β₁ + β₂) / 2))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly b c₁' c₂' (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly e c₁' c₂'
              (((x ^ (11 / 20 + ε)) ^ 2) ^ (1 - (2 * β₁ + β₂) / 2 - (1 - β₁ - β₂)))
              (1 : DirichletCharacter ℂ q) (Thm4.half t)‖ := by
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [lemma33c_len_MMN hY, lemma33c_len_LL hY, lemma33c_len_N hY, (hpoly q 1 _).1,
      (hpoly q 1 _).2.1, (hpoly q 1 _).2.2, ← norm_pow]
    congr 1
    ring
  rw [hsum]
  refine le_trans key ?_
  have hsqrt : ((x ^ (11 / 20 + ε)) ^ 2) ^ (1 / 2 : ℝ) = x ^ (11 / 20 + ε) := by
    rw [← Real.rpow_natCast (x ^ (11 / 20 + ε)) 2, ← Real.rpow_mul hY.le]
    norm_num
  rw [hsqrt, hlog, Real.mul_rpow hcpos.le hlogx]
  have hLg : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlogx _
  have hcA : (2 * (11 / 20 + ε)) ^ (-A) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hc1 (by linarith)
  have hcA0 : 0 ≤ (2 * (11 / 20 + ε)) ^ (-A) := Real.rpow_nonneg hcpos.le _
  have e1 : (2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A) ≤ Real.log x ^ (-A) :=
    mul_le_of_le_one_left hLg hcA
  have e0 : 0 ≤ (2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A) := mul_nonneg hcA0 hLg
  have hCle : C ≤ max |C| C₀ := le_trans (le_abs_self C) (le_max_left _ _)
  have hC0 : 0 ≤ max |C| C₀ := le_trans (abs_nonneg C) (le_max_left _ _)
  calc C * x ^ (11 / 20 + ε) * ((2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A))
      ≤ max |C| C₀ * x ^ (11 / 20 + ε) * ((2 * (11 / 20 + ε)) ^ (-A) * Real.log x ^ (-A)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCle hY.le) e0
    _ ≤ max |C| C₀ * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
        mul_le_mul_of_nonneg_left e1 (mul_nonneg hC0 hY.le)

/-- P0069 page 48, "if t is in [T, T + T2]": the exact statement of the LEAF kept52_lemma33_R
of Burst1129Lemma33BlockSplit, from its centred form kept52_lemma33_R_centred by the move of the
block to the origin. PROVED from that LEAF, so CONDITIONAL on it and on the cited Theorem 4. -/
theorem kept52_lemma33_R_of_centred (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, β₂ ≤ β₁ → (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        2*β₂-(2*(1/16-1/10^5))+ε ≤ β₁ → β₁ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₁) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨C, hC⟩ := kept52_lemma33_R_centred h4 hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ a b hab hlen S hS hsp β₁ β₂ h1 h2 h3 h5 eL eM eN hL hM hN h32
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℝ, T0 = (a + b) / 2 := ⟨_, rfl⟩
  have key := hC x hx q hq hqQ ((b - a) / 2) (by linarith) (by linarith)
    (S.image (fun t => t - T0)) (shift_image_abs hS hT0) (shift_image_spaced T0 hsp)
    β₁ β₂ h1 h2 h3 h5
    (fun n => eL n * (n : ℂ) ^ (-((T0 : ℂ) * I))) (fun n => eM n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (fun n => eN n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (kept52_coeffBound_shift hL T0) (kept52_coeffBound_shift hM T0)
    (kept52_coeffBound_shift hN T0)
    (fun A' hA' s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      rw [← kept52_dirPoly_shift eM, sub_add_cancel]
      exact h32 A' hA' t ht)
  rw [shift_sum] at key
  exact key

/-- P0069 page 48, "if t is in [T, T + T2]": the exact statement of the LEAF kept52_lemma33_P1
of Burst1129Lemma33BlockSplit, from its centred form kept52_lemma33_P1_centred by the move of
the block to the origin. PROVED from that LEAF, so CONDITIONAL on it and on the cited
Theorem 4. -/
theorem kept52_lemma33_P1_of_centred (h4 : Thm4.Theorem4Paper) {ε : ℝ} (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 10 ^ 8) :
    ∀ B c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ → ∀ K : ℝ → ℝ, ∀ A : ℝ, 0 < A → ∃ C : ℝ,
      ∀ x : ℝ, C ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ sieveQ ε x →
      ∀ a b : ℝ, a ≤ b → b - a ≤ x ^ (11 / 20 + ε) / (q * sieveQ ε x) →
      ∀ S : Finset ℝ, (∀ t ∈ S, a ≤ t ∧ t ≤ b) →
        (∀ t ∈ S, ∀ t' ∈ S, t ≠ t' → 1 ≤ |t - t'|) →
      ∀ β₁ β₂ : ℝ, (1+7*(2*(1/16-1/10^5)))/15-ε ≤ β₂ →
        β₂ ≤ (36*(2*(1/16-1/10^5))-2)/11-ε →
        |4*β₁+3*β₂-2| ≤ 2*(1/16-1/10^5)-ε →
      ∀ eL eM eN : ℕ → ℂ, Thm4.CoeffBound eL B → Thm4.CoeffBound eM B →
        Thm4.CoeffBound eN B →
        (∀ A' : ℝ, 0 < A' → ∀ t ∈ S,
          ‖Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ≤
            K A' * ((x ^ (11 / 20 + ε)) ^ β₂) ^ (1 / 2 : ℝ) * Real.log x ^ (-A')) →
        ∑ t ∈ S, ‖Thm4.dirPoly eL c₁ c₂ ((x ^ (11 / 20 + ε)) ^ (1 - β₁ - β₂))
              (1 : DirichletCharacter ℂ q) (Thm4.half t) *
            Thm4.dirPoly eM c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₁) (1 : DirichletCharacter ℂ q)
              (Thm4.half t) *
            Thm4.dirPoly eN c₁ c₂ ((x ^ (11 / 20 + ε)) ^ β₂) (1 : DirichletCharacter ℂ q)
              (Thm4.half t)‖ ^ 2 ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro B c₁ c₂ hc₁ hc₂ K A hA
  obtain ⟨C, hC⟩ := kept52_lemma33_P1_centred h4 hε hε8 B c₁ c₂ hc₁ hc₂ K A hA
  refine ⟨C, ?_⟩
  intro x hx q hq hqQ a b hab hlen S hS hsp β₁ β₂ h1 h2 h3 eL eM eN hL hM hN h32
  obtain ⟨T0, hT0⟩ : ∃ T0 : ℝ, T0 = (a + b) / 2 := ⟨_, rfl⟩
  have key := hC x hx q hq hqQ ((b - a) / 2) (by linarith) (by linarith)
    (S.image (fun t => t - T0)) (shift_image_abs hS hT0) (shift_image_spaced T0 hsp)
    β₁ β₂ h1 h2 h3
    (fun n => eL n * (n : ℂ) ^ (-((T0 : ℂ) * I))) (fun n => eM n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (fun n => eN n * (n : ℂ) ^ (-((T0 : ℂ) * I)))
    (kept52_coeffBound_shift hL T0) (kept52_coeffBound_shift hM T0)
    (kept52_coeffBound_shift hN T0)
    (fun A' hA' s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      rw [← kept52_dirPoly_shift eN, sub_add_cancel]
      exact h32 A' hA' t ht)
  rw [shift_sum] at key
  exact key

end LeanLab.BHP1997.DecompC165d
