import LeanLab.GoldbachGaps.Goldston1990Cor1
import LeanLab.LZPowersOfTwo.Burst8PNT
import Mathlib
import LeanLab.GoldbachGaps.Goldston1990Main
import LeanLab.GoldbachGaps.Goldston1990Sec5
import LeanLab.GoldbachGaps.Goldston1990Display10
import LeanLab.GoldbachGaps.VarianceTransfer
import LeanLab.BrunGap.Uniform

namespace LeanLab.GoldbachGaps.DecompJ205
open Real Chebyshev Finset Filter Topology
open LeanLab.GoldbachGaps.Goldston1990

lemma fejer_eq (N K : ℕ) (hNK : K ≤ N) :
    fejer N K = ∑ n ∈ Icc (N - K) (N + K), ((K : ℝ) - |(n : ℝ) - N|) * Rg n := by
  unfold fejer
  apply sum_bij (fun j _ => j + N - K)
  case hi =>
    intro a ha
    simp only [mem_range] at ha
    simp only [mem_Icc]
    have h1 : N - K ≤ a + N - K := by omega
    have h2 : a + N - K ≤ N + K := by omega
    exact ⟨h1, h2⟩
  case h =>
    intro a ha
    simp only [mem_range] at ha
    congr 2
    · have h1 : ((a + N - K : ℕ) : ℝ) = (a : ℝ) + (N : ℝ) - (K : ℝ) := by
        have : a + N ≥ K := by omega
        rw [Nat.cast_sub this, Nat.cast_add]
      rw [h1]
      have : (a : ℝ) + (N : ℝ) - (K : ℝ) - (N : ℝ) = (a : ℝ) - (K : ℝ) := by ring
      rw [this]
    · have h1 : N + a - K = a + N - K := by omega
      rw [h1]
  case i_inj =>
    intro a1 ha1 a2 ha2 heq
    omega
  case i_surj =>
    intro b hb
    simp only [mem_Icc] at hb
    use b - (N - K)
    have h1 : N - K ≤ b := hb.1
    have h2 : b ≤ N + K := hb.2
    refine ⟨?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega

/-- `Σ_{|n| ≤ K} R(N + n)` in both spellings, for `K ≤ N`. -/
lemma Rsum_eq_Icc (N K : ℕ) (hKN : K ≤ N) :
    ∑ n ∈ Icc (N - K) (N + K), Rg n = Rsum N K := by
  symm
  unfold Rsum
  apply sum_bij (fun j _ => j + N - K)
  case hi =>
    intro a ha
    simp only [mem_range] at ha
    simp only [mem_Icc]
    omega
  case h =>
    intro a ha
    congr 1
    omega
  case i_inj =>
    intro a1 ha1 a2 ha2 heq
    omega
  case i_surj =>
    intro b hb
    simp only [mem_Icc] at hb
    refine ⟨b - (N - K), ?_, ?_⟩
    · simp only [mem_range]
      omega
    · omega

/-- LEAF p. 291, display (7) and the line above it: `S(K) ~ K² N` from the Theorem when
`J(N, K) = o(K² N)`. The range is the Theorem's, `1 ≤ K ≤ N / log³ N`, which also excludes
`K = 0`, where both quotients are `0`. `K → ∞` is needed for the Theorem's `O(K N)` term. It is
implied in the paper: for bounded `K` most `x ≤ N` have no prime in `(x, x + K]`, so `J` is about
`K² N`. -/
theorem leaf_fejer_asymp (K : ℕ → ℕ)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3)
    (hinf : Tendsto K atTop atTop) :
    Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0) →
    Tendsto (fun N : ℕ => fejer N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 1) := by
  intro hJ
  obtain ⟨C, hC, hT⟩ := theorem6_proved
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨N0, hN0⟩ := hT (δ / 3) (by positivity)
  have e1 : ∀ᶠ N : ℕ in atTop, Jg N (K N) / ((K N : ℝ) ^ 2 * N) < δ / 3 :=
    hJ.eventually (Iio_mem_nhds (by positivity))
  have e2 : ∀ᶠ N : ℕ in atTop, C * ((K N : ℝ))⁻¹ < δ / 3 := by
    have h1 : Tendsto (fun N : ℕ => ((K N : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hinf)
    have h2 : Tendsto (fun N : ℕ => C * ((K N : ℝ))⁻¹) atTop (nhds (C * 0)) :=
      tendsto_const_nhds.mul h1
    rw [mul_zero] at h2
    exact h2.eventually (Iio_mem_nhds (by positivity))
  have e3 : ∀ᶠ N : ℕ in atTop, N0 ≤ N := eventually_ge_atTop N0
  obtain ⟨M, hM⟩ := eventually_atTop.1 (e1.and (e2.and (e3.and hK)))
  refine ⟨M, fun N hN => ?_⟩
  obtain ⟨h1, h2, h3, h4a, h4b⟩ := hM N hN
  have hKpos : (0 : ℝ) < K N := by exact_mod_cast h4a
  -- the range `1 ≤ K ≤ N / log³ N` forces `N > 1`
  have hq : (1 : ℝ) ≤ (N : ℝ) / Real.log N ^ 3 := le_trans (by exact_mod_cast h4a) h4b
  have hL3 : 0 < Real.log N ^ 3 := by
    rcases lt_trichotomy (Real.log N ^ 3) 0 with h | h | h
    · have hle : (N : ℝ) / Real.log N ^ 3 ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) h.le
      linarith
    · rw [h, div_zero] at h4b
      linarith
    · exact h
  have hlogpos : 0 < Real.log N := by
    by_contra h
    push_neg at h
    exact absurd hL3 (not_lt.mpr ((by decide : Odd 3).pow_nonpos h))
  have hN1 : (1 : ℝ) < N := (Real.log_pos_iff (Nat.cast_nonneg N)).mp hlogpos
  have hNpos : (0 : ℝ) < N := by linarith
  have hD : 0 < (K N : ℝ) ^ 2 * N := by positivity
  rw [Real.dist_eq]
  have hrw : fejer N (K N) / ((K N : ℝ) ^ 2 * N) - 1 =
      (fejer N (K N) - (K N : ℝ) ^ 2 * N) / ((K N : ℝ) ^ 2 * N) := by
    field_simp
  rw [hrw, abs_div, abs_of_pos hD, div_lt_iff₀ hD]
  have hJ' : Jg N (K N) < δ / 3 * ((K N : ℝ) ^ 2 * N) := by
    rwa [div_lt_iff₀ hD] at h1
  have hCK : C * (K N : ℝ) * N < δ / 3 * ((K N : ℝ) ^ 2 * N) := by
    have hm := mul_lt_mul_of_pos_right h2 hD
    have he : C * ((K N : ℝ))⁻¹ * ((K N : ℝ) ^ 2 * N) = C * (K N : ℝ) * N := by
      field_simp
    rwa [he] at hm
  have hT' := hN0 N h3 (K N) h4a h4b
  have heps : δ / 3 * ((K N : ℝ) ^ 2 * N) * 3 = δ * ((K N : ℝ) ^ 2 * N) := by ring
  linarith

/-- PROVED p. 292: `S(K) - S(K - h) ≤ h Σ_{|n| ≤ K} R(N + n)`, so the backward difference quotient
is the lower bound. The old leaf ran the forward difference this way and was false. -/
theorem leaf_sum_R_lower (N K h : ℕ) (hpos : 0 < h) (hK : h ≤ K) (hKN : K ≤ N) :
    (fejer N K - fejer N (K - h)) / (h : ℝ) ≤ ∑ n ∈ Icc (N - K) (N + K), Rg n := by
  rw [Rsum_eq_Icc N K hKN, div_le_iff₀ (by exact_mod_cast hpos), mul_comm]
  exact fejer_diff_lower N K h hK

/-- PROVED p. 292: `h Σ_{|n| ≤ K} R(N + n) ≤ S(K + h) - S(K)`, so the forward difference quotient
is the upper bound. -/
theorem leaf_sum_R_upper (N K h : ℕ) (hpos : 0 < h) (hKN : K ≤ N) :
    ∑ n ∈ Icc (N - K) (N + K), Rg n ≤ (fejer N (K + h) - fejer N K) / (h : ℝ) := by
  rw [Rsum_eq_Icc N K hKN, le_div_iff₀ (by exact_mod_cast hpos), mul_comm]
  exact fejer_diff_upper N K h

/-- The shape of the conclusion of `leaf_sum_R_asymp`, at one `K`: the hypotheses of Corollary 1
give `Σ_{|n| ≤ K} R(N + n) ~ 2 K N`. -/
def SumRAsymp (K : ℕ → ℕ) : Prop :=
  (∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3) →
    Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0) →
    Tendsto (fun N : ℕ => (∑ n ∈ Icc (N - K N) (N + K N), Rg n) / (2 * (K N : ℝ) * N)) atTop (nhds 1)

/-- P0030 page 287 display 10: vanishing normalized variance forces K above log N / 4. -/
theorem width_eventually_gt_log (K : ℕ → ℕ)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N)
    (hJ : Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0)) :
    ∀ᶠ N : ℕ in atTop, Real.log N / 4 < K N := by
  obtain ⟨N0, hN0⟩ := no_detection_below_log_proved (1 / 4) (by norm_num) (by norm_num)
  have he : ∀ᶠ N : ℕ in atTop,
      Jg N (K N) / ((K N : ℝ) ^ 2 * N) < 1 :=
    hJ.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hK, he, eventually_ge_atTop N0, eventually_ge_atTop 1] with N hK1 hJ1 hN hN1
  have hD : 0 < (K N : ℝ) ^ 2 * N := by
    have hk : (0 : ℝ) < K N := by exact_mod_cast hK1
    have hn : (0 : ℝ) < N := by exact_mod_cast hN1
    positivity
  have hJlt : Jg N (K N) < (K N : ℝ) ^ 2 * N := by
    simpa using (div_lt_iff₀ hD).mp hJ1
  by_contra h
  have hc := hN0 N hN (K N) hK1 (by push Not at h; linarith)
  exact hc hJlt

/-- P0030 p. 292 and U-1613 trapezoid support. The number of a below K with a at most s and s minus a below h is min of K and s plus one, minus the natural difference of s plus one and h. -/
theorem rectangle_fiber_card (K h s : ℕ) :
    ((range K).filter (fun a => a ≤ s ∧ s - a < h)).card =
      min K (s + 1) - (s + 1 - h) := by
  have he : (range K).filter (fun a => a ≤ s ∧ s - a < h) =
      Ico (s + 1 - h) (min K (s + 1)) := by
    ext a
    simp only [mem_filter, mem_range, mem_Ico, lt_min_iff]
    omega
  rw [he, Nat.card_Ico]

/-- P0030 p. 292 and U-1613 trapezoid support. A rectangular double sum of f at a plus b is the single sum of f times the exact trapezoid pair count. -/
theorem rectangle_group (K h : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ range K, ∑ b ∈ range h, f (a + b) =
      ∑ s ∈ range (K + h),
        ((min K (s + 1) - (s + 1 - h) : ℕ) : ℝ) * f s := by
  have hi : ∀ a ∈ range K, ∑ b ∈ range h, f (a + b) =
      ∑ s ∈ range (K + h), if a ≤ s ∧ s - a < h then f s else 0 := by
    intro a ha
    rw [← sum_filter]
    apply sum_bij (fun b _ => a + b)
    · intro b hb
      simp only [mem_filter, mem_range] at hb ⊢
      have := mem_range.mp ha
      omega
    case h =>
      intro b hb
      simp
    case i_inj =>
      intro b hb c hc he
      omega
    case i_surj =>
      intro s hs
      simp only [mem_filter, mem_range] at hs
      refine ⟨s - a, mem_range.mpr hs.2.2, ?_⟩
      omega
  rw [sum_congr rfl hi]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [← sum_filter, sum_const, nsmul_eq_mul, rectangle_fiber_card]

/-- P0030 p. 292 and U-1613 trapezoid support. Every trapezoid pair count is at most h. -/
theorem trapezoid_weight_le (K h s : ℕ) :
    min K (s + 1) - (s + 1 - h) ≤ h := by
  omega

/-- P0030 p. 292 and U-1613 trapezoid support. The pair count equals h on the plateau where h is at most s plus one and s is below K. -/
theorem trapezoid_weight_plateau (K h s : ℕ) (hhs : h ≤ s + 1) (hsK : s < K) :
    min K (s + 1) - (s + 1 - h) = h := by
  omega

/-- P0030 p. 292 and U-1613 reflected trapezoid support. The centered reflected theta product equals the uncentered product minus both first moment terms plus K h times N minus one. -/
theorem trapezoid_covariance_expansion (N K h : ℕ) (hN : 1 ≤ N) :
    (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K) - θ m - K) *
      (θ (((N - m : ℕ) : ℝ) + h) - θ (N - m : ℕ) - h)) =
      (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K) - θ m) * (θ (((N - m : ℕ) : ℝ) + h) - θ (N - m : ℕ))) -
      h * (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K) - θ m)) - K * (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + h) - θ m)) +
      (K : ℝ) * h * ((N : ℝ) - 1) := by
  let X : ℕ → ℝ := fun m => θ ((m : ℝ) + K) - θ m
  let Y : ℕ → ℝ := fun m => θ ((m : ℝ) + h) - θ m
  change (∑ m ∈ Ico 1 N, (X m - K) * (Y (N - m) - h)) =
    (∑ m ∈ Ico 1 N, X m * Y (N - m)) -
    h * (∑ m ∈ Ico 1 N, X m) - K * (∑ m ∈ Ico 1 N, Y m) +
    (K : ℝ) * h * ((N : ℝ) - 1)
  have hr : ∑ m ∈ Ico 1 N, Y (N - m) = ∑ m ∈ Ico 1 N, Y m := by
    simpa using (Finset.sum_Ico_reflect Y 1 (n := N) (m := N) (by omega))
  simp_rw [sub_mul, mul_sub, sum_sub_distrib]
  simp only [← sum_mul, ← mul_sum, sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub hN, Nat.cast_one, hr]
  ring

/-- P0030 p. 292 and U-1613 reflected trapezoid support. The reflected covariance divided by K squared N is at most the square root of j times twice j plus two, where j is J divided by K squared N and h is at most K. -/
theorem trapezoid_covariance_normalized_le (N K h : ℕ) (hN : 1 ≤ N)
    (hK : 1 ≤ K) (hhK : h ≤ K) :
    |(∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K) - θ m - K) *
      (θ (((N - m : ℕ) : ℝ) + h) - θ (N - m : ℕ) - h))| / ((K : ℝ) ^ 2 * N) ≤
      Real.sqrt ((Jg N K / ((K : ℝ) ^ 2 * N)) *
        (2 * (Jg N K / ((K : ℝ) ^ 2 * N)) + 2)) := by
  let E : ℝ := (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K) - θ m - K) *
      (θ (((N - m : ℕ) : ℝ) + h) - θ (N - m : ℕ) - h))
  let D : ℝ := (K : ℝ) ^ 2 * N
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hk : (0 : ℝ) < K := by exact_mod_cast hK
  have hD : 0 < D := by dsimp [D]; positivity
  have hJN : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hJ : 0 ≤ Jg N K := jg_nonneg hJN _
  have hH : 0 ≤ Jg N h := jg_nonneg hJN _
  have hc : |E| ≤ Real.sqrt (Jg N K) * Real.sqrt (Jg N h) :=
    reflected_window_covariance_le N K h hN
  have hh : Jg N h ≤ 2 * Jg N K + 2 * D := by
    have hs := jg_small_width_le hJN (Nat.cast_nonneg h)
      (show (h : ℝ) ≤ K by exact_mod_cast hhK)
    dsimp [D]
    nlinarith [sq_nonneg (K : ℝ)]
  have hc2 : E ^ 2 ≤ Jg N K * Jg N h := by
    have hs := mul_self_le_mul_self (abs_nonneg E) hc
    simpa only [← sq, sq_abs, mul_pow, Real.sq_sqrt hJ, Real.sq_sqrt hH] using hs
  change |E| / D ≤ Real.sqrt ((Jg N K / D) * (2 * (Jg N K / D) + 2))
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, sq_abs, div_le_iff₀ (sq_pos_of_pos hD)]
  calc E ^ 2 ≤ Jg N K * Jg N h := hc2
       _ ≤ Jg N K * (2 * Jg N K + 2 * D) := mul_le_mul_of_nonneg_left hh hJ
       _ = Jg N K / D * (2 * (Jg N K / D) + 2) * D ^ 2 := by field_simp

/-- P0030 pp. 290 and 292, range bookkeeping. The theorem range K at most N divided by log cubed N implies K divided by N tends to zero. -/
theorem width_div_center_tendsto_zero (K : ℕ → ℕ)
    (hK : ∀ᶠ N : ℕ in atTop, (K N : ℝ) ≤ N / Real.log N ^ 3) :
    Tendsto (fun N : ℕ => (K N : ℝ) / N) atTop (nhds 0) := by
  have hi : Tendsto (fun N : ℕ => (Real.log N)⁻¹ ^ 3) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).pow 3
  apply squeeze_zero' (Eventually.of_forall fun N => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ hi
  filter_upwards [hK, eventually_ge_atTop 2] with N hKN hN
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ hn (by positivity)]
  simpa only [one_mul] using (le_div_iff₀ (by positivity : 0 < Real.log N ^ 3)).mp hKN

/-- P0030 p. 286 display 5, ordered prime representations. The full convolution of log p on primes equals the weighted ordered representation function R. -/
theorem Rg_eq_prime_convolution (n : ℕ) : Thm6.conv Thm6.lp n = Rg n := by
  unfold Thm6.conv
  rw [sum_range_succ]
  have hz : Thm6.lp n * Thm6.lp (n-n) = 0 := by simp [Thm6.lp]
  rw [hz, add_zero]
  unfold Rg
  apply sum_congr rfl
  intro p hp
  unfold Thm6.lp
  by_cases h1 : p.Prime <;> by_cases h2 : (n-p).Prime <;> simp [h1,h2]

/-- P0030 p. 292 and U-1613 finite trapezoid convolution support. The inner reflected window sum reindexes to the middle interval of the full convolution at N plus a plus b plus two. -/
theorem trapezoid_window_reindex (N a b : ℕ) (F : ℕ → ℝ) :
    ∑ m ∈ Ico 1 N, F (m + 1 + a) * F (N - m + 1 + b) =
      ∑ p ∈ Ico (a + 2) (N + a + 1), F p * F (N + a + b + 2 - p) := by
  apply sum_bij (fun m _ => m + 1 + a)
  case hi =>
    intro m hm
    simp only [mem_Ico] at hm ⊢
    omega
  case i_inj =>
    intro m hm m' hm' he
    omega
  case i_surj =>
    intro p hp
    simp only [mem_Ico] at hp
    refine ⟨p - (a + 1), ?_, ?_⟩
    · simp only [mem_Ico]; omega
    · omega
  case h =>
    intro m hm
    have := mem_Ico.mp hm
    congr 2
    omega

/-- P0030 p. 292 and U-1613 finite trapezoid convolution support. For r at most l at most n plus one, removing the middle interval from a sum whose terms on zero through n lie between zero and B leaves a nonnegative error bounded by the removed index count times B. -/
theorem trapezoid_chunk_error (f : ℕ → ℝ) (n l r : ℕ) (hrl : r ≤ l) (hln : l ≤ n + 1)
    (B : ℝ) (hf : ∀ p < n + 1, 0 ≤ f p ∧ f p ≤ B) :
    0 ≤ (∑ p ∈ range (n + 1), f p) - ∑ p ∈ Ico r l, f p ∧
    (∑ p ∈ range (n + 1), f p) - ∑ p ∈ Ico r l, f p ≤
      ((r : ℝ) + (n + 1 - l : ℕ)) * B := by
  have he : (∑ p ∈ range (n + 1), f p) - ∑ p ∈ Ico r l, f p =
      (∑ p ∈ range r, f p) + ∑ p ∈ Ico l (n + 1), f p := by
    rw [← sum_range_add_sum_Ico f (hrl.trans hln),
      ← sum_Ico_consecutive f hrl hln]
    ring
  rw [he]
  constructor
  · exact add_nonneg
      (sum_nonneg fun p hp => (hf p ((mem_range.mp hp).trans_le (hrl.trans hln))).1)
      (sum_nonneg fun p hp => (hf p (mem_Ico.mp hp).2).1)
  · have h1 : ∑ p ∈ range r, f p ≤ (r : ℝ) * B := by
      calc _ ≤ ∑ p ∈ range r, B := sum_le_sum fun p hp =>
             (hf p ((mem_range.mp hp).trans_le (hrl.trans hln))).2
           _ = _ := by simp
    have h2 : ∑ p ∈ Ico l (n + 1), f p ≤ ((n + 1 - l : ℕ) : ℝ) * B := by
      calc _ ≤ ∑ p ∈ Ico l (n + 1), B := sum_le_sum fun p hp =>
             (hf p (mem_Ico.mp hp).2).2
           _ = _ := by simp
    nlinarith

/-- P0030 p. 290 display 25 and p. 292, U-1613 discrete trapezoid support. For N at least one and coefficients between zero and nonnegative L on zero through N plus K plus h plus two, the full rectangular convolution exceeds the reflected window product by at most K h times K plus h plus two times L squared. -/
theorem trapezoid_convolution_error (N K h : ℕ) (hN : 1 ≤ N) (F : ℕ → ℝ) (L : ℝ)
    (hL : 0 ≤ L) (hF : ∀ p ≤ N + K + h + 2, 0 ≤ F p ∧ F p ≤ L) :
    0 ≤ (∑ a ∈ range K, ∑ b ∈ range h, Thm6.conv F (N + a + b + 2)) -
      (∑ m ∈ Ico 1 N, (∑ a ∈ range K, F (m + 1 + a)) *
        (∑ b ∈ range h, F (N - m + 1 + b))) ∧
    (∑ a ∈ range K, ∑ b ∈ range h, Thm6.conv F (N + a + b + 2)) -
      (∑ m ∈ Ico 1 N, (∑ a ∈ range K, F (m + 1 + a)) *
        (∑ b ∈ range h, F (N - m + 1 + b))) ≤
      (K : ℝ) * h * (K + h + 2) * L ^ 2 := by
  let B : ℝ := (K + h + 2) * L ^ 2
  have hi : ∀ a ∈ range K, ∀ b ∈ range h,
      0 ≤ Thm6.conv F (N + a + b + 2) -
        (∑ m ∈ Ico 1 N, F (m + 1 + a) * F (N - m + 1 + b)) ∧
      Thm6.conv F (N + a + b + 2) -
        (∑ m ∈ Ico 1 N, F (m + 1 + a) * F (N - m + 1 + b)) ≤ B := by
    intro a ha b hb
    have haK := mem_range.mp ha
    have hbh := mem_range.mp hb
    let n := N + a + b + 2
    let f : ℕ → ℝ := fun p => F p * F (n - p)
    have hf : ∀ p < n + 1, 0 ≤ f p ∧ f p ≤ L ^ 2 := by
      intro p hp
      have hpM : p ≤ N + K + h + 2 := by dsimp [n] at hp; omega
      have hqM : n - p ≤ N + K + h + 2 := by dsimp [n]; omega
      obtain ⟨hp0, hpL⟩ := hF p hpM
      obtain ⟨hq0, hqL⟩ := hF (n - p) hqM
      refine ⟨mul_nonneg hp0 hq0, ?_⟩
      exact (mul_le_mul hpL hqL hq0 hL).trans_eq (pow_two L).symm
    have hc := trapezoid_chunk_error f n (N + a + 1) (a + 2) (by omega) (by dsimp [n]; omega) (L ^ 2) hf
    have he := trapezoid_window_reindex N a b F
    change 0 ≤ Thm6.conv F n - (∑ p ∈ Ico (a + 2) (N + a + 1), f p) ∧
      Thm6.conv F n - (∑ p ∈ Ico (a + 2) (N + a + 1), f p) ≤
        ((a + 2 : ℕ) + ((n + 1 - (N + a + 1) : ℕ) : ℝ)) * L ^ 2 at hc
    have hh : n + 1 - (N + a + 1) = b + 2 := by dsimp [n]; omega
    rw [hh] at hc
    change (∑ m ∈ Ico 1 N, F (m + 1 + a) * F (N - m + 1 + b)) =
      ∑ p ∈ Ico (a + 2) (N + a + 1), f p at he
    rw [← he] at hc
    refine ⟨hc.1, hc.2.trans ?_⟩
    dsimp [B]
    have hw : (a : ℝ) + 2 + (b + 2) ≤ K + h + 2 := by
      have haR : (a : ℝ) + 1 ≤ K := by exact_mod_cast haK
      have hbR : (b : ℝ) + 1 ≤ h := by exact_mod_cast hbh
      linarith
    push_cast
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg L)
  have hT : (∑ m ∈ Ico 1 N, (∑ a ∈ range K, F (m + 1 + a)) *
      (∑ b ∈ range h, F (N - m + 1 + b))) =
      ∑ a ∈ range K, ∑ b ∈ range h, ∑ m ∈ Ico 1 N,
        F (m + 1 + a) * F (N - m + 1 + b) := by
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [sum_comm]
  rw [hT]
  have he : (∑ a ∈ range K, ∑ b ∈ range h, Thm6.conv F (N + a + b + 2)) -
      (∑ a ∈ range K, ∑ b ∈ range h, ∑ m ∈ Ico 1 N,
        F (m + 1 + a) * F (N - m + 1 + b)) =
      ∑ a ∈ range K, ∑ b ∈ range h, (Thm6.conv F (N + a + b + 2) -
        ∑ m ∈ Ico 1 N, F (m + 1 + a) * F (N - m + 1 + b)) := by
    simp_rw [sum_sub_distrib]
  rw [he]
  constructor
  · exact sum_nonneg fun a ha => sum_nonneg fun b hb => (hi a ha b hb).1
  · calc _ ≤ ∑ a ∈ range K, ∑ b ∈ range h, B :=
           sum_le_sum fun a ha => sum_le_sum fun b hb => (hi a ha b hb).2
         _ = (K : ℝ) * h * (K + h + 2) * L ^ 2 := by simp [B]; ring

/-- P0030 p. 290 display 25 and p. 292, U-1613 discrete trapezoid support. For N at least one, the weighted representation rectangle exceeds the discrete theta product by a nonnegative truncation error at most K h times K plus h plus two times log squared of N plus K plus h plus two. -/
theorem prime_trapezoid_edge_bound (N K h : ℕ) (hN : 1 ≤ N) :
    0 ≤ (∑ a ∈ range K, ∑ b ∈ range h, Rg (N + a + b + 2)) -
      (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K) - θ m) *
        (θ (((N - m : ℕ) : ℝ) + h) - θ (N - m : ℕ))) ∧
    (∑ a ∈ range K, ∑ b ∈ range h, Rg (N + a + b + 2)) -
      (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K) - θ m) *
        (θ (((N - m : ℕ) : ℝ) + h) - θ (N - m : ℕ))) ≤
      (K : ℝ) * h * (K + h + 2) * Real.log ((N + K + h + 2 : ℕ) : ℝ) ^ 2 := by
  have hc := trapezoid_convolution_error N K h hN Thm6.lp
    (Real.log ((N + K + h + 2 : ℕ) : ℝ))
    (Real.log_natCast_nonneg _) (fun p hp => ⟨Thm6.lp_nonneg p, Thm6.lp_le hp⟩)
  simp_rw [Rg_eq_prime_convolution, ← D10.win_eq] at hc
  exact hc

/-- P0030 p. 292, passage from R to r in Corollary 1. The forward weighted sum divided by log squared of N plus K is at most the forward count of ordered prime pairs. -/
theorem rg_interval_ge (N K : ℕ) :
    (∑ n ∈ Icc N (N + K), Rg n) / Real.log (N + K) ^ 2 ≤
      ∑ n ∈ Icc N (N + K), (rg n : ℝ) := by
  rcases eq_or_lt_of_le (sq_nonneg (Real.log (N + K))) with h0 | hpos
  · rw [← h0, div_zero]
    exact sum_nonneg fun _ _ => Nat.cast_nonneg _
  rw [div_le_iff₀ hpos, sum_mul]
  apply sum_le_sum
  intro n hn
  have hb := Rg_le_rg (n := n) (M := N + K) (mem_Icc.mp hn).2
  push_cast at hb
  exact hb

/-- P0030 p. 292, passage from R to r in Corollary 1. For y greater than one, the forward prime pair count is at most the weighted sum divided by log squared y plus two times the product of K plus one and y plus one. -/
theorem rg_interval_le (N K : ℕ) {y : ℝ} (hy : 1 < y) :
    (∑ n ∈ Icc N (N + K), (rg n : ℝ)) ≤
      (∑ n ∈ Icc N (N + K), Rg n) / Real.log y ^ 2 +
        ((K : ℝ) + 1) * (2 * (y + 1)) := by
  calc _ ≤ ∑ n ∈ Icc N (N + K), (Rg n / Real.log y ^ 2 + 2 * (y + 1)) :=
         sum_le_sum fun n _ => rg_le_Rg n hy
       _ = _ := by
         rw [sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul, Nat.card_Icc]
         have he : N + K + 1 - N = K + 1 := by omega
         rw [he]
         push_cast
         ring

set_option maxHeartbeats 1000000 in

/-- P0030 p. 292, passage from R to r in Corollary 1. In the sealed size range, a forward R asymptotic implies the forward r asymptotic with log squared N removed. -/
theorem rg_interval_asymp_of_Rg (K : ℕ → ℕ)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3)
    (hR : Tendsto (fun N : ℕ => (∑ n ∈ Icc N (N + K N), Rg n) /
      ((K N : ℝ) * N)) atTop (nhds 1)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc N (N + K N), (rg n : ℝ)) /
      ((K N : ℝ) * N / Real.log N ^ 2)) atTop (nhds 1) := by
  let S : ℕ → ℕ → ℝ := fun N k => ∑ n ∈ Icc N (N + k), Rg n
  let T : ℕ → ℕ → ℝ := fun N k => ∑ n ∈ Icc N (N + k), (rg n : ℝ)
  change Tendsto (fun N : ℕ => T N (K N) / ((K N : ℝ) * N / Real.log N ^ 2)) atTop (nhds 1)

  rw [Metric.tendsto_atTop]
  intro δ0 hδ0
  set δ := min δ0 1 with hδdef
  have hδ : 0 < δ := lt_min hδ0 one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  set ε := min (1 / 5 : ℝ) (δ / 10) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε5 : ε ≤ 1 / 5 := min_le_left _ _
  have hεδ : ε ≤ δ / 10 := min_le_right _ _
  have aR : Tendsto (fun N : ℕ => S N (K N) / ((K N : ℝ) * N)) atTop (nhds 1) := hR
  rw [Metric.tendsto_atTop] at aR
  obtain ⟨A1, hA1⟩ := aR (δ / 4) (by positivity)
  have tL := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have eL : ∀ᶠ N : ℕ in atTop, max (max 1 (64 / ε ^ 2)) (max (8 / δ) (48 / δ)) ≤ Real.log N :=
    tL.eventually_ge_atTop _
  have t4 : Tendsto (fun N : ℕ => Real.log N ^ 4 / (1 * (N : ℝ) + 0)) atTop (nhds 0) :=
    (Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero).comp tendsto_natCast_atTop_atTop
  have e4 : ∀ᶠ N : ℕ in atTop, Real.log N ^ 4 / (1 * (N : ℝ) + 0) < δ / 48 :=
    t4.eventually (Iio_mem_nhds (by positivity))
  have eN : ∀ᶠ N : ℕ in atTop, A1 ≤ N := eventually_ge_atTop A1
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eL.and (e4.and (eN.and (hK.and (eventually_ge_atTop 3)))))
  refine ⟨M, fun N hNM => ?_⟩
  obtain ⟨hLb, h4, hNA, ⟨hK1, hKupper⟩, hN3⟩ := hM N hNM
  set L := Real.log N with hLdef
  have hL1 : 1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLb
  have hL64 : 64 / ε ^ 2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLb
  have hL8 : 8 / δ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLb
  have hL24 : 48 / δ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLb
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hkpos : (0 : ℝ) < K N := by exact_mod_cast hK1
  have hKN : (K N : ℝ) ≤ N := by exact_mod_cast K_le_N hN3 hKupper
  have hL0 : 0 < L := by linarith
  -- the R sum
  have hR := hA1 N hNA
  have hD : (0 : ℝ) < K N * N := by positivity
  rw [Real.dist_eq, abs_lt] at hR
  have hRlo : (1 - δ / 4) * (K N * N) ≤ S N (K N) := by
    have := hR.1; rw [lt_sub_iff_add_lt, lt_div_iff₀ hD] at this; nlinarith
  have hRhi : S N (K N) ≤ (1 + δ / 4) * (K N * N) := by
    have := hR.2; rw [sub_lt_iff_lt_add, div_lt_iff₀ hD] at this; nlinarith
  have hδδ : δ ≤ δ0 := min_le_left _ _
  have hL24' : 24 ≤ δ * L := by rw [div_le_iff₀ hδ] at hL24; linarith
  have hR0 : 0 ≤ S N (K N) := le_trans (by nlinarith) hRlo
  rw [show T N (K N) / (K N * N / L ^ 2) = T N (K N) * L ^ 2 / (K N * N) by
    field_simp]
  rw [Real.dist_eq, abs_lt]
  constructor
  · -- lower bound
    have hlog2 : Real.log ((N : ℝ) + K N) ≤ L + 1 := by
      have h2N : (N : ℝ) + K N ≤ 2 * N := by linarith
      have := Real.log_le_log (by positivity) h2N
      rw [Real.log_mul (by norm_num) hNpos.ne'] at this
      have : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
      linarith
    have hlog0 : 0 < Real.log ((N : ℝ) + K N) := by
      have hN1 : (1 : ℝ) < N := by
        by_contra h; push_neg at h
        have : L ≤ 0 := by rw [hLdef]; exact Real.log_nonpos hNpos.le h
        linarith
      exact Real.log_pos (by linarith)
    have hge := rg_interval_ge N (K N)
    have := cor1_lower hδ hδ1 hL1 hL24' hD hRlo hge hlog0 hlog2
    linarith only [this, hδδ]
  · -- upper bound
    set y : ℝ := N / L ^ 4 with hydef
    have hL4 : 0 < L ^ 4 := by positivity
    have h4' : L ^ 4 / N < δ / 48 := by simpa using h4
    have h4'' : L ^ 4 < δ / 48 * N := by rwa [div_lt_iff₀ hNpos] at h4'
    have hy2 : 2 ≤ y := by
      rw [hydef, le_div_iff₀ hL4]; nlinarith
    have hy1 : 1 < y := by linarith
    have hlogy : (1 - ε) * L ≤ Real.log y := by
      rw [hydef, Real.log_div hNpos.ne' hL4.ne', Real.log_pow]
      have hll : Real.log L ≤ 2 * Real.sqrt L := LeanLab.GoldbachAverage.log_le_two_sqrt hL0
      have hL64' : 64 ≤ ε ^ 2 * L := by rw [div_le_iff₀ (by positivity)] at hL64; linarith
      have hsq : 8 ≤ ε * Real.sqrt L := by
        have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
        have h0 : 0 ≤ ε * Real.sqrt L := by positivity
        nlinarith
      have hsL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0.le
      have : 8 * Real.sqrt L ≤ ε * L := by nlinarith [Real.sqrt_nonneg L]
      push_cast
      linarith
    have hle := rg_interval_le N (K N) hy1
    have hL48' : 24 ≤ (δ / 2) * L := by
      rw [div_le_iff₀ hδ] at hL24
      linarith
    have hEc := cor1_E (k := (K N : ℝ)) (n := (N : ℝ)) (L := L) (δ := δ / 2)
      (y := y) (by exact_mod_cast hK1) hNpos hL1 hL48' (by positivity)
      (by rw [hydef]; field_simp) (by linarith)
    have hE : ((K N : ℝ) + 1) * (2 * (y + 1)) * L ^ 2 ≤ δ / 4 * (K N * N) := by
      calc _ = ((K N : ℝ) + 1) * (2 * (y + 1) * L ^ 2) := by ring
           _ ≤ (2 * K N + 1) * (2 * (y + 1) * L ^ 2) :=
             mul_le_mul_of_nonneg_right (by linarith) (by positivity)
           _ = (2 * K N + 1) * (2 * (y + 1)) * L ^ 2 := by ring
           _ ≤ (δ / 2) / 4 * (2 * K N * N) := hEc
           _ = δ / 4 * (K N * N) := by ring
    have := cor1_upper hδ hδ1 hε hε5 hεδ hL0 hlogy hD hRhi hR0 hle hE
    linarith only [this, hδδ]

private lemma priv_odd_card_below (S : Finset ℕ) (hS : ∀ p ∈ S, 3 ≤ p ∧ Odd p)
    (a : ℕ) (ha : 3 ≤ a ∧ Odd a) (hlt : ∀ p ∈ S, p < a) :
    2 * S.card + 3 ≤ a := by
  have hinj : Set.InjOn (fun p : ℕ => p / 2) (S : Set ℕ) := by
    intro p hp q hq hpq
    change p / 2 = q / 2 at hpq
    have hpodd := Nat.odd_iff.mp (hS p hp).2
    have hqodd := Nat.odd_iff.mp (hS q hq).2
    omega
  have hsub : S.image (fun p => p / 2) ⊆ Ioo 0 (a / 2) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    have hp3 := (hS p hp).1
    have hpodd := Nat.odd_iff.mp (hS p hp).2
    have haodd := Nat.odd_iff.mp ha.2
    have hpa := hlt p hp
    simp only [mem_Ioo]
    omega
  have hc := card_le_card hsub
  rw [card_image_of_injOn hinj] at hc
  simp only [Nat.card_Ioo] at hc
  have haodd := Nat.odd_iff.mp ha.2
  omega
private lemma priv_odd_product_sq_le_card (S : Finset ℕ) (hS : ∀ p ∈ S, 3 ≤ p ∧ Odd p) :
    (∏ p ∈ S, (1 + 1 / (p : ℝ))) ^ 2 ≤ (S.card : ℝ) + 1 := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hlt ih =>
    have haS : a ∉ S := fun h => lt_irrefl a (hlt a h)
    have ha := hS a (mem_insert_self a S)
    have hS' : ∀ p ∈ S, 3 ≤ p ∧ Odd p := fun p hp => hS p (mem_insert_of_mem hp)
    have ih' := ih hS'
    have hrank := priv_odd_card_below S hS' a ha hlt
    have haR : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hrankR : 2 * (S.card : ℝ) + 3 ≤ a := by exact_mod_cast hrank
    have hlocal : (1 + 1 / (a : ℝ)) ^ 2 * ((S.card : ℝ) + 1) ≤ (S.card : ℝ) + 2 := by
      rw [show (1 + 1 / (a : ℝ)) = ((a : ℝ) + 1) / a by field_simp,
        div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hrankR haR.le
      have hc : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      nlinarith
    rw [prod_insert haS, mul_pow, card_insert_of_notMem haS]
    push_cast
    calc (1 + 1 / (a : ℝ)) ^ 2 * (∏ p ∈ S, (1 + 1 / (p : ℝ))) ^ 2
        ≤ (1 + 1 / (a : ℝ)) ^ 2 * ((S.card : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left ih' (sq_nonneg _)
      _ ≤ (S.card : ℝ) + 1 + 1 := by linarith
private lemma priv_singProd_sq_le_card (n : ℕ) :
    LeanLab.SchnirelmannGoldbach.singProd n ^ 2 ≤
      (9 / 4 : ℝ) * ((n.primeFactors.card : ℝ) + 1) := by
  let S := n.primeFactors.erase 2
  have hS : ∀ p ∈ S, 3 ≤ p ∧ Odd p := by
    intro p hp
    obtain ⟨hp2, hp⟩ := mem_erase.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hodd := (hprime.eq_two_or_odd').resolve_left hp2
    exact ⟨by have := hprime.two_le; omega, hodd⟩
  have hodd := priv_odd_product_sq_le_card S hS
  have hcard : (S.card : ℝ) ≤ n.primeFactors.card := by
    exact_mod_cast card_le_card (erase_subset 2 n.primeFactors)
  unfold LeanLab.SchnirelmannGoldbach.singProd
  by_cases h2 : 2 ∈ n.primeFactors
  · have heq : (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ))) =
        (3 / 2 : ℝ) * ∏ p ∈ S, (1 + 1 / (p : ℝ)) := by
      rw [← mul_prod_erase n.primeFactors (fun p => (1 + 1 / (p : ℝ))) h2]
      norm_num [S]
    rw [heq, mul_pow]
    nlinarith
  · have heq : S = n.primeFactors := erase_eq_of_notMem h2
    rw [heq] at hodd
    have hc : (0 : ℝ) ≤ n.primeFactors.card := Nat.cast_nonneg _
    nlinarith
private lemma priv_singProd_sq_le_log (n : ℕ) (hn : 3 ≤ n) :
    LeanLab.SchnirelmannGoldbach.singProd n ^ 2 ≤ 9 * Real.log n := by
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ) := by
    have h1 : 2 ^ n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p :=
      Finset.pow_card_le_prod _ _ _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have h2 : ∏ p ∈ n.primeFactors, p ≤ n :=
      Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
    exact_mod_cast h1.trans h2
  have hω := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hω
  have hω0 : (0 : ℝ) ≤ n.primeFactors.card := Nat.cast_nonneg _
  have hω2 : (n.primeFactors.card : ℝ) ≤ 2 * Real.log n := by
    nlinarith [Real.log_two_gt_d9]
  have hlog : 1 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < n)).mpr
      (Real.exp_one_lt_three.le.trans hnR)
  have hsp := priv_singProd_sq_le_card n
  nlinarith
private lemma priv_Rg_le_singProd_mul :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      Rg n ≤ C * (n : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n := by
  obtain ⟨C, hC⟩ := LeanLab.SchnirelmannGoldbach.S1u_holds
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n hn => ?_⟩
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hnpos : (0 : ℝ) < n := by linarith
  have hL : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hL2 : 0 < Real.log (n : ℝ) ^ 2 := by positivity
  have hsp : 0 ≤ LeanLab.SchnirelmannGoldbach.singProd n :=
    LeanLab.SchnirelmannGoldbach.singProd_nonneg n
  have hC' := hC n hn n (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hr : (rg n : ℝ) ≤ C * (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n := hC'
  have hr' : (rg n : ℝ) = (LeanLab.SchnirelmannGoldbach.r n : ℝ) := rfl
  rw [hr'] at hr
  have hRg := Rg_le_rg (n := n) (M := n) le_rfl
  have hle : C * (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n ≤
      max C 1 * (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n := by
    have h0 : 0 ≤ (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n := by positivity
    have hm := mul_le_mul_of_nonneg_right (le_max_left C 1) h0
    have e1 : C * ((n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n) =
        C * (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n := by ring
    have e2 : max C 1 * ((n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n) =
        max C 1 * (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n := by ring
    rwa [e1, e2] at hm
  calc Rg n ≤ (rg n : ℝ) * Real.log (n : ℝ) ^ 2 := hRg
    _ ≤ (max C 1 * (n : ℝ) / Real.log (n : ℝ) ^ 2 * LeanLab.SchnirelmannGoldbach.singProd n) * Real.log (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (hr.trans hle) hL2.le
    _ = max C 1 * (n : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n := by
        field_simp
open Real Chebyshev Finset Filter Topology
open LeanLab.GoldbachGaps.Goldston1990
private lemma priv_prod_Icc_self_div_pred (H : ℕ) (hH : 2 ≤ H) :
    (∏ n ∈ Icc 2 H, (n : ℝ) / ((n - 1 : ℕ) : ℝ)) = (H : ℝ) := by
  induction H, hH using Nat.le_induction with
  | base => norm_num
  | succ H hH ih =>
      have hH2 : 2 ≤ H + 1 := by omega
      rw [Finset.prod_Icc_succ_top hH2, ih]
      have hH0 : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
      have hH1 : ((H + 1 : ℕ) : ℝ) = (H : ℝ) + 1 := by push_cast; ring
      have hsub : H + 1 - 1 = H := by omega
      rw [hH1, hsub]
      field_simp
private lemma priv_sum_smooth_inv_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ) :
    (∑ d ∈ (Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ∈ P), (1 : ℝ) / d) ≤
      ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  induction P using Finset.induction_on generalizing N with
  | empty =>
      have hsub : (Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ∈ (∅ : Finset ℕ)) ⊆ {1} := by
        intro d hd
        rw [mem_singleton]
        obtain ⟨hdI, hpf⟩ := mem_filter.mp hd
        by_contra hne
        have h2 : 2 ≤ d := by
          have := mem_Icc.mp hdI
          omega
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hpmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
        have := hpf p hpmem
        simp at this
      calc (∑ d ∈ (Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ∈ (∅ : Finset ℕ)), (1 : ℝ) / d)
          ≤ ∑ d ∈ ({1} : Finset ℕ), (1 : ℝ) / d := by
            apply sum_le_sum_of_subset_of_nonneg hsub
            intro d _ _
            positivity
        _ = 1 := by simp
        _ = ∏ p ∈ (∅ : Finset ℕ), (1 - 1 / (p : ℝ))⁻¹ := by simp
  | insert a P' haP' ih =>
      have ha : a.Prime := hP a (mem_insert_self a P')
      have hP' : ∀ p ∈ P', p.Prime := fun p hp => hP p (mem_insert_of_mem hp)
      have haP : a ∉ P' := haP'
      have ha2 : 2 ≤ a := ha.two_le
      have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have h1a : (0 : ℝ) < 1 - 1 / (a : ℝ) := by
        have hlt : (1 : ℝ) < a := by exact_mod_cast (show 1 < a by omega)
        rw [sub_pos, div_lt_one ha0]
        exact hlt
      let S : Finset ℕ → ℕ → ℝ := fun P N =>
        ∑ d ∈ (Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ∈ P), (1 : ℝ) / d
      have hrec : ∀ N, S (insert a P') N = S P' N + (1 / (a : ℝ)) * S (insert a P') (N / a) := by
        intro N
        dsimp [S]
        let F := (Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ∈ insert a P')
        have hsplit : ∑ d ∈ F, (1 : ℝ) / d =
            (∑ d ∈ F.filter (fun d => ¬ a ∣ d), (1 : ℝ) / d) +
            (∑ d ∈ F.filter (fun d => a ∣ d), (1 : ℝ) / d) := by
          have h := Finset.sum_filter_add_sum_filter_not F (fun d => a ∣ d) (fun d => (1 : ℝ) / d)
          exact h.symm.trans (add_comm _ _)
        rw [hsplit]
        congr 1
        · congr 1
          ext d
          constructor
          · intro hd
            obtain ⟨hdF, hnd⟩ := mem_filter.mp hd
            obtain ⟨hdI, hpf⟩ := mem_filter.mp hdF
            obtain ⟨h1, h2⟩ := mem_Icc.mp hdI
            refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
            intro p hp
            have hmem := hpf p hp
            rcases mem_insert.mp hmem with rfl | h
            · exfalso
              exact hnd (Nat.dvd_of_mem_primeFactors hp)
            · exact h
          · intro hd
            obtain ⟨hdI, hpf⟩ := mem_filter.mp hd
            obtain ⟨h1, h2⟩ := mem_Icc.mp hdI
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1, h2⟩, ?_⟩, ?_⟩
            · intro p hp
              exact mem_insert_of_mem (hpf p hp)
            · intro hdv
              have hmem : a ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨ha, hdv, by omega⟩
              exact haP (hpf a hmem)
        · let E := (Icc 1 (N / a)).filter (fun e => ∀ p ∈ e.primeFactors, p ∈ insert a P')
          have hbij : F.filter (fun d => a ∣ d) = E.image (fun e => a * e) := by
            ext d
            constructor
            · intro hd
              obtain ⟨hdF, hdv⟩ := mem_filter.mp hd
              obtain ⟨hdI, hpf⟩ := mem_filter.mp hdF
              obtain ⟨h1, h2⟩ := mem_Icc.mp hdI
              have hdpos : 0 < d := by omega
              refine mem_image.mpr ⟨d / a, ?_, Nat.mul_div_cancel' hdv⟩
              refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
              · exact Nat.div_pos (Nat.le_of_dvd hdpos hdv) (by omega : 0 < a)
              · exact Nat.div_le_div_right h2
              · intro p hp
                have hpp := Nat.mem_primeFactors.mp hp
                have hpd : p ∣ d := by
                  have hdvd : p ∣ a * (d / a) := dvd_mul_of_dvd_right hpp.2.1 a
                  rwa [Nat.mul_div_cancel' hdv] at hdvd
                have hpmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp.1, hpd, by omega⟩
                exact hpf p hpmem
            · intro hd
              rcases mem_image.mp hd with ⟨e, heE, rfl⟩
              obtain ⟨heI, hpf⟩ := mem_filter.mp heE
              have he12 := mem_Icc.mp heI
              have hene : e ≠ 0 := by omega
              refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, ⟨e, rfl⟩⟩
              · have hpos : 0 < a * e := Nat.mul_pos (by omega) (by omega)
                omega
              · calc a * e ≤ a * (N / a) := Nat.mul_le_mul_left a he12.2
                  _ ≤ N := Nat.mul_div_le N a
              · intro p hp
                have hpp := Nat.mem_primeFactors.mp hp
                rcases (Nat.Prime.dvd_mul hpp.1).mp hpp.2.1 with hpa | hpe
                · have hEq : a = p := (ha.dvd_iff_eq (hpp.1.ne_one)).mp hpa
                  rw [← hEq]
                  exact mem_insert_self a P'
                · have hepmem : p ∈ e.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp.1, hpe, hene⟩
                  exact hpf p hepmem
          rw [hbij, sum_image]
          · rw [mul_sum]
            apply sum_congr rfl
            intro e he
            have heI := (mem_filter.mp he).1
            have he1 : 0 < e := by
              have := mem_Icc.mp heI
              omega
            have heR : (e : ℝ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
            push_cast
            field_simp
          · intro e1 he1 e2 he2 heq
            exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < a) heq
      have hbound : ∀ N, S (insert a P') N ≤ (1 - 1 / (a : ℝ))⁻¹ * S P' N := by
        intro N
        induction N using Nat.strong_induction_on with
        | h N ihN =>
            rcases Nat.eq_zero_or_pos N with rfl | hNpos0
            · simp [S]
            · rw [hrec N]
              have hNa : N / a < N := by
                by_cases haN : a ≤ N
                · exact Nat.div_lt_self hNpos0 (by omega)
                · have hlt : N < a := by omega
                  have h0 : N / a = 0 := Nat.div_eq_of_lt hlt
                  omega
              have hIH := ihN (N / a) hNa
              have hmono : S P' (N / a) ≤ S P' N := by
                dsimp [S]
                apply sum_le_sum_of_subset_of_nonneg
                · intro d hd
                  obtain ⟨hdI, hpf⟩ := mem_filter.mp hd
                  have h12 := mem_Icc.mp hdI
                  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h12.1, by omega⟩, hpf⟩
                · intro d _ _
                  exact div_nonneg zero_le_one (Nat.cast_nonneg d)
              have hstep : (1 / (a : ℝ)) * S (insert a P') (N / a) ≤
                  (1 / (a : ℝ)) * ((1 - 1 / (a : ℝ))⁻¹ * S P' (N / a)) :=
                mul_le_mul_of_nonneg_left hIH (by positivity)
              have hstep2 : (1 / (a : ℝ)) * ((1 - 1 / (a : ℝ))⁻¹ * S P' (N / a)) ≤
                  (1 / (a : ℝ)) * ((1 - 1 / (a : ℝ))⁻¹ * S P' N) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (by positivity)) (by positivity)
              have hcoef : (1 : ℝ) + (1 / (a : ℝ)) * (1 - 1 / (a : ℝ))⁻¹ = (1 - 1 / (a : ℝ))⁻¹ := by
                have h1r : (1 : ℝ) - 1 / (a : ℝ) = ((a : ℝ) - 1) / (a : ℝ) := by field_simp
                rw [h1r, inv_div]
                have hne : (a : ℝ) - 1 ≠ 0 := by
                  have : (2 : ℝ) ≤ a := by exact_mod_cast ha2
                  linarith
                field_simp
                ring
              calc S P' N + (1 / (a : ℝ)) * S (insert a P') (N / a)
                  ≤ S P' N + (1 / (a : ℝ)) * ((1 - 1 / (a : ℝ))⁻¹ * S P' N) := by linarith
                _ = (1 + (1 / (a : ℝ)) * (1 - 1 / (a : ℝ))⁻¹) * S P' N := by ring
                _ = (1 - 1 / (a : ℝ))⁻¹ * S P' N := by rw [hcoef]
      have ih' := ih hP'
      calc S (insert a P') N
          ≤ (1 - 1 / (a : ℝ))⁻¹ * S P' N := hbound N
        _ ≤ (1 - 1 / (a : ℝ))⁻¹ * (∏ p ∈ P', (1 - 1 / (p : ℝ))⁻¹) :=
            mul_le_mul_of_nonneg_left (ih' N) (by positivity)
        _ = (∏ p ∈ insert a P', (1 - 1 / (p : ℝ))⁻¹) := by
            rw [prod_insert haP']
private lemma priv_smooth_inv_le (H N : ℕ) (hH : 2 ≤ H) :
    (∑ d ∈ (Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H), (1 : ℝ) / d) ≤ (H : ℝ) := by
  classical
  set P : Finset ℕ := (Icc 2 H).filter Nat.Prime with hPdef
  have hP : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hsub : (Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H) ⊆
      (Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ∈ P) := by
    intro d hd
    obtain ⟨hdI, hpf⟩ := mem_filter.mp hd
    refine mem_filter.mpr ⟨hdI, fun p hp => ?_⟩
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hle := hpf p hp
    have hp2 := hpp.two_le
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp2, hle⟩, hpp⟩
  have h1 : (∑ d ∈ (Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H), (1 : ℝ) / d) ≤
      ∑ d ∈ (Icc 1 N).filter (fun d => ∀ p ∈ d.primeFactors, p ∈ P), (1 : ℝ) / d := by
    apply sum_le_sum_of_subset_of_nonneg hsub
    intro d _ _
    exact div_nonneg zero_le_one (Nat.cast_nonneg d)
  have h2 := priv_sum_smooth_inv_le P hP N
  have h3 : (∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹) = ∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1) := by
    apply prod_congr rfl
    intro p hp
    have hp2 : 2 ≤ p := (hP p hp).two_le
    have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    field_simp
  rw [h3] at h2
  have h4 : (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) ≤ (H : ℝ) := by
    have hsub2 : P ⊆ Icc 2 H := fun p hp => (mem_filter.mp hp).1
    have hle := Finset.prod_le_prod_of_subset_of_one_le₀ (s := P) (t := Icc 2 H)
      (f := fun n : ℕ => (n : ℝ) / ((n - 1 : ℕ) : ℝ)) hsub2
      (fun p hp => by
        have hp2 := (hP p hp).two_le
        have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
        have hsubn : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ p)]; norm_num
        rw [hsubn]
        apply div_nonneg (by positivity) (by linarith))
      (fun n hn hns => by
        have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
        have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
        have hsubn : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        rw [hsubn, le_div_iff₀ (by linarith)]
        linarith)
    have hPeq : (∏ p ∈ P, (p : ℝ) / ((p : ℝ) - 1)) =
        ∏ p ∈ P, (p : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      apply prod_congr rfl
      intro p hp
      have hp2 := (hP p hp).two_le
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      norm_num
    rw [hPeq]
    exact le_trans hle (le_of_eq (priv_prod_Icc_self_div_pred H hH))
  linarith
private lemma priv_sum_inv_sq_le_two (N : ℕ) :
    (∑ d ∈ Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 := by
  have hstrong : ∀ N : ℕ, (∑ d ∈ Icc 1 N, (1 : ℝ) / (d : ℝ) ^ 2) ≤ 2 - 1 / (N : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · norm_num
        · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
          have hterm : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤
              1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
            have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
            push_cast
            have he : 1 / (N : ℝ) - 1 / ((N : ℝ) + 1) = 1 / ((N : ℝ) * ((N : ℝ) + 1)) := by
              field_simp
              ring
            rw [he]
            apply one_div_le_one_div_of_le (by positivity)
            nlinarith
          linarith
  have h := hstrong N
  have hpos : 0 ≤ (1 : ℝ) / (N : ℝ) := by positivity
  linarith
private lemma priv_card_dvd_Ioc_le (M H d : ℕ) (hd : 1 ≤ d) :
    (((Ioc M (M + H)).filter (fun n => d ∣ n)).card : ℝ) ≤ (H : ℝ) / d + 1 := by
  classical
  have hset : (Ioc 0 (M + H)).filter (fun n => d ∣ n) =
      (Ioc 0 M).filter (fun n => d ∣ n) ∪ (Ioc M (M + H)).filter (fun n => d ∣ n) := by
    ext n
    simp only [mem_filter, mem_union, mem_Ioc]
    constructor
    · rintro ⟨⟨h0, h2⟩, hdvd⟩
      by_cases hM : n ≤ M
      · exact Or.inl ⟨⟨h0, hM⟩, hdvd⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hdvd⟩
    · rintro (⟨⟨h0, h1⟩, hdvd⟩ | ⟨⟨h1, h2⟩, hdvd⟩)
      · exact ⟨⟨h0, by omega⟩, hdvd⟩
      · exact ⟨⟨by omega, h2⟩, hdvd⟩
  have hdisj : Disjoint ((Ioc 0 M).filter (fun n => d ∣ n))
      ((Ioc M (M + H)).filter (fun n => d ∣ n)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [mem_filter, mem_Ioc] at h1 h2
    omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [← hset] at hcard
  have hdiff : ((Ioc M (M + H)).filter (fun n => d ∣ n)).card =
      ((Ioc 0 (M + H)).filter (fun n => d ∣ n)).card -
      ((Ioc 0 M).filter (fun n => d ∣ n)).card := by omega
  rw [hdiff, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div]
  have hle : M / d ≤ (M + H) / d := Nat.div_le_div_right (by omega)
  rw [Nat.cast_sub hle]
  have hkey : (M + H) / d ≤ M / d + H / d + 1 := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < d)]
    have hM := Nat.div_add_mod M d
    have hH := Nat.div_add_mod H d
    have hmodM := Nat.mod_lt M (by omega : 0 < d)
    have hmodH := Nat.mod_lt H (by omega : 0 < d)
    have hsum : M + H = d * (M / d) + d * (H / d) + (M % d + H % d) := by
      have h1 := hM
      have h2 := hH
      omega
    have hbound : M % d + H % d ≤ 2 * d - 2 := by omega
    have hdist : d * (M / d + H / d + 1) = d * (M / d) + d * (H / d) + d := by ring
    have hR : d * (M / d + H / d + 1) + (d - 1) =
        d * (M / d) + d * (H / d) + (2 * d - 1) := by
      rw [hdist]; omega
    rw [hR]
    omega
  have hle_div : (((H / d : ℕ) : ℝ)) ≤ (H : ℝ) / d := Nat.cast_div_le
  have h1 : (((M + H) / d : ℕ) : ℝ) ≤ ((M / d : ℕ) : ℝ) + ((H / d : ℕ) : ℝ) + 1 := by
    exact_mod_cast hkey
  linarith
private lemma priv_singProd_small_le_sum (n H : ℕ) (hn : 1 ≤ n) :
    (∏ p ∈ n.primeFactors.filter (fun p => p ≤ H), (1 + 1 / (p : ℝ))) ≤
      ∑ d ∈ (Icc 1 n).filter (fun d => d ∣ n ∧ ∀ p ∈ d.primeFactors, p ≤ H), (1 : ℝ) / d := by
  classical
  let S := n.primeFactors.filter (fun p => p ≤ H)
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hprod : (∏ p ∈ S, (1 + 1 / (p : ℝ))) =
      ∑ t ∈ S.powerset, (1 : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ) := by
    rw [show (∏ p ∈ S, (1 + 1 / (p : ℝ))) = ∏ p ∈ S, (1 / (p : ℝ) + 1) by
      apply prod_congr rfl; intro p _; ring]
    rw [Finset.prod_add]
    apply sum_congr rfl
    intro t ht
    rw [show (∏ p ∈ S \ t, (1 : ℝ)) = 1 by simp, mul_one]
    have he : (∏ i ∈ t, (1 : ℝ) / (i : ℝ)) = (∏ i ∈ t, (i : ℝ))⁻¹ := by
      rw [← Finset.prod_inv_distrib]
      apply prod_congr rfl
      intro i _
      rw [one_div]
    rw [he]
    push_cast
    rw [one_div]
  rw [hprod]
  let D := (Icc 1 n).filter (fun d => d ∣ n ∧ ∀ p ∈ d.primeFactors, p ≤ H)
  have hsub : S.powerset.image (fun t => ∏ p ∈ t, p) ⊆ D := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    have htS : t ⊆ S := mem_powerset.mp ht
    have hpr : ∀ p ∈ t, p.Prime := fun p hp => hSprime p (htS hp)
    have hpf : (∏ p ∈ t, p).primeFactors = t := Nat.primeFactors_prod hpr
    have hdvd : (∏ p ∈ t, p) ∣ ∏ p ∈ n.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset t n.primeFactors (fun p => p) (fun p hp => (mem_filter.mp (htS hp)).1)
    have hdvdn : (∏ p ∈ t, p) ∣ n := hdvd.trans (Nat.prod_primeFactors_dvd n)
    have hpos : 0 < ∏ p ∈ t, p := Finset.prod_pos (fun p hp => (hpr p hp).pos)
    have hpos1 : (1 : ℕ) ≤ ∏ p ∈ t, p := by omega
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hpos1, Nat.le_of_dvd (by omega) hdvdn⟩, hdvdn, ?_⟩
    intro p hp
    rw [hpf] at hp
    exact (mem_filter.mp (htS hp)).2
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (S.powerset : Set (Finset ℕ)) := by
    intro t1 ht1 t2 ht2 heq
    have h1 : (∏ p ∈ t1, p).primeFactors = t1 :=
      Nat.primeFactors_prod (fun p hp => hSprime p (mem_powerset.mp ht1 hp))
    have h2 : (∏ p ∈ t2, p).primeFactors = t2 :=
      Nat.primeFactors_prod (fun p hp => hSprime p (mem_powerset.mp ht2 hp))
    change (∏ p ∈ t1, p) = (∏ p ∈ t2, p) at heq
    rw [← h1, heq, h2]
  calc ∑ t ∈ S.powerset, (1 : ℝ) / ((∏ p ∈ t, p : ℕ) : ℝ)
      = ∑ d ∈ S.powerset.image (fun t => ∏ p ∈ t, p), (1 : ℝ) / d := by
          rw [Finset.sum_image hinj]
    _ ≤ ∑ d ∈ D, (1 : ℝ) / d := by
          apply sum_le_sum_of_subset_of_nonneg hsub
          intro d _ _
          exact div_nonneg zero_le_one (Nat.cast_nonneg d)
private lemma priv_singProd_big_le (n M H : ℕ) (hn : 1 ≤ n) (hnM : n ≤ M + H)
    (hH : 2 ≤ H) (hcond : Real.log ((M + H : ℕ) : ℝ) ≤
      ((H + 1 : ℕ) : ℝ) * Real.log ((H + 1 : ℕ) : ℝ)) :
    (∏ p ∈ n.primeFactors.filter (fun p => H < p), (1 + 1 / (p : ℝ))) ≤ 3 := by
  classical
  let B := n.primeFactors.filter (fun p => H < p)
  have hBprime : ∀ p ∈ B, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hBgt : ∀ p ∈ B, H < p := fun p hp => (mem_filter.mp hp).2
  have hprod_le : (∏ p ∈ B, (1 + 1 / (p : ℝ))) ≤ Real.exp (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) := by
    rw [Real.exp_sum]
    classical
    refine Finset.induction_on B ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      refine mul_le_mul ?_ ih (by positivity) (by positivity)
      have := Real.add_one_le_exp (1 / (a : ℝ))
      linarith
  have hsum_le : (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ≤
      Real.log ((M + H : ℕ) : ℝ) / (((H + 1 : ℕ) : ℝ) * Real.log ((H + 1 : ℕ) : ℝ)) := by
    have hH1pos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) := by positivity
    have hlogH : (0 : ℝ) < Real.log ((H + 1 : ℕ) : ℝ) := by
      apply Real.log_pos
      have : (2 : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ H + 1 by omega)
      linarith
    have hpt : ∀ p ∈ B, (1 : ℝ) / (p : ℝ) ≤ 1 / ((H + 1 : ℕ) : ℝ) := by
      intro p hp
      have hpH : H + 1 ≤ p := by have := hBgt p hp; omega
      have hpR : (0 : ℝ) < p := by exact_mod_cast (hBprime p hp).pos
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hpH)
    have hsum1 : (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ≤ (B.card : ℝ) / ((H + 1 : ℕ) : ℝ) := by
      calc ∑ p ∈ B, (1 : ℝ) / (p : ℝ)
          ≤ ∑ p ∈ B, (1 : ℝ) / ((H + 1 : ℕ) : ℝ) := sum_le_sum hpt
        _ = (B.card : ℝ) * (1 / ((H + 1 : ℕ) : ℝ)) := by rw [sum_const]; simp [nsmul_eq_mul]
        _ = (B.card : ℝ) / ((H + 1 : ℕ) : ℝ) := by ring
    have hpow : ((H + 1 : ℕ) : ℝ) ^ B.card ≤ (n : ℝ) := by
      have h1 : (H + 1) ^ B.card ≤ ∏ p ∈ B, p :=
        Finset.pow_card_le_prod B (fun p => p) (H + 1) (fun p hp => by
          have := hBgt p hp; omega)
      have h2 : ∏ p ∈ B, p ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod_of_subset_of_one_le₀ (s := B) (t := n.primeFactors)
          (f := fun p => p) (fun p hp => (mem_filter.mp hp).1)
          (fun p hp => by omega)
          (fun p hp hnot => by
            have := (Nat.prime_of_mem_primeFactors hp).two_le; omega)
      have h3n : ∏ p ∈ n.primeFactors, p ∣ n := Nat.prod_primeFactors_dvd n
      have h3 : ∏ p ∈ n.primeFactors, p ≤ n := Nat.le_of_dvd (by omega) h3n
      exact_mod_cast le_trans h1 (le_trans h2 h3)
    have hcardle : (B.card : ℝ) * Real.log ((H + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ)) := by
      have hpowpos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) ^ B.card := by positivity
      have hlog := Real.log_le_log hpowpos hpow
      rw [Real.log_pow] at hlog
      exact hlog
    have hlogn_le : Real.log ((n : ℝ)) ≤ Real.log ((M + H : ℕ) : ℝ) := by
      apply Real.log_le_log (by exact_mod_cast hn)
      exact_mod_cast hnM
    have hcard : (B.card : ℝ) ≤ Real.log ((M + H : ℕ) : ℝ) / Real.log ((H + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hlogH]
      exact le_trans hcardle hlogn_le
    calc ∑ p ∈ B, (1 : ℝ) / (p : ℝ)
        ≤ (B.card : ℝ) / ((H + 1 : ℕ) : ℝ) := hsum1
      _ ≤ (Real.log ((M + H : ℕ) : ℝ) / Real.log ((H + 1 : ℕ) : ℝ)) / ((H + 1 : ℕ) : ℝ) := by
          have hH1nn : (0 : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by positivity
          exact div_le_div_of_nonneg_right hcard hH1nn
      _ = Real.log ((M + H : ℕ) : ℝ) / (((H + 1 : ℕ) : ℝ) * Real.log ((H + 1 : ℕ) : ℝ)) := by
          field_simp
  have hsum1 : (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) ≤ 1 := by
    have hH1pos : (0 : ℝ) < ((H + 1 : ℕ) : ℝ) * Real.log ((H + 1 : ℕ) : ℝ) := by
      have : (2 : ℝ) ≤ ((H + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ H + 1 by omega)
      have := Real.log_pos (by linarith : (1 : ℝ) < ((H + 1 : ℕ) : ℝ))
      positivity
    have hlogNN : 0 ≤ Real.log ((M + H : ℕ) : ℝ) := by
      apply Real.log_nonneg
      have hn1 : 1 ≤ n := hn
      have : (1 : ℝ) ≤ ((M + H : ℕ) : ℝ) := by exact_mod_cast (le_trans hn1 hnM)
      linarith
    calc ∑ p ∈ B, (1 : ℝ) / (p : ℝ)
        ≤ Real.log ((M + H : ℕ) : ℝ) / (((H + 1 : ℕ) : ℝ) * Real.log ((H + 1 : ℕ) : ℝ)) := hsum_le
      _ ≤ 1 := by rw [div_le_one hH1pos]; exact hcond
  change (∏ p ∈ B, (1 + 1 / (p : ℝ))) ≤ 3
  calc (∏ p ∈ B, (1 + 1 / (p : ℝ))) ≤ Real.exp (∑ p ∈ B, (1 : ℝ) / (p : ℝ)) := hprod_le
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hsum1
    _ ≤ 3 := Real.exp_one_lt_three.le
private lemma priv_sum_singProd_Ioc_le (M H : ℕ) (hH : 2 ≤ H)
    (hcond : Real.log ((M + H : ℕ) : ℝ) ≤
      ((H + 1 : ℕ) : ℝ) * Real.log ((H + 1 : ℕ) : ℝ)) :
    (∑ n ∈ Ioc M (M + H), LeanLab.SchnirelmannGoldbach.singProd n) ≤ 9 * (H : ℝ) := by
  classical
  have hpt : ∀ n ∈ Ioc M (M + H),
      LeanLab.SchnirelmannGoldbach.singProd n ≤
        3 * ∑ d ∈ (Icc 1 (M + H)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H),
          if d ∣ n then (1 : ℝ) / d else 0 := by
    intro n hn
    have hnI := mem_Ioc.mp hn
    have hn1 : 1 ≤ n := by omega
    have hnM : n ≤ M + H := hnI.2
    let S := n.primeFactors.filter (fun p => p ≤ H)
    let B := n.primeFactors.filter (fun p => H < p)
    have hsplit : LeanLab.SchnirelmannGoldbach.singProd n =
        (∏ p ∈ S, (1 + 1 / (p : ℝ))) * (∏ p ∈ B, (1 + 1 / (p : ℝ))) := by
      unfold LeanLab.SchnirelmannGoldbach.singProd
      change (∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ))) = _
      have h := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ H)
        (fun p => (1 + 1 / (p : ℝ)))
      have hB : n.primeFactors.filter (fun p => ¬ p ≤ H) = B := by
        ext p; simp [B, not_le]
      rw [hB] at h
      exact h.symm
    have hsmall := priv_singProd_small_le_sum n H hn1
    have hbig := priv_singProd_big_le n M H hn1 hnM hH hcond
    have hsmall' : (∏ p ∈ S, (1 + 1 / (p : ℝ))) ≤
        ∑ d ∈ (Icc 1 (M + H)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H),
          if d ∣ n then (1 : ℝ) / d else 0 := by
      refine le_trans hsmall ?_
      let D1 := (Icc 1 n).filter (fun d => d ∣ n ∧ ∀ p ∈ d.primeFactors, p ≤ H)
      let D2 := (Icc 1 (M + H)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H)
      have hsub : D1 ⊆ D2 := by
        intro d hd
        obtain ⟨hdI, hdvd, hsm⟩ := mem_filter.mp hd
        have hd12 := mem_Icc.mp hdI
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd12.1, le_trans hd12.2 hnM⟩, hsm⟩
      have hfilt : D2.filter (fun d => d ∣ n) = D1 := by
        ext d
        simp only [D1, D2, mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, hs⟩, hdv⟩
          refine ⟨⟨h1, ?_⟩, hdv, hs⟩
          have hdle : d ≤ n := Nat.le_of_dvd (m := d) (n := n) (by omega) hdv
          omega
        · rintro ⟨⟨h1, h2⟩, hdv, hs⟩
          refine ⟨⟨⟨h1, ?_⟩, hs⟩, hdv⟩
          exact le_trans h2 hnM
      change ∑ d ∈ D1, (1 : ℝ) / d ≤
        ∑ d ∈ D2, if d ∣ n then (1 : ℝ) / d else 0
      calc ∑ d ∈ D1, (1 : ℝ) / d
          = ∑ d ∈ D2.filter (fun d => d ∣ n), (1 : ℝ) / d := by rw [hfilt]
        _ = ∑ d ∈ D2, if d ∣ n then (1 : ℝ) / d else 0 := by
            rw [Finset.sum_filter]
      exact le_of_eq rfl
    rw [hsplit]
    calc (∏ p ∈ S, (1 + 1 / (p : ℝ))) * (∏ p ∈ B, (1 + 1 / (p : ℝ)))
        ≤ (∑ d ∈ (Icc 1 (M + H)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H),
            if d ∣ n then (1 : ℝ) / d else 0) * 3 := by
          exact mul_le_mul hsmall' hbig (by positivity) (by positivity)
      _ = 3 * ∑ d ∈ (Icc 1 (M + H)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H),
            if d ∣ n then (1 : ℝ) / d else 0 := by ring
  calc ∑ n ∈ Ioc M (M + H), LeanLab.SchnirelmannGoldbach.singProd n
      ≤ ∑ n ∈ Ioc M (M + H), 3 * ∑ d ∈ (Icc 1 (M + H)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H),
          if d ∣ n then (1 : ℝ) / d else 0 := by
        apply sum_le_sum hpt
    _ = 3 * ∑ d ∈ (Icc 1 (M + H)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H),
          ∑ n ∈ Ioc M (M + H), if d ∣ n then (1 : ℝ) / d else 0 := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
    _ = 3 * ∑ d ∈ (Icc 1 (M + H)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H),
          (1 : ℝ) / d * (((Ioc M (M + H)).filter (fun n => d ∣ n)).card : ℝ) := by
        congr 1
        apply sum_congr rfl
        intro d hd
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, sum_const]
        simp [nsmul_eq_mul, mul_comm]
    _ ≤ 3 * ∑ d ∈ (Icc 1 (M + H)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H),
          (1 : ℝ) / d * ((H : ℝ) / d + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro d hd
        have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
        apply mul_le_mul_of_nonneg_left
        · exact priv_card_dvd_Ioc_le M H d hd1
        · positivity
    _ ≤ 3 * (2 * (H : ℝ) + (H : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        let P := (Icc 1 (M + H)).filter (fun d => ∀ p ∈ d.primeFactors, p ≤ H)
        have hsum1 : ∑ d ∈ P, (1 : ℝ) / d ≤ (H : ℝ) := priv_smooth_inv_le H (M + H) hH
        have hsum2 : ∑ d ∈ P, (1 : ℝ) / d ^ 2 ≤ 2 := by
          refine le_trans ?_ (priv_sum_inv_sq_le_two (M + H))
          apply sum_le_sum_of_subset_of_nonneg
          · intro d hd
            exact mem_filter.mp hd |>.1
          · intro d _ _
            positivity
        have hsplit : ∑ d ∈ P, (1 : ℝ) / d * ((H : ℝ) / d + 1) =
            (H : ℝ) * ∑ d ∈ P, (1 : ℝ) / d ^ 2 + ∑ d ∈ P, (1 : ℝ) / d := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          apply sum_congr rfl
          intro d hd
          have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
          have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
          field_simp
        rw [hsplit]
        have hnonneg : 0 ≤ ∑ d ∈ P, (1 : ℝ) / d ^ 2 := sum_nonneg fun d _ => by positivity
        nlinarith
    _ = 9 * (H : ℝ) := by ring
private lemma priv_Rg_interval_le :
    ∃ C_edge : ℝ, 0 < C_edge ∧ ∀ M H : ℕ, 2 ≤ H → H ≤ M →
      Real.log ((M + H : ℕ) : ℝ) ≤
        ((H + 1 : ℕ) : ℝ) * Real.log ((H + 1 : ℕ) : ℝ) →
      (∑ n ∈ Ioc M (M + H), Rg n) ≤ C_edge * (H : ℝ) * (M : ℝ) := by
  obtain ⟨C_R, hC_Rpos, hRg⟩ := priv_Rg_le_singProd_mul
  refine ⟨18 * C_R, by positivity, fun M H hH hHM hcond => ?_⟩
  have hsum := priv_sum_singProd_Ioc_le M H hH hcond
  have hpt : ∀ n ∈ Ioc M (M + H),
      Rg n ≤ C_R * ((M + H : ℕ) : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n := by
    intro n hn
    have hnI := mem_Ioc.mp hn
    have hn3 : 3 ≤ n := by omega
    have h := hRg n hn3
    have hnle : (n : ℝ) ≤ ((M + H : ℕ) : ℝ) := by exact_mod_cast hnI.2
    have hsp : 0 ≤ LeanLab.SchnirelmannGoldbach.singProd n :=
      LeanLab.SchnirelmannGoldbach.singProd_nonneg n
    calc Rg n ≤ C_R * (n : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n := h
      _ ≤ C_R * ((M + H : ℕ) : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n := by
          refine mul_le_mul_of_nonneg_right ?_ hsp
          exact mul_le_mul_of_nonneg_left hnle hC_Rpos.le
  calc ∑ n ∈ Ioc M (M + H), Rg n
      ≤ ∑ n ∈ Ioc M (M + H),
          C_R * ((M + H : ℕ) : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n :=
        sum_le_sum hpt
    _ = C_R * ((M + H : ℕ) : ℝ) *
          (∑ n ∈ Ioc M (M + H), LeanLab.SchnirelmannGoldbach.singProd n) := by
        rw [Finset.mul_sum]
    _ ≤ C_R * ((M + H : ℕ) : ℝ) * (9 * (H : ℝ)) := by
        apply mul_le_mul_of_nonneg_left hsum
        positivity
    _ ≤ 18 * C_R * (H : ℝ) * (M : ℝ) := by
        have hMH : M + H ≤ 2 * M := by omega
        have hMHr : ((M + H : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hMH
        have hle := mul_le_mul_of_nonneg_left hMHr (by positivity : (0 : ℝ) ≤ 9 * C_R * (H : ℝ))
        have heq1 : C_R * ((M + H : ℕ) : ℝ) * (9 * (H : ℝ)) =
            9 * C_R * (H : ℝ) * ((M + H : ℕ) : ℝ) := by ring
        have heq2 : 18 * C_R * (H : ℝ) * (M : ℝ) = 9 * C_R * (H : ℝ) * (2 * (M : ℝ)) := by ring
        rw [heq1, heq2]
        exact hle
private theorem priv_theta_window_mean_asymp_A (A L : ℕ → ℕ)
    (hA : Tendsto A atTop atTop)
    (hA1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A N)
    (hL1 : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hLA : Tendsto (fun N : ℕ => (L N : ℝ) / (A N : ℝ)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (∑ m ∈ Ico 1 (A N), (θ ((m : ℝ) + L N) - θ m)) /
      ((L N : ℝ) * (A N : ℝ))) atTop (nhds 1) := by
  let S : ℕ → ℕ → ℝ := fun N k => ∑ m ∈ Ico 1 (A N), (θ ((m : ℝ) + k) - θ m)
  change Tendsto (fun N : ℕ => S N (L N) / ((L N : ℝ) * (A N : ℝ))) atTop (nhds 1)
  let C : ℝ := Real.log 4
  have hAreal : Tendsto (fun N : ℕ => ((A N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hA
  have ht : Tendsto (fun N : ℕ => θ ((A N : ℕ) : ℝ) / ((A N : ℕ) : ℝ)) atTop (nhds 1) :=
    LeanLab.LZPowersOfTwo.Burst8P2.theta_div_tendsto_one_p2.comp hAreal
  have htC : ∀ N, θ ((A N : ℕ) : ℝ) ≤ C * ((A N : ℕ) : ℝ) :=
    fun N => theta_le_log4_mul_x (by positivity)
  have hinv : Tendsto (fun N : ℕ => ((A N : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hAreal
  have hsmall : Tendsto (fun N : ℕ => θ ((1 + L N : ℕ) : ℝ) / ((A N : ℕ) : ℝ)) atTop (nhds 0) := by
    have hu : Tendsto (fun N : ℕ => C * ((L N : ℝ) / (A N : ℝ) + ((A N : ℕ) : ℝ)⁻¹))
        atTop (nhds 0) := by
      simpa using (hLA.add hinv).const_mul C
    apply squeeze_zero' (Eventually.of_forall fun N =>
      div_nonneg (theta_nonneg _) (Nat.cast_nonneg _)) _ hu
    filter_upwards [hA1] with N hA1N
    have hAne : ((A N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show A N ≠ 0 by omega)
    have h1 : θ ((1 + L N : ℕ) : ℝ) ≤ C * (1 + (L N : ℝ)) := by
      have := theta_le_log4_mul_x (x := ((1 + L N : ℕ) : ℝ)) (by positivity)
      push_cast at this
      simpa [C] using this
    calc θ ((1 + L N : ℕ) : ℝ) / ((A N : ℕ) : ℝ)
        ≤ (C * (1 + (L N : ℝ))) / ((A N : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = C * ((L N : ℝ) / (A N : ℝ) + ((A N : ℕ) : ℝ)⁻¹) := by
          field_simp
          ring
  have hlarge : Tendsto (fun N : ℕ => θ (((A N + L N : ℕ)) : ℝ) / ((A N : ℕ) : ℝ))
      atTop (nhds 1) := by
    have hc : Tendsto (fun N : ℕ => A N + L N) atTop atTop :=
      tendsto_atTop_mono (fun N => Nat.le_add_right (A N) (L N)) hA
    have hcr : Tendsto (fun N : ℕ => ((A N + L N : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hc
    have hratio : Tendsto (fun N : ℕ => ((A N + L N : ℕ) : ℝ) / (A N : ℝ)) atTop (nhds 1) := by
      have h : Tendsto (fun N : ℕ => (1 : ℝ) + (L N : ℝ) / (A N : ℝ)) atTop (nhds (1 + 0)) :=
        tendsto_const_nhds.add hLA
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [hA1] with N hA1N
      have hAne : ((A N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show A N ≠ 0 by omega)
      push_cast
      field_simp
    have hp := (LeanLab.LZPowersOfTwo.Burst8P2.theta_div_tendsto_one_p2.comp hcr).mul hratio
    have hp1 : Tendsto (fun N : ℕ =>
        θ ((A N + L N : ℕ) : ℝ) / ((A N + L N : ℕ) : ℝ) *
          (((A N + L N : ℕ) : ℝ) / ((A N : ℕ) : ℝ))) atTop (nhds 1) := by
      simpa using hp
    have hp2 : Tendsto (fun N : ℕ => θ ((A N + L N : ℕ) : ℝ) / ((A N : ℕ) : ℝ))
        atTop (nhds 1) := by
      apply hp1.congr'
      filter_upwards [hA1] with N hA1N
      have hAne : ((A N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show A N ≠ 0 by omega)
      have hALne : ((A N + L N : ℕ) : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ ((A N : ℕ) : ℝ) := by exact_mod_cast hA1N
        positivity
      field_simp
    simpa using hp2
  have hlo : Tendsto (fun N : ℕ => θ ((A N : ℕ) : ℝ) / ((A N : ℕ) : ℝ) -
      θ ((1 + L N : ℕ) : ℝ) / ((A N : ℕ) : ℝ)) atTop (nhds 1) := by
    simpa using ht.sub hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hlarge
  · filter_upwards [hA1, hL1] with N hAN hLN
    have hL0 : (L N : ℝ) ≠ 0 := by exact_mod_cast (show L N ≠ 0 by omega)
    have hA0 : ((A N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show A N ≠ 0 by omega)
    have hge : (L N : ℝ) * (θ ((A N : ℕ) : ℝ) - θ ((1 + L N : ℕ) : ℝ)) ≤ S N (L N) :=
      D10.sumX_ge (A N) 1 (L N) (by omega)
    calc θ ((A N : ℕ) : ℝ) / ((A N : ℕ) : ℝ) - θ ((1 + L N : ℕ) : ℝ) / ((A N : ℕ) : ℝ) =
           ((L N : ℝ) * (θ ((A N : ℕ) : ℝ) - θ ((1 + L N : ℕ) : ℝ))) /
             ((L N : ℝ) * (A N : ℝ)) := by
             field_simp
      _ ≤ S N (L N) / ((L N : ℝ) * (A N : ℝ)) :=
           div_le_div_of_nonneg_right hge (by positivity)
  · filter_upwards [hA1, hL1] with N hAN hLN
    have hL0 : (L N : ℝ) ≠ 0 := by exact_mod_cast (show L N ≠ 0 by omega)
    have hA0 : ((A N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show A N ≠ 0 by omega)
    have hle : S N (L N) ≤ (L N : ℝ) * θ ((A N + L N : ℕ) : ℝ) :=
      D10.sumX_le (A N) 1 (L N) (by omega)
    calc S N (L N) / ((L N : ℝ) * (A N : ℝ)) ≤
           ((L N : ℝ) * θ ((A N + L N : ℕ) : ℝ)) / ((L N : ℝ) * (A N : ℝ)) :=
           div_le_div_of_nonneg_right hle (by positivity)
      _ = θ ((A N + L N : ℕ) : ℝ) / ((A N : ℕ) : ℝ) := by
           field_simp
private theorem priv_trapezoid_covariance_tendsto_zero_A (A K h : ℕ → ℕ)
    (hA1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A N)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ h N ≤ K N)
    (hJ : Tendsto (fun N : ℕ => Jg ((A N : ℕ) : ℝ) (K N) /
      ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => |∑ m ∈ Ico 1 (A N), (θ ((m : ℝ) + K N) - θ m - K N) *
      (θ (((A N - m : ℕ) : ℝ) + h N) - θ ((A N - m : ℕ) : ℝ) - h N)| /
      ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) atTop (nhds 0) := by
  have hs : Tendsto (fun N : ℕ => Real.sqrt
      ((Jg ((A N : ℕ) : ℝ) (K N) / ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) *
        (2 * (Jg ((A N : ℕ) : ℝ) (K N) / ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) + 2)))
      atTop (nhds 0) := by
    have ht : Tendsto (fun N : ℕ => 2 * (Jg ((A N : ℕ) : ℝ) (K N) /
        ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) + 2) atTop (nhds (2 * 0 + 2)) :=
      (hJ.const_mul 2).add_const 2
    simpa using (hJ.mul ht).sqrt
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hs
  filter_upwards [hA1, hK] with N hAN hkN
  exact trapezoid_covariance_normalized_le (A N) (K N) (h N) hAN hkN.1 hkN.2
private theorem priv_trapezoid_covariance_scaled_tendsto_zero_A (A K h : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε)
    (hA1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A N)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ ε * K N ≤ h N ∧ h N ≤ K N)
    (hJ : Tendsto (fun N : ℕ => Jg ((A N : ℕ) : ℝ) (K N) /
      ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => |∑ m ∈ Ico 1 (A N), (θ ((m : ℝ) + K N) - θ m - K N) *
      (θ (((A N - m : ℕ) : ℝ) + h N) - θ ((A N - m : ℕ) : ℝ) - h N)| /
      ((K N : ℝ) * (h N) * ((A N : ℕ) : ℝ))) atTop (nhds 0) := by
  let E : ℕ → ℝ := fun N => ∑ m ∈ Ico 1 (A N),
    (θ ((m : ℝ) + K N) - θ m - K N) *
    (θ (((A N - m : ℕ) : ℝ) + h N) - θ ((A N - m : ℕ) : ℝ) - h N)
  have hE : Tendsto (fun N : ℕ => |E N| / ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) atTop (nhds 0) :=
    priv_trapezoid_covariance_tendsto_zero_A A K h hA1
      (hK.mono fun _ hk => ⟨hk.1, hk.2.2⟩) hJ
  have hu : Tendsto (fun N : ℕ => (|E N| / ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) / ε)
      atTop (nhds 0) := by
    simpa using hE.div_const ε
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hu
  filter_upwards [hA1, hK] with N hAN hk
  have hkpos : (0 : ℝ) < K N := by exact_mod_cast hk.1
  have hApos : (0 : ℝ) < ((A N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A N by omega)
  have hD : 0 < (K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ) := by positivity
  have hden : ε * ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ)) ≤
      (K N : ℝ) * (h N) * ((A N : ℕ) : ℝ) := by
    have hp := mul_le_mul_of_nonneg_right hk.2.1 (mul_nonneg hkpos.le hApos.le)
    nlinarith
  calc |E N| / ((K N : ℝ) * (h N) * ((A N : ℕ) : ℝ))
      ≤ |E N| / (ε * ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hε hD) hden
    _ = (|E N| / ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) / ε := by ring
private theorem priv_trapezoid_asymp_of_variance_A (A K h : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε)
    (hA : Tendsto A atTop atTop)
    (hA1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A N)
    (hK1 : ∀ᶠ N : ℕ in atTop, 1 ≤ K N)
    (hKh : ∀ᶠ N : ℕ in atTop, ε * K N ≤ h N ∧ h N ≤ K N)
    (hKA : Tendsto (fun N : ℕ => (K N : ℝ) / ((A N : ℕ) : ℝ)) atTop (nhds 0))
    (hJ : Tendsto (fun N : ℕ => Jg ((A N : ℕ) : ℝ) (K N) /
      ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
      (∑ m ∈ Ico 1 (A N), (θ ((m : ℝ) + K N) - θ m) *
        (θ (((A N - m : ℕ) : ℝ) + h N) - θ ((A N - m : ℕ) : ℝ))) /
      ((K N : ℝ) * (h N) * ((A N : ℕ) : ℝ))) atTop (nhds 1) := by
  let E : ℕ → ℝ := fun N => ∑ m ∈ Ico 1 (A N),
    (θ ((m : ℝ) + K N) - θ m - K N) *
    (θ (((A N - m : ℕ) : ℝ) + h N) - θ ((A N - m : ℕ) : ℝ) - h N)
  have hha : ∀ᶠ N : ℕ in atTop, 1 ≤ h N := by
    filter_upwards [hA1, hK1, hKh] with N hAN hk1 hkh
    have hkpos : (0 : ℝ) < K N := by exact_mod_cast hk1
    have hhpos : (0 : ℝ) < h N := lt_of_lt_of_le (mul_pos hε hkpos) hkh.1
    have : 0 < h N := by exact_mod_cast hhpos
    omega
  have hhA : Tendsto (fun N : ℕ => (h N : ℝ) / ((A N : ℕ) : ℝ)) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hKA
    filter_upwards [hA1, hKh] with N hAN hkh
    exact div_le_div_of_nonneg_right (by exact_mod_cast hkh.2) (Nat.cast_nonneg _)
  have hkmean := priv_theta_window_mean_asymp_A A K hA hA1 hK1 hKA
  have hhmean := priv_theta_window_mean_asymp_A A h hA hA1 hha hhA
  have hcovabs : Tendsto (fun N : ℕ => |E N| / ((K N : ℝ) * (h N) * ((A N : ℕ) : ℝ)))
      atTop (nhds 0) :=
    priv_trapezoid_covariance_scaled_tendsto_zero_A A K h ε hε hA1
      (by filter_upwards [hK1, hKh] with N hk1 hkh; exact ⟨hk1, hkh⟩) hJ
  have hcov : Tendsto (fun N : ℕ => E N / ((K N : ℝ) * (h N) * ((A N : ℕ) : ℝ)))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have he : (fun N : ℕ => ‖E N / ((K N : ℝ) * (h N) * ((A N : ℕ) : ℝ))‖) =
        (fun N : ℕ => |E N| / ((K N : ℝ) * (h N) * ((A N : ℕ) : ℝ))) := by
      funext N
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg
        (show 0 ≤ (K N : ℝ) * (h N) * ((A N : ℕ) : ℝ) by positivity)]
    rw [he]
    exact hcovabs
  have hinv : Tendsto (fun N : ℕ => (((A N : ℕ) : ℝ) - 1) / ((A N : ℕ) : ℝ)) atTop (nhds 1) := by
    have hAreal : Tendsto (fun N : ℕ => ((A N : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hA
    have hinvA : Tendsto (fun N : ℕ => ((A N : ℕ) : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hAreal
    have ht : Tendsto (fun N : ℕ => 1 - (((A N : ℕ) : ℝ))⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinvA
    apply ht.congr'
    filter_upwards [hA1] with N hAN
    have hA0 : ((A N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show A N ≠ 0 by omega)
    field_simp
  have htend := ((hcov.add hkmean).add hhmean).sub hinv
  have ht' : Tendsto (fun N : ℕ =>
      E N / ((K N : ℝ) * (h N) * ((A N : ℕ) : ℝ)) +
      (∑ m ∈ Ico 1 (A N), (θ ((m : ℝ) + K N) - θ m)) / ((K N : ℝ) * ((A N : ℕ) : ℝ)) +
      (∑ m ∈ Ico 1 (A N), (θ ((m : ℝ) + h N) - θ m)) / ((h N : ℝ) * ((A N : ℕ) : ℝ)) -
      (((A N : ℕ) : ℝ) - 1) / ((A N : ℕ) : ℝ)) atTop (nhds 1) := by
    simpa using htend
  apply ht'.congr'
  filter_upwards [hA1, hK1, hha] with N hAN hk1 hh1
  have hA0 : ((A N : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show A N ≠ 0 by omega)
  have hk0 : (K N : ℝ) ≠ 0 := by exact_mod_cast (show K N ≠ 0 by omega)
  have hh0 : (h N : ℝ) ≠ 0 := by exact_mod_cast (show h N ≠ 0 by omega)
  dsimp [E]
  rw [trapezoid_covariance_expansion (A N) (K N) (h N) hAN]
  push_cast
  field_simp
  ring
private theorem priv_edge_factor_A (A L H : ℕ → ℕ)
    (hA : Tendsto A atTop atTop)
    (hA1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A N)
    (hL1 : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hLA : Tendsto (fun N : ℕ => (L N : ℝ) / ((A N : ℕ) : ℝ)) atTop (nhds 0))
    (hLgrowth : Tendsto (fun N : ℕ => (L N : ℝ) * Real.log ((A N : ℕ) : ℝ) ^ 2 /
      ((A N : ℕ) : ℝ)) atTop (nhds 0))
    (hHL : ∀ᶠ N : ℕ in atTop, H N ≤ L N) :
    Tendsto (fun N : ℕ => ((L N : ℝ) + (H N : ℝ) + 2) *
      Real.log (((A N + L N + H N + 2 : ℕ)) : ℝ) ^ 2 / ((A N : ℕ) : ℝ)) atTop (nhds 0) := by
  have hAreal : Tendsto (fun N : ℕ => ((A N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hA
  have hlog2 : Tendsto (fun N : ℕ => Real.log ((A N : ℕ) : ℝ) ^ 2 / ((A N : ℕ) : ℝ))
      atTop (nhds 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hAreal
    simpa [Function.comp_def] using h
  have hlim : Tendsto (fun N : ℕ => 16 * ((L N : ℝ) * Real.log ((A N : ℕ) : ℝ) ^ 2 /
      ((A N : ℕ) : ℝ)) + 16 * (Real.log ((A N : ℕ) : ℝ) ^ 2 / ((A N : ℕ) : ℝ)))
      atTop (nhds 0) := by
    simpa using (hLgrowth.const_mul 16).add (hlog2.const_mul 16)
  have hLhalf : ∀ᶠ N : ℕ in atTop, (L N : ℝ) / ((A N : ℕ) : ℝ) ≤ 1 / 2 := by
    have := hLA.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with N hN
    exact le_of_lt hN
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hlim
  filter_upwards [hA1, hL1, hHL, hLhalf, hA.eventually (eventually_ge_atTop 4)] with N hA1N hL1N hHLN hLAN hA4
  have hApos : (0 : ℝ) < ((A N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A N by omega)
  have hA4r : (4 : ℝ) ≤ ((A N : ℕ) : ℝ) := by exact_mod_cast hA4
  have hLpos : (0 : ℝ) < (L N : ℝ) := by exact_mod_cast (show 0 < L N by omega)
  have hLHle : (L N : ℝ) + (H N : ℝ) + 2 ≤ 4 * (L N : ℝ) := by
    have hHLr : (H N : ℝ) ≤ (L N : ℝ) := by exact_mod_cast hHLN
    have hL1r : (1 : ℝ) ≤ (L N : ℝ) := by exact_mod_cast hL1N
    linarith
  have hLle : (L N : ℝ) ≤ ((A N : ℕ) : ℝ) / 2 := by
    have h1 := (div_le_iff₀ hApos).mp hLAN
    linarith
  have hMle : ((A N + L N + H N + 2 : ℕ) : ℝ) ≤ ((A N : ℕ) : ℝ) ^ 2 := by
    have hHLr : (H N : ℝ) ≤ (L N : ℝ) := by exact_mod_cast hHLN
    push_cast
    nlinarith [hA4r, hLle]
  have hlogM : Real.log (((A N + L N + H N + 2 : ℕ)) : ℝ) ≤
      2 * Real.log ((A N : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((A N + L N + H N + 2 : ℕ) : ℝ) := by positivity
    calc Real.log (((A N + L N + H N + 2 : ℕ)) : ℝ)
        ≤ Real.log (((A N : ℕ) : ℝ) ^ 2) := Real.log_le_log hpos hMle
      _ = 2 * Real.log ((A N : ℕ) : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogM0 : 0 ≤ Real.log (((A N + L N + H N + 2 : ℕ)) : ℝ) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ ((A N + L N + H N + 2 : ℕ) : ℝ) := by
      have hA1r : (1 : ℝ) ≤ ((A N : ℕ) : ℝ) := by exact_mod_cast hA1N
      push_cast
      linarith
    linarith)
  have hs : Real.log (((A N + L N + H N + 2 : ℕ)) : ℝ) ^ 2 ≤
      4 * Real.log ((A N : ℕ) : ℝ) ^ 2 := by
    nlinarith [hlogM0, hlogM]
  have hup : ((L N : ℝ) + (H N : ℝ) + 2) *
      Real.log (((A N + L N + H N + 2 : ℕ)) : ℝ) ^ 2 ≤
      16 * (L N : ℝ) * Real.log ((A N : ℕ) : ℝ) ^ 2 := by
    calc _ ≤ (4 * (L N : ℝ)) * (4 * Real.log ((A N : ℕ) : ℝ) ^ 2) :=
          mul_le_mul hLHle hs (sq_nonneg _) (by positivity)
      _ = _ := by ring
  calc ((L N : ℝ) + (H N : ℝ) + 2) *
        Real.log (((A N + L N + H N + 2 : ℕ)) : ℝ) ^ 2 / ((A N : ℕ) : ℝ)
      ≤ 16 * (L N : ℝ) * Real.log ((A N : ℕ) : ℝ) ^ 2 / ((A N : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hup hApos.le
    _ = 16 * ((L N : ℝ) * Real.log ((A N : ℕ) : ℝ) ^ 2 / ((A N : ℕ) : ℝ)) := by ring
    _ ≤ 16 * ((L N : ℝ) * Real.log ((A N : ℕ) : ℝ) ^ 2 / ((A N : ℕ) : ℝ)) +
        16 * (Real.log ((A N : ℕ) : ℝ) ^ 2 / ((A N : ℕ) : ℝ)) := by
        have : 0 ≤ 16 * (Real.log ((A N : ℕ) : ℝ) ^ 2 / ((A N : ℕ) : ℝ)) := by positivity
        linarith
private theorem priv_rectangle_Rg_asymp_of_variance_A (A L H : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε)
    (hA : Tendsto A atTop atTop)
    (hA1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A N)
    (hL1 : ∀ᶠ N : ℕ in atTop, 1 ≤ L N)
    (hLA : Tendsto (fun N : ℕ => (L N : ℝ) / ((A N : ℕ) : ℝ)) atTop (nhds 0))
    (hLgrowth : Tendsto (fun N : ℕ => (L N : ℝ) * Real.log ((A N : ℕ) : ℝ) ^ 2 /
      ((A N : ℕ) : ℝ)) atTop (nhds 0))
    (hHL : ∀ᶠ N : ℕ in atTop, H N ≤ L N)
    (hKh : ∀ᶠ N : ℕ in atTop, ε * (L N : ℝ) ≤ (H N : ℝ))
    (hJ : Tendsto (fun N : ℕ => Jg ((A N : ℕ) : ℝ) (L N) /
      ((L N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (∑ a ∈ range (L N), ∑ b ∈ range (H N),
      Rg (A N + a + b + 2)) / ((L N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ))) atTop (nhds 1) := by
  let T : ℕ → ℝ := fun N => ∑ m ∈ Ico 1 (A N),
    (θ ((m : ℝ) + L N) - θ m) *
    (θ (((A N - m : ℕ) : ℝ) + H N) - θ ((A N - m : ℕ) : ℝ))
  let Q : ℕ → ℝ := fun N => ∑ a ∈ range (L N), ∑ b ∈ range (H N), Rg (A N + a + b + 2)
  have hH1 : ∀ᶠ N : ℕ in atTop, 1 ≤ H N := by
    filter_upwards [hL1, hKh] with N hLN hKH
    have hLpos : (0 : ℝ) < (L N : ℝ) := by exact_mod_cast (show 0 < L N by omega)
    have hHpos : (0 : ℝ) < (H N : ℝ) := lt_of_lt_of_le (mul_pos hε hLpos) hKH
    have : 0 < H N := by exact_mod_cast hHpos
    omega
  have hKh' : ∀ᶠ N : ℕ in atTop, ε * (L N : ℝ) ≤ (H N : ℝ) ∧ H N ≤ L N := by
    filter_upwards [hKh, hHL] with N hKH hHLN
    exact ⟨hKH, hHLN⟩
  have hT : Tendsto (fun N : ℕ => T N /
      ((L N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ))) atTop (nhds 1) :=
    priv_trapezoid_asymp_of_variance_A A L H ε hε hA hA1 hL1 hKh' hLA hJ
  have hf := priv_edge_factor_A A L H hA hA1 hL1 hLA hLgrowth hHL
  have herr : Tendsto (fun N : ℕ => (Q N - T N) /
      ((L N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ))) atTop (nhds 0) := by
    apply squeeze_zero' _ _ hf
    · filter_upwards [hA1] with N hAN
      exact div_nonneg (prime_trapezoid_edge_bound (A N) (L N) (H N) hAN).1 (by positivity)
    · filter_upwards [hA1, hL1, hH1, hHL, hKh] with N hAN hLN hHN hHLN hKH
      have hLpos : (0 : ℝ) < (L N : ℝ) := by exact_mod_cast (show 0 < L N by omega)
      have hHpos : (0 : ℝ) < (H N : ℝ) := by exact_mod_cast (show 0 < H N by omega)
      have hApos : (0 : ℝ) < ((A N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A N by omega)
      have hc := (prime_trapezoid_edge_bound (A N) (L N) (H N) hAN).2
      calc (Q N - T N) / ((L N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ))
          ≤ ((L N : ℝ) * (H N : ℝ) * ((L N : ℝ) + (H N : ℝ) + 2) *
              Real.log (((A N + L N + H N + 2 : ℕ)) : ℝ) ^ 2) /
              ((L N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right hc (by positivity)
        _ = ((L N : ℝ) + (H N : ℝ) + 2) *
              Real.log (((A N + L N + H N + 2 : ℕ)) : ℝ) ^ 2 / ((A N : ℕ) : ℝ) := by
            field_simp
  have htend := herr.add hT
  have ht' : Tendsto (fun N : ℕ => (Q N - T N) /
      ((L N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ)) + T N /
      ((L N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ))) atTop (nhds 1) := by
    simpa using htend
  apply ht'.congr'
  filter_upwards [hA1] with N hAN
  dsimp [Q]
  ring
private theorem priv_width_gt_log_A (A K : ℕ → ℕ)
    (hA : Tendsto A atTop atTop)
    (hA1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A N)
    (hK1 : ∀ᶠ N : ℕ in atTop, 1 ≤ K N)
    (hJ : Tendsto (fun N : ℕ => Jg ((A N : ℕ) : ℝ) (K N) /
      ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) atTop (nhds 0)) :
    ∀ᶠ N : ℕ in atTop, Real.log ((A N : ℕ) : ℝ) / 4 < K N := by
  obtain ⟨N0, hN0⟩ := no_detection_below_log_proved (1 / 4) (by norm_num) (by norm_num)
  have he : ∀ᶠ N : ℕ in atTop,
      Jg ((A N : ℕ) : ℝ) (K N) / ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ)) < 1 :=
    hJ.eventually (Iio_mem_nhds (by norm_num))
  have hAge : ∀ᶠ N : ℕ in atTop, N0 ≤ A N := hA.eventually (eventually_ge_atTop N0)
  filter_upwards [hK1, he, hAge, hA1] with N hk1 hJ1 hAN hA1N
  have hD : 0 < (K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ) := by
    have hk : (0 : ℝ) < K N := by exact_mod_cast hk1
    have ha : (0 : ℝ) < ((A N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A N by omega)
    positivity
  have hJlt : Jg ((A N : ℕ) : ℝ) (K N) < (K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ) := by
    simpa using (div_lt_iff₀ hD).mp hJ1
  by_contra h
  have hc := hN0 (A N) hAN (K N) hk1 (by push Not at h; linarith)
  exact hc hJlt
private lemma priv_Rg_single_le :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 3 ≤ n →
      Rg n ≤ C * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by
  obtain ⟨C0, hC0pos, hRg⟩ := priv_Rg_le_singProd_mul
  refine ⟨3 * C0, by positivity, fun n hn => ?_⟩
  have h := hRg n hn
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogpos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ n)
    linarith
  have hsp := LeanLab.SchnirelmannGoldbach.singProd_nonneg n
  have hsq := priv_singProd_sq_le_log n hn
  have hsp_le : LeanLab.SchnirelmannGoldbach.singProd n ≤
      3 * Real.sqrt (Real.log (n : ℝ)) := by
    have hsqrt : Real.sqrt (LeanLab.SchnirelmannGoldbach.singProd n ^ 2) ≤
        Real.sqrt (9 * Real.log (n : ℝ)) := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hsp] at hsqrt
    have h9 : Real.sqrt (9 * Real.log (n : ℝ)) = 3 * Real.sqrt (Real.log (n : ℝ)) := by
      rw [show (9 : ℝ) * Real.log (n : ℝ) = 3 ^ 2 * Real.log (n : ℝ) by norm_num,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3 ^ 2), Real.sqrt_sq (by norm_num)]
    rwa [h9] at hsqrt
  calc Rg n ≤ C0 * (n : ℝ) * LeanLab.SchnirelmannGoldbach.singProd n := h
    _ ≤ C0 * (n : ℝ) * (3 * Real.sqrt (Real.log (n : ℝ))) := by
        refine mul_le_mul_of_nonneg_left hsp_le ?_
        positivity
    _ = 3 * C0 * (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by ring
private lemma priv_rectangle_vs_flat (M L H : ℕ) (hH : 2 ≤ H) (hHL : H ≤ L) :
    |(∑ a ∈ range L, ∑ b ∈ range H, Rg (M + a + b + 2)) -
      (H : ℝ) * (∑ s ∈ range L, Rg (M + s + 2))| ≤
    (H : ℝ) * ((∑ s ∈ range (H - 1), Rg (M + s + 2)) +
      (∑ s ∈ Ico L (L + H), Rg (M + s + 2))) := by
  classical
  let R : ℕ → ℝ := fun s => Rg (M + s + 2)
  let w : ℕ → ℝ := fun s => ((min L (s + 1) - (s + 1 - H) : ℕ) : ℝ)
  let f : ℕ → ℝ := fun s => w s * R s
  have hQ : (∑ a ∈ range L, ∑ b ∈ range H, Rg (M + a + b + 2)) =
      ∑ s ∈ range (L + H), f s := by
    have h := rectangle_group L H (fun s => Rg (M + s + 2))
    simpa [f, w, R, Nat.add_assoc] using h
  have hH1 : H - 1 ≤ L := by omega
  have hLH : L ≤ L + H := Nat.le_add_right L H
  have hsplitQ : ∑ s ∈ range (L + H), f s =
      (∑ s ∈ range (H - 1), f s) + (∑ s ∈ Ico (H - 1) L, f s) +
        (∑ s ∈ Ico L (L + H), f s) := by
    have a := Finset.sum_range_add_sum_Ico f hH1
    have b := Finset.sum_range_add_sum_Ico f hLH
    linarith
  have hsplitF : (H : ℝ) * (∑ s ∈ range L, R s) =
      (H : ℝ) * (∑ s ∈ range (H - 1), R s) +
        (H : ℝ) * (∑ s ∈ Ico (H - 1) L, R s) := by
    have a := Finset.sum_range_add_sum_Ico R hH1
    have : ∑ s ∈ range L, R s = (∑ s ∈ range (H - 1), R s) +
        ∑ s ∈ Ico (H - 1) L, R s := by linarith
    rw [this]; ring
  have hmid : (∑ s ∈ Ico (H - 1) L, f s) =
      (H : ℝ) * (∑ s ∈ Ico (H - 1) L, R s) := by
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro s hs
    obtain ⟨hs1, hs2⟩ := mem_Ico.mp hs
    have hnat := trapezoid_weight_plateau L H s (by omega) hs2
    have hw : w s = (H : ℝ) := by
      dsimp [w]
      exact_mod_cast hnat
    simp [f, hw]
  rw [hQ, hsplitQ, hsplitF, hmid]
  have hleft : |(∑ s ∈ range (H - 1), f s) -
      (H : ℝ) * (∑ s ∈ range (H - 1), R s)| ≤
      (H : ℝ) * (∑ s ∈ range (H - 1), R s) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ s ∈ range (H - 1), (w s * R s - (H : ℝ) * R s)|
        ≤ ∑ s ∈ range (H - 1), |w s * R s - (H : ℝ) * R s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ range (H - 1), (H : ℝ) * R s := by
          apply sum_le_sum
          intro s hs
          have hwle : w s ≤ (H : ℝ) := by
            dsimp [w]
            exact_mod_cast trapezoid_weight_le L H s
          have hw0 : 0 ≤ w s := by
            dsimp [w]; positivity
          have hR0 : 0 ≤ R s := by dsimp [R]; exact Rg_nonneg _
          have hrew : w s * R s - (H : ℝ) * R s = (w s - H) * R s := by ring
          rw [hrew, abs_mul, abs_of_nonneg hR0]
          have : |w s - (H : ℝ)| ≤ (H : ℝ) := by
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul_of_nonneg_right this hR0
      _ = ∑ s ∈ range (H - 1), (H : ℝ) * R s := rfl
  have hright : |∑ s ∈ Ico L (L + H), f s| ≤
      (H : ℝ) * (∑ s ∈ Ico L (L + H), R s) := by
    calc |∑ s ∈ Ico L (L + H), f s| ≤ ∑ s ∈ Ico L (L + H), |f s| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Ico L (L + H), (H : ℝ) * R s := by
          apply sum_le_sum
          intro s hs
          have hwle : w s ≤ (H : ℝ) := by
            dsimp [w]
            exact_mod_cast trapezoid_weight_le L H s
          have hw0 : 0 ≤ w s := by dsimp [w]; positivity
          have hR0 : 0 ≤ R s := by dsimp [R]; exact Rg_nonneg _
          rw [show f s = w s * R s by rfl, abs_of_nonneg (mul_nonneg hw0 hR0)]
          exact mul_le_mul_of_nonneg_right hwle hR0
      _ = (H : ℝ) * (∑ s ∈ Ico L (L + H), R s) := by
          rw [Finset.mul_sum]
  have hsum := abs_add_le
    ((∑ s ∈ range (H - 1), f s) - (H : ℝ) * (∑ s ∈ range (H - 1), R s))
    (∑ s ∈ Ico L (L + H), f s)
  have hrew2 : ((∑ s ∈ range (H - 1), f s) +
        (H : ℝ) * (∑ s ∈ Ico (H - 1) L, R s) +
        (∑ s ∈ Ico L (L + H), f s)) -
      ((H : ℝ) * (∑ s ∈ range (H - 1), R s) +
        (H : ℝ) * (∑ s ∈ Ico (H - 1) L, R s)) =
      ((∑ s ∈ range (H - 1), f s) - (H : ℝ) * (∑ s ∈ range (H - 1), R s)) +
        (∑ s ∈ Ico L (L + H), f s) := by
    ring
  rw [hrew2]
  dsimp [R] at hleft hright hsum ⊢
  nlinarith
private lemma priv_sum_Ioc_eq_range (M H : ℕ) :
    (∑ n ∈ Ioc M (M + H), Rg n) = ∑ s ∈ range H, Rg (M + 1 + s) := by
  have hIoc : Ioc M (M + H) = Ico (M + 1) (M + H + 1) := by
    ext n; simp only [mem_Ioc, mem_Ico]; omega
  rw [hIoc, Finset.sum_Ico_eq_sum_range]
  have hsub : M + H + 1 - (M + 1) = H := by omega
  rw [hsub]
private lemma priv_sum_Ico_eq_range_shift (A K H : ℕ) :
    (∑ s ∈ Ico K (K + H), Rg (A + s + 2)) = ∑ t ∈ range H, Rg (A + K + 2 + t) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hsub : K + H - K = H := by omega
  rw [hsub]
  apply sum_congr rfl
  intro t ht
  congr 1
  omega
private lemma priv_forward_log_cond (A K H m : ℕ) (hm : 2 ≤ m) (hA1 : 1 ≤ A)
    (hKleA : K ≤ A) (hHleK : H ≤ K) (hKgt : Real.log (A : ℝ) / 4 < (K : ℝ))
    (hKH : K ≤ m * H) (hlogH : 8 * (m : ℝ) + 2 ≤ Real.log ((H : ℝ) + 1)) :
    Real.log (((A + 1 + H : ℕ) : ℝ)) ≤ ((H : ℝ) + 1) * Real.log ((H : ℝ) + 1) ∧
    Real.log (((A + K + 1 + H : ℕ) : ℝ)) ≤ ((H : ℝ) + 1) * Real.log ((H : ℝ) + 1) := by
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (show 0 < A by omega)
  have hA1r : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hKleAr : (K : ℝ) ≤ (A : ℝ) := by exact_mod_cast hKleA
  have hKHr : (K : ℝ) ≤ (m : ℝ) * (H : ℝ) := by exact_mod_cast hKH
  have hlogA : Real.log (A : ℝ) < 4 * (K : ℝ) := by linarith
  have h4K : 4 * (K : ℝ) ≤ 4 * (m : ℝ) * (H : ℝ) := by nlinarith [hKHr, hmpos]
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith
  have harg1 : ((A + 1 + H : ℕ) : ℝ) ≤ 4 * (A : ℝ) := by
    have : A + 1 + H ≤ 4 * A := by omega
    exact_mod_cast this
  have harg2 : ((A + K + 1 + H : ℕ) : ℝ) ≤ 4 * (A : ℝ) := by
    have : A + K + 1 + H ≤ 4 * A := by omega
    exact_mod_cast this
  have hpos1 : (0 : ℝ) < ((A + 1 + H : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < ((A + K + 1 + H : ℕ) : ℝ) := by positivity
  have hlog1 : Real.log (((A + 1 + H : ℕ) : ℝ)) ≤ Real.log (4 * (A : ℝ)) :=
    Real.log_le_log hpos1 harg1
  have hlog2 : Real.log (((A + K + 1 + H : ℕ) : ℝ)) ≤ Real.log (4 * (A : ℝ)) :=
    Real.log_le_log hpos2 harg2
  have hlog4A : Real.log (4 * (A : ℝ)) ≤ 2 + Real.log (A : ℝ) := by
    rw [Real.log_mul (by norm_num) hApos.ne']
    linarith
  have hup : 2 + Real.log (A : ℝ) ≤ ((H : ℝ) + 1) * Real.log ((H : ℝ) + 1) := by
    have hlogH0 : 0 ≤ Real.log ((H : ℝ) + 1) := by
      apply Real.log_nonneg
      have : (0 : ℕ) ≤ H := Nat.zero_le H
      have : (1 : ℝ) ≤ (H : ℝ) + 1 := by
        have : (0 : ℝ) ≤ H := Nat.cast_nonneg H
        linarith
      linarith
    have hprod : ((H : ℝ) + 1) * (8 * (m : ℝ) + 2) ≤
        ((H : ℝ) + 1) * Real.log ((H : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlogH (by positivity)
    have hHH : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
    nlinarith [hprod, h4K, hlogA, hmpos, hHH]
  exact ⟨le_trans hlog1 (le_trans hlog4A hup), le_trans hlog2 (le_trans hlog4A hup)⟩
private lemma priv_sum_range_shift_Icc (A K : ℕ) :
    (∑ s ∈ range K, Rg (A + s + 2)) = ∑ n ∈ Icc (A + 2) (A + K + 1), Rg n := by
  symm
  have hIcc : Icc (A + 2) (A + K + 1) = Ico (A + 2) (A + K + 2) := by
    ext n; simp only [mem_Icc, mem_Ico]; omega
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hsub : A + K + 2 - (A + 2) = K := by omega
  rw [hsub]
  apply sum_congr rfl
  intro s hs
  congr 1
  omega
private theorem priv_forward_Rg_asymp_A (A K : ℕ → ℕ)
    (hA : Tendsto A atTop atTop)
    (hA1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A N)
    (hK1 : ∀ᶠ N : ℕ in atTop, 1 ≤ K N)
    (hKA : Tendsto (fun N : ℕ => (K N : ℝ) / ((A N : ℕ) : ℝ)) atTop (nhds 0))
    (hKgrowth : Tendsto (fun N : ℕ => (K N : ℝ) * Real.log ((A N : ℕ) : ℝ) ^ 2 /
      ((A N : ℕ) : ℝ)) atTop (nhds 0))
    (hJ : Tendsto (fun N : ℕ => Jg ((A N : ℕ) : ℝ) (K N) /
      ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc (A N + 2) (A N + K N + 1), Rg n) /
      ((K N : ℝ) * ((A N : ℕ) : ℝ))) atTop (nhds 1) := by
  obtain ⟨C_edge, hCpos, hEdge⟩ := priv_Rg_interval_le
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨m0, hm0⟩ := exists_nat_gt (16 * C_edge / δ)
  let m : ℕ := max 2 (m0 + 1)
  have hm2 : 2 ≤ m := le_max_left _ _
  have hmm0 : (m0 : ℝ) < (m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (Nat.lt_succ_self m0) (le_max_right _ _)
  have hmr : 16 * C_edge / δ < (m : ℝ) := lt_trans hm0 hmm0
  have hmposn : 0 < m := by omega
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmposn
  have herr_small : 8 * C_edge / (m : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hδ] at hmr
    rw [div_lt_iff₀ hmpos]
    nlinarith
  let H : ℕ → ℕ := fun N => (K N + m - 1) / m
  have hAreal : Tendsto (fun N : ℕ => ((A N : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hA
  have hKgt := priv_width_gt_log_A A K hA hA1 hK1 hJ
  have hKtop : Tendsto K atTop atTop := by
    have hlogA : Tendsto (fun N : ℕ => Real.log ((A N : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hAreal
    have h4 : Tendsto (fun N : ℕ => Real.log ((A N : ℕ) : ℝ) / 4) atTop atTop := by
      have := hlogA.atTop_div_const (by norm_num : (0 : ℝ) < 4)
      simpa using this
    have hkR : Tendsto (fun N : ℕ => (K N : ℝ)) atTop atTop :=
      Filter.tendsto_atTop_mono' atTop (hKgt.mono fun _ h => h.le) h4
    exact tendsto_atTop.2 fun b => (hkR.eventually_ge_atTop (b : ℝ)).mono fun N h => by
      exact_mod_cast h
  have hHtop : Tendsto H atTop atTop := by
    rw [tendsto_atTop]
    intro b
    have hKb : ∀ᶠ N : ℕ in atTop, m * b ≤ K N :=
      hKtop.eventually (eventually_ge_atTop (m * b))
    filter_upwards [hK1, hKb] with N hk1 hkb
    have hmul : K N ≤ m * H N := by
      have hdm := Nat.div_add_mod (K N + m - 1) m
      have hmod := Nat.mod_lt (K N + m - 1) hmposn
      dsimp [H]
      omega
    exact Nat.le_of_mul_le_mul_left (le_trans hkb hmul) hmposn
  have hHL : ∀ᶠ N : ℕ in atTop, H N ≤ K N := by
    filter_upwards [hK1] with N hk1
    dsimp [H]
    rw [Nat.div_le_iff_le_mul_add_pred hmposn]
    have hle : K N ≤ m * K N := Nat.le_mul_of_pos_left (K N) hmposn
    omega
  have hKh : ∀ᶠ N : ℕ in atTop, (1 / (m : ℝ)) * (K N : ℝ) ≤ (H N : ℝ) := by
    filter_upwards [hK1] with N hk1
    have hmul : K N ≤ m * H N := by
      have hdm := Nat.div_add_mod (K N + m - 1) m
      have hmod := Nat.mod_lt (K N + m - 1) hmposn
      dsimp [H]
      omega
    have hmulR : (K N : ℝ) ≤ (m : ℝ) * (H N : ℝ) := by exact_mod_cast hmul
    have hdiv : (K N : ℝ) / (m : ℝ) ≤ (H N : ℝ) := by
      rw [div_le_iff₀ hmpos]
      simpa [mul_comm] using hmulR
    simpa [div_eq_mul_inv, mul_comm] using hdiv
  have hQ := priv_rectangle_Rg_asymp_of_variance_A A K H (1 / (m : ℝ))
    (by positivity) hA hA1 hK1 hKA hKgrowth hHL hKh hJ
  have hQclose : ∀ᶠ N : ℕ in atTop,
      |(∑ a ∈ range (K N), ∑ b ∈ range (H N), Rg (A N + a + b + 2)) /
        ((K N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ)) - 1| < δ / 2 := by
    have hball := hQ.eventually (Metric.ball_mem_nhds (1 : ℝ) (by linarith : (0 : ℝ) < δ / 2))
    filter_upwards [hball] with N hN
    simpa [Metric.mem_ball, Real.dist_eq] using hN
  have hKleA : ∀ᶠ N : ℕ in atTop, K N ≤ A N := by
    have hlt : ∀ᶠ N : ℕ in atTop, (K N : ℝ) / ((A N : ℕ) : ℝ) < 1 :=
      hKA.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hlt, hA1] with N hltN hAN
    have hApos : (0 : ℝ) < ((A N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A N by omega)
    have : (K N : ℝ) < ((A N : ℕ) : ℝ) := by
      have h := (div_lt_iff₀ hApos).mp hltN
      simpa using h
    exact le_of_lt (by exact_mod_cast this)
  have hlogHbig : ∀ᶠ N : ℕ in atTop, 8 * (m : ℝ) + 2 ≤
      Real.log (((H N : ℕ) : ℝ) + 1) := by
    have hHr : Tendsto (fun N : ℕ => ((H N : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hHtop
    have hHplus : Tendsto (fun N : ℕ => ((H N : ℕ) : ℝ) + 1) atTop atTop :=
      hHr.atTop_add (tendsto_const_nhds)
    exact (Real.tendsto_log_atTop.comp hHplus).eventually
      (eventually_ge_atTop (8 * (m : ℝ) + 2))
  have hH2 : ∀ᶠ N : ℕ in atTop, 2 ≤ H N := by
    filter_upwards [hHtop.eventually (eventually_ge_atTop 2)] with N hN
    exact hN
  have hKbigA : ∀ᶠ N : ℕ in atTop, 2 ≤ A N :=
    hA.eventually (eventually_ge_atTop 2)
  have hKbig : ∀ᶠ N : ℕ in atTop, 2 * m ≤ K N :=
    hKtop.eventually (eventually_ge_atTop (2 * m))
  have hKHmul : ∀ᶠ N : ℕ in atTop, K N ≤ m * H N := by
    filter_upwards [hK1] with N hk1
    have hdm := Nat.div_add_mod (K N + m - 1) m
    have hmod := Nat.mod_lt (K N + m - 1) hmposn
    dsimp [H]
    omega
  have hlogcond : ∀ᶠ N : ℕ in atTop,
      Real.log (((A N + 1 + H N : ℕ) : ℝ)) ≤ ((H N : ℝ) + 1) * Real.log ((H N : ℝ) + 1) ∧
      Real.log (((A N + K N + 1 + H N : ℕ) : ℝ)) ≤ ((H N : ℝ) + 1) * Real.log ((H N : ℝ) + 1) := by
    filter_upwards [hA1, hKleA, hHL, hKgt, hKHmul, hlogHbig] with N hAN hKle hHLN hKgtN hKHN hlogHN
    exact priv_forward_log_cond (A N) (K N) (H N) m hm2 hAN hKle hHLN hKgtN hKHN hlogHN
  have herr : ∀ᶠ N : ℕ in atTop,
      |(∑ n ∈ Icc (A N + 2) (A N + K N + 1), Rg n) /
        ((K N : ℝ) * ((A N : ℕ) : ℝ)) - 1| < δ := by
    filter_upwards [hQclose, hlogcond, hA1, hK1, hKleA, hH2, hHL, hKHmul,
      hlogHbig, hKbig, hKbigA] with N hq hcond hAN hKN1 hKle hH2N hHLN hKHN hlogHN hKbigN hA2N
    have hApos : (0 : ℝ) < ((A N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A N by omega)
    have hKpos : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast (show 0 < K N by omega)
    have hHpos : (0 : ℝ) < (H N : ℝ) := by exact_mod_cast (show 0 < H N by omega)
    have hleft_bound : (∑ s ∈ range (H N - 1), Rg (A N + s + 2)) ≤
        C_edge * (H N : ℝ) * (((A N : ℕ) : ℝ) + 1) := by
      have he := hEdge (A N + 1) (H N) hH2N (by omega) (by
        have h := hcond.1
        simpa [Nat.cast_add, Nat.cast_one, add_assoc] using h)
      rw [priv_sum_Ioc_eq_range] at he
      have hsub : range (H N - 1) ⊆ range (H N) := by
        intro s hs; simp only [mem_range] at hs ⊢; omega
      have hle := sum_le_sum_of_subset_of_nonneg hsub
        (fun s _ _ => Rg_nonneg (A N + 1 + 1 + s))
      have he' : (∑ s ∈ range (H N), Rg (A N + 1 + 1 + s)) ≤
          C_edge * (H N : ℝ) * (((A N : ℕ) : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using he
      refine le_trans ?_ he'
      refine le_trans (le_of_eq (sum_congr rfl ?_)) hle
      intro s hs
      simp only [mem_range] at hs
      congr 1
      omega
    have hright_bound : (∑ s ∈ Ico (K N) (K N + H N), Rg (A N + s + 2)) ≤
        C_edge * (H N : ℝ) * (((A N : ℕ) : ℝ) + (K N : ℝ) + 1) := by
      have he := hEdge (A N + K N + 1) (H N) hH2N (by omega) (by
        have h := hcond.2
        simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using h)
      rw [priv_sum_Ioc_eq_range] at he
      have he' : (∑ s ∈ range (H N), Rg (A N + K N + 1 + 1 + s)) ≤
          C_edge * (H N : ℝ) * (((A N : ℕ) : ℝ) + (K N : ℝ) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using he
      rw [priv_sum_Ico_eq_range_shift] at *
      refine le_trans ?_ he'
      apply sum_le_sum
      intro t ht
      have harg : A N + K N + 2 + t = A N + K N + 1 + 1 + t := by omega
      rw [harg]
    have hflat := priv_rectangle_vs_flat (A N) (K N) (H N) hH2N hHLN
    have hsum1 := hleft_bound
    have hsum2 := hright_bound
    have hHLr : (H N : ℝ) ≤ (K N : ℝ) := by exact_mod_cast hHLN
    have hKHr : (K N : ℝ) ≤ (m : ℝ) * (H N : ℝ) := by exact_mod_cast hKHN
    have hramp : (∑ s ∈ range (H N - 1), Rg (A N + s + 2)) +
        (∑ s ∈ Ico (K N) (K N + H N), Rg (A N + s + 2)) ≤
        4 * C_edge * (H N : ℝ) * ((A N : ℕ) : ℝ) := by
      have hKleAr : (K N : ℝ) ≤ ((A N : ℕ) : ℝ) := by exact_mod_cast hKle
      have h1 : C_edge * (H N : ℝ) * (((A N : ℕ) : ℝ) + 1) +
          C_edge * (H N : ℝ) * (((A N : ℕ) : ℝ) + (K N : ℝ) + 1) ≤
          4 * C_edge * (H N : ℝ) * ((A N : ℕ) : ℝ) := by
        have hC := hCpos
        have hA2r : (2 : ℝ) ≤ (A N : ℝ) := by exact_mod_cast hA2N
        have hsum : (((A N : ℕ) : ℝ) + 1) +
            (((A N : ℕ) : ℝ) + (K N : ℝ) + 1) ≤ 4 * ((A N : ℕ) : ℝ) := by
          linarith [hKleAr, hA2r]
        calc C_edge * (H N : ℝ) * (((A N : ℕ) : ℝ) + 1) +
              C_edge * (H N : ℝ) * (((A N : ℕ) : ℝ) + (K N : ℝ) + 1)
            = C_edge * (H N : ℝ) * ((((A N : ℕ) : ℝ) + 1) +
                (((A N : ℕ) : ℝ) + (K N : ℝ) + 1)) := by ring
          _ ≤ C_edge * (H N : ℝ) * (4 * ((A N : ℕ) : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hsum
              positivity
          _ = 4 * C_edge * (H N : ℝ) * ((A N : ℕ) : ℝ) := by ring
      exact le_trans (add_le_add hsum1 hsum2) h1
    have hbound : |(∑ a ∈ range (K N), ∑ b ∈ range (H N), Rg (A N + a + b + 2)) -
        (H N : ℝ) * (∑ s ∈ range (K N), Rg (A N + s + 2))| ≤
        (H N : ℝ) * (4 * C_edge * (H N : ℝ) * ((A N : ℕ) : ℝ)) :=
      le_trans hflat (mul_le_mul_of_nonneg_left hramp hHpos.le)
    have hflat_eq : (∑ s ∈ range (K N), Rg (A N + s + 2)) =
        ∑ n ∈ Icc (A N + 2) (A N + K N + 1), Rg n :=
      priv_sum_range_shift_Icc (A N) (K N)
    have hHKpos : (0 : ℝ) < (H N : ℝ) * (K N : ℝ) * ((A N : ℕ) : ℝ) := by positivity
    have hKApos : (0 : ℝ) < (K N : ℝ) * ((A N : ℕ) : ℝ) := by positivity
    have hratio_bound :
        |(∑ n ∈ Icc (A N + 2) (A N + K N + 1), Rg n) /
          ((K N : ℝ) * ((A N : ℕ) : ℝ)) - 1| < δ := by
      let Q := ∑ a ∈ range (K N), ∑ b ∈ range (H N), Rg (A N + a + b + 2)
      let F := ∑ n ∈ Icc (A N + 2) (A N + K N + 1), Rg n
      have hq' : |Q / ((K N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ)) - 1| < δ / 2 := hq
      have hidentity : F / ((K N : ℝ) * ((A N : ℕ) : ℝ)) - 1 =
          (Q / ((K N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ)) - 1) -
            (Q - (H N : ℝ) * F) / ((H N : ℝ) * (K N : ℝ) * ((A N : ℕ) : ℝ)) := by
        field_simp
        ring
      have herr_ratio : |(Q - (H N : ℝ) * F) / ((H N : ℝ) * (K N : ℝ) * ((A N : ℕ) : ℝ))| < δ / 2 := by
        rw [abs_div, abs_of_pos hHKpos]
        have hb := hbound
        rw [hflat_eq] at hb
        have hHle : (H N : ℝ) ≤ (K N : ℝ) / (m : ℝ) + 1 := by
          have hHle_nat : H N ≤ K N / m + 1 := by
            dsimp [H]
            rw [Nat.div_le_iff_le_mul_add_pred hmposn]
            have hdm := Nat.div_add_mod (K N) m
            have hmod := Nat.mod_lt (K N) hmposn
            have hrhs : m * (K N / m + 1) = m * (K N / m) + m := by ring
            rw [hrhs]
            have : K N ≤ m * (K N / m) + (m - 1) := by omega
            omega
          have h1 : (H N : ℝ) ≤ ((K N / m + 1 : ℕ) : ℝ) := by exact_mod_cast hHle_nat
          have h2 : ((K N / m + 1 : ℕ) : ℝ) ≤ (K N : ℝ) / (m : ℝ) + 1 := by
            push_cast
            have := Nat.cast_div_le (α := ℝ) (m := K N) (n := m)
            linarith
          linarith
        have hHKle : (H N : ℝ) / (K N : ℝ) ≤ 2 / (m : ℝ) := by
          have hKge : (m : ℝ) ≤ (K N : ℝ) := by
            have : 2 * m ≤ K N := hKbigN
            exact_mod_cast (le_trans (by omega : m ≤ 2 * m) this)
          have h1 : (H N : ℝ) / (K N : ℝ) ≤ ((K N : ℝ) / (m : ℝ) + 1) / (K N : ℝ) :=
            div_le_div_of_nonneg_right hHle hKpos.le
          have h2 : ((K N : ℝ) / (m : ℝ) + 1) / (K N : ℝ) = 1 / (m : ℝ) + 1 / (K N : ℝ) := by
            field_simp
          have h3 : 1 / (K N : ℝ) ≤ 1 / (m : ℝ) :=
            one_div_le_one_div_of_le hmpos hKge
          have h4 : 1 / (m : ℝ) + 1 / (K N : ℝ) ≤ 2 / (m : ℝ) := by
            have e : 2 / (m : ℝ) = 1 / (m : ℝ) + 1 / (m : ℝ) := by ring
            rw [e]; linarith
          linarith [h1, h2]
        calc |Q - (H N : ℝ) * F| / ((H N : ℝ) * (K N : ℝ) * ((A N : ℕ) : ℝ))
            ≤ (4 * C_edge * (H N : ℝ) ^ 2 * ((A N : ℕ) : ℝ)) /
                ((H N : ℝ) * (K N : ℝ) * ((A N : ℕ) : ℝ)) := by
              apply div_le_div_of_nonneg_right _ (by positivity)
              have hb2 := hb
              nlinarith [hb2]
          _ = 4 * C_edge * ((H N : ℝ) / (K N : ℝ)) := by
              field_simp
          _ ≤ 4 * C_edge * (2 / (m : ℝ)) := by
              apply mul_le_mul_of_nonneg_left hHKle (by positivity)
          _ = 8 * C_edge / (m : ℝ) := by ring
          _ < δ / 2 := herr_small
      rw [hidentity]
      have hs := add_lt_add hq' herr_ratio
      calc |Q / ((K N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ)) - 1 -
              (Q - (H N : ℝ) * F) / ((H N : ℝ) * (K N : ℝ) * ((A N : ℕ) : ℝ))|
          ≤ |Q / ((K N : ℝ) * (H N : ℝ) * ((A N : ℕ) : ℝ)) - 1| +
              |(Q - (H N : ℝ) * F) / ((H N : ℝ) * (K N : ℝ) * ((A N : ℕ) : ℝ))| :=
            abs_sub _ _
        _ < δ / 2 + δ / 2 := hs
        _ = δ := by ring
    exact hratio_bound
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp herr
  refine ⟨N0, fun N hN => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_lt_of_le (hN0 N hN) (by linarith [hδ])
private lemma priv_Jg_ratio_shift (A K : ℕ → ℕ)
    (hA1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A N)
    (hAN : ∀ᶠ N : ℕ in atTop, A N ≤ N)
    (hN2A : ∀ᶠ N : ℕ in atTop, N ≤ 2 * A N)
    (hK1 : ∀ᶠ N : ℕ in atTop, 1 ≤ K N)
    (hJ : Tendsto (fun N : ℕ => Jg (N : ℝ) (K N) /
      ((K N : ℝ) ^ 2 * (N : ℝ))) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => Jg ((A N : ℕ) : ℝ) (K N) /
      ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) atTop (nhds 0) := by
  have hnonneg : ∀ᶠ N : ℕ in atTop,
      0 ≤ Jg ((A N : ℕ) : ℝ) (K N) / ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ)) := by
    filter_upwards [hA1] with N hAN1
    have hj0 : 0 ≤ Jg ((A N : ℕ) : ℝ) (K N) :=
      jg_nonneg (by exact_mod_cast (show 1 ≤ A N by omega) : (1 : ℝ) ≤ ((A N : ℕ) : ℝ)) (K N)
    positivity
  have hupper : ∀ᶠ N : ℕ in atTop,
      Jg ((A N : ℕ) : ℝ) (K N) / ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ)) ≤
        2 * (Jg (N : ℝ) (K N) / ((K N : ℝ) ^ 2 * (N : ℝ))) := by
    filter_upwards [hA1, hAN, hN2A, hK1] with N hA1N hANN hN2AN hK1N
    have hKpos : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hK1N
    have hApos : (0 : ℝ) < ((A N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hmono : Jg ((A N : ℕ) : ℝ) (K N) ≤ Jg (N : ℝ) (K N) :=
      jg_mono_upper (by exact_mod_cast (show 1 ≤ A N by omega)) (by exact_mod_cast hANN) (K N)
    have hJnonneg : 0 ≤ Jg (N : ℝ) (K N) :=
      jg_nonneg (by exact_mod_cast (show 1 ≤ N by omega)) (K N)
    have hA_ge : (N : ℝ) / 2 ≤ ((A N : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ 2 * ((A N : ℕ) : ℝ) := by exact_mod_cast hN2AN
      linarith
    have hden_le : (K N : ℝ) ^ 2 * (N : ℝ) ≤
        2 * ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ)) := by nlinarith [hA_ge, hKpos]
    have hstep : Jg (N : ℝ) (K N) / (2 * ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))) ≤
        Jg (N : ℝ) (K N) / ((K N : ℝ) ^ 2 * (N : ℝ)) :=
      div_le_div_of_nonneg_left hJnonneg (by positivity) hden_le
    calc Jg ((A N : ℕ) : ℝ) (K N) / ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ))
        ≤ Jg (N : ℝ) (K N) / ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hmono (by positivity)
      _ = 2 * (Jg (N : ℝ) (K N) / (2 * ((K N : ℝ) ^ 2 * ((A N : ℕ) : ℝ)))) := by
          field_simp
      _ ≤ 2 * (Jg (N : ℝ) (K N) / ((K N : ℝ) ^ 2 * (N : ℝ))) := by
          linarith
  apply squeeze_zero' hnonneg _ (by simpa using hJ.const_mul 2)
  exact hupper
private lemma priv_K_log_sq_div_tendsto_zero (K : ℕ → ℕ)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3) :
    Tendsto (fun N : ℕ => (K N : ℝ) * Real.log (N : ℝ) ^ 2 / (N : ℝ)) atTop (nhds 0) := by
  have hi : Tendsto (fun N : ℕ => (Real.log (N : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hi
  filter_upwards [hK, eventually_ge_atTop 2] with N hKN hN2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  rw [inv_eq_one_div]
  rw [div_le_div_iff₀ hNpos (by positivity : (0 : ℝ) < Real.log (N : ℝ))]
  have hp := (le_div_iff₀ (by positivity : (0 : ℝ) < Real.log (N : ℝ) ^ 3)).mp hKN.2
  have hL0 : 0 ≤ Real.log (N : ℝ) := hL.le
  nlinarith [hp, sq_nonneg (Real.log (N : ℝ)), hL0]
private lemma priv_K_div_A_tendsto_zero (A K : ℕ → ℕ)
    (hA1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A N)
    (hAN : ∀ᶠ N : ℕ in atTop, A N ≤ N)
    (hN2A : ∀ᶠ N : ℕ in atTop, N ≤ 2 * A N)
    (hKN : Tendsto (fun N : ℕ => (K N : ℝ) / (N : ℝ)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (K N : ℝ) / ((A N : ℕ) : ℝ)) atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ (by simpa using hKN.const_mul 2)
  filter_upwards [hA1, hAN, hN2A] with N hA1N hANN hN2AN
  have hApos : (0 : ℝ) < ((A N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have h2A : (N : ℝ) ≤ 2 * ((A N : ℕ) : ℝ) := by exact_mod_cast hN2AN
  have hKnn : (0 : ℝ) ≤ K N := Nat.cast_nonneg (K N)
  have hgoal : (K N : ℝ) / ((A N : ℕ) : ℝ) ≤ (2 * (K N : ℝ)) / (N : ℝ) := by
    rw [div_le_div_iff₀ hApos hNpos]
    nlinarith [h2A, hKnn]
  simpa [mul_div_assoc] using hgoal
private lemma priv_K_log_sq_div_A_tendsto_zero (A K : ℕ → ℕ)
    (hA1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A N)
    (hAN : ∀ᶠ N : ℕ in atTop, A N ≤ N)
    (hN2A : ∀ᶠ N : ℕ in atTop, N ≤ 2 * A N)
    (hKg : Tendsto (fun N : ℕ => (K N : ℝ) * Real.log (N : ℝ) ^ 2 / (N : ℝ)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (K N : ℝ) * Real.log ((A N : ℕ) : ℝ) ^ 2 /
      ((A N : ℕ) : ℝ)) atTop (nhds 0) := by
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ (by simpa using hKg.const_mul 2)
  filter_upwards [hA1, hAN, hN2A] with N hA1N hANN hN2AN
  have hApos : (0 : ℝ) < ((A N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A N by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hA_le_N : ((A N : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hANN
  have h2A : (N : ℝ) ≤ 2 * ((A N : ℕ) : ℝ) := by exact_mod_cast hN2AN
  have hKnn : (0 : ℝ) ≤ K N := Nat.cast_nonneg (K N)
  have hlogA0 : 0 ≤ Real.log ((A N : ℕ) : ℝ) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ ((A N : ℕ) : ℝ) := by exact_mod_cast hA1N
    linarith)
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (A N : ℝ) := by exact_mod_cast hA1N
    have := hA_le_N; linarith)
  have hlog_le : Real.log ((A N : ℕ) : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hApos hA_le_N
  have hlog_sq : Real.log ((A N : ℕ) : ℝ) ^ 2 ≤ Real.log (N : ℝ) ^ 2 := by
    nlinarith [hlogA0, hlog_le]
  have h1 : (K N : ℝ) * Real.log ((A N : ℕ) : ℝ) ^ 2 ≤
      (K N : ℝ) * Real.log (N : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hlog_sq hKnn
  calc (K N : ℝ) * Real.log ((A N : ℕ) : ℝ) ^ 2 / ((A N : ℕ) : ℝ)
      ≤ ((K N : ℝ) * Real.log (N : ℝ) ^ 2) / ((A N : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right h1 hApos.le
    _ ≤ 2 * ((K N : ℝ) * Real.log (N : ℝ) ^ 2 / (N : ℝ)) := by
        rw [div_le_iff₀ hApos]
        have h2 : (K N : ℝ) * Real.log (N : ℝ) ^ 2 ≤
            2 * ((K N : ℝ) * Real.log (N : ℝ) ^ 2 / (N : ℝ)) * ((A N : ℕ) : ℝ) := by
          have hχ : (0 : ℝ) ≤ (K N : ℝ) * Real.log (N : ℝ) ^ 2 := by positivity
          have hNdiv : (N : ℝ) ≤ 2 * ((A N : ℕ) : ℝ) := h2A
          calc (K N : ℝ) * Real.log (N : ℝ) ^ 2
              = ((K N : ℝ) * Real.log (N : ℝ) ^ 2 / (N : ℝ)) * (N : ℝ) := by
                  field_simp
            _ ≤ ((K N : ℝ) * Real.log (N : ℝ) ^ 2 / (N : ℝ)) *
                  (2 * ((A N : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_left hNdiv (by positivity)
            _ = 2 * ((K N : ℝ) * Real.log (N : ℝ) ^ 2 / (N : ℝ)) *
                  ((A N : ℕ) : ℝ) := by ring
        linarith
private lemma priv_sum_Icc_center_split (N K : ℕ) (hK1 : 1 ≤ K) (hKN : K ≤ N) :
    (∑ n ∈ Icc (N - K) (N + K), Rg n) =
      (∑ n ∈ Icc (N - K) (N - 1), Rg n) +
      (∑ n ∈ Icc N (N + K - 1), Rg n) + Rg (N + K) := by
  have h1 : (∑ n ∈ Icc (N - K) (N + K), Rg n) =
      (∑ n ∈ Icc (N - K) (N + K - 1), Rg n) + Rg (N + K) := by
    have hsucc := Finset.sum_Icc_succ_top (a := N - K) (b := N + K - 1) (f := Rg) (by omega)
    have hb : N + K - 1 + 1 = N + K := by omega
    simpa [hb] using hsucc
  have hsplit : Icc (N - K) (N + K - 1) = Icc (N - K) (N - 1) ∪ Icc N (N + K - 1) := by
    ext n
    simp only [mem_Icc, mem_union]
    omega
  have hdisj : Disjoint (Icc (N - K) (N - 1)) (Icc N (N + K - 1)) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [mem_Icc] at h1 h2
    omega
  rw [h1, hsplit, Finset.sum_union hdisj]
private lemma priv_Rg_endpoint_tendsto (K : ℕ → ℕ)
    (hK1 : ∀ᶠ N : ℕ in atTop, 1 ≤ K N)
    (hKrange : ∀ᶠ N : ℕ in atTop, (K N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3)
    (hKgt : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) / 4 < K N) :
    Tendsto (fun N : ℕ => Rg (N + K N) / (2 * (K N : ℝ) * (N : ℝ))) atTop (nhds 0) := by
  obtain ⟨C, hCpos, hC⟩ := priv_Rg_single_le
  have hlogtop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrtlog : Tendsto (fun N : ℕ => Real.sqrt (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlogtop
  have hlim : Tendsto (fun N : ℕ => (4 * C * Real.sqrt 2) *
      (Real.sqrt (Real.log (N : ℝ)))⁻¹) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hsqrtlog).const_mul (4 * C * Real.sqrt 2)
  have hnonneg : ∀ᶠ N : ℕ in atTop,
      0 ≤ Rg (N + K N) / (2 * (K N : ℝ) * (N : ℝ)) := by
    filter_upwards with N
    exact div_nonneg (Rg_nonneg _) (by positivity)
  apply squeeze_zero' hnonneg _ hlim
  filter_upwards [hK1, hKrange, hKgt, eventually_ge_atTop 4] with N hk1 hkrange hkgt hN4
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hKpos : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hk1
  have hKn : K N ≤ N := K_le_N (by omega) hkrange
  have hdenpos : 0 < 2 * (K N : ℝ) * (N : ℝ) := by positivity
  have hNKpos : (0 : ℝ) < ((N + K N : ℕ) : ℝ) := by
    push_cast; positivity
  have hNK3 : 3 ≤ N + K N := by omega
  have hR := hC (N + K N) hNK3
  have hlogNK_le : Real.log ((N + K N : ℕ) : ℝ) ≤ 2 * Real.log (N : ℝ) := by
    have hle : ((N + K N : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
      push_cast
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      have hKnR : (K N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKn
      nlinarith [hN2, hKnR]
    calc Real.log ((N + K N : ℕ) : ℝ) ≤ Real.log ((N : ℝ) ^ 2) :=
          Real.log_le_log hNKpos hle
      _ = 2 * Real.log (N : ℝ) := by rw [Real.log_pow]; norm_num
  have hlogNpos : 0 < Real.log (N : ℝ) := by
    apply Real.log_pos
    have : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    exact this
  have hsqrtpos : 0 < Real.sqrt (Real.log (N : ℝ)) := Real.sqrt_pos.mpr hlogNpos
  have hsqrt_le : Real.sqrt (Real.log ((N + K N : ℕ) : ℝ)) ≤
      Real.sqrt 2 * Real.sqrt (Real.log (N : ℝ)) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    apply Real.sqrt_le_sqrt
    have h0 := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ N)
    linarith
  have hNKle : ((N + K N : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    push_cast
    have : (K N : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKn
    linarith
  have hstep1 : Rg (N + K N) / (2 * (K N : ℝ) * (N : ℝ)) ≤
      C * Real.sqrt 2 * Real.sqrt (Real.log (N : ℝ)) / (K N : ℝ) := by
    have hR2 : Rg (N + K N) ≤ C * (2 * (N : ℝ)) *
        (Real.sqrt 2 * Real.sqrt (Real.log (N : ℝ))) := by
      refine le_trans hR ?_
      have hsqrt0 : 0 ≤ Real.sqrt (Real.log ((N + K N : ℕ) : ℝ)) := Real.sqrt_nonneg _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hNKle hCpos.le) hsqrt_le hsqrt0 (by positivity)
    calc Rg (N + K N) / (2 * (K N : ℝ) * (N : ℝ))
        ≤ (C * (2 * (N : ℝ)) * (Real.sqrt 2 * Real.sqrt (Real.log (N : ℝ)))) /
            (2 * (K N : ℝ) * (N : ℝ)) :=
          div_le_div_of_nonneg_right hR2 hdenpos.le
      _ = C * Real.sqrt 2 * Real.sqrt (Real.log (N : ℝ)) / (K N : ℝ) := by
          field_simp
  have hstep2 : C * Real.sqrt 2 * Real.sqrt (Real.log (N : ℝ)) / (K N : ℝ) ≤
      4 * C * Real.sqrt 2 * (Real.sqrt (Real.log (N : ℝ)))⁻¹ := by
    have e : 4 * C * Real.sqrt 2 * (Real.sqrt (Real.log (N : ℝ)))⁻¹ =
        4 * C * Real.sqrt 2 / Real.sqrt (Real.log (N : ℝ)) := by
      field_simp
    rw [e]
    rw [div_le_div_iff₀ hKpos hsqrtpos]
    have hsq : Real.sqrt (Real.log (N : ℝ)) * Real.sqrt (Real.log (N : ℝ)) =
        Real.log (N : ℝ) := Real.mul_self_sqrt hlogNpos.le
    have hlog_le : Real.log (N : ℝ) ≤ 4 * (K N : ℝ) := by linarith
    have hsqrt2pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hmul := mul_le_mul_of_nonneg_left (show Real.sqrt (Real.log (N : ℝ)) *
        Real.sqrt (Real.log (N : ℝ)) ≤ 4 * (K N : ℝ) by linarith [hsq, hlog_le])
        (by positivity : (0 : ℝ) ≤ C * Real.sqrt 2)
    nlinarith [hmul, hCpos, hsqrt2pos]
  exact le_trans hstep1 hstep2

/-- LEAF p. 292: `Σ_{|n| ≤ K} R(N + n) ~ 2 K N`, under the Theorem's range and `J(N, K) = o(K² N)`.
OPEN. Q-1610 answered by U-1613: true as stated, by hand, unformalized. J at K only is enough. The
printed differencing needs J at K plus or minus h, which needs a sieve bound `J(M, h) ≪ h² M`. The
better route is the trapezoid leaf in the docstring of `leaf_relabel`, at M = N and M = N - K,
using that J is monotone in its first argument. -/
theorem leaf_sum_R_asymp (K : ℕ → ℕ) : SumRAsymp K := by
  intro hK hJ
  have hK1 : ∀ᶠ N : ℕ in atTop, 1 ≤ K N := hK.mono fun _ h => h.1
  have hKrange : ∀ᶠ N : ℕ in atTop, (K N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3 :=
    hK.mono fun _ h => h.2
  have hKN : Tendsto (fun N : ℕ => (K N : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    width_div_center_tendsto_zero K hKrange
  have hKgrow := priv_K_log_sq_div_tendsto_zero K hK
  have hKgt := width_eventually_gt_log K hK1 hJ
  have hlogtop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog2 : ∀ᶠ N : ℕ in atTop, 2 ≤ Real.log (N : ℝ) :=
    hlogtop.eventually (eventually_ge_atTop 2)
  have hK8 : ∀ᶠ N : ℕ in atTop, (K N : ℝ) ≤ (N : ℝ) / 8 := by
    filter_upwards [hK, hlog2, eventually_ge_atTop 2] with N hKNrange hL2 hN2
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hL0 : 0 < Real.log (N : ℝ) := by linarith
    have hL3 : 8 ≤ (Real.log (N : ℝ)) ^ 3 := by
      have h2 : (2 : ℝ) ^ 3 ≤ (Real.log (N : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hL2 3
      norm_num at h2
      exact h2
    have h1 : (N : ℝ) / (Real.log (N : ℝ)) ^ 3 ≤ (N : ℝ) / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      exact mul_le_mul_of_nonneg_left hL3 (show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N)
    linarith [hKNrange.2, h1]
  let A1 : ℕ → ℕ := fun N => N - K N - 2
  let A2 : ℕ → ℕ := fun N => N - 2
  have hK8nat : ∀ᶠ N : ℕ in atTop, 8 * K N ≤ N := by
    filter_upwards [hK8] with N hk
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mp hk
    exact_mod_cast (by linarith : (8 : ℝ) * (K N : ℝ) ≤ (N : ℝ))
  have hA1_le : ∀ᶠ N : ℕ in atTop, A1 N ≤ N := by
    filter_upwards with N; dsimp [A1]; omega
  have hA2_le : ∀ᶠ N : ℕ in atTop, A2 N ≤ N := by
    filter_upwards with N; dsimp [A2]; omega
  have hA1_1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A1 N := by
    filter_upwards [hK8nat, eventually_ge_atTop 24] with N hk8 hN
    dsimp [A1]; omega
  have hA2_1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A2 N := by
    filter_upwards [eventually_ge_atTop 3] with N hN; dsimp [A2]; omega
  have hA1_N2 : ∀ᶠ N : ℕ in atTop, N ≤ 2 * A1 N := by
    filter_upwards [hK8nat, eventually_ge_atTop 16] with N hk8 hN
    dsimp [A1]; omega
  have hA2_N2 : ∀ᶠ N : ℕ in atTop, N ≤ 2 * A2 N := by
    filter_upwards [eventually_ge_atTop 4] with N hN; dsimp [A2]; omega
  have hA1_top : Tendsto A1 atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hA1_N2, eventually_ge_atTop (2 * b)] with N hN2 hNb
    omega
  have hA2_top : Tendsto A2 atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hA2_N2, eventually_ge_atTop (2 * b)] with N hN2 hNb
    omega
  have hJ1 := priv_Jg_ratio_shift A1 K hA1_1 hA1_le hA1_N2 hK1 hJ
  have hJ2 := priv_Jg_ratio_shift A2 K hA2_1 hA2_le hA2_N2 hK1 hJ
  have hKA1 := priv_K_div_A_tendsto_zero A1 K hA1_1 hA1_le hA1_N2 hKN
  have hKA2 := priv_K_div_A_tendsto_zero A2 K hA2_1 hA2_le hA2_N2 hKN
  have hKg1 := priv_K_log_sq_div_A_tendsto_zero A1 K hA1_1 hA1_le hA1_N2 hKgrow
  have hKg2 := priv_K_log_sq_div_A_tendsto_zero A2 K hA2_1 hA2_le hA2_N2 hKgrow
  have hF1 := priv_forward_Rg_asymp_A A1 K hA1_top hA1_1 hK1 hKA1 hKg1 hJ1
  have hF2 := priv_forward_Rg_asymp_A A2 K hA2_top hA2_1 hK1 hKA2 hKg2 hJ2
  -- ratio factor limits
  have hA1_ratio : Tendsto (fun N : ℕ => ((A1 N : ℕ) : ℝ) / (2 * (N : ℝ)))
      atTop (nhds (1 / 2)) := by
    have hinv0 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (nhds 0) := by
      simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2inv : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv0.const_mul 2
    have hbase : Tendsto (fun N : ℕ => 1 - (K N : ℝ) / (N : ℝ) - 2 / (N : ℝ))
        atTop (nhds (1 - 0 - 0)) := (tendsto_const_nhds.sub hKN).sub h2inv
    rw [sub_zero, sub_zero] at hbase
    have hbase2 : Tendsto (fun N : ℕ => (1 - (K N : ℝ) / (N : ℝ) - 2 / (N : ℝ)) / 2)
        atTop (nhds (1 / 2)) := by
      simpa using hbase.div_const 2
    refine hbase2.congr' ?_
    filter_upwards [hK8nat, eventually_ge_atTop 24] with N hk8 hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hle : K N + 2 ≤ N := by omega
    have hAeq : A1 N = N - (K N + 2) := by dsimp [A1]; omega
    rw [hAeq, Nat.cast_sub hle, Nat.cast_add]
    push_cast
    field_simp
    ring
  have hA2_ratio : Tendsto (fun N : ℕ => ((A2 N : ℕ) : ℝ) / (2 * (N : ℝ)))
      atTop (nhds (1 / 2)) := by
    have hinv : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (nhds 0) := by
        simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using h1.const_mul 2
    have hbase : Tendsto (fun N : ℕ => (1 - 2 / (N : ℝ)) / 2) atTop (nhds (1 / 2)) := by
      have hsub : Tendsto (fun N : ℕ => (1 : ℝ) - 2 / (N : ℝ)) atTop (nhds (1 - 0)) :=
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub hinv
      have := hsub.div_const 2
      simpa using this
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hAeq : A2 N = N - 2 := rfl
    rw [hAeq, Nat.cast_sub (by omega : 2 ≤ N)]
    push_cast
    field_simp
  have hend := priv_Rg_endpoint_tendsto K hK1 hKrange hKgt
  -- combine
  have hterm1 : Tendsto (fun N : ℕ =>
      ((∑ n ∈ Icc ((A1 N) + 2) ((A1 N) + K N + 1), Rg n) /
        ((K N : ℝ) * ((A1 N : ℕ) : ℝ))) * (((A1 N : ℕ) : ℝ) / (2 * (N : ℝ))))
      atTop (nhds (1 / 2)) := by
    simpa using hF1.mul hA1_ratio
  have hterm2 : Tendsto (fun N : ℕ =>
      ((∑ n ∈ Icc ((A2 N) + 2) ((A2 N) + K N + 1), Rg n) /
        ((K N : ℝ) * ((A2 N : ℕ) : ℝ))) * (((A2 N : ℕ) : ℝ) / (2 * (N : ℝ))))
      atTop (nhds (1 / 2)) := by
    simpa using hF2.mul hA2_ratio
  have hsum := (hterm1.add hterm2).add hend
  have hsum' : Tendsto (fun N : ℕ =>
      ((∑ n ∈ Icc ((A1 N) + 2) ((A1 N) + K N + 1), Rg n) /
        ((K N : ℝ) * ((A1 N : ℕ) : ℝ))) * (((A1 N : ℕ) : ℝ) / (2 * (N : ℝ))) +
      ((∑ n ∈ Icc ((A2 N) + 2) ((A2 N) + K N + 1), Rg n) /
        ((K N : ℝ) * ((A2 N : ℕ) : ℝ))) * (((A2 N : ℕ) : ℝ) / (2 * (N : ℝ))) +
      Rg (N + K N) / (2 * (K N : ℝ) * (N : ℝ))) atTop (nhds 1) := by
    have hlim : (2⁻¹ + 2⁻¹ : ℝ) = 1 := by norm_num
    simpa [hlim] using hsum
  apply hsum'.congr'
  filter_upwards [hK1, hA1_1, hA2_1, hK8nat, eventually_ge_atTop 24] with N hk1 hA11 hA21 hk8 hN
  -- rewrite A1 sum to Icc(N-K)(N-1), A2 sum to Icc N (N+K-1)
  have hKNle : K N ≤ N := by omega
  have hA1eq : (A1 N) + 2 = N - K N := by dsimp [A1]; omega
  have hA1eq2 : (A1 N) + K N + 1 = N - 1 := by dsimp [A1]; omega
  have hA2eq : (A2 N) + 2 = N := by dsimp [A2]; omega
  have hA2eq2 : (A2 N) + K N + 1 = N + K N - 1 := by dsimp [A2]; omega
  rw [hA1eq, hA1eq2, hA2eq, hA2eq2]
  have hsplit := priv_sum_Icc_center_split N (K N) hk1 hKNle
  rw [hsplit]
  have hKpos : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hk1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hA1pos : (0 : ℝ) < ((A1 N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A1 N by omega)
  have hA2pos : (0 : ℝ) < ((A2 N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A2 N by omega)
  have hA1eqR : ((A1 N : ℕ) : ℝ) = (N : ℝ) - (K N : ℝ) - 2 := by
    have hle : K N + 2 ≤ N := by omega
    have hAeq : A1 N = N - (K N + 2) := by dsimp [A1]; omega
    rw [hAeq, Nat.cast_sub hle, Nat.cast_add]
    push_cast; ring
  have hA2eqR : ((A2 N : ℕ) : ℝ) = (N : ℝ) - 2 := by
    dsimp [A2]
    rw [Nat.cast_sub (by omega : 2 ≤ N)]
    norm_num
  field_simp [hKpos.ne', hNpos.ne', hA1pos.ne', hA2pos.ne']

/-- LEAF p. 292, Corollary 1. OPEN. Q-1610, U-1613: `Corollary1` is true as stated, by hand, but
not by relabeling: the moved centre wants J at K/2, which J at K does not bound. Hypothesis
`h_asymp` is then unused. Route: `∫ (θ(x+K)-θ(x)) (θ(N-x+h)-θ(N-x)) dx` over [1, N] is a trapezoid
sum of R on [N, N+K+h], h = ε K. Its error is at most `√(J(N,K) J(N,h))` by Cauchy, with
`J(N,h) ≪ h²N` from the pair sieve. The edges take the sieve bound for R. -/
theorem leaf_relabel (h_asymp : ∀ K : ℕ → ℕ, SumRAsymp K) : Corollary1 := by
  intro K hK hJ
  have hK1 : ∀ᶠ N : ℕ in atTop, 1 ≤ K N := hK.mono fun _ h => h.1
  have hKrange : ∀ᶠ N : ℕ in atTop, (K N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ 3 :=
    hK.mono fun _ h => h.2
  have hKN : Tendsto (fun N : ℕ => (K N : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    width_div_center_tendsto_zero K hKrange
  have hKgrow := priv_K_log_sq_div_tendsto_zero K hK
  have hKgt := width_eventually_gt_log K hK1 hJ
  let A2 : ℕ → ℕ := fun N => N - 2
  have hA2_le : ∀ᶠ N : ℕ in atTop, A2 N ≤ N := by
    filter_upwards with N; dsimp [A2]; omega
  have hA2_1 : ∀ᶠ N : ℕ in atTop, 1 ≤ A2 N := by
    filter_upwards [eventually_ge_atTop 3] with N hN; dsimp [A2]; omega
  have hA2_N2 : ∀ᶠ N : ℕ in atTop, N ≤ 2 * A2 N := by
    filter_upwards [eventually_ge_atTop 4] with N hN; dsimp [A2]; omega
  have hA2_top : Tendsto A2 atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [hA2_N2, eventually_ge_atTop (2 * b)] with N hN2 hNb
    omega
  have hJ2 := priv_Jg_ratio_shift A2 K hA2_1 hA2_le hA2_N2 hK1 hJ
  have hKA2 := priv_K_div_A_tendsto_zero A2 K hA2_1 hA2_le hA2_N2 hKN
  have hKg2 := priv_K_log_sq_div_A_tendsto_zero A2 K hA2_1 hA2_le hA2_N2 hKgrow
  have hF2 := priv_forward_Rg_asymp_A A2 K hA2_top hA2_1 hK1 hKA2 hKg2 hJ2
  have hA2_Nratio : Tendsto (fun N : ℕ => ((A2 N : ℕ) : ℝ) / (N : ℝ)) atTop (nhds 1) := by
    have hinv : Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (nhds 0) := by
        simpa [Function.comp_def] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using h1.const_mul 2
    have hbase : Tendsto (fun N : ℕ => (1 : ℝ) - 2 / (N : ℝ)) atTop (nhds (1 - 0)) :=
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).sub hinv
    rw [sub_zero] at hbase
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hAeq : A2 N = N - 2 := rfl
    rw [hAeq, Nat.cast_sub (by omega : 2 ≤ N)]
    push_cast
    field_simp
  have hend := priv_Rg_endpoint_tendsto K hK1 hKrange hKgt
  have hend2 : Tendsto (fun N : ℕ => Rg (N + K N) / ((K N : ℝ) * (N : ℝ)))
      atTop (nhds 0) := by
    have h := hend.const_mul 2
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hK1, eventually_ge_atTop 4] with N hk1 hN
    have hKpos : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hk1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    field_simp
  have hterm2 : Tendsto (fun N : ℕ =>
      ((∑ n ∈ Icc ((A2 N) + 2) ((A2 N) + K N + 1), Rg n) /
        ((K N : ℝ) * ((A2 N : ℕ) : ℝ))) * (((A2 N : ℕ) : ℝ) / (N : ℝ)))
      atTop (nhds 1) := by
    simpa using hF2.mul hA2_Nratio
  have hsum0 := hterm2.add hend2
  have hsum1 : Tendsto (fun N : ℕ =>
      ((∑ n ∈ Icc ((A2 N) + 2) ((A2 N) + K N + 1), Rg n) /
        ((K N : ℝ) * ((A2 N : ℕ) : ℝ))) * (((A2 N : ℕ) : ℝ) / (N : ℝ)) +
      Rg (N + K N) / ((K N : ℝ) * (N : ℝ))) atTop (nhds 1) := by
    have hlim : (1 : ℝ) + 0 = 1 := by norm_num
    simpa [hlim] using hsum0
  have hR : Tendsto (fun N : ℕ => (∑ n ∈ Icc N (N + K N), Rg n) /
      ((K N : ℝ) * (N : ℝ))) atTop (nhds 1) := by
    apply hsum1.congr'
    filter_upwards [hK1, hA2_1, eventually_ge_atTop 3] with N hk1 hA21 hN
    have hKN1 : 1 ≤ K N := hk1
    have hA2eq : (A2 N) + 2 = N := by dsimp [A2]; omega
    have hA2eq2 : (A2 N) + K N + 1 = N + K N - 1 := by dsimp [A2]; omega
    rw [hA2eq, hA2eq2]
    have hsucc := Finset.sum_Icc_succ_top (a := N) (b := N + K N - 1) (f := Rg) (by omega)
    have hb : N + K N - 1 + 1 = N + K N := by omega
    rw [hb] at hsucc
    rw [hsucc]
    have hKpos : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast hk1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hA2pos : (0 : ℝ) < ((A2 N : ℕ) : ℝ) := by exact_mod_cast (show 0 < A2 N by omega)
    field_simp [hKpos.ne', hNpos.ne', hA2pos.ne']
  exact rg_interval_asymp_of_Rg K hK hR

theorem assembly_corollary1 : Corollary1 :=
  leaf_relabel leaf_sum_R_asymp

/-- P0030 p. 287 display 10 and p. 292 Fejer asymptotic. An eventually positive natural width with J divided by K squared N tending to zero tends to infinity. -/
theorem width_tendsto_atTop (K : ℕ → ℕ)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N)
    (hJ : Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0)) :
    Tendsto K atTop atTop := by
  have he := width_eventually_gt_log K hK hJ
  have hl : Tendsto (fun N : ℕ => Real.log N / 4) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have hk : Tendsto (fun N : ℕ => (K N : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop (he.mono fun _ h => h.le) hl
  exact tendsto_atTop.2 fun b => (hk.eventually_ge_atTop (b : ℝ)).mono fun N h => by
    exact_mod_cast h

/-- P0030 p. 292 first display. The Fejer sum divided by K squared N tends to one under the sealed range and variance premises, without an extra growth premise. -/
theorem fejer_asymp_of_variance (K : ℕ → ℕ)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3)
    (hJ : Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => fejer N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 1) := by
  exact leaf_fejer_asymp K hK (width_tendsto_atTop K (hK.mono fun _ h => h.1) hJ) hJ

/-- P0030 p. 292 and U-1613 reflected trapezoid support. Vanishing normalized variance at K makes the covariance at widths K and any h at most K vanish after division by K squared N. -/
theorem trapezoid_covariance_tendsto_zero (K h : ℕ → ℕ)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ h N ≤ K N)
    (hJ : Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => |(∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K N) - θ m - K N) *
      (θ (((N - m : ℕ) : ℝ) + h N) - θ (N - m : ℕ) - h N))| / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0) := by
  have hs : Tendsto (fun N : ℕ => Real.sqrt
      ((Jg N (K N) / ((K N : ℝ) ^ 2 * N)) *
        (2 * (Jg N (K N) / ((K N : ℝ) ^ 2 * N)) + 2))) atTop (nhds 0) := by
    have ht : Tendsto (fun N : ℕ => 2 * (Jg N (K N) / ((K N : ℝ) ^ 2 * N)) + 2)
        atTop (nhds (2 * 0 + 2)) := (hJ.const_mul 2).add_const 2
    simpa using (hJ.mul ht).sqrt
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hs
  filter_upwards [hK, eventually_ge_atTop 1] with N hk hn
  exact trapezoid_covariance_normalized_le N (K N) (h N) hn hk.1 hk.2

/-- P0030 p. 292 and U-1613 reflected trapezoid support. At a fixed positive fractional width h, the reflected covariance is little o of K h N using only variance at K and the existing crude width comparison. -/
theorem trapezoid_covariance_scaled_tendsto_zero (K h : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ ε * K N ≤ h N ∧ h N ≤ K N)
    (hJ : Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => |(∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K N) - θ m - K N) *
      (θ (((N - m : ℕ) : ℝ) + h N) - θ (N - m : ℕ) - h N))| / ((K N : ℝ) * h N * N)) atTop (nhds 0) := by
  let E : ℕ → ℝ := fun N => (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K N) - θ m - K N) *
      (θ (((N - m : ℕ) : ℝ) + h N) - θ (N - m : ℕ) - h N))
  have hE : Tendsto (fun N : ℕ => |E N| / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0) :=
    trapezoid_covariance_tendsto_zero K h (hK.mono fun _ hk => ⟨hk.1, hk.2.2⟩) hJ
  have hu : Tendsto (fun N : ℕ => (|E N| / ((K N : ℝ) ^ 2 * N)) / ε) atTop (nhds 0) := by
    simpa using hE.div_const ε
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hu
  filter_upwards [hK, eventually_ge_atTop 1] with N hk hn
  have hkpos : (0 : ℝ) < K N := by exact_mod_cast hk.1
  have hnpos : (0 : ℝ) < N := by exact_mod_cast hn
  have hD : 0 < (K N : ℝ) ^ 2 * N := by positivity
  have hden : ε * ((K N : ℝ) ^ 2 * N) ≤ (K N : ℝ) * h N * N := by
    have hp := mul_le_mul_of_nonneg_right hk.2.1 (mul_nonneg hkpos.le hnpos.le)
    nlinarith
  calc |E N| / ((K N : ℝ) * h N * N)
      ≤ |E N| / (ε * ((K N : ℝ) ^ 2 * N)) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hε hD) hden
    _ = (|E N| / ((K N : ℝ) ^ 2 * N)) / ε := by ring

/-- P0030 p. 290 display 25, first moment evaluation. For eventually positive K with K divided by N tending to zero, the sum of theta increments over integer m from one to N minus one is asymptotic to K N. -/
theorem theta_window_mean_asymp (K : ℕ → ℕ)
    (hK1 : ∀ᶠ N : ℕ in atTop, 1 ≤ K N)
    (hKN : Tendsto (fun N : ℕ => (K N : ℝ) / N) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K N) - θ m)) /
      ((K N : ℝ) * N)) atTop (nhds 1) := by
  let t : ℕ → ℝ := fun N => θ (N : ℝ)
  let S : ℕ → ℕ → ℝ := fun N k => ∑ m ∈ Ico 1 N, (θ ((m : ℝ) + k) - θ m)
  change Tendsto (fun N : ℕ => S N (K N) / ((K N : ℝ) * N)) atTop (nhds 1)
  let C : ℝ := Real.log 4
  have ht : Tendsto (fun N : ℕ => t N / N) atTop (nhds 1) :=
    LeanLab.LZPowersOfTwo.Burst8P2.theta_div_tendsto_one_p2.comp tendsto_natCast_atTop_atTop
  have ht0 : ∀ N, 0 ≤ t N := fun N => theta_nonneg _
  have htC : ∀ N, t N ≤ C * N := fun N => theta_le_log4_mul_x (by positivity)

  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun N : ℕ => t (1 + K N) / N) atTop (nhds 0) := by
    have hu : Tendsto (fun N : ℕ => C * ((K N : ℝ) / N + (N : ℝ)⁻¹)) atTop (nhds 0) := by
      simpa using (hKN.add hinv).const_mul C
    apply squeeze_zero' (Eventually.of_forall fun N => div_nonneg (ht0 _) (Nat.cast_nonneg _)) _ hu
    filter_upwards [eventually_ge_atTop 1] with N hn
    have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    calc t (1 + K N) / N ≤ C * (1 + K N) / N :=
           div_le_div_of_nonneg_right (by simpa only [Nat.cast_add, Nat.cast_one] using htC (1 + K N)) (Nat.cast_nonneg N)
         _ = C * ((K N : ℝ) / N + (N : ℝ)⁻¹) := by field_simp <;> ring
  have hlarge : Tendsto (fun N : ℕ => t (N + K N) / N) atTop (nhds 1) := by
    have hc : Tendsto (fun N : ℕ => N + K N) atTop atTop :=
      tendsto_atTop_mono (fun N => Nat.le_add_right N (K N)) tendsto_id
    have hp := (ht.comp hc).mul ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)).add hKN)
    have hp' : Tendsto (fun N : ℕ => t (N + K N) / (N + K N) * (1 + (K N : ℝ) / N))
        atTop (nhds 1) := by simpa using hp
    apply hp'.congr'
    filter_upwards [eventually_ge_atTop 1] with N hn
    have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hnk0 : (N : ℝ) + K N ≠ 0 := by positivity
    field_simp
  have hlo : Tendsto (fun N : ℕ => t N / N - t (1 + K N) / N) atTop (nhds 1) := by
    simpa using ht.sub hsmall
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hlarge
  · filter_upwards [hK1, eventually_ge_atTop 1] with N hk hn
    have hk0 : (K N : ℝ) ≠ 0 := by exact_mod_cast (show K N ≠ 0 by omega)
    have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    calc t N / N - t (1 + K N) / N =
           ((K N : ℝ) * (t N - t (1 + K N))) / ((K N : ℝ) * N) := by field_simp
         _ ≤ S N (K N) / ((K N : ℝ) * N) :=
           div_le_div_of_nonneg_right (D10.sumX_ge N 1 (K N) (by omega)) (by positivity)
  · filter_upwards [hK1, eventually_ge_atTop 1] with N hk hn
    have hk0 : (K N : ℝ) ≠ 0 := by exact_mod_cast (show K N ≠ 0 by omega)
    have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    calc S N (K N) / ((K N : ℝ) * N) ≤
           ((K N : ℝ) * t (N + K N)) / ((K N : ℝ) * N) :=
           div_le_div_of_nonneg_right (D10.sumX_le N 1 (K N) (by omega)) (by positivity)
         _ = t (N + K N) / N := by field_simp

/-- P0030 p. 292 and U-1613 trapezoid route, discrete reflected version. The discrete reflected theta product is asymptotic to K h N when K is little o of N, h lies between epsilon K and K, and normalized variance vanishes at K alone. -/
theorem trapezoid_asymp_of_variance (K h : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ ε * K N ≤ h N ∧ h N ≤ K N)
    (hKN : Tendsto (fun N : ℕ => (K N : ℝ) / N) atTop (nhds 0))
    (hJ : Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
      (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K N) - θ m) *
        (θ (((N - m : ℕ) : ℝ) + h N) - θ (N - m : ℕ))) /
      ((K N : ℝ) * h N * N)) atTop (nhds 1) := by
  let E : ℕ → ℝ := fun N => ∑ m ∈ Ico 1 N,
    (θ ((m : ℝ) + K N) - θ m - K N) *
    (θ (((N - m : ℕ) : ℝ) + h N) - θ (N - m : ℕ) - h N)
  have hha : ∀ᶠ N : ℕ in atTop, 1 ≤ h N := by
    filter_upwards [hK] with N hk
    have hkpos : (0 : ℝ) < K N := by exact_mod_cast hk.1
    have hhpos : (0 : ℝ) < h N := lt_of_lt_of_le (mul_pos hε hkpos) hk.2.1
    have : 0 < h N := by exact_mod_cast hhpos
    omega
  have hhN : Tendsto (fun N : ℕ => (h N : ℝ) / N) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hKN
    filter_upwards [hK] with N hk
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk.2.2) (Nat.cast_nonneg N)
  have hkmean := theta_window_mean_asymp K (hK.mono fun _ hk => hk.1) hKN
  have hhmean := theta_window_mean_asymp h hha hhN
  have hcovabs : Tendsto (fun N : ℕ => |E N| / ((K N : ℝ) * h N * N))
      atTop (nhds 0) := trapezoid_covariance_scaled_tendsto_zero K h ε hε hK hJ
  have hcov : Tendsto (fun N : ℕ => E N / ((K N : ℝ) * h N * N)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have he : (fun N : ℕ => ‖E N / ((K N : ℝ) * h N * N)‖) =
        (fun N : ℕ => |E N| / ((K N : ℝ) * h N * N)) := by
      funext N
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg
        (show 0 ≤ (K N : ℝ) * h N * N by positivity)]
    rw [he]
    exact hcovabs
  have hinv : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnratio : Tendsto (fun N : ℕ => ((N : ℝ) - 1) / N) atTop (nhds 1) := by
    have ht : Tendsto (fun N : ℕ => 1 - (N : ℝ)⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hinv
    apply ht.congr'
    filter_upwards [eventually_ge_atTop 1] with N hn
    have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
  have ht := ((hcov.add hkmean).add hhmean).sub hnratio
  have ht' : Tendsto (fun N : ℕ =>
      E N / ((K N : ℝ) * h N * N) +
      (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + K N) - θ m)) / ((K N : ℝ) * N) +
      (∑ m ∈ Ico 1 N, (θ ((m : ℝ) + h N) - θ m)) / ((h N : ℝ) * N) -
      ((N : ℝ) - 1) / N) atTop (nhds 1) := by simpa using ht
  apply ht'.congr'
  filter_upwards [hK, hha, eventually_ge_atTop 1] with N hk hh hn
  have hk0 : (K N : ℝ) ≠ 0 := by exact_mod_cast (show K N ≠ 0 by omega)
  have hh0 : (h N : ℝ) ≠ 0 := by exact_mod_cast (show h N ≠ 0 by omega)
  have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  dsimp [E]
  rw [trapezoid_covariance_expansion N (K N) (h N) hn]
  field_simp <;> ring

/-- P0030 p. 292 and U-1613 trapezoid route. The normalized convolution truncation factor tends to zero in the sealed logarithmic range for h at most K. -/
theorem trapezoid_edge_factor_tendsto_zero (K h : ℕ → ℕ)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3)
    (hhK : ∀ᶠ N : ℕ in atTop, h N ≤ K N) :
    Tendsto (fun N : ℕ => ((K N : ℝ) + h N + 2) *
      Real.log ((N + K N + h N + 2 : ℕ) : ℝ) ^ 2 / N) atTop (nhds 0) := by
  have hi : Tendsto (fun N : ℕ => (Real.log N)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun N : ℕ => 16 / Real.log N) atTop (nhds 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hi.const_mul (16 : ℝ)
  apply squeeze_zero' (Eventually.of_forall fun N => by positivity) _ hlim
  filter_upwards [hK, hhK, eventually_ge_atTop 4] with N hk hh hn
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hkN : K N ≤ N := K_le_N (by omega) hk.2
  have hn4 : (4 : ℝ) ≤ N := by exact_mod_cast hn
  have hk1 : (1 : ℝ) ≤ K N := by exact_mod_cast hk.1
  have hhR : (h N : ℝ) ≤ K N := by exact_mod_cast hh
  have hkNR : (K N : ℝ) ≤ N := by exact_mod_cast hkN
  have hM : ((N + K N + h N + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by
    push_cast
    nlinarith [sq_nonneg ((N : ℝ) - 4)]
  have hlog : Real.log ((N + K N + h N + 2 : ℕ) : ℝ) ≤ 2 * Real.log N := by
    calc _ ≤ Real.log ((N : ℝ) ^ 2) := Real.log_le_log (by positivity) hM
         _ = _ := by rw [Real.log_pow]; norm_num
  have hlog0 : 0 ≤ Real.log ((N + K N + h N + 2 : ℕ) : ℝ) := Real.log_natCast_nonneg _
  have hs : Real.log ((N + K N + h N + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * Real.log N ^ 2 := by
    nlinarith [mul_self_le_mul_self hlog0 hlog]
  have hw : (K N : ℝ) + h N + 2 ≤ 4 * K N := by linarith
  have hup : ((K N : ℝ) + h N + 2) *
      Real.log ((N + K N + h N + 2 : ℕ) : ℝ) ^ 2 ≤
      16 * K N * Real.log N ^ 2 := by
    calc _ ≤ (4 * K N) * (4 * Real.log N ^ 2) :=
           mul_le_mul hw hs (sq_nonneg _) (by positivity)
         _ = _ := by ring
  calc _ ≤ 16 * K N * Real.log N ^ 2 / N := div_le_div_of_nonneg_right hup hnpos.le
       _ ≤ 16 / Real.log N := by
         rw [div_le_div_iff₀ hnpos hL]
         have hp := (le_div_iff₀ (by positivity : 0 < Real.log N ^ 3)).mp hk.2
         nlinarith

/-- P0030 p. 292 and U-1613 trapezoid route. For fixed positive epsilon and epsilon K at most h at most K, the rectangular double sum of R at N plus a plus b plus two is asymptotic to K h N under variance at K alone and the sealed size range. -/
theorem rectangle_Rg_asymp_of_variance (K h : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3)
    (hh : ∀ᶠ N : ℕ in atTop, ε * K N ≤ h N ∧ h N ≤ K N)
    (hJ : Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => (∑ a ∈ range (K N), ∑ b ∈ range (h N),
      Rg (N + a + b + 2)) / ((K N : ℝ) * h N * N)) atTop (nhds 1) := by
  let T : ℕ → ℝ := fun N => ∑ m ∈ Ico 1 N,
    (θ ((m : ℝ) + K N) - θ m) *
    (θ (((N - m : ℕ) : ℝ) + h N) - θ (N - m : ℕ))
  let Q : ℕ → ℝ := fun N => ∑ a ∈ range (K N), ∑ b ∈ range (h N), Rg (N + a + b + 2)
  have hrange : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ ε * K N ≤ h N ∧ h N ≤ K N := by
    filter_upwards [hK, hh] with N hk hh
    exact ⟨hk.1, hh⟩
  have hT : Tendsto (fun N : ℕ => T N / ((K N : ℝ) * h N * N)) atTop (nhds 1) :=
    trapezoid_asymp_of_variance K h ε hε hrange
      (width_div_center_tendsto_zero K (hK.mono fun _ hk => hk.2)) hJ
  have hf := trapezoid_edge_factor_tendsto_zero K h hK (hh.mono fun _ hn => hn.2)
  have herr : Tendsto (fun N : ℕ => (Q N - T N) / ((K N : ℝ) * h N * N))
      atTop (nhds 0) := by
    apply squeeze_zero' _ _ hf
    · filter_upwards [eventually_ge_atTop 1] with N hn
      exact div_nonneg (prime_trapezoid_edge_bound N (K N) (h N) hn).1 (by positivity)
    · filter_upwards [hrange, eventually_ge_atTop 1] with N hk hn
      have hkpos : (0 : ℝ) < K N := by exact_mod_cast hk.1
      have hhpos : (0 : ℝ) < h N := lt_of_lt_of_le (mul_pos hε hkpos) hk.2.1
      have hnpos : (0 : ℝ) < N := by exact_mod_cast hn
      have hc := (prime_trapezoid_edge_bound N (K N) (h N) hn).2
      calc (Q N - T N) / ((K N : ℝ) * h N * N)
          ≤ ((K N : ℝ) * h N * (K N + h N + 2) *
            Real.log ((N + K N + h N + 2 : ℕ) : ℝ) ^ 2) / ((K N : ℝ) * h N * N) :=
            div_le_div_of_nonneg_right hc (by positivity)
        _ = ((K N : ℝ) + h N + 2) *
            Real.log ((N + K N + h N + 2 : ℕ) : ℝ) ^ 2 / N := by
          field_simp
  have ht : Tendsto (fun N : ℕ => (Q N - T N) / ((K N : ℝ) * h N * N) +
      T N / ((K N : ℝ) * h N * N)) atTop (nhds 1) := by simpa using herr.add hT
  convert ht using 1
  funext N
  dsimp [Q]
  ring

/-- P0030 p. 292 and U-1613 trapezoid route. For fixed positive epsilon and epsilon K at most h at most K, the exact trapezoid weighted sum of R is asymptotic to K h N under the sealed range and variance at K alone. -/
theorem weighted_trapezoid_Rg_asymp (K h : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε)
    (hK : ∀ᶠ N : ℕ in atTop, 1 ≤ K N ∧ (K N : ℝ) ≤ N / Real.log N ^ 3)
    (hh : ∀ᶠ N : ℕ in atTop, ε * K N ≤ h N ∧ h N ≤ K N)
    (hJ : Tendsto (fun N : ℕ => Jg N (K N) / ((K N : ℝ) ^ 2 * N)) atTop (nhds 0)) :
    Tendsto (fun N : ℕ =>
      (∑ s ∈ range (K N + h N),
        ((min (K N) (s + 1) - (s + 1 - h N) : ℕ) : ℝ) * Rg (N + s + 2)) /
      ((K N : ℝ) * h N * N)) atTop (nhds 1) := by
  have ht := rectangle_Rg_asymp_of_variance K h ε hε hK hh hJ
  convert ht using 1
  funext N
  congr 1
  simpa only [Nat.add_assoc] using
    (rectangle_group (K N) (h N) (fun s => Rg (N + s + 2))).symm

/-- P0030 p. 293 display 26, supporting audit of the attempted edge estimate. For every fixed positive epsilon, the square root of epsilon squared plus epsilon log N grows without bound. This is the scalar square mean edge majorant at the logarithmic scale. -/
theorem square_mean_edge_majorant_diverges (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => Real.sqrt (ε ^ 2 + ε * Real.log N)) atTop atTop := by
  have hl : Tendsto (fun N : ℕ => ε * Real.log N) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hε
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun N : ℕ => ε ^ 2 + ε * Real.log N) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (sq_nonneg ε)) hl
  exact Real.tendsto_sqrt_atTop.comp hs

end LeanLab.GoldbachGaps.DecompJ205
