/-
Split of the statement `weylLemma` of `LeanLab.Perelli1996.StatementsA`:
`∀ F : ℤ[X], WeylLemma F`.

The statement is cut into four estimates: the degree-one case, the Weyl
differencing bound (equation 6), the heavy divisor contribution (equation 7)
and the light contribution with the rational approximation (equation 8).
`weylLemma_split` is assembled from these four leaves with no `sorry`.
-/
import LeanLab.Perelli1996.StatementsA
import LeanLab.Perelli1996.Decomp103b

namespace LeanLab.Perelli1996.EncA
open Real Filter Topology ArithmeticFunction Polynomial
open LeanLab.ExceptionalSet.Pintz2021 (EPoly EPoly_le PolyLogPowerSaving)

attribute [local instance] Classical.propDecidable

/-- The two exponential conventions agree. -/
private theorem pp_e_eq_Kernel_e (x : ℝ) :
    LeanLab.PerelliPintz1992.e x = LeanLab.Perelli1996.Kernel.e x := by
  unfold LeanLab.PerelliPintz1992.e LeanLab.Perelli1996.Kernel.e
  congr 1
  push_cast
  ring

/-- `Kexp` is `Section2.polynomialKernel`. -/
private theorem kexp_eq_polynomialKernel (F : ℤ[X]) (N H α : ℝ) :
    Kexp F N H α = LeanLab.Perelli1996.Section2.polynomialKernel F N H α := by
  unfold Kexp LeanLab.Perelli1996.Section2.polynomialKernel
  simp only [LeanLab.Perelli1996.EncA.nRange, LeanLab.Perelli1996.win,
    LeanLab.Perelli1996.EncA.deg, LeanLab.Perelli1996.Fv]
  apply Finset.sum_congr rfl
  intro n hn
  rw [pp_e_eq_Kernel_e]

/-- The finite linear sums agree with `Kernel.T`. -/
private theorem linear_sum_eq_T (start len : ℕ → ℕ) (α : ℝ) (h : ℕ) :
    ‖∑ n ∈ Finset.range (len h),
        LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖ =
      ‖LeanLab.Perelli1996.Kernel.T (start h) (len h) (α * h)‖ := by
  unfold LeanLab.Perelli1996.Kernel.T
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  exact pp_e_eq_Kernel_e _

/-- `divisorCount` is the Dirichlet-convolution power of `ζ`. -/
private theorem divisorCount_eq_zeta (k h : ℕ) :
    LeanLab.Perelli1996.Section2.divisorCount k h = (ArithmeticFunction.zeta ^ k) h := rfl

/-- The interval `nRange x H` has at most `H + 2` integers for `x, H ≥ 0`. -/
private theorem card_nRange_le (x H : ℝ) (hx : 0 ≤ x) (hH : 0 ≤ H) :
    ((nRange x H).card : ℝ) ≤ H + 2 := by
  unfold nRange
  by_cases hle : ⌈x⌉₊ ≤ ⌊x + H⌋₊
  · rw [Nat.card_Icc]
    have h1 : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
    have h2 : (⌊x + H⌋₊ : ℝ) ≤ x + H := Nat.floor_le (by linarith)
    have hcard : ((⌊x + H⌋₊ + 1 - ⌈x⌉₊ : ℕ) : ℝ) =
        (⌊x + H⌋₊ : ℝ) + 1 - (⌈x⌉₊ : ℝ) := by
      rw [Nat.cast_sub (by omega : ⌈x⌉₊ ≤ ⌊x + H⌋₊ + 1)]
      push_cast
      ring
    rw [hcard]
    linarith
  · have hempty : Finset.Icc ⌈x⌉₊ ⌊x + H⌋₊ = ∅ := Finset.Icc_eq_empty hle
    rw [hempty]
    simp
    linarith

/-- The polynomial exponential sum is bounded by the number of terms. -/
private theorem norm_Kexp_le_card (F : ℤ[X]) (N H α : ℝ) :
    ‖Kexp F N H α‖ ≤ ((nRange (N ^ (1 / deg F)) H).card : ℝ) := by
  unfold Kexp
  calc ‖∑ n ∈ nRange (N ^ (1 / deg F)) H,
        LeanLab.PerelliPintz1992.e (((F.eval (n : ℤ) : ℤ) : ℝ) * α)‖
      ≤ ∑ n ∈ nRange (N ^ (1 / deg F)) H,
          ‖LeanLab.PerelliPintz1992.e (((F.eval (n : ℤ) : ℤ) : ℝ) * α)‖ := norm_sum_le _ _
    _ = ∑ _n ∈ nRange (N ^ (1 / deg F)) H, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro n hn
        simp [LeanLab.PerelliPintz1992.e, Complex.norm_exp]
    _ = ((nRange (N ^ (1 / deg F)) H).card : ℝ) := by simp

/-- Under the window hypotheses the exponential sum is at most `3 H`. -/
private theorem norm_Kexp_le_three (F : ℤ[X]) (hF : Admissible F)
    {N H α : ℝ} (hN : 2 ≤ N) (hH : 1 ≤ H) (hHu : H ≤ N ^ (1 / deg F)) :
    ‖Kexp F N H α‖ ≤ 3 * H := by
  have hdeg1 : (1 : ℝ) ≤ deg F := by
    dsimp [deg]
    exact_mod_cast hF.1
  have hexp : 1 / deg F ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hdeg1
  have hNle : N ^ (1 / deg F) ≤ N := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) hexp
    simpa using h
  have hHleN : H ≤ N := le_trans hHu hNle
  have hx0 : 0 ≤ N ^ (1 / deg F) := Real.rpow_nonneg (by linarith) _
  have hcard := card_nRange_le (N ^ (1 / deg F)) H hx0 (by linarith)
  have hnorm := norm_Kexp_le_card F N H α
  linarith

/-- Algebra of the `K`-th power factor in Weyl differencing. -/
private theorem weyl_rpow_factor (H K : ℝ) (k : ℕ) (S : ℝ)
    (hH : 0 < H) (hk : 1 ≤ k) :
    H ^ K * (1 / H + S / H ^ k) =
      H ^ (K - (k : ℝ)) * (H ^ (k - 1) + S) := by
  have hk0 : H ^ (k : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hH _).ne'
  have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    push_cast
    ring
  have hHk : H ^ k = H ^ (k : ℝ) := (Real.rpow_natCast H k).symm
  have hHkm1 : H ^ (k - 1) = H ^ ((k - 1 : ℕ) : ℝ) :=
    (Real.rpow_natCast H (k - 1)).symm
  rw [hHk, hHkm1, hsub]
  have h1 : H ^ K / H = H ^ (K - 1) := by
    apply (div_eq_iff hH.ne').mpr
    rw [show K = (K - 1) + 1 by ring, Real.rpow_add hH, Real.rpow_one]
    ring
  have h2 : H ^ K / H ^ (k : ℝ) = H ^ (K - (k : ℝ)) := by
    apply (div_eq_iff hk0).mpr
    rw [show K = (K - (k : ℝ)) + (k : ℝ) by ring, Real.rpow_add hH]
    ring
  have h3 : H ^ (K - (k : ℝ)) * H ^ ((k : ℝ) - 1) = H ^ (K - 1) := by
    rw [← Real.rpow_add hH]
    congr 1
    ring
  calc H ^ K * (1 / H + S / H ^ (k : ℝ))
      = H ^ K / H + H ^ K * S / H ^ (k : ℝ) := by ring
    _ = H ^ (K - 1) + H ^ (K - (k : ℝ)) * S := by
        rw [h1]
        have h2' : H ^ K * S / H ^ (k : ℝ) = H ^ (K - (k : ℝ)) * S := by
          rw [← h2]
          ring
        rw [h2']
    _ = H ^ (K - (k : ℝ)) * H ^ ((k : ℝ) - 1) + H ^ (K - (k : ℝ)) * S := by
        rw [h3]
    _ = H ^ (K - (k : ℝ)) * (H ^ ((k : ℝ) - 1) + S) := by ring

/-- The linear exponential sum in the target notation is bounded by the envelope. -/
private theorem linear_sum_norm_le_env (start len : ℕ → ℕ) (H α : ℝ)
    (hlen : ∀ h, (len h : ℝ) ≤ H + 1) (h : ℕ) :
    ‖∑ n ∈ Finset.range (len h),
        LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖ ≤
      LeanLab.Perelli1996.Decomp103b.linearEnvelope H (α * h) := by
  rw [linear_sum_eq_T]
  exact LeanLab.Perelli1996.Decomp103b.norm_T_le_linearEnvelope (start h) (len h) H (α * h) (hlen h)

/-- The same linear sum is at most its length. -/
private theorem linear_sum_norm_le_len (start len : ℕ → ℕ) (α : ℝ) (h : ℕ) :
    ‖∑ n ∈ Finset.range (len h),
        LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖ ≤ (len h : ℝ) := by
  rw [linear_sum_eq_T]
  exact LeanLab.Perelli1996.Kernel.norm_T_le (start h) (len h) (α * h)


/-- The real-power exponent `2^(deg F - 1)` agrees with `Section2.weylExponent`. -/
private theorem two_rpow_eq_weylExponent (F : ℤ[X]) (hk : 2 ≤ F.natDegree) :
    (2 : ℝ) ^ (deg F - 1) = LeanLab.Perelli1996.Section2.weylExponent F := by
  unfold LeanLab.Perelli1996.EncA.deg LeanLab.Perelli1996.Section2.weylExponent
  have hsub : ((F.natDegree : ℝ) - 1) = ((F.natDegree - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ F.natDegree)]
    push_cast
    ring
  rw [hsub, Real.rpow_natCast]

/-- LEAF. The degree-one case: for a polynomial of degree one the exponential
sum is controlled directly by the reduced approximation, with root exponent
`2^(deg F - 1) = 1`. -/
theorem leaf_degree_one (F : ℤ[X]) (hF : Admissible F) (hdeg : F.natDegree = 1) :
    ∀ D : ℝ, 0 < D → ∃ C : ℝ, ∀ N H α : ℝ, 2 ≤ N → 1 ≤ H →
      H ≤ N ^ (1 / deg F) →
      ∀ a q : ℕ, 1 ≤ q → Nat.Coprime a q → |α - a / q| ≤ 1 / (q : ℝ) ^ 2 →
        ‖Kexp F N H α‖ ≤ C * H * (1 / q + 1 / H + q / H ^ deg F +
            Real.log N ^ (-2 * D + deg F ^ 2 - 2)) ^ (1 / (2 : ℝ) ^ (deg F - 1)) *
          Real.log N ^ ((D + 1) / (2 : ℝ) ^ (deg F - 1)) := by
  intro D hD
  obtain ⟨a, ha, b, heq⟩ := Polynomial.natDegree_eq_one.mp hdeg
  have hlc : F.leadingCoeff = a := by rw [← heq, Polynomial.leadingCoeff_linear ha]
  have ha0 : 0 < a := by have hh := hF.2; rwa [hlc] at hh
  let l := a.toNat
  have hl : 0 < l := by dsimp [l]; omega
  have hla : (l : ℤ) = a := Int.toNat_of_nonneg ha0.le
  have hrep : C (l : ℤ) * X + C b = F := by rw [hla]; exact heq
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c0 : ℝ := Real.log 2 ^ (D + 1)
  have hc0pos : 0 < c0 := Real.rpow_pos_of_pos hlog2pos _
  refine ⟨4 * (l : ℝ) / c0, ?_⟩
  intro N H α hN hH hHu a' q hq hcop happ
  have hN0 : 0 < N := by linarith
  have hH0 : 0 < H := by linarith
  have hLge : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
  have hL0 : 0 ≤ Real.log N := le_trans hlog2pos.le hLge
  have hLpow : c0 ≤ Real.log N ^ (D + 1) := by
    dsimp [c0]
    exact Real.rpow_le_rpow hlog2pos.le hLge (by linarith)
  let x : ℝ := N ^ (1 / (F.natDegree : ℝ))
  let lo := ⌈x⌉₊
  let hi := ⌊x + H⌋₊
  let M := hi + 1 - lo
  have hx0 : 0 ≤ x := Real.rpow_nonneg hN0.le _
  have hlo : x ≤ (lo : ℝ) := Nat.le_ceil _
  have hhi : (hi : ℝ) ≤ x + H := Nat.floor_le (by positivity)
  have hM : (M : ℝ) ≤ H + 1 := by
    by_cases hb : lo ≤ hi + 1
    · dsimp [M]
      rw [Nat.cast_sub hb]
      push_cast
      linarith
    · have hz : M = 0 := by dsimp [M]; omega
      rw [hz]
      simp only [Nat.cast_zero]
      linarith
  have hkernel : ‖LeanLab.Perelli1996.Section2.polynomialKernel F N H α‖ =
      ‖LeanLab.Perelli1996.Kernel.T lo M ((l : ℝ) * α)‖ := by
    have heqk : LeanLab.Perelli1996.Section2.polynomialKernel F N H α =
        LeanLab.Perelli1996.Kernel.e ((b : ℝ) * α) *
          LeanLab.Perelli1996.Kernel.T lo M ((l : ℝ) * α) := by
      unfold LeanLab.Perelli1996.Section2.polynomialKernel LeanLab.Perelli1996.win
        LeanLab.Perelli1996.Kernel.T
      have hset : Finset.Icc lo hi = Finset.Ico lo (hi + 1) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_Ico]
        omega
      rw [hset, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      have hFx : F.eval (((lo + n : ℕ) : ℤ)) = (l : ℤ) * ((lo + n : ℕ) : ℤ) + b := by
        rw [← hrep]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
      simp only [LeanLab.Perelli1996.Fv]
      rw [hFx]
      unfold LeanLab.Perelli1996.Kernel.e
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [heqk, norm_mul]
    simp [LeanLab.Perelli1996.Kernel.e, Complex.norm_exp]
  have hnorm := LeanLab.Perelli1996.Section2.norm_T_le_scaled_rational lo M l hl
    (a' : ℤ) q (by omega) (by simpa using hcop) happ
  have hKexp : ‖Kexp F N H α‖ = ‖LeanLab.Perelli1996.Kernel.T lo M ((l : ℝ) * α)‖ := by
    rw [kexp_eq_polynomialKernel, hkernel]
  rw [hKexp]
  simp only [LeanLab.Perelli1996.EncA.deg, hdeg, Nat.cast_one, sub_self,
    Real.rpow_zero, one_div_one, Real.rpow_one, div_one, pow_one]
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hM2 : (M : ℝ) ≤ 2 * H := by linarith
  have hnon : 0 ≤ Real.log N ^ (-2 * D + (1 : ℝ) ^ 2 - 2) :=
    Real.rpow_nonneg hL0 _
  have hJnon : 0 ≤ 1 / (q : ℝ) + 1 / H + (q : ℝ) / H +
      Real.log N ^ (-2 * D + (1 : ℝ) ^ 2 - 2) := by positivity
  have hbase : (M : ℝ) / q + q ≤
      2 * H * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H +
        Real.log N ^ (-2 * D + (1 : ℝ) ^ 2 - 2)) := by
    have heqJ : 2 * H * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H +
        Real.log N ^ (-2 * D + (1 : ℝ) ^ 2 - 2)) =
        2 * H / q + 2 + 2 * q +
          2 * H * Real.log N ^ (-2 * D + (1 : ℝ) ^ 2 - 2) := by
      field_simp <;> ring
    rw [heqJ]
    have hpart : (M : ℝ) / q ≤ 2 * H / q :=
      div_le_div_of_nonneg_right hM2 hqR.le
    have hrest : (q : ℝ) ≤ 2 + 2 * q +
        2 * H * Real.log N ^ (-2 * D + (1 : ℝ) ^ 2 - 2) := by
      have hnn : 0 ≤ 2 * H * Real.log N ^ (-2 * D + (1 : ℝ) ^ 2 - 2) := by positivity
      linarith
    calc (M : ℝ) / q + q ≤ 2 * H / q +
          (2 + 2 * q + 2 * H * Real.log N ^ (-2 * D + (1 : ℝ) ^ 2 - 2)) :=
        add_le_add hpart hrest
      _ = _ := by ring
  calc ‖LeanLab.Perelli1996.Kernel.T lo M ((l : ℝ) * α)‖
      ≤ 2 * (l : ℝ) * ((M : ℝ) / q + q) := hnorm
    _ ≤ 2 * (l : ℝ) * (2 * H * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H +
          Real.log N ^ (-2 * D + (1 : ℝ) ^ 2 - 2))) :=
        mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = (4 * (l : ℝ) / c0) * H * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H +
          Real.log N ^ (-2 * D + (1 : ℝ) ^ 2 - 2)) * c0 := by
        field_simp [hc0pos.ne'] <;> ring
    _ ≤ (4 * (l : ℝ) / c0) * H * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H +
          Real.log N ^ (-2 * D + (1 : ℝ) ^ 2 - 2)) * Real.log N ^ (D + 1) := by
        exact mul_le_mul_of_nonneg_left hLpow (by positivity)

/-- LEAF. Weyl differencing in the form of equation 6: after the `k - 1` fold
difference, `|K(F,α)|^K` is at most a constant times `H^K` times
`1/H` plus the normalized sum over `1 ≤ h ≤ c H^(k-1)` of the divisor weight
`τ_k(h)` times one linear exponential sum of length at most `H + 1`. -/
theorem leaf_weyl_differencing (F : ℤ[X]) (hF : Admissible F)
    (hk : 2 ≤ F.natDegree) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N H α : ℝ, 2 ≤ N → 1 ≤ H → H ≤ N ^ (1 / deg F) →
        ∃ start len : ℕ → ℕ, (∀ h, (len h : ℝ) ≤ H + 1) ∧
          ‖Kexp F N H α‖ ^ ((2 : ℝ) ^ (deg F - 1)) ≤
            C * H ^ ((2 : ℝ) ^ (deg F - 1)) *
              (1 / H +
                (∑ h ∈ Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊,
                    ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
                      ‖∑ n ∈ Finset.range (len h),
                        LeanLab.PerelliPintz1992.e
                          ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
                  H ^ F.natDegree) := by
  classical
  obtain ⟨c0, C0, N0, hc0, hC0, hN03, hbound⟩ :=
    LeanLab.Perelli1996.Diff1122.leaf_weyl_differencing F hF hk
  let K : ℝ := (2 : ℝ) ^ (deg F - 1)
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hKweyl : K = LeanLab.Perelli1996.Section2.weylExponent F :=
    two_rpow_eq_weylExponent F hk
  let B : ℝ := max N0 3
  have hB3 : (3 : ℝ) ≤ B := le_max_right _ _
  have hN0B : N0 ≤ B := le_max_left _ _
  let C : ℝ := max C0 ((3 : ℝ) ^ K * B)
  have hCpos : 0 < C := lt_max_of_lt_left hC0
  refine ⟨c0, C, hc0, hCpos, ?_⟩
  intro N H α hN hH hHu
  have hH0 : 0 < H := by linarith
  by_cases hNB : B ≤ N
  · have hNbig : N0 ≤ N := le_trans hN0B hNB
    obtain ⟨start, len, hlen, hbd⟩ := hbound N H α hNbig hH hHu
    refine ⟨start, len, hlen, ?_⟩
    have hsum_eq : (∑ h ∈ Finset.Icc 1 ⌊c0 * H ^ (F.natDegree - 1)⌋₊,
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
            ‖∑ n ∈ Finset.range (len h),
              LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) =
        ∑ h ∈ Finset.Icc 1 ⌊c0 * H ^ (F.natDegree - 1)⌋₊,
          (LeanLab.Perelli1996.Section2.divisorCount F.natDegree h : ℝ) *
            ‖LeanLab.Perelli1996.Kernel.T (start h) (len h) (α * h)‖ := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [divisorCount_eq_zeta, linear_sum_eq_T]
    have hKraw : ((2 : ℝ) ^ (deg F - 1)) = K := rfl
    have hdx : ‖Kexp F N H α‖ ^ ((2 : ℝ) ^ (deg F - 1)) =
        ‖LeanLab.Perelli1996.Section2.polynomialKernel F N H α‖ ^
          LeanLab.Perelli1996.Section2.weylExponent F := by
      rw [hKraw, ← hKweyl, kexp_eq_polynomialKernel]
    have hbd' : ‖LeanLab.Perelli1996.Section2.polynomialKernel F N H α‖ ^ K ≤
        C * H ^ (LeanLab.Perelli1996.Section2.weylExponent F - F.natDegree) *
          (H ^ (F.natDegree - 1) +
            ∑ h ∈ Finset.Icc 1 ⌊c0 * H ^ (F.natDegree - 1)⌋₊,
              (LeanLab.Perelli1996.Section2.divisorCount F.natDegree h : ℝ) *
                ‖LeanLab.Perelli1996.Kernel.T (start h) (len h) (α * h)‖) := by
      rw [hKweyl]
      refine hbd.trans ?_
      have hC0le : C0 ≤ C := le_max_left C0 ((3 : ℝ) ^ K * B)
      have hA0 : 0 ≤ H ^ (LeanLab.Perelli1996.Section2.weylExponent F - F.natDegree) :=
        Real.rpow_nonneg hH0.le _
      have hS0 : 0 ≤ H ^ (F.natDegree - 1) +
          ∑ h ∈ Finset.Icc 1 ⌊c0 * H ^ (F.natDegree - 1)⌋₊,
            (LeanLab.Perelli1996.Section2.divisorCount F.natDegree h : ℝ) *
              ‖LeanLab.Perelli1996.Kernel.T (start h) (len h) (α * h)‖ := by
        apply add_nonneg (pow_nonneg hH0.le _)
        apply Finset.sum_nonneg
        intro h hh
        exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC0le hA0) hS0
    rw [hdx, hsum_eq]
    let S : ℝ := ∑ h ∈ Finset.Icc 1 ⌊c0 * H ^ (F.natDegree - 1)⌋₊,
      (LeanLab.Perelli1996.Section2.divisorCount F.natDegree h : ℝ) *
        ‖LeanLab.Perelli1996.Kernel.T (start h) (len h) (α * h)‖
    have hfac := weyl_rpow_factor H K (F.natDegree) S hH0 (by omega)
    have hCeq : C * H ^ ((2 : ℝ) ^ (deg F - 1)) *
          (1 / H +
            (∑ h ∈ Finset.Icc 1 ⌊c0 * H ^ (F.natDegree - 1)⌋₊,
              (LeanLab.Perelli1996.Section2.divisorCount F.natDegree h : ℝ) *
                ‖LeanLab.Perelli1996.Kernel.T (start h) (len h) (α * h)‖) /
              H ^ F.natDegree) =
        C * H ^ (LeanLab.Perelli1996.Section2.weylExponent F - F.natDegree) *
          (H ^ (F.natDegree - 1) +
            ∑ h ∈ Finset.Icc 1 ⌊c0 * H ^ (F.natDegree - 1)⌋₊,
              (LeanLab.Perelli1996.Section2.divisorCount F.natDegree h : ℝ) *
                ‖LeanLab.Perelli1996.Kernel.T (start h) (len h) (α * h)‖) := by
      rw [hKraw]
      change C * H ^ K * (1 / H + S / H ^ F.natDegree) =
        C * H ^ (LeanLab.Perelli1996.Section2.weylExponent F - F.natDegree) *
          (H ^ (F.natDegree - 1) + S)
      have h1 : C * H ^ K * (1 / H + S / H ^ F.natDegree) =
          C * (H ^ K * (1 / H + S / H ^ F.natDegree)) := by ring
      have h2 : C * (H ^ K * (1 / H + S / H ^ F.natDegree)) =
          C * (H ^ (K - F.natDegree) * (H ^ (F.natDegree - 1) + S)) := by rw [hfac]
      have h3 : C * (H ^ (K - F.natDegree) * (H ^ (F.natDegree - 1) + S)) =
          C * H ^ (LeanLab.Perelli1996.Section2.weylExponent F - F.natDegree) *
            (H ^ (F.natDegree - 1) + S) := by rw [hKweyl]; ring
      exact h1.trans (h2.trans h3)
    rw [hCeq]
    rw [hKweyl] at hbd'
    exact hbd'
  · have hNlt : N < B := lt_of_not_ge hNB
    have hNleB : N ≤ B := le_of_lt hNlt
    have hdeg1 : (1 : ℝ) ≤ deg F := by
      dsimp [deg]
      exact_mod_cast hF.1
    have hexp : 1 / deg F ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hdeg1
    have hNle : N ^ (1 / deg F) ≤ N := by
      have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) hexp
      simpa using h
    have hHleB : H ≤ B := le_trans (le_trans hHu hNle) hNleB
    refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
    · intro h
      simp
      linarith
    · have hsum0 : (∑ h ∈ Finset.Icc 1 ⌊c0 * H ^ (F.natDegree - 1)⌋₊,
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
            ‖∑ n ∈ Finset.range ((fun _ : ℕ => 0) h),
              LeanLab.PerelliPintz1992.e
                ((((((fun _ : ℕ => 0) h) + n : ℕ) : ℝ) * (α * h)))‖) = 0 := by
        simp
      rw [hsum0]
      simp only [zero_div, add_zero]
      have hKraw : ((2 : ℝ) ^ (deg F - 1)) = K := rfl
      rw [hKraw]
      have hnorm : ‖Kexp F N H α‖ ≤ 3 * H :=
        norm_Kexp_le_three F hF hN hH hHu
      have hpow : ‖Kexp F N H α‖ ^ K ≤ (3 * H) ^ K :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm hKpos.le
      have hmul : (3 * H) ^ K = (3 : ℝ) ^ K * H ^ K :=
        Real.mul_rpow (by norm_num) hH0.le
      have hBH : (1 : ℝ) ≤ B / H := (one_le_div hH0).mpr hHleB
      have hnon : 0 ≤ (3 : ℝ) ^ K * H ^ K :=
        mul_nonneg (Real.rpow_pos_of_pos (by norm_num) K).le (Real.rpow_nonneg hH0.le K)
      have hmul2 := mul_le_mul_of_nonneg_left hBH hnon
      calc ‖Kexp F N H α‖ ^ K ≤ (3 * H) ^ K := hpow
        _ = (3 : ℝ) ^ K * H ^ K := hmul
        _ = ((3 : ℝ) ^ K * H ^ K) * 1 := by ring
        _ ≤ ((3 : ℝ) ^ K * H ^ K) * (B / H) := hmul2
        _ = ((3 : ℝ) ^ K * B) * H ^ K * (1 / H) := by
            field_simp [hH0.ne']
        _ ≤ C * H ^ K * (1 / H) := by
            gcongr
            exact le_max_right C0 ((3 : ℝ) ^ K * B)

/-- LEAF. The heavy divisor contribution, equation 7: the part of the
normalized sum where `τ_k(h) > (log N)^D` is bounded by the divisor second
moment, giving the term `(log N)^(-2D + k² - 2) * (log N)^(D+1)`. -/
theorem leaf_heavy_cost (F : ℤ[X]) (hF : Admissible F)
    (hk : 2 ≤ F.natDegree) (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N H α : ℝ, 2 ≤ N → 1 ≤ H → H ≤ N ^ (1 / deg F) →
        ∀ start len : ℕ → ℕ, (∀ h, (len h : ℝ) ≤ H + 1) →
          (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
              (fun h => Real.log N ^ D <
                ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
              ‖∑ n ∈ Finset.range (len h),
                LeanLab.PerelliPintz1992.e
                  ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
            H ^ F.natDegree
          ≤ C * Real.log N ^ (-2 * D + deg F ^ 2 - 2) *
              Real.log N ^ (D + 1) := by
  classical
  obtain ⟨C0, N0, hC0, hN03, hheavy⟩ :=
    LeanLab.Perelli1996.Decomp103b.leaf_heavy F hF hk c D hc hD
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN0pos : 0 < N0 := by linarith
  have hlogN0pos : 0 < Real.log N0 := Real.log_pos (by linarith)
  let r : ℝ := -D + (deg F) ^ 2 - 1
  let cpos : ℝ := if 0 ≤ r then Real.log 2 ^ r else Real.log N0 ^ r
  have hcpos : 0 < cpos := by
    dsimp [cpos]
    split_ifs with hr
    · exact Real.rpow_pos_of_pos hlog2pos r
    · exact Real.rpow_pos_of_pos hlogN0pos r
  let X0 : ℕ := ⌊c * N0 ^ (F.natDegree - 1)⌋₊
  let S0 : ℝ := ∑ h ∈ Finset.Icc 1 X0, ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)
  have hS0nonneg : 0 ≤ S0 := Finset.sum_nonneg (fun h _ => Nat.cast_nonneg _)
  let C1 : ℝ := (N0 + 1) * S0 / cpos
  let C : ℝ := max C0 C1
  have hCpos : 0 < C := lt_max_of_lt_left hC0
  refine ⟨C, hCpos, ?_⟩
  intro N H α hN hH hHu start len hlen
  have hH0 : 0 < H := by linarith
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hfilter_eq : (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
        (fun h => Real.log N ^ D <
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)) =
      (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
        (fun h => Real.log N ^ D <
          (LeanLab.Perelli1996.Section2.divisorCount F.natDegree h : ℝ)) := by
    apply Finset.filter_congr
    intro h hh
    rw [divisorCount_eq_zeta]
  by_cases hNB : N0 ≤ N
  · have hle : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
          (fun h => Real.log N ^ D <
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
        ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
          ‖∑ n ∈ Finset.range (len h),
            LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
        H ^ F.natDegree ≤
        LeanLab.Perelli1996.Decomp103b.divisorCost F c N H D α true := by
      unfold LeanLab.Perelli1996.Decomp103b.divisorCost
      simp only [Bool.true_eq, ite_true]
      rw [hfilter_eq]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro h hh
      exact mul_le_mul_of_nonneg_left (linear_sum_norm_le_env start len H α hlen h)
        (Nat.cast_nonneg _)
    have hdiv := hheavy N H α hNB hH hHu
    calc _ ≤ LeanLab.Perelli1996.Decomp103b.divisorCost F c N H D α true := hle
      _ ≤ C0 * Real.log N ^ (-D + (F.natDegree : ℝ) ^ 2 - 1) := hdiv
      _ ≤ C * Real.log N ^ (-D + (F.natDegree : ℝ) ^ 2 - 1) :=
          mul_le_mul_of_nonneg_right (le_max_left C0 C1) (Real.rpow_nonneg hLpos.le _)
      _ = C * Real.log N ^ (-2 * D + deg F ^ 2 - 2) *
            Real.log N ^ (D + 1) := by
          rw [mul_assoc, ← Real.rpow_add hLpos]
          congr 1
          simp only [LeanLab.Perelli1996.EncA.deg]
          ring
  · have hNB' : N < N0 := lt_of_not_ge hNB
    have hNleN0 : N ≤ N0 := le_of_lt hNB'
    have hdeg1 : (1 : ℝ) ≤ deg F := by
      dsimp [deg]
      exact_mod_cast hF.1
    have hexp : 1 / deg F ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hdeg1
    have hNle : N ^ (1 / deg F) ≤ N := by
      have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) hexp
      simpa using h
    have hHleN0 : H ≤ N0 := le_trans (le_trans hHu hNle) hNleN0
    have hXle : ⌊c * H ^ (F.natDegree - 1)⌋₊ ≤ X0 := by
      apply Nat.floor_le_floor
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact pow_le_pow_left₀ hH0.le hHleN0 (F.natDegree - 1)
    have hsubset : (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
        (fun h => Real.log N ^ D <
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)) ⊆ Finset.Icc 1 X0 := by
      intro h hh
      have hhI := (Finset.mem_filter.mp hh).1
      exact Finset.Icc_subset_Icc_right hXle hhI
    have hnum : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
          (fun h => Real.log N ^ D <
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
        ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
          ‖∑ n ∈ Finset.range (len h),
            LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) ≤
        (H + 1) * S0 := by
      have hstep : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
          (fun h => Real.log N ^ D <
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
        ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
          ‖∑ n ∈ Finset.range (len h),
            LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) ≤
          ∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => Real.log N ^ D <
              ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) * (H + 1) := by
        apply Finset.sum_le_sum
        intro h hh
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc _ ≤ (len h : ℝ) := linear_sum_norm_le_len start len α h
          _ ≤ H + 1 := hlen h
      have hsumτ : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => Real.log N ^ D <
              ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) * (H + 1)) =
          (H + 1) * (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => Real.log N ^ D <
              ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro h hh
        ring
      have hsuble : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => Real.log N ^ D <
              ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)) ≤ S0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun h _ _ => Nat.cast_nonneg _)
      exact le_trans hstep (le_trans (le_of_eq hsumτ)
        (mul_le_mul_of_nonneg_left hsuble (by linarith)))
    have hnon : 0 ≤ (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
          (fun h => Real.log N ^ D <
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
        ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
          ‖∑ n ∈ Finset.range (len h),
            LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) := by
      apply Finset.sum_nonneg
      intro h hh
      exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
    have hsmall : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
          (fun h => Real.log N ^ D <
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
        ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
          ‖∑ n ∈ Finset.range (len h),
            LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
        H ^ F.natDegree ≤ (N0 + 1) * S0 := by
      have hHk1 : 1 ≤ H ^ F.natDegree := one_le_pow₀ hH
      have hdiv : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
          (fun h => Real.log N ^ D <
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
        ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
          ‖∑ n ∈ Finset.range (len h),
            LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
        H ^ F.natDegree ≤
        (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
          (fun h => Real.log N ^ D <
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)),
        ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
          ‖∑ n ∈ Finset.range (len h),
            LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) := by
        rw [div_le_iff₀ (pow_pos hH0 _)]
        nlinarith [mul_le_mul_of_nonneg_left hHk1 hnon]
      exact le_trans hdiv (le_trans hnum (mul_le_mul_of_nonneg_right (by linarith) hS0nonneg))
    have hLge2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
    have hLle0 : Real.log N ≤ Real.log N0 := Real.log_le_log (by linarith) hNleN0
    have hLr_ge : cpos ≤ Real.log N ^ r := by
      dsimp [cpos]
      split_ifs with hr
      · exact Real.rpow_le_rpow hlog2pos.le hLge2 hr
      · exact Real.rpow_le_rpow_of_nonpos hLpos hLle0 (le_of_not_ge hr)
    have hRHS_eq : C * Real.log N ^ (-2 * D + deg F ^ 2 - 2) *
          Real.log N ^ (D + 1) = C * Real.log N ^ r := by
      rw [mul_assoc, ← Real.rpow_add hLpos]
      congr 1
      simp only [r, LeanLab.Perelli1996.EncA.deg]
      ring
    rw [hRHS_eq]
    have hEq1 : (N0 + 1) * S0 = C1 * cpos := by
      dsimp [C1]
      field_simp [hcpos.ne']
    have hEq2 : C1 * cpos ≤ C * cpos :=
      mul_le_mul_of_nonneg_right (le_max_right C0 C1) hcpos.le
    have hEq3 : C * cpos ≤ C * Real.log N ^ r :=
      mul_le_mul_of_nonneg_left hLr_ge hCpos.le
    exact le_trans hsmall (le_trans (le_of_eq hEq1) (le_trans hEq2 hEq3))

/-- LEAF. The light divisor contribution, equation 8: on the part where
`τ_k(h) ≤ (log N)^D`, the rational approximation and the linear exponential
sum bound control `1/H` plus the normalized sum by
`(1/q + 1/H + q/H^k) * (log N)^(D+1)`. -/
theorem leaf_light_cost (F : ℤ[X]) (hF : Admissible F)
    (hk : 2 ≤ F.natDegree) (c D : ℝ) (hc : 0 < c) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧
      ∀ N H α : ℝ, 2 ≤ N → 1 ≤ H → H ≤ N ^ (1 / deg F) →
        ∀ a q : ℕ, 1 ≤ q → Nat.Coprime a q → |α - a / q| ≤ 1 / (q : ℝ) ^ 2 →
          ∀ start len : ℕ → ℕ, (∀ h, (len h : ℝ) ≤ H + 1) →
            1 / H +
              (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
                  (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤
                    Real.log N ^ D),
                ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
                  ‖∑ n ∈ Finset.range (len h),
                    LeanLab.PerelliPintz1992.e
                      ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
                H ^ F.natDegree
            ≤ C * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ deg F) *
                Real.log N ^ (D + 1) := by
  classical
  obtain ⟨C0, N0, hC0, hN03, hlight⟩ :=
    LeanLab.Perelli1996.Decomp103b.leaf_light F hF hk c D hc hD
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN0pos : 0 < N0 := by linarith
  let X0 : ℕ := ⌊c * N0 ^ (F.natDegree - 1)⌋₊
  let S0 : ℝ := ∑ h ∈ Finset.Icc 1 X0, ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)
  have hS0nonneg : 0 ≤ S0 := Finset.sum_nonneg (fun h _ => Nat.cast_nonneg _)
  let cL : ℝ := Real.log 2 ^ (D + 1)
  have hcLpos : 0 < cL := Real.rpow_pos_of_pos hlog2pos _
  let C1 : ℝ := (1 + (N0 + 1) * S0) * N0 / cL
  let C : ℝ := max C0 C1
  have hCpos : 0 < C := lt_max_of_lt_left hC0
  refine ⟨C, hCpos, ?_⟩
  intro N H α hN hH hHu a q hq hcop happ start len hlen
  have hH0 : 0 < H := by linarith
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hfilter_eq : (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
        (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D) =
      (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
        (fun h => (LeanLab.Perelli1996.Section2.divisorCount F.natDegree h : ℝ) ≤
          Real.log N ^ D) := by
    apply Finset.filter_congr
    intro h hh
    rw [divisorCount_eq_zeta]
  by_cases hNB : N0 ≤ N
  · have hcopZ : Nat.Coprime ((a : ℤ).natAbs) q := by simpa using hcop
    have happZ : |α - ((a : ℤ) : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by simpa using happ
    have hle : 1 / H +
        (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤
              Real.log N ^ D),
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
            ‖∑ n ∈ Finset.range (len h),
              LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
          H ^ F.natDegree ≤
        1 / H + LeanLab.Perelli1996.Decomp103b.divisorCost F c N H D α false := by
      have hsumle : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤
              Real.log N ^ D),
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
            ‖∑ n ∈ Finset.range (len h),
              LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) ≤
          (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => (LeanLab.Perelli1996.Section2.divisorCount F.natDegree h : ℝ) ≤
              Real.log N ^ D),
            (LeanLab.Perelli1996.Section2.divisorCount F.natDegree h : ℝ) *
              LeanLab.Perelli1996.Decomp103b.linearEnvelope H (α * h)) := by
        rw [hfilter_eq]
        apply Finset.sum_le_sum
        intro h hh
        exact mul_le_mul_of_nonneg_left (linear_sum_norm_le_env start len H α hlen h)
          (Nat.cast_nonneg _)
      have hdivle := div_le_div_of_nonneg_right hsumle (by positivity : (0 : ℝ) ≤ H ^ F.natDegree)
      unfold LeanLab.Perelli1996.Decomp103b.divisorCost
      simp only [Bool.false_eq_true, ite_false]
      linarith
    have hlightN := hlight N H α hNB hH hHu (a : ℤ) q (by omega) hcopZ happZ
    calc 1 / H +
          (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
              (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤
                Real.log N ^ D),
            ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
              ‖∑ n ∈ Finset.range (len h),
                LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
              H ^ F.natDegree ≤
          1 / H + LeanLab.Perelli1996.Decomp103b.divisorCost F c N H D α false := hle
      _ ≤ C0 * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree) *
            Real.log N ^ (D + 1) := hlightN
      _ ≤ C * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree) *
            Real.log N ^ (D + 1) := by
          have hfac : 0 ≤ 1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree := by positivity
          have hLpow0 : 0 ≤ Real.log N ^ (D + 1) := Real.rpow_nonneg hLpos.le _
          have h1 := mul_le_mul_of_nonneg_right (le_max_left C0 C1) hfac
          have h2 := mul_le_mul_of_nonneg_right h1 hLpow0
          simpa [mul_assoc] using h2
      _ = C * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ deg F) *
            Real.log N ^ (D + 1) := by
          simp [LeanLab.Perelli1996.EncA.deg]
  · have hNB' : N < N0 := lt_of_not_ge hNB
    have hNleN0 : N ≤ N0 := le_of_lt hNB'
    have hdeg1 : (1 : ℝ) ≤ deg F := by
      dsimp [deg]
      exact_mod_cast hF.1
    have hexp : 1 / deg F ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hdeg1
    have hNle : N ^ (1 / deg F) ≤ N := by
      have h := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ N) hexp
      simpa using h
    have hHleN0 : H ≤ N0 := le_trans (le_trans hHu hNle) hNleN0
    have hXle : ⌊c * H ^ (F.natDegree - 1)⌋₊ ≤ X0 := by
      apply Nat.floor_le_floor
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact pow_le_pow_left₀ hH0.le hHleN0 (F.natDegree - 1)
    have hsubset : (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
        (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D) ⊆
        Finset.Icc 1 X0 := by
      intro h hh
      have hhI := (Finset.mem_filter.mp hh).1
      exact Finset.Icc_subset_Icc_right hXle hhI
    have hsmall : 1 / H +
        (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D),
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
            ‖∑ n ∈ Finset.range (len h),
              LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
          H ^ F.natDegree ≤ 1 + (N0 + 1) * S0 := by
      have hnum : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D),
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
            ‖∑ n ∈ Finset.range (len h),
              LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) ≤
          (H + 1) * S0 := by
        have hstep : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D),
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
            ‖∑ n ∈ Finset.range (len h),
              LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) ≤
            ∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
              (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D),
              ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) * (H + 1) := by
          apply Finset.sum_le_sum
          intro h hh
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          calc _ ≤ (len h : ℝ) := linear_sum_norm_le_len start len α h
            _ ≤ H + 1 := hlen h
        have hsumτ : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
              (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D),
              ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) * (H + 1)) =
            (H + 1) * (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
              (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D),
              ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro h hh
          ring
        have hsuble : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
              (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D),
              ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)) ≤ S0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun h _ _ => Nat.cast_nonneg _)
        exact le_trans hstep (le_trans (le_of_eq hsumτ)
          (mul_le_mul_of_nonneg_left hsuble (by linarith)))
      have hnon : 0 ≤ (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D),
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
            ‖∑ n ∈ Finset.range (len h),
              LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) := by
        apply Finset.sum_nonneg
        intro h hh
        exact mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
      have hHk1 : 1 ≤ H ^ F.natDegree := one_le_pow₀ hH
      have hdiv : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D),
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
            ‖∑ n ∈ Finset.range (len h),
              LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) /
          H ^ F.natDegree ≤
          (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D),
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
            ‖∑ n ∈ Finset.range (len h),
              LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) := by
        rw [div_le_iff₀ (pow_pos hH0 _)]
        nlinarith [mul_le_mul_of_nonneg_left hHk1 hnon]
      have h1H : 1 / H ≤ 1 := by
        rw [div_le_one hH0]
        exact hH
      have hnum_le : (∑ h ∈ (Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊).filter
            (fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) ≤ Real.log N ^ D),
          ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ) *
            ‖∑ n ∈ Finset.range (len h),
              LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))‖) ≤
          (N0 + 1) * S0 :=
        le_trans hnum (mul_le_mul_of_nonneg_right (by linarith) hS0nonneg)
      linarith
    have hLge2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN
    have hLpow : cL ≤ Real.log N ^ (D + 1) := by
      dsimp [cL]
      exact Real.rpow_le_rpow hlog2pos.le hLge2 (by linarith)
    have hinv : 1 / N0 ≤ 1 / H := by
      rw [div_le_div_iff₀ hN0pos hH0]
      linarith
    have hfactor : (1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree) ≥ 1 / N0 := by
      have hq0 : 0 ≤ 1 / (q : ℝ) := by positivity
      have hqH : 0 ≤ (q : ℝ) / H ^ F.natDegree := by positivity
      linarith
    have hRHS : C * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ deg F) *
        Real.log N ^ (D + 1) =
        C * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree) *
          Real.log N ^ (D + 1) := by
      simp [LeanLab.Perelli1996.EncA.deg]
    rw [hRHS]
    simp only [LeanLab.Perelli1996.EncA.deg] at hRHS
    have hEq1 : 1 + (N0 + 1) * S0 = C1 * ((1 / N0) * cL) := by
      dsimp [C1]
      field_simp [hN0pos.ne', hcLpos.ne']
    have hprod : (1 / N0) * cL ≤
        (1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree) *
          Real.log N ^ (D + 1) := by
      apply mul_le_mul hfactor hLpow (by positivity) (by positivity)
    have hEq2 : C1 * ((1 / N0) * cL) ≤
        C * ((1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree) *
          Real.log N ^ (D + 1)) := by
      have hstep1 : C1 * ((1 / N0) * cL) ≤ C * ((1 / N0) * cL) :=
        mul_le_mul_of_nonneg_right (le_max_right C0 C1) (by positivity)
      have hstep2 : C * ((1 / N0) * cL) ≤
          C * ((1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree) *
            Real.log N ^ (D + 1)) :=
        mul_le_mul_of_nonneg_left hprod hCpos.le
      exact le_trans hstep1 hstep2
    have hEq3 : C * ((1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree) *
          Real.log N ^ (D + 1)) =
        C * (1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ F.natDegree) *
          Real.log N ^ (D + 1) := by ring
    exact le_trans hsmall (le_trans (le_of_eq hEq1) (le_trans hEq2 (le_of_eq hEq3)))

/-- A single exponential sum of length `l` has norm at most `l`. -/
private theorem norm_exp_sum_le (r l : ℕ) (β : ℝ) :
    ‖∑ n ∈ Finset.range l,
        LeanLab.PerelliPintz1992.e ((((r + n : ℕ) : ℝ) * β))‖ ≤ (l : ℝ) := by
  calc ‖∑ n ∈ Finset.range l,
          LeanLab.PerelliPintz1992.e ((((r + n : ℕ) : ℝ) * β))‖
      ≤ ∑ n ∈ Finset.range l,
          ‖LeanLab.PerelliPintz1992.e ((((r + n : ℕ) : ℝ) * β))‖ := norm_sum_le _ _
    _ = (l : ℝ) := by
        simp [LeanLab.PerelliPintz1992.e, Complex.norm_exp]

/-- The `K`-th root of a nonnegative `K`-th power. -/
private theorem eq_rpow_pow (a K : ℝ) (ha : 0 ≤ a) (hK : 0 < K) :
    a = (a ^ K) ^ (1 / K) := by
  rw [← Real.rpow_mul ha, mul_one_div_cancel hK.ne', Real.rpow_one]

/-- Assembly of the Weyl bound from the four leaves. -/
theorem weylLemma_split (F : ℤ[X]) : WeylLemma F := by
  intro hF D hD
  by_cases hdeg : F.natDegree = 1
  · exact leaf_degree_one F hF hdeg D hD
  · have hk : 2 ≤ F.natDegree := by have := hF.1; omega
    obtain ⟨c, Cdiff, hc, hCdiff, hdiff⟩ := leaf_weyl_differencing F hF hk
    obtain ⟨Ch, hCh, hheavy⟩ := leaf_heavy_cost F hF hk c D hc hD
    obtain ⟨Cl, hCl, hlight⟩ := leaf_light_cost F hF hk c D hc hD
    let K : ℝ := (2 : ℝ) ^ (deg F - 1)
    have hKpos : 0 < K := by dsimp [K]; positivity
    refine ⟨(Cdiff * (Ch + Cl)) ^ (1 / K), ?_⟩
    intro N H α hN hH hHu a q hq hcop happ
    have hN0 : 0 < N := by linarith
    have hH0 : 0 < H := by linarith
    have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
    obtain ⟨start, len, hlen, hdiffN⟩ := hdiff N H α hN hH hHu
    let L : ℝ := Real.log N
    let R : ℝ := 1 / (q : ℝ) + 1 / H + (q : ℝ) / H ^ deg F
    let T : ℝ := Real.log N ^ (-2 * D + deg F ^ 2 - 2)
    have hL0 : 0 ≤ L := hLpos.le
    have hR0 : 0 ≤ R := by
      dsimp [R]
      positivity
    have hT0 : 0 ≤ T := Real.rpow_nonneg hL0 _
    let τ : ℕ → ℝ := fun h => ((ArithmeticFunction.zeta ^ F.natDegree) h : ℝ)
    let lin : ℕ → ℂ := fun h => ∑ n ∈ Finset.range (len h),
      LeanLab.PerelliPintz1992.e ((((start h + n : ℕ) : ℝ) * (α * h)))
    let idx : Finset ℕ := Finset.Icc 1 ⌊c * H ^ (F.natDegree - 1)⌋₊
    let S_all : ℝ := ∑ h ∈ idx, τ h * ‖lin h‖
    let S_light : ℝ := ∑ h ∈ idx.filter (fun h => τ h ≤ Real.log N ^ D), τ h * ‖lin h‖
    let S_heavy : ℝ := ∑ h ∈ idx.filter (fun h => Real.log N ^ D < τ h), τ h * ‖lin h‖
    have hheavy' : S_heavy / H ^ F.natDegree ≤ Ch * T * L ^ (D + 1) := by
      have h := hheavy N H α hN hH hHu start len hlen
      simpa [S_heavy, τ, lin, idx, T, L] using h
    have hlight' : 1 / H + S_light / H ^ F.natDegree ≤ Cl * R * L ^ (D + 1) := by
      have h := hlight N H α hN hH hHu a q hq hcop happ start len hlen
      simpa [S_light, τ, lin, idx, R, L] using h
    have hpart : S_light + S_heavy = S_all := by
      have hsp := Finset.sum_filter_add_sum_filter_not idx
        (fun h => τ h ≤ Real.log N ^ D) (fun h => τ h * ‖lin h‖)
      have hfilt : idx.filter (fun h => ¬ τ h ≤ Real.log N ^ D) =
          idx.filter (fun h => Real.log N ^ D < τ h) := by
        apply Finset.filter_congr
        intro h _
        exact not_le
      rw [hfilt] at hsp
      simpa [S_light, S_heavy] using hsp
    have hcost : 1 / H + S_all / H ^ F.natDegree ≤
        (Ch + Cl) * (R + T) * L ^ (D + 1) := by
      have hdiv : S_all / H ^ F.natDegree =
          S_light / H ^ F.natDegree + S_heavy / H ^ F.natDegree := by
        rw [← add_div, hpart]
      rw [hdiv]
      have h1 : 1 / H + (S_light / H ^ F.natDegree + S_heavy / H ^ F.natDegree)
          = (1 / H + S_light / H ^ F.natDegree) + S_heavy / H ^ F.natDegree := by ring
      rw [h1]
      have hsum := add_le_add hlight' hheavy'
      refine hsum.trans ?_
      have hCh0 : 0 ≤ Ch := le_of_lt hCh
      have hCl0 : 0 ≤ Cl := le_of_lt hCl
      have hLpow : 0 ≤ L ^ (D + 1) := Real.rpow_nonneg hL0 _
      nlinarith [mul_nonneg hCh0 hR0, mul_nonneg hCl0 hT0,
        mul_nonneg (mul_nonneg hCh0 hR0) hLpow,
        mul_nonneg (mul_nonneg hCl0 hT0) hLpow]
    have hdiffK : ‖Kexp F N H α‖ ^ K ≤
        Cdiff * H ^ K * (1 / H + S_all / H ^ F.natDegree) := by
      have h := hdiffN
      simpa [K, S_all, τ, lin, idx] using h
    have hpow_le : ‖Kexp F N H α‖ ^ K ≤
        Cdiff * H ^ K * ((Ch + Cl) * (R + T) * L ^ (D + 1)) := by
      refine hdiffK.trans ?_
      have hHK : 0 ≤ H ^ K := Real.rpow_nonneg hH0.le K
      have hmul := mul_le_mul_of_nonneg_left hcost (mul_nonneg (le_of_lt hCdiff) hHK)
      simpa [mul_assoc] using hmul
    have hroot := eq_rpow_pow ‖Kexp F N H α‖ K (norm_nonneg _) hKpos
    have hstep : (‖Kexp F N H α‖ ^ K) ^ (1 / K) ≤
        (Cdiff * H ^ K * ((Ch + Cl) * (R + T) * L ^ (D + 1))) ^ (1 / K) := by
      apply Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) K) hpow_le (by positivity)
    have heq : (Cdiff * H ^ K * ((Ch + Cl) * (R + T) * L ^ (D + 1))) ^ (1 / K) =
        (Cdiff * (Ch + Cl)) ^ (1 / K) * H * (R + T) ^ (1 / K) * L ^ ((D + 1) / K) := by
      have hC0 : 0 ≤ Cdiff := le_of_lt hCdiff
      have hChCl0 : 0 ≤ Ch + Cl := by linarith
      have hRT0 : 0 ≤ R + T := add_nonneg hR0 hT0
      have hHK0 : 0 ≤ H ^ K := Real.rpow_nonneg hH0.le K
      have hLpow0 : 0 ≤ L ^ (D + 1) := Real.rpow_nonneg hL0 _
      have hC0' : 0 ≤ (Ch + Cl) * (R + T) * L ^ (D + 1) := by positivity
      have hHroot : (H ^ K) ^ (1 / K) = H := by
        rw [← Real.rpow_mul hH0.le, mul_one_div_cancel hKpos.ne', Real.rpow_one]
      have hLroot : (L ^ (D + 1)) ^ (1 / K) = L ^ ((D + 1) / K) := by
        rw [← Real.rpow_mul hL0]
        congr 1
        rw [one_div, div_eq_mul_inv]
      calc (Cdiff * H ^ K * ((Ch + Cl) * (R + T) * L ^ (D + 1))) ^ (1 / K)
          = ((Cdiff * H ^ K) ^ (1 / K)) *
              (((Ch + Cl) * (R + T) * L ^ (D + 1)) ^ (1 / K)) := by
              rw [Real.mul_rpow (mul_nonneg hC0 hHK0) hC0']
        _ = (Cdiff ^ (1 / K) * (H ^ K) ^ (1 / K)) *
              ((((Ch + Cl) * (R + T)) ^ (1 / K)) * ((L ^ (D + 1)) ^ (1 / K))) := by
              rw [Real.mul_rpow hC0 hHK0,
                Real.mul_rpow (by positivity : 0 ≤ (Ch + Cl) * (R + T)) hLpow0]
        _ = (Cdiff ^ (1 / K) * (Ch + Cl) ^ (1 / K)) * (H ^ K) ^ (1 / K) *
              ((R + T) ^ (1 / K)) * ((L ^ (D + 1)) ^ (1 / K)) := by
              rw [Real.mul_rpow hChCl0 hRT0]; ring
        _ = (Cdiff * (Ch + Cl)) ^ (1 / K) * H * (R + T) ^ (1 / K) *
              L ^ ((D + 1) / K) := by
              rw [← Real.mul_rpow hC0 hChCl0, hHroot, hLroot]
    calc ‖Kexp F N H α‖ = (‖Kexp F N H α‖ ^ K) ^ (1 / K) := hroot
      _ ≤ (Cdiff * H ^ K * ((Ch + Cl) * (R + T) * L ^ (D + 1))) ^ (1 / K) := hstep
      _ = (Cdiff * (Ch + Cl)) ^ (1 / K) * H * (R + T) ^ (1 / K) *
            L ^ ((D + 1) / K) := heq
      _ = (Cdiff * (Ch + Cl)) ^ (1 / K) * H *
            (1 / q + 1 / H + q / H ^ deg F +
              Real.log N ^ (-2 * D + deg F ^ 2 - 2)) ^ (1 / (2 : ℝ) ^ (deg F - 1)) *
            Real.log N ^ ((D + 1) / (2 : ℝ) ^ (deg F - 1)) := by
          simp [R, T, L, K]

end LeanLab.Perelli1996.EncA
