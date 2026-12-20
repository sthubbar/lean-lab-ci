/-
Split of `theorem2_logarithmic_window` in `Perelli1996/LogarithmicWindows.lean`
into three leaves: the first moment of the representation error on the
logarithmic window, the average of the singular series over the window, and
the total size of the singular series over the window. The assembly
`theorem2_logarithmic_window_split` derives the sealed statement from the
leaves with no gap: it splits the window sum through `Delta`, bounds the
error part by the first-moment leaf, and compares the singular-series main
term with `averageConstant` through the elementary polynomial comparison on
the window, the power-beats-log step and the two singular-series leaves.
-/
import LeanLab.Perelli1996.LogarithmicWindows
import LeanLab.Perelli1996.Average88

namespace LeanLab.Perelli1996.LogarithmicWindows

open Finset Real Polynomial
open LeanLab.Perelli1996.Section3
open scoped Classical

/-- The power `Real.log N ^ r` is eventually at most `N ^ s` when `0 <= r`
and `0 < s`: the power-beats-log step, from the asymptotic comparison of the
logarithm with real powers. -/
private theorem log_rpow_le_rpow_eventually (r s : ℝ) (hr : 0 ≤ r) (hs : 0 < s) :
    ∃ X : ℝ, ∀ N : ℝ, X ≤ N → 0 < N → Real.log N ^ r ≤ N ^ s := by
  have hb := (isLittleO_log_rpow_rpow_atTop r hs).bound
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp hb
  refine ⟨X, fun N hN hN0 => ?_⟩
  have h1 := hX N hN
  have h2 : |Real.log N ^ r| ≤ (1 : ℝ) * |N ^ s| := by
    simpa only [Real.norm_eq_abs] using h1
  rw [one_mul, abs_of_nonneg (Real.rpow_nonneg hN0.le s)] at h2
  calc Real.log N ^ r ≤ |Real.log N ^ r| := le_abs_self _
    _ ≤ N ^ s := h2

/-- Bernoulli comparison: for `0 <= v <= u` and `m >= 1`,
`u^m <= v^m + m (u - v) u^(m-1)`. -/
private theorem pow_le_pow_add_mul (m : ℕ) (u v : ℝ) (hv : 0 ≤ v) (hvu : v ≤ u) :
    1 ≤ m → u ^ m ≤ v ^ m + (m : ℝ) * (u - v) * u ^ (m - 1) := by
  induction m with
  | zero => intro hm; exact absurd hm (by omega)
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [Nat.zero_add, pow_one, pow_zero, Nat.cast_one, one_mul, mul_one,
        Nat.sub_self]
      linarith
    · have hexp : (n + 1 : ℕ) - 1 = n := by omega
      rw [hexp]
      have hmono : v ^ n ≤ u ^ n := pow_le_pow_left₀ hv hvu n
      have hstep : u ^ (n - 1) * u = u ^ n := by
        rw [← pow_succ u (n - 1)]
        congr 1
        omega
      have h0 : u ^ (n + 1) = u ^ n * u := pow_succ u n
      have h1 : u ^ n * u ≤ v ^ n * u + (n : ℝ) * (u - v) * u ^ n := by
        have h1a : u ^ n * u ≤ (v ^ n + (n : ℝ) * (u - v) * u ^ (n - 1)) * u :=
          mul_le_mul_of_nonneg_right (ih hn) (by linarith)
        have h1b : (v ^ n + (n : ℝ) * (u - v) * u ^ (n - 1)) * u =
            v ^ n * u + (n : ℝ) * (u - v) * (u ^ (n - 1) * u) := by ring
        rw [hstep] at h1b
        linarith [h1a, h1b]
      have h3 : v ^ n * u ≤ v ^ (n + 1) + (u - v) * u ^ n := by
        have h3a : v ^ n * u = v ^ n * v + (u - v) * v ^ n := by ring
        have h4 : v ^ (n + 1) = v ^ n * v := pow_succ v n
        have h5 : (u - v) * v ^ n ≤ (u - v) * u ^ n :=
          mul_le_mul_of_nonneg_left hmono (by linarith)
        linarith [h3a, h4, h5]
      have h6 : ((n + 1 : ℕ) : ℝ) * (u - v) * u ^ n =
          (u - v) * u ^ n + (n : ℝ) * (u - v) * u ^ n := by
        push_cast
        ring
      have hfin : u ^ (n + 1) ≤ v ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * (u - v) * u ^ n := by
        calc u ^ (n + 1) = u ^ n * u := h0
          _ ≤ v ^ n * u + (n : ℝ) * (u - v) * u ^ n := h1
          _ ≤ (v ^ (n + 1) + (u - v) * u ^ n) + (n : ℝ) * (u - v) * u ^ n := by
              linarith [h3]
          _ = v ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * (u - v) * u ^ n := by rw [h6]; ring
      exact hfin

/-- The value of `F` at a positive integer is its leading term plus an error
of size `C_F n^(k-1)`, where `C_F` is the sum of the absolute values of the
lower coefficients. -/
private theorem eval_sub_lead_le (F : ℤ[X]) (n : ℕ) (hn : 1 ≤ n) :
    |(Fv F n : ℝ) - (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree| ≤
      (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (n : ℝ) ^ (F.natDegree - 1) := by
  set G : ℝ[X] := F.map (Int.castRingHom ℝ) with hG
  have hinj : Function.Injective (Int.castRingHom ℝ) := (Int.castRingHom ℝ).injective_int
  have hdeg : G.natDegree = F.natDegree := natDegree_map_eq_of_injective hinj F
  have hco : ∀ i : ℕ, G.coeff i = (F.coeff i : ℝ) := fun i => by simp [hG]
  have hlc : G.leadingCoeff = (F.leadingCoeff : ℝ) := leadingCoeff_map_of_injective hinj F
  have hev : G.eval ((n : ℕ) : ℝ) = ((Polynomial.eval (n : ℤ) F : ℤ) : ℝ) := by
    simp [hG, Polynomial.eval_map]
  rw [Fv, ← hev, ← hlc, ← hdeg]
  simp only [fun i => (hco i).symm]
  have hsum : G.eval ((n : ℕ) : ℝ) - (G.leadingCoeff : ℝ) * (n : ℝ) ^ G.natDegree =
      ∑ i ∈ Finset.range G.natDegree, G.coeff i * (n : ℝ) ^ i := by
    have h0 := G.eval_eq_sum_range ((n : ℕ) : ℝ)
    rw [Finset.sum_range_succ, Polynomial.coeff_natDegree] at h0
    linarith
  rw [hsum]
  have hterm : ∀ i ∈ Finset.range G.natDegree,
      |G.coeff i * (n : ℝ) ^ i| ≤ |G.coeff i| * (n : ℝ) ^ (G.natDegree - 1) := by
    intro i hi
    have him : i < G.natDegree := Finset.mem_range.mp hi
    have hi1 : (n : ℝ) ^ i ≤ (n : ℝ) ^ (G.natDegree - 1) := by
      rcases Nat.lt_or_ge (G.natDegree - 1) i with hlt | hle
      · exact absurd hlt (by have h2 := Finset.mem_range.mp hi; omega)
      · exact pow_le_pow_right₀ (by exact_mod_cast hn) hle
    calc |G.coeff i * (n : ℝ) ^ i| = |G.coeff i| * (n : ℝ) ^ i :=
        by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ i)]
      _ ≤ |G.coeff i| * (n : ℝ) ^ (G.natDegree - 1) :=
          mul_le_mul_of_nonneg_left hi1 (abs_nonneg _)
  calc |∑ i ∈ Finset.range G.natDegree, G.coeff i * (n : ℝ) ^ i| ≤
      ∑ i ∈ Finset.range G.natDegree, |G.coeff i * (n : ℝ) ^ i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range G.natDegree, |G.coeff i| * (n : ℝ) ^ (G.natDegree - 1) :=
        Finset.sum_le_sum hterm
    _ = (∑ j ∈ Finset.range G.natDegree, |G.coeff j|) * (n : ℝ) ^ (G.natDegree - 1) :=
        (Finset.sum_mul _ _ _).symm

/-- The association identity relating `averageConstant` to its leading
coefficient times the root-count product, with the product opaque. -/
private theorem avg_assoc (a c s p : ℝ) : a * c / 2 * s * p = a * (c / 2 * s * p) := by ring

/-- Window membership bounds. -/
private theorem win_bounds {F : ℤ[X]} {N H : ℝ} (hN : 0 ≤ N) (hH : 0 ≤ H) {n : ℕ}
    (hn : n ∈ win F N H) :
    (N ^ (1 / (F.natDegree : ℝ)) : ℝ) ≤ (n : ℝ) ∧
      (n : ℝ) ≤ N ^ (1 / (F.natDegree : ℝ)) + H := by
  simp only [win, Finset.mem_Icc] at hn
  have hxH : 0 ≤ (N ^ (1 / (F.natDegree : ℝ)) : ℝ) + H := by positivity
  exact ⟨(Nat.le_ceil _).trans (Nat.cast_le.mpr hn.1),
    (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hxH)⟩

/-- LEAF. First moment of the representation error on the logarithmic window.
This is the error-term step of the proof: for each admissible polynomial and
each saving exponent there are a logarithmic power, a constant and a height
such that on the logarithmic window the sum of `|Delta F n|` over `win F N H`
is at most `K H N log^(-A) N`. -/
theorem leaf_delta_first_moment (F : ℤ[X]) (hF : Admissible F) (A : ℝ) (hA : 0 < A) :
    ∃ D K N₀ : ℝ, 0 < D ∧ 0 < K ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-D) →
      ∑ n ∈ win F N H, |Delta F n| ≤ K * H * N * Real.log N ^ (-A) := by
  sorry

/-- LEAF. Average of the singular series over the window: the main-term step.
For each positive epsilon there are a constant and a height such that on
`0 <= H <= N^(1/k)` the sum of `Sing (Fv F n).toNat` over the window is the
root-count product written out below, times `H`, up to `C N^ε`. -/
theorem leaf_singular_average (F : ℤ[X]) (hF : Admissible F) :
    ∀ ε : ℝ, 0 < ε → ∃ C N₀ : ℝ, 0 ≤ C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      0 ≤ H → H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
        ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
          ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
            (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| ≤
        C * N ^ ε := by
  intro ε hε
  obtain ⟨C, N₀, hb⟩ := LeanLab.Perelli1996.Section3.singularAverage F hF ε hε
  refine ⟨|C|, max N₀ 3, abs_nonneg C, le_max_right _ _, ?_⟩
  intro N H hN hH hHu
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 3) hN
  have hN3 : (3 : ℝ) ≤ N := le_trans (le_max_right N₀ 3) hN
  have h := hb N H hN0 hH hHu
  calc
    |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
        ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
          ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
            (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))|
        ≤ C * N ^ ε := h
    _ ≤ |C| * N ^ ε :=
        mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (by linarith) ε)

/-- LEAF. Size of the singular series over the window: for a constant and a
height, the sum of `|Sing (Fv F n).toNat|` over the window is at most
`C H log N` on `0 < H <= N^(1/k)`. Pointwise this is `|Sing m| <= C log(m+1)`
for `m >= 1`, from the Mertens product over the primes up to the largest
prime factor of `m`; the window holds at most `H + 1` integers. -/
theorem leaf_sing_sum_log (F : ℤ[X]) (hF : Admissible F) :
    ∃ C N₀ : ℝ, 0 < C ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      0 < H → H ≤ N ^ (1 / (F.natDegree : ℝ)) →
      ∑ n ∈ win F N H, |Sing (Fv F n).toNat| ≤ C * H * Real.log N := by
  sorry

/-- Assembly of the logarithmic-window first moment from the three leaves:
the sum is split through `Delta`, the error part is bounded by the
first-moment leaf, and the singular-series main term is compared with
`averageConstant` through the elementary polynomial comparison on the
window, the power-beats-log step and the two singular-series leaves. -/
theorem theorem2_logarithmic_window_split (F : ℤ[X]) (hF : Admissible F) (A : ℝ) (hA : 0 < A) :
    ∃ D K N₀ : ℝ, 0 < D ∧ 0 < K ∧ 3 ≤ N₀ ∧ ∀ N H : ℝ, N₀ ≤ N →
      N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ D ≤ H →
      H ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-D) →
      |(∑ n ∈ win F N H, R (Fv F n).toNat) - averageConstant F * H * N| ≤
        K * H * N * Real.log N ^ (-A) := by
  classical
  have hk12pos : (0 : ℝ) < 12 * (F.natDegree : ℝ) := by
    have h1 := hF.1
    have h : (0 : ℕ) < 12 * F.natDegree := by omega
    exact_mod_cast h
  obtain ⟨D₁, K₁, N₁, hD₁, hK₁, hN₁, hfm⟩ := leaf_delta_first_moment F hF A hA
  obtain ⟨C₂, N₂, hC₂, hN₂, hsa⟩ :=
    leaf_singular_average F hF (1 / (12 * (F.natDegree : ℝ)))
      (div_pos one_pos hk12pos)
  obtain ⟨C₃, N₃, hC₃, hN₃, hss⟩ := leaf_sing_sum_log F hF
  obtain ⟨X₁, hX₁⟩ := log_rpow_le_rpow_eventually (1 + A) (1 / (F.natDegree : ℝ))
    (by linarith : (0 : ℝ) ≤ 1 + A)
    (div_pos one_pos (by exact_mod_cast hF.1 : (0 : ℝ) < (F.natDegree : ℝ)))
  have ha0 : 0 < (F.leadingCoeff : ℝ) := by exact_mod_cast hF.2
  have hkpos : 0 < (F.natDegree : ℝ) := by exact_mod_cast hF.1
  have hCF0 : 0 ≤ (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have h2p : 0 < (2 : ℝ) ^ (F.natDegree - 1) := pow_pos (by norm_num) _
  have hK2 : 0 ≤ (F.leadingCoeff : ℝ) * C₂ := mul_nonneg ha0.le hC₂
  have hK3a : 0 ≤ (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ :=
    mul_nonneg (mul_nonneg (mul_nonneg ha0.le hkpos.le) h2p.le) hC₃.le
  have hK3b : 0 ≤ (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
      (2 : ℝ) ^ (F.natDegree - 1) * C₃ := mul_nonneg (mul_nonneg hCF0 h2p.le) hC₃.le
  refine ⟨max D₁ (2 + A),
    K₁ + (F.leadingCoeff : ℝ) * C₂ +
      (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ +
      (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) * C₃,
    max (max N₁ N₂) (max N₃ X₁), lt_of_lt_of_le hD₁ (le_max_left _ _),
    by linarith [hK₁, hK2, hK3a, hK3b],
    (hN₁.trans (le_max_left N₁ N₂)).trans (le_max_left (max N₁ N₂) (max N₃ X₁)), ?_⟩
  intro N H hN hlo hhi
  have hN1 : N₁ ≤ N := (le_trans (le_max_left N₁ N₂) (le_max_left (max N₁ N₂) (max N₃ X₁))).trans hN
  have hN2 : N₂ ≤ N := (le_trans (le_max_right N₁ N₂) (le_max_left (max N₁ N₂) (max N₃ X₁))).trans hN
  have hN3 : N₃ ≤ N := (le_trans (le_max_left N₃ X₁) (le_max_right (max N₁ N₂) (max N₃ X₁))).trans hN
  have hNX : X₁ ≤ N := (le_trans (le_max_right N₃ X₁) (le_max_right (max N₁ N₂) (max N₃ X₁))).trans hN
  have hn3 : (3 : ℝ) ≤ N :=
    ((show (3 : ℝ) ≤ N₁ from hN₁).trans (le_max_left N₁ N₂)).trans
      ((le_max_left (max N₁ N₂) (max N₃ X₁)).trans hN)
  have hN0 : 0 < N := by linarith
  have hL1 : 1 ≤ Real.log N := by
    have hlt : (Real.exp 1 : ℝ) < N := lt_of_lt_of_le Real.exp_one_lt_three hn3
    have h := Real.log_lt_log (Real.exp_pos 1) hlt
    rw [Real.log_exp] at h
    linarith
  have hL0 : 0 ≤ Real.log N := le_trans (by norm_num : (0 : ℝ) ≤ 1) hL1
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hxp : 0 < 1 / (F.natDegree : ℝ) :=
    div_pos one_pos (by exact_mod_cast hF.1 : (0 : ℝ) < (F.natDegree : ℝ))
  have hx1 : 1 ≤ N ^ (1 / (F.natDegree : ℝ)) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (le_trans (by norm_num : (1 : ℝ) ≤ 3) hn3) hxp.le
    rwa [Real.one_rpow] at h
  have hx0 : 0 < N ^ (1 / (F.natDegree : ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hxk : (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree = N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
      (by field_simp : (1 : ℝ) / (F.natDegree : ℝ) * (F.natDegree : ℝ) = 1)]
    rw [Real.rpow_one]
  have hxk2 : (F.natDegree - 1 : ℕ) + 1 = F.natDegree := by
    have h1 := hF.1
    omega
  have hDmax : D₁ ≤ max D₁ (2 + A) := le_max_left _ _
  have hHup : H ≤ N ^ (1 / (F.natDegree : ℝ)) := by
    have h2 : Real.log N ^ (-(max D₁ (2 + A))) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1
        (by linarith : (-(max D₁ (2 + A))) ≤ 0)
      rwa [Real.rpow_zero] at h
    calc H ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-(max D₁ (2 + A))) := hhi
      _ ≤ N ^ (1 / (F.natDegree : ℝ)) * 1 := mul_le_mul_of_nonneg_left h2 hx0.le
      _ ≤ N ^ (1 / (F.natDegree : ℝ)) := by rw [mul_one]
  have hHpos : 0 < H := by
    have h1 : (1 : ℝ) ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) := by
      have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
        (le_trans (by norm_num : (1 : ℝ) ≤ 3) hn3)
        (div_nonneg zero_le_one (by positivity : (0 : ℝ) ≤ 6 * (F.natDegree : ℝ)))
      rwa [Real.one_rpow] at h
    have h2 : (1 : ℝ) ≤ Real.log N ^ (max D₁ (2 + A)) := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1
        (by linarith : (0 : ℝ) ≤ (max D₁ (2 + A)))
      rwa [Real.rpow_zero] at h
    have hH1 : (1 : ℝ) ≤ H := by
      calc (1 : ℝ) ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) := h1
        _ ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) * 1 := by rw [mul_one]
        _ ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ (max D₁ (2 + A)) :=
            mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN0.le _)
        _ ≤ H := hlo
    linarith
  -- the three leaves on the assembly window
  have hfm' : ∑ n ∈ win F N H, |Delta F n| ≤ K₁ * H * N * Real.log N ^ (-A) := by
    refine hfm N H hN1 ?_ ?_
    · have hLmono : Real.log N ^ D₁ ≤ Real.log N ^ (max D₁ (2 + A)) :=
        Real.rpow_le_rpow_of_exponent_le hL1 hDmax
      calc N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ D₁
          ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ (max D₁ (2 + A)) :=
            mul_le_mul_of_nonneg_left hLmono (Real.rpow_nonneg hN0.le _)
        _ ≤ H := hlo
    · have hLmono : Real.log N ^ (-(max D₁ (2 + A))) ≤ Real.log N ^ (-D₁) :=
        Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      calc H ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-(max D₁ (2 + A))) := hhi
        _ ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-D₁) :=
            mul_le_mul_of_nonneg_left hLmono (Real.rpow_nonneg hN0.le _)
  have hss' : ∑ n ∈ win F N H, |Sing (Fv F n).toNat| ≤ C₃ * H * Real.log N :=
    hss N H hN3 hHpos hHup
  -- the averageConstant relation
  have hav : averageConstant F = (F.leadingCoeff : ℝ) *
      (((Roots.rootResidues F 2).card : ℝ) / 2 * singularConstant *
        ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
          (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))) := by
    rw [averageConstant]
    exact avg_assoc _ _ _ _
  have hsa' : |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
        ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
          ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
            (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| ≤
      C₂ * N ^ (1 / (12 * (F.natDegree : ℝ))) :=
    hsa N H hN2 (by linarith) hHup
  -- the split through Delta
  have hRsplit : (∑ n ∈ win F N H, R (Fv F n).toNat) =
      (∑ n ∈ win F N H, Delta F n) +
        (∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [Delta]
    ring
  have hT1 : (∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
      (F.leadingCoeff : ℝ) * N * (∑ n ∈ win F N H, Sing (Fv F n).toNat) =
      ∑ n ∈ win F N H, ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  -- per-window-point bounds
  have hmem : ∀ n ∈ win F N H,
      N ^ (1 / (F.natDegree : ℝ)) ≤ (n : ℝ) ∧ (n : ℝ) ≤ N ^ (1 / (F.natDegree : ℝ)) + H :=
    fun n hn => win_bounds hN0.le hHpos.le hn
  have hn1 : ∀ n ∈ win F N H, 1 ≤ (n : ℝ) := fun n hn => hx1.trans (hmem n hn).1
  have hn2x : ∀ n ∈ win F N H, (n : ℝ) ≤ 2 * N ^ (1 / (F.natDegree : ℝ)) := by
    intro n hn
    have h1 := (hmem n hn).2
    linarith [hHup, h1]
  have hxmono : ∀ n ∈ win F N H, (n : ℝ) ^ (F.natDegree - 1) ≤
      ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
    fun n hn => pow_le_pow_left₀ (by positivity) (hn2x n hn) _
  have hxk1 : ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) =
      (2 : ℝ) ^ (F.natDegree - 1) * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
    mul_pow _ _ _
  have hxk2 : (F.natDegree - 1 : ℕ) + 1 = F.natDegree := by
    have h1 := hF.1
    omega
  have hpowN : ∀ n ∈ win F N H,
      (n : ℝ) ^ F.natDegree ≤ N + (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
        (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) ∧
      N ≤ (n : ℝ) ^ F.natDegree := by
    intro n hn
    constructor
    · have hbern := pow_le_pow_add_mul F.natDegree
        (N ^ (1 / (F.natDegree : ℝ)) + H) (N ^ (1 / (F.natDegree : ℝ)))
        hx0.le (by linarith) hF.1
      have hmono2 : (N ^ (1 / (F.natDegree : ℝ)) + H) ^ (F.natDegree - 1) ≤
          ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith [hHup]) (F.natDegree - 1)
      have hkH : 0 ≤ (F.natDegree : ℝ) * H := mul_nonneg hkpos.le hHpos.le
      have hstep3 : (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree +
            (F.natDegree : ℝ) *
              (N ^ (1 / (F.natDegree : ℝ)) + H - N ^ (1 / (F.natDegree : ℝ))) *
              (N ^ (1 / (F.natDegree : ℝ)) + H) ^ (F.natDegree - 1) =
          N + (F.natDegree : ℝ) * H * (N ^ (1 / (F.natDegree : ℝ)) + H) ^ (F.natDegree - 1) := by
        rw [hxk]; ring
      calc (n : ℝ) ^ F.natDegree ≤ (N ^ (1 / (F.natDegree : ℝ)) + H) ^ F.natDegree :=
            pow_le_pow_left₀ (by positivity) (hmem n hn).2 _
        _ ≤ (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree +
              (F.natDegree : ℝ) *
                (N ^ (1 / (F.natDegree : ℝ)) + H - N ^ (1 / (F.natDegree : ℝ))) *
                (N ^ (1 / (F.natDegree : ℝ)) + H) ^ (F.natDegree - 1) := hbern
        _ = N + (F.natDegree : ℝ) * H *
              (N ^ (1 / (F.natDegree : ℝ)) + H) ^ (F.natDegree - 1) := hstep3
        _ ≤ N + (F.natDegree : ℝ) * H *
              ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
              by linarith [mul_le_mul_of_nonneg_left hmono2 hkH]
        _ = N + (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
              rw [hxk1]; ring
    · calc N = (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree := hxk.symm
        _ ≤ (n : ℝ) ^ F.natDegree := pow_le_pow_left₀ (by positivity) (hmem n hn).1 _
  have hpt : ∀ n ∈ win F N H,
      |((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| ≤
        ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
            (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) +
          (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
            (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) *
          |Sing (Fv F n).toNat| := by
    intro n hn
    have h1 := eval_sub_lead_le F n (by exact_mod_cast hn1 n hn : (1 : ℕ) ≤ n)
    have h2 := hpowN n hn
    have habs2 : |(n : ℝ) ^ F.natDegree - N| = (n : ℝ) ^ F.natDegree - N :=
      abs_of_nonneg (by linarith [h2.2])
    have htri : |(Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N| ≤
        |(Fv F n : ℝ) - (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree| +
          (F.leadingCoeff : ℝ) * |(n : ℝ) ^ F.natDegree - N| := by
      have hsplit : (Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N =
          ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree) +
            (F.leadingCoeff : ℝ) * ((n : ℝ) ^ F.natDegree - N) := by ring
      have h2a := abs_add_le
        ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * (n : ℝ) ^ F.natDegree)
        ((F.leadingCoeff : ℝ) * ((n : ℝ) ^ F.natDegree - N))
      rw [hsplit]
      exact h2a.trans_eq (by rw [abs_mul, abs_of_pos ha0])
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hstep : (n : ℝ) ^ (F.natDegree - 1) ≤
        (2 : ℝ) ^ (F.natDegree - 1) * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
      calc (n : ℝ) ^ (F.natDegree - 1) ≤
            ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := hxmono n hn
        _ = (2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by rw [hxk1]
    have hCFstep : (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (n : ℝ) ^ (F.natDegree - 1) ≤
        (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
      calc (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (n : ℝ) ^ (F.natDegree - 1) ≤
            (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
              ((2 : ℝ) * N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
            mul_le_mul_of_nonneg_left (hxmono n hn) hCF0
        _ = (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * ((2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) := by rw [hxk1]
        _ = (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by ring
    have hsub : (n : ℝ) ^ F.natDegree - N ≤
        (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
      linarith [h2.1]
    have hNat : (F.leadingCoeff : ℝ) * |(n : ℝ) ^ F.natDegree - N| ≤
        (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
      rw [habs2]
      calc (F.leadingCoeff : ℝ) * ((n : ℝ) ^ F.natDegree - N) ≤
            (F.leadingCoeff : ℝ) * ((F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) :=
            mul_le_mul_of_nonneg_left hsub ha0.le
        _ = (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by ring
    linarith [htri, h1, hCFstep, hNat]
  have hT1b : |∑ n ∈ win F N H,
        ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| ≤
      (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * C₃ * H * Real.log N +
        (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H * H *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N := by
    have hB0 : 0 ≤ (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
        (2 : ℝ) ^ (F.natDegree - 1) * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) +
        (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) := by
      have hB1 : 0 ≤ (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
          (2 : ℝ) ^ (F.natDegree - 1) * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
        mul_nonneg (mul_nonneg hCF0 h2p.le) (pow_nonneg hx0.le _)
      have hB2 : 0 ≤ (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) *
          H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha0.le hkpos.le) h2p.le) hHpos.le)
          (pow_nonneg hx0.le _)
      linarith
    calc |∑ n ∈ win F N H,
            ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| ≤
        ∑ n ∈ win F N H,
          |((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ win F N H,
            (((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
                  (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) +
                (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
                  (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) *
              |Sing (Fv F n).toNat|) := Finset.sum_le_sum hpt
      _ = ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) +
            (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) *
            ∑ n ∈ win F N H, |Sing (Fv F n).toNat| := by rw [Finset.mul_sum]
      _ ≤ ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) +
            (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * H *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1)) *
            (C₃ * H * Real.log N) := mul_le_mul_of_nonneg_left hss' hB0
      _ = (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
            (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * C₃ * H * Real.log N +
          (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H * H *
            (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N := by ring
  -- the two power conversions
  have hXL : Real.log N ^ (1 + A) ≤ N ^ (1 / (F.natDegree : ℝ)) :=
    hX₁ N hNX hN0
  have hHL : H * Real.log N ^ (1 + A) ≤ N ^ (1 / (F.natDegree : ℝ)) := by
    have hstep : H * Real.log N ^ (1 + A) ≤
        (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-(max D₁ (2 + A)))) *
          Real.log N ^ (1 + A) :=
      mul_le_mul_of_nonneg_right hhi (Real.rpow_nonneg hL0 _)
    have hjoin : (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-(max D₁ (2 + A)))) *
        Real.log N ^ (1 + A) =
        N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ ((1 + A) + -(max D₁ (2 + A))) := by
      rw [Real.rpow_add hLpos (1 + A) (-(max D₁ (2 + A)))]
      ring
    have hsmall : Real.log N ^ ((1 + A) + -(max D₁ (2 + A))) ≤ 1 := by
      have h := Real.rpow_le_rpow_of_exponent_le hL1
        (by linarith [le_max_right D₁ (2 + A)] :
          ((1 : ℝ) + A) + -(max D₁ (2 + A)) ≤ 0)
      rwa [Real.rpow_zero] at h
    calc H * Real.log N ^ (1 + A) ≤
          N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ ((1 + A) + -(max D₁ (2 + A))) := by
            linarith [hstep, hjoin]
      _ ≤ N ^ (1 / (F.natDegree : ℝ)) * 1 := mul_le_mul_of_nonneg_left hsmall hx0.le
      _ = N ^ (1 / (F.natDegree : ℝ)) := by ring
  have hP1b : (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
      (2 : ℝ) ^ (F.natDegree - 1) *
      (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * C₃ * H * Real.log N ≤
      (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
      C₃ * H * N * Real.log N ^ (-A) := by
    have hsplitL : Real.log N = Real.log N ^ (1 + A) * Real.log N ^ (-A) := by
      have hexp : (1 : ℝ) + A + -A = 1 := by ring
      calc Real.log N = Real.log N ^ 1 := (Real.rpow_one _).symm
        _ = Real.log N ^ ((1 : ℝ) + A + -A) := by rw [hexp]
        _ = Real.log N ^ (1 + A) * Real.log N ^ (-A) := Real.rpow_add hLpos (1 + A) (-A)
    have h1 : (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N ≤
        (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
          (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A)) := by
      calc (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N
          = (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (Real.log N ^ (1 + A) * Real.log N ^ (-A)) := by
            conv_lhs => rw [hsplitL]
        _ = ((N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
                Real.log N ^ (1 + A)) * Real.log N ^ (-A) := by ring
        _ ≤ ((N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
                N ^ (1 / (F.natDegree : ℝ))) * Real.log N ^ (-A) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hXL (pow_nonneg hx0.le _))
                (Real.rpow_nonneg hL0 _)
        _ = (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A)) := by ring
    have h2 : (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
        (N ^ (1 / (F.natDegree : ℝ))) = (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree := by
      rw [← pow_succ (N ^ (1 / (F.natDegree : ℝ))) (F.natDegree - 1), hxk2]
    have hkey : (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N ≤
        N * Real.log N ^ (-A) := by
      calc (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N
          ≤ (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A)) := h1
        _ = (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) * Real.log N ^ (-A) := by ring
        _ = (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree * Real.log N ^ (-A) := by rw [h2]
        _ = N * Real.log N ^ (-A) := by rw [hxk]
    have hc0 : 0 ≤ (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
        (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H :=
      mul_nonneg (mul_nonneg (mul_nonneg hCF0 h2p.le) hC₃.le) hHpos.le
    have hkeym : ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
          (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) *
        ((N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N) ≤
        ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
          (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) * (N * Real.log N ^ (-A)) :=
      mul_le_mul_of_nonneg_left hkey hc0
    calc (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
          (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * C₃ * H * Real.log N
        = ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
            (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) *
          ((N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N) := by ring
      _ ≤ ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
            (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) * (N * Real.log N ^ (-A)) := hkeym
      _ = (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
            C₃ * H * N * Real.log N ^ (-A) := by ring
  have hP1a : (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ *
      H * H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N ≤
      (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H * N *
      Real.log N ^ (-A) := by
    have hsplitL : Real.log N = Real.log N ^ (1 + A) * Real.log N ^ (-A) := by
      have hexp : (1 : ℝ) + A + -A = 1 := by ring
      calc Real.log N = Real.log N ^ 1 := (Real.rpow_one _).symm
        _ = Real.log N ^ ((1 : ℝ) + A + -A) := by rw [hexp]
        _ = Real.log N ^ (1 + A) * Real.log N ^ (-A) := Real.rpow_add hLpos (1 + A) (-A)
    have h1 : H * Real.log N ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A) := by
      calc H * Real.log N
          = H * (Real.log N ^ (1 + A) * Real.log N ^ (-A)) := by
            conv_lhs => rw [hsplitL]
        _ = (H * Real.log N ^ (1 + A)) * Real.log N ^ (-A) := by ring
        _ ≤ N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A) :=
              mul_le_mul_of_nonneg_right hHL (Real.rpow_nonneg hL0 _)
    have h2 : (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
        (N ^ (1 / (F.natDegree : ℝ))) = (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree := by
      rw [← pow_succ (N ^ (1 / (F.natDegree : ℝ))) (F.natDegree - 1), hxk2]
    have hkey : H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N ≤
        N * Real.log N ^ (-A) := by
      calc H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N
          = (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * (H * Real.log N) := by ring
        _ ≤ (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ)) * Real.log N ^ (-A)) :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg hx0.le _)
        _ = (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) * Real.log N ^ (-A) := by ring
        _ = (N ^ (1 / (F.natDegree : ℝ))) ^ F.natDegree * Real.log N ^ (-A) := by rw [h2]
        _ = N * Real.log N ^ (-A) := by rw [hxk]
    have hc0 : 0 ≤ (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) *
        C₃ * H :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ha0.le hkpos.le) h2p.le) hC₃.le) hHpos.le
    have hkeym : ((F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) *
          C₃ * H) * (H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N) ≤
        ((F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) *
          (N * Real.log N ^ (-A)) :=
      mul_le_mul_of_nonneg_left hkey hc0
    calc (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ *
          H * H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N
        = ((F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) *
          (H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N) := by ring
      _ ≤ ((F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H) *
            (N * Real.log N ^ (-A)) := hkeym
      _ = (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H * N *
            Real.log N ^ (-A) := by ring
  have hP2 : (F.leadingCoeff : ℝ) * N *
      |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
        ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
          ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
            (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| ≤
      (F.leadingCoeff : ℝ) * C₂ * H * N * Real.log N ^ (-A) := by
    have h1 : N ^ (1 / (12 * (F.natDegree : ℝ))) ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) := by
      have h12 : (12 : ℝ) * (F.natDegree : ℝ) ≠ 0 :=
        mul_ne_zero (by norm_num) (ne_of_gt hkpos)
      have h6 : (6 : ℝ) * (F.natDegree : ℝ) ≠ 0 :=
        mul_ne_zero (by norm_num) (ne_of_gt hkpos)
      have hexp : (1 : ℝ) / (12 * (F.natDegree : ℝ)) ≤ (1 : ℝ) / (6 * (F.natDegree : ℝ)) := by
        field_simp
        linarith [hkpos]
      exact Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num : (1 : ℝ) ≤ 3) hn3) hexp
    have h2 : Real.log N ^ A ≤ Real.log N ^ (max D₁ (2 + A)) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_max_right D₁ (2 + A)])
    have hkey : N ^ (1 / (12 * (F.natDegree : ℝ))) * Real.log N ^ A ≤ H := by
      calc N ^ (1 / (12 * (F.natDegree : ℝ))) * Real.log N ^ A
          ≤ N ^ (1 / (12 * (F.natDegree : ℝ))) * Real.log N ^ (max D₁ (2 + A)) :=
              mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hN0.le _)
        _ ≤ N ^ (1 / (6 * (F.natDegree : ℝ))) * Real.log N ^ (max D₁ (2 + A)) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL0 _)
        _ ≤ H := hlo
    have hkey2 : N ^ (1 / (12 * (F.natDegree : ℝ))) ≤ H * Real.log N ^ (-A) := by
      have hsplitL : Real.log N ^ A * Real.log N ^ (-A) = 1 := by
        rw [← Real.rpow_add hLpos, (by ring : A + -A = 0), Real.rpow_zero]
      calc N ^ (1 / (12 * (F.natDegree : ℝ)))
          = N ^ (1 / (12 * (F.natDegree : ℝ))) * (Real.log N ^ A * Real.log N ^ (-A)) := by
              rw [hsplitL, mul_one]
        _ = (N ^ (1 / (12 * (F.natDegree : ℝ))) * Real.log N ^ A) * Real.log N ^ (-A) := by
              ring
        _ ≤ H * Real.log N ^ (-A) :=
              mul_le_mul_of_nonneg_right hkey (Real.rpow_nonneg hL0 _)
    calc (F.leadingCoeff : ℝ) * N *
          |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
            ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| ≤
        (F.leadingCoeff : ℝ) * N * (C₂ * N ^ (1 / (12 * (F.natDegree : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsa' (mul_nonneg ha0.le hN0.le)
      _ ≤ (F.leadingCoeff : ℝ) * N * (C₂ * (H * Real.log N ^ (-A))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hkey2 hC₂) (mul_nonneg ha0.le hN0.le)
      _ = (F.leadingCoeff : ℝ) * C₂ * H * N * Real.log N ^ (-A) := by ring
  -- the middle identity and the final assembly
  have hid : (∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
      averageConstant F * H * N =
      (∑ n ∈ win F N H,
          ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat) +
        (F.leadingCoeff : ℝ) * N *
          ((∑ n ∈ win F N H, Sing (Fv F n).toNat) -
            ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))) := by
    have hflat : (∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
        averageConstant F * H * N =
        (∑ n ∈ win F N H,
            ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat) +
          (F.leadingCoeff : ℝ) * N * (∑ n ∈ win F N H, Sing (Fv F n).toNat) -
          (F.leadingCoeff : ℝ) * N *
            (((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) /
                  ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))) := by
      rw [← hT1, hav]
      ring
    rw [hflat]
    generalize hw : ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
      ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
        (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2))) = w
    rw [← hT1]
    ring
  have hmid : |(∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
        averageConstant F * H * N| ≤
      |∑ n ∈ win F N H,
          ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| +
        (F.leadingCoeff : ℝ) * N *
          |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
            ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| := by
    rw [hid]
    refine le_trans (abs_add_le _ _) ?_
    have habs1 : |(F.leadingCoeff : ℝ) * N *
          ((∑ n ∈ win F N H, Sing (Fv F n).toNat) -
            ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2))))| =
        (F.leadingCoeff : ℝ) * N *
          |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
            ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
              ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))| := by
      rw [abs_mul, abs_mul, abs_of_pos ha0, abs_of_nonneg hN0.le]
    rw [habs1]
  calc |(∑ n ∈ win F N H, R (Fv F n).toNat) - averageConstant F * H * N|
      = |(∑ n ∈ win F N H, Delta F n) +
          ((∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
            averageConstant F * H * N)| := by rw [hRsplit]; ring
    _ ≤ |(∑ n ∈ win F N H, Delta F n)| +
          |(∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
            averageConstant F * H * N| := abs_add_le _ _
    _ ≤ (∑ n ∈ win F N H, |Delta F n|) +
          |(∑ n ∈ win F N H, (Fv F n : ℝ) * Sing (Fv F n).toNat) -
            averageConstant F * H * N| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (le_refl _)
    _ ≤ (∑ n ∈ win F N H, |Delta F n|) +
          (|∑ n ∈ win F N H,
              ((Fv F n : ℝ) - (F.leadingCoeff : ℝ) * N) * Sing (Fv F n).toNat| +
            (F.leadingCoeff : ℝ) * N *
              |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
                ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
                  ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                    (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))|) := add_le_add (le_refl _) hmid
    _ ≤ (∑ n ∈ win F N H, |Delta F n|) +
          ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
              (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * C₃ * H * Real.log N +
            (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H *
              H * (N ^ (1 / (F.natDegree : ℝ))) ^ (F.natDegree - 1) * Real.log N +
            (F.leadingCoeff : ℝ) * N *
              |(∑ n ∈ win F N H, Sing (Fv F n).toNat) -
                ((Roots.rootResidues F 2).card : ℝ) / 2 * H * singularConstant *
                  ∏' p : {p : ℕ // p.Prime ∧ 2 < p},
                    (1 + ((Roots.rootResidues F p.1).card : ℝ) / ((p.1 : ℝ) * ((p.1 : ℝ) - 2)))|) :=
          add_le_add (le_refl _) (by linarith [hT1b])
    _ ≤ K₁ * H * N * Real.log N ^ (-A) +
        ((∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) * (2 : ℝ) ^ (F.natDegree - 1) *
          C₃ * H * N * Real.log N ^ (-A) +
        ((F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ * H * N *
          Real.log N ^ (-A) + (F.leadingCoeff : ℝ) * C₂ * H * N * Real.log N ^ (-A))) := by
        linarith [hfm', hP1b, hP1a, hP2]
    _ = (K₁ + (F.leadingCoeff : ℝ) * C₂ +
          (F.leadingCoeff : ℝ) * (F.natDegree : ℝ) * (2 : ℝ) ^ (F.natDegree - 1) * C₃ +
          (∑ i ∈ Finset.range F.natDegree, |(F.coeff i : ℝ)|) *
            (2 : ℝ) ^ (F.natDegree - 1) * C₃) * H * N * Real.log N ^ (-A) := by
        ring

end LeanLab.Perelli1996.LogarithmicWindows
