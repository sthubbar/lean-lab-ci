/-
Split of the sealed short distribution leaf of task3579 into two raw twisted prefix estimates,
one for the principal character and one for nonprincipal characters, together with a finite
weighted partial summation bound. No existing statement is changed.
-/
import LeanLab.task3579.DecompF3579

namespace LeanLab.BHP1997.DecompC165d
open Classical Complex Decomp132 DecompC165b
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- LEAF: the principal-character raw prefix estimate. For the raw page 53 weight with the
local density profile D, the centered prefix sum twisted by the principal character is bounded
by a constant times Y over a negative power of log x, uniformly for all moduli at most a power
of log x and all cutoffs up to 2Y. This is one half of the twisted raw prefix input behind the
short distribution condition, and it involves only the raw weight rather than the rescaled
normalized coefficient. -/
theorem leaf_raw_prefix_principal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {D : ℝ → ℕ → ℝ} {c K v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hv_def : v = ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
      upperDeletedIntegral ω ε + δ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ = 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * ((D x m : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: the nonprincipal-character raw prefix estimate. For the raw page 53 weight with the
local density profile D, the centered prefix sum twisted by every nonprincipal character is
bounded by a constant times Y over a negative power of log x, uniformly for all moduli at most
a power of log x and all cutoffs up to 2Y. The principal character is excluded, so this is the
other half of the twisted raw prefix input. -/
theorem leaf_raw_prefix_nonprincipal
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {D : ℝ → ℕ → ℝ} {c K v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hv_def : v = ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
      upperDeletedIntegral ω ε + δ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * ((D x m : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  sorry

/-- LEAF: finite weighted partial summation. For a finite set S of naturals, a complex
sequence a whose prefixes up to 2Y are bounded by B, and a real weight w bounded by W with
Lipschitz step L/Y and diameter at most 2Y, every weighted prefix up to 2Y is bounded by
(W + 2L) times B. This is the elementary summation-by-parts step that turns the raw twisted
prefix estimate into the rescaled normalized estimate. -/
theorem leaf_weighted_prefix_bound
    (S : Finset ℕ) (a : ℕ → ℂ) (w : ℕ → ℝ) {B W L Y : ℝ}
    (hY : 0 < Y) (hB0 : 0 ≤ B) (hW0 : 0 ≤ W) (hL0 : 0 ≤ L)
    (hW : ∀ m ∈ S, |w m| ≤ W)
    (hL : ∀ m ∈ S, ∀ m' ∈ S, |w m - w m'| ≤ L * |(m : ℝ) - (m' : ℝ)| / Y)
    (hdiam : ∀ m ∈ S, ∀ m' ∈ S, |(m : ℝ) - (m' : ℝ)| ≤ 2 * Y)
    (hB : ∀ t : ℝ, t ≤ 2 * Y →
      ‖∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ≤ t), a m‖ ≤ B) :
    ∀ T : ℝ, T ≤ 2 * Y →
      ‖∑ m ∈ S.filter (fun m : ℕ => (m : ℝ) ≤ T), (w m : ℂ) * a m‖ ≤
        (W + 2 * L) * B := by
  sorry

private theorem raw_prefix_both
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {D : ℝ → ℕ → ℝ} {c K v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hv_def : v = ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
      upperDeletedIntegral ω ε + δ) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 4 ≤ C ∧ ∀ x : ℝ, C ≤ x → ∀ q : ℕ,
      1 ≤ q → (q : ℝ) ≤ Real.log x ^ A → ∀ χ : DirichletCharacter ℂ q,
      ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
        ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
          (((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
            Thm2.delta χ * ((D x m : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))‖ ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
  intro A hA
  obtain ⟨Cp, hCp⟩ :=
    leaf_raw_prefix_principal h4 h9 hω hz hε hε8 hδ hc hv hDc hDLip hDpre hv_def A hA
  obtain ⟨Cn, hCn⟩ :=
    leaf_raw_prefix_nonprincipal h4 h9 hω hz hε hε8 hδ hc hv hDc hDLip hDpre hv_def A hA
  refine ⟨max (max Cp Cn) 4, ?_, ?_⟩
  · exact le_max_right (max Cp Cn) 4
  intro x hx q hq hqx χ t ht
  have hx4 : 4 ≤ x := (le_max_right (max Cp Cn) 4).trans hx
  have hxcp : Cp ≤ x :=
    (le_trans (le_max_left Cp Cn) (le_max_left (max Cp Cn) 4)).trans hx
  have hxcn : Cn ≤ x :=
    (le_trans (le_max_right Cp Cn) (le_max_left (max Cp Cn) 4)).trans hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := Real.rpow_nonneg (by linarith) _
  have hlogpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
  have hCp_le : Cp ≤ max (max Cp Cn) 4 :=
    le_trans (le_max_left Cp Cn) (le_max_left (max Cp Cn) 4)
  have hCn_le : Cn ≤ max (max Cp Cn) 4 :=
    le_trans (le_max_right Cp Cn) (le_max_left (max Cp Cn) 4)
  by_cases hχ : χ = 1
  · have h := hCp x hxcp q hq hqx χ hχ t ht
    have hle : Cp * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        max (max Cp Cn) 4 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCp_le hY0) hlogpow
    exact h.trans hle
  · have h := hCn x hxcn q hq hqx χ hχ t ht
    have hle : Cn * x ^ (11 / 20 + ε) * Real.log x ^ (-A) ≤
        max (max Cp Cn) 4 * x ^ (11 / 20 + ε) * Real.log x ^ (-A) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCn_le hY0) hlogpow
    exact h.trans hle

private theorem weight_abs {D : ℝ → ℕ → ℝ} {c v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m) (x : ℝ) (m : ℕ) :
    |v / D x m| ≤ v / c := by
  have hD : 0 < D x m := lt_of_lt_of_le hc (hDc x m)
  rw [abs_of_pos (div_pos hv hD)]
  exact div_le_div_of_nonneg_left hv.le hc (hDc x m)

private theorem weight_lip {D : ℝ → ℕ → ℝ} {c K v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m)
    {ε x : ℝ} (hxpos : 0 < x) {m m' : ℕ}
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hm : m ∈ rightInterval ε x) (hm' : m' ∈ rightInterval ε x) :
    |v / D x m - v / D x m'| ≤
      (v * |K| / c ^ 2) * |(m : ℝ) - (m' : ℝ)| / x ^ (11 / 20 + ε) := by
  set Y := x ^ (11 / 20 + ε) with hYdef
  have hY : 0 < Y := Real.rpow_pos_of_pos hxpos _
  have hDm : 0 < D x m := lt_of_lt_of_le hc (hDc x m)
  have hDm' : 0 < D x m' := lt_of_lt_of_le hc (hDc x m')
  have hDdiff : |D x m - D x m'| ≤ |K| * |(m : ℝ) - (m' : ℝ)| / Y := by
    have ha : 0 ≤ |(m : ℝ) - (m' : ℝ)| / Y := by positivity
    have hK := hDLip x m hm m' hm'
    rw [← hYdef] at hK
    have hKa : K * |(m : ℝ) - (m' : ℝ)| / Y = K * (|(m : ℝ) - (m' : ℝ)| / Y) := by ring
    rw [hKa] at hK
    have hKle : K * (|(m : ℝ) - (m' : ℝ)| / Y) ≤ |K| * |(m : ℝ) - (m' : ℝ)| / Y := by
      calc
        K * (|(m : ℝ) - (m' : ℝ)| / Y) ≤ |K| * (|(m : ℝ) - (m' : ℝ)| / Y) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) ha
        _ = |K| * |(m : ℝ) - (m' : ℝ)| / Y := by ring
    exact hK.trans hKle
  have heq : v / D x m - v / D x m' =
      v * (D x m' - D x m) / (D x m * D x m') := by
    field_simp [hDm.ne', hDm'.ne']
  rw [heq]
  have hnum : |v * (D x m' - D x m)| = v * |D x m - D x m'| := by
    rw [abs_mul, abs_of_pos hv, abs_sub_comm]
  have hden : |D x m * D x m'| = D x m * D x m' := abs_of_pos (mul_pos hDm hDm')
  rw [abs_div, hnum, hden]
  have hnum_le : v * |D x m - D x m'| ≤ v * (|K| * |(m : ℝ) - (m' : ℝ)| / Y) :=
    mul_le_mul_of_nonneg_left hDdiff hv.le
  have hnum_nonneg : 0 ≤ v * (|K| * |(m : ℝ) - (m' : ℝ)| / Y) := by positivity
  have hden_le : c ^ 2 ≤ D x m * D x m' := by
    have h1 := hDc x m
    have h2 := hDc x m'
    nlinarith
  have hden_pos : 0 < D x m * D x m' := mul_pos hDm hDm'
  calc
    v * |D x m - D x m'| / (D x m * D x m')
        ≤ v * (|K| * |(m : ℝ) - (m' : ℝ)| / Y) / (D x m * D x m') :=
          div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ v * (|K| * |(m : ℝ) - (m' : ℝ)| / Y) / c ^ 2 :=
          div_le_div_of_nonneg_left hnum_nonneg (by positivity) hden_le
    _ = (v * |K| / c ^ 2) * |(m : ℝ) - (m' : ℝ)| / Y := by
          field_simp [hY.ne']

private theorem rightInterval_diam {ε x : ℝ} (hY0 : 0 ≤ 2 * x ^ (11 / 20 + ε))
    {m m' : ℕ} (hm : m ∈ rightInterval ε x) (hm' : m' ∈ rightInterval ε x) :
    |(m : ℝ) - (m' : ℝ)| ≤ 2 * x ^ (11 / 20 + ε) := by
  have hmk := Finset.mem_Ioc.mp hm
  have hm'k := Finset.mem_Ioc.mp hm'
  have hm_hi : (m : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
    exact le_trans (by exact_mod_cast hmk.2) (Nat.floor_le hY0)
  have hm'_hi : (m' : ℝ) ≤ 2 * x ^ (11 / 20 + ε) := by
    exact le_trans (by exact_mod_cast hm'k.2) (Nat.floor_le hY0)
  have hm_lo : (0 : ℝ) ≤ m := by exact_mod_cast Nat.zero_le m
  have hm'_lo : (0 : ℝ) ≤ m' := by exact_mod_cast Nat.zero_le m'
  rw [abs_le]
  constructor <;> linarith

/-- The sealed statement of `leaf_short_distribution` of task3579, assembled from the three
new leaves. -/
theorem leaf_short_distribution_split
    (h4 : Thm4.Theorem4Paper) (h9 : MeanValue132.Lemma9) {ω : ℝ → ℝ}
    (hω : LeanLab.ChenDoubleSieve.Wu04Functional.IsBuchstab ω)
    (hz : LeanLab.ChenDoubleSieve.Wu04Functional.ZeroBelowOne ω)
    {ε : ℝ} (hε : 0 < ε) (hε8 : ε ≤ 1 / 10 ^ 8) {δ : ℝ} (hδ : 0 < δ)
    {D : ℝ → ℕ → ℝ} {c K v : ℝ}
    (hc : 0 < c) (hv : 0 < v) (hDc : ∀ x m, c ≤ D x m)
    (hDLip : ∀ x : ℝ, ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |D x m - D x m'| ≤ K * |(m : ℝ) - m'| / x ^ (11 / 20 + ε))
    (hDpre : ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ x : ℝ, C ≤ x → ∀ t : ℝ, t ≤ 2 * x ^ (11 / 20 + ε) →
      |∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (upperRawWeight ε (x ^ (11 / 20 + ε)) m - D x m / Real.log (x ^ (11 / 20 + ε)))| ≤
          C * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (hv_def : v = ω (1/(1/4+(2*(1/16-1/10^5))/8-ε)) / (1/4+(2*(1/16-1/10^5))/8-ε) +
      upperDeletedIntegral ω ε + δ) :
    Task308.ShortDistribution ε v (upperNormCoeff ε (fun x m => v / D x m)) := by
  intro A hA
  obtain ⟨Craw, hCraw4, hCraw⟩ :=
    raw_prefix_both h4 h9 hω hz hε hε8 hδ hc hv hDc hDLip hDpre hv_def A hA
  set W : ℝ := v / c with hWdef
  set L : ℝ := v * |K| / c ^ 2 with hLdef
  have hW0 : 0 ≤ W := by
    rw [hWdef]
    positivity
  have hL0 : 0 ≤ L := by
    rw [hLdef]
    positivity
  refine ⟨max (max Craw 4) ((W + 2 * L) * Craw), ?_⟩
  intro x hxC q hq hqx χ t ht
  have hxCraw : Craw ≤ x :=
    (le_trans (le_max_left Craw 4) (le_max_left (max Craw 4) _)).trans hxC
  have hx4 : 4 ≤ x :=
    (le_trans (le_max_right Craw 4) (le_max_left (max Craw 4) _)).trans hxC
  have hxpos : 0 < x := by linarith
  have hYge2 : 2 ≤ x ^ (11 / 20 + ε) := upper_Y_ge_two hε hx4
  have hYpos : 0 < x ^ (11 / 20 + ε) := Real.rpow_pos_of_pos hxpos _
  have hlog : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hrpow : 0 ≤ Real.log x ^ (-A) := Real.rpow_nonneg hlog _
  have hY0 : 0 ≤ x ^ (11 / 20 + ε) := hYpos.le
  have hB0 : 0 ≤ Craw * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    have hc0 : 0 ≤ Craw := by linarith
    positivity
  let a : ℕ → ℂ := fun m =>
    (((upperRawWeight ε (x ^ (11 / 20 + ε)) m : ℝ) : ℂ) * χ (m : ZMod q) -
      Thm2.delta χ * ((D x m : ℝ) : ℂ) / Real.log (x ^ (11 / 20 + ε)))
  let w : ℕ → ℝ := fun m => v / D x m
  have hW : ∀ m ∈ rightInterval ε x, |w m| ≤ W := by
    intro m hm
    rw [hWdef]
    exact weight_abs hc hv hDc x m
  have hL : ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |w m - w m'| ≤ L * |(m : ℝ) - (m' : ℝ)| / x ^ (11 / 20 + ε) := by
    intro m hm m' hm'
    rw [hLdef]
    exact weight_lip hc hv hDc hxpos hDLip hm hm'
  have hdiam : ∀ m ∈ rightInterval ε x, ∀ m' ∈ rightInterval ε x,
      |(m : ℝ) - (m' : ℝ)| ≤ 2 * x ^ (11 / 20 + ε) := by
    intro m hm m' hm'
    exact rightInterval_diam (by linarith) hm hm'
  have hbound : ∀ T : ℝ, T ≤ 2 * x ^ (11 / 20 + ε) →
      ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ T), a m‖ ≤
        Craw * x ^ (11 / 20 + ε) * Real.log x ^ (-A) := by
    intro T hT
    exact hCraw x hxCraw q hq hqx χ T hT
  have hweighted := leaf_weighted_prefix_bound (rightInterval ε x) a w
    (B := Craw * x ^ (11 / 20 + ε) * Real.log x ^ (-A))
    (W := W) (L := L) (Y := x ^ (11 / 20 + ε))
    hYpos hB0 hW0 hL0 hW hL hdiam hbound t ht
  rw [upper_norm_coeff_centered_sum_factor hc hDc hYge2 χ]
  calc
    ‖∑ m ∈ (rightInterval ε x).filter (fun m : ℕ => (m : ℝ) ≤ t),
        (w m : ℂ) * a m‖
        ≤ (W + 2 * L) * (Craw * x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := hweighted
    _ = ((W + 2 * L) * Craw) * (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by ring
    _ ≤ max (max Craw 4) ((W + 2 * L) * Craw) *
          (x ^ (11 / 20 + ε) * Real.log x ^ (-A)) := by
        exact mul_le_mul_of_nonneg_right
          (le_max_right (max Craw 4) ((W + 2 * L) * Craw))
          (mul_nonneg hY0 hrpow)
    _ = max (max Craw 4) ((W + 2 * L) * Craw) * x ^ (11 / 20 + ε) *
          Real.log x ^ (-A) := by ring

end LeanLab.BHP1997.DecompC165d
