import LeanLab.ChenDoubleSieve.Decomp349cSplitFinite
import LeanLab.ChenDoubleSieve.Decomp349bSwitchExceptions

/-!
Split of `pair_low_upper` into smaller leaves.
The low first prime range `p1 <= N^(1/10)` of the switched finite prime sum for
Upsilon nine, handled by the improved switched weight `36/5 / (1 - log p1/log N)`.
Each leaf below is one step of the proof. AI wrote the Lean code.
Binary Goldbach is open.
-/
noncomputable section
open Real Finset Filter Set
open scoped Classical Topology
namespace LeanLab.ChenDoubleSieve.Task349.SplitFinite
open Task275 Task348 Task349
open Wu41 (S)
open Wu04Functional (IsBuchstab)

/-- Power-log decay, private copy of the lab's swe_decay_aux pattern. -/
private theorem low_decay_aux_mx4n (k : ℕ) {c : ℝ} (hc : 0 < c) (K : ℝ) :
    Tendsto (fun N : ℕ => K * log (N : ℝ) ^ k / (N : ℝ) ^ c) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hc).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ => K * (log x ^ (k : ℝ) / x ^ c)) atTop (𝓝 0) := by
    simpa using h.const_mul K
  refine (h'.comp tendsto_natCast_atTop_atTop).congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp, Real.rpow_natCast]
  ring

/-- The summed exception bound over the low-p1 filtered refined pairs:
the per pair bounds 2 + log N/log 2 + N/(p^2 q) sum to o of Theta N, using
C_N >= twinC > 0 and the reciprocal prime sum bound. Private to this file. -/
private theorem low_exc_sum_mx4n :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (2 + log N / log 2 + (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) ≤ η * Θ N := by
  intro η hη
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have htw := LeanLab.ChenExplicit.twinC_pos
  set c1 : ℝ := 2 + 1 / log 2 with hc1
  have hc10 : 0 < c1 := by positivity
  have hd1 := low_decay_aux_mx4n 5 (show (0 : ℝ) < 2 / 5 by norm_num) (4 * c1)
  have hd2 := low_decay_aux_mx4n 4 (show (0 : ℝ) < 1 / 12 by norm_num) 4
  have hε : 0 < η * LeanLab.ChenExplicit.twinC / 2 := by positivity
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hd1.eventually (gt_mem_nhds hε))
  obtain ⟨M2, hM2⟩ := eventually_atTop.mp (hd2.eventually (gt_mem_nhds hε))
  refine ⟨max 3 (max M1 M2), fun N hEven hN => ?_⟩
  have hN2 : 3 ≤ N := le_trans (le_max_left _ _) hN
  have hM1' : M1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hM2' : M2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1R : (1 : ℝ) < N := by linarith
  set L := log (N : ℝ) with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hL0 : 0 < L := by linarith
  set A : ℝ := c1 * L * (N : ℝ) ^ (3 / 5 : ℝ) + (N : ℝ) ^ (11 / 12 : ℝ) with hA
  have hN35 : 0 < (N : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have hN1112 : 0 < (N : ℝ) ^ (11 / 12 : ℝ) := Real.rpow_pos_of_pos hN0 _
  have hA0 : 0 ≤ A := by positivity
  have hterm : ∀ x ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      2 + L / log 2 + (N : ℝ) / ((x.1 : ℝ) * (x.1 * x.2)) ≤
        A * (1 / ((x.1 : ℝ) * x.2)) := by
    intro x hx
    have hxf := Finset.mem_filter.mp hx
    rw [refinedPairs] at hxf
    simp only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxf
    obtain ⟨⟨⟨hp1N, hp2N⟩, hp, hq, hcop1, hcop2, hC⟩, hfilter⟩ := hxf
    obtain ⟨hκ1, hσ1, hσ2, hsqrt⟩ := hC
    unfold Task275.kappa1 at hκ1
    unfold Task275.sigma1 at hσ1 hσ2
    have hp0 : (0 : ℝ) < x.1 := by exact_mod_cast hp.pos
    have hq0 : (0 : ℝ) < x.2 := by exact_mod_cast hq.pos
    have hpq0 : (0 : ℝ) < (x.1 : ℝ) * x.2 := mul_pos hp0 hq0
    have hp110 : (x.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := hfilter
    have hp12 : (N : ℝ) ^ (1 / 12 : ℝ) ≤ (x.1 : ℝ) := by
      have := hκ1
      norm_num at this ⊢
      exact this
    have hq12 : (N : ℝ) ^ (41 / 125 : ℝ) ≤ (x.2 : ℝ) := by
      have := hσ2
      norm_num at this ⊢
      exact this
    have hsqrtR : (x.2 : ℝ) < Real.sqrt ((N : ℝ) / x.1) := hsqrt
    have hx2le : (x.2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have hs1 : (N : ℝ) / x.1 ≤ (N : ℝ) := by
        rw [div_le_iff₀ hp0]
        have h1x : (1 : ℝ) ≤ x.1 := by exact_mod_cast hp.one_lt.le
        have hmono : (N : ℝ) * 1 ≤ (N : ℝ) * x.1 := mul_le_mul_of_nonneg_left h1x hN0.le
        linarith
      have hs2 : Real.sqrt ((N : ℝ) / x.1) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hs1
      have hsq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := (Real.sqrt_eq_rpow _).trans (by norm_num)
      rw [hsq] at hs2
      exact le_of_lt (lt_of_lt_of_le hsqrtR hs2)
    have hprod : (x.1 : ℝ) * x.2 ≤ (N : ℝ) ^ (3 / 5 : ℝ) := by
      calc (x.1 : ℝ) * x.2 ≤ (N : ℝ) ^ (1 / 10 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul hp110 hx2le (le_of_lt hq0) (Real.rpow_pos_of_pos hN0 _).le
        _ = (N : ℝ) ^ (3 / 5 : ℝ) := by
            rw [← Real.rpow_add hN0]; norm_num
    have h1 : 2 + L / log 2 ≤ c1 * L * (N : ℝ) ^ (3 / 5 : ℝ) * (1 / ((x.1 : ℝ) * x.2)) := by
      have hge : 1 ≤ (N : ℝ) ^ (3 / 5 : ℝ) * (1 / ((x.1 : ℝ) * x.2)) := by
        rw [mul_one_div, le_div_iff₀ hpq0]; linarith
      have : 2 + L / log 2 ≤ c1 * L := by
        rw [hc1]; have : L / log 2 = (1 / log 2) * L := by ring
        rw [this]; nlinarith
      calc 2 + L / log 2 ≤ c1 * L := this
        _ = c1 * L * 1 := by ring
        _ ≤ c1 * L * ((N : ℝ) ^ (3 / 5 : ℝ) * (1 / ((x.1 : ℝ) * x.2))) :=
            mul_le_mul_of_nonneg_left hge (by positivity)
        _ = _ := by ring
    have h2 : (N : ℝ) / ((x.1 : ℝ) * (x.1 * x.2)) ≤
        (N : ℝ) ^ (11 / 12 : ℝ) * (1 / ((x.1 : ℝ) * x.2)) := by
      have hNdiv : (N : ℝ) / x.1 ≤ (N : ℝ) ^ (11 / 12 : ℝ) := by
        rw [div_le_iff₀ hp0]
        have hxx : (N : ℝ) ^ (11 / 12 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) ≤
            (N : ℝ) ^ (11 / 12 : ℝ) * x.1 :=
          mul_le_mul_of_nonneg_left hp12 (Real.rpow_pos_of_pos hN0 _).le
        have hN1 : (N : ℝ) ^ (11 / 12 : ℝ) * (N : ℝ) ^ (1 / 12 : ℝ) = N := by
          rw [← Real.rpow_add hN0]; norm_num
        linarith
      have hcast : ((x.1 : ℝ) * (x.1 * x.2)) = (x.1 : ℝ) * ((x.1 : ℝ) * x.2) := by ring
      have heq : (N : ℝ) / ((x.1 : ℝ) * (x.1 * x.2)) =
          (1 / ((x.1 : ℝ) * x.2)) * ((N : ℝ) / x.1) := by
        rw [hcast]; field_simp
      calc (N : ℝ) / ((x.1 : ℝ) * (x.1 * x.2))
          = (1 / ((x.1 : ℝ) * x.2)) * ((N : ℝ) / x.1) := heq
        _ ≤ (1 / ((x.1 : ℝ) * x.2)) * (N : ℝ) ^ (11 / 12 : ℝ) :=
            mul_le_mul_of_nonneg_left hNdiv (by positivity)
        _ = (N : ℝ) ^ (11 / 12 : ℝ) * (1 / ((x.1 : ℝ) * x.2)) := by ring
    calc 2 + L / log 2 + (N : ℝ) / ((x.1 : ℝ) * (x.1 * x.2))
        ≤ c1 * L * (N : ℝ) ^ (3 / 5 : ℝ) * (1 / ((x.1 : ℝ) * x.2)) +
          (N : ℝ) ^ (11 / 12 : ℝ) * (1 / ((x.1 : ℝ) * x.2)) := add_le_add h1 h2
      _ = A * (1 / ((x.1 : ℝ) * x.2)) := by rw [hA]; ring
  have hsubQ : (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)) ⊆
      ((Finset.range (N + 1)).filter Nat.Prime) ×ˢ ((Finset.range (N + 1)).filter Nat.Prime) := by
    intro x hx
    have hxf := Finset.mem_filter.mp hx
    unfold refinedPairs at hxf
    simp only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxf
    obtain ⟨⟨⟨hp1N, hp2N⟩, hp, hq, hcop1, hcop2, hC⟩, hfilter⟩ := hxf
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩⟩
  have hH := bc_prime_recip_le N
  have hrec : ∑ x ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      (1 / ((x.1 : ℝ) * x.2)) ≤ (1 + L) ^ 2 := by
    calc ∑ x ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            (1 / ((x.1 : ℝ) * x.2))
        ≤ ∑ x ∈ (Finset.range (N + 1)).filter Nat.Prime ×ˢ
            (Finset.range (N + 1)).filter Nat.Prime, (1 / ((x.1 : ℝ) * x.2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubQ (fun _ _ _ => by positivity)
      _ = (∑ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / p) *
          ∑ q ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 : ℝ) / q := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [one_div_mul_one_div]
      _ ≤ (1 + L) * (1 + L) := mul_le_mul hH hH (Finset.sum_nonneg fun _ _ => by positivity)
          (by linarith)
      _ = (1 + L) ^ 2 := by ring
  have hsum : ∑ x ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      (2 + L / log 2 + (N : ℝ) / ((x.1 : ℝ) * (x.1 * x.2))) ≤ A * (4 * L ^ 2) := by
    calc _ ≤ ∑ x ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            A * (1 / ((x.1 : ℝ) * x.2)) := Finset.sum_le_sum hterm
      _ = A * ∑ x ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            (1 / ((x.1 : ℝ) * x.2)) := by rw [Finset.mul_sum]
      _ ≤ A * (1 + L) ^ 2 := mul_le_mul_of_nonneg_left hrec hA0
      _ ≤ A * (4 * L ^ 2) := mul_le_mul_of_nonneg_left (by nlinarith) hA0
  have hΘ : LeanLab.ChenExplicit.twinC * N / L ^ 2 ≤ Θ N := by
    unfold Θ CN
    rw [← hL]
    have hodd := oddFactor_one_le N
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h := mul_le_mul_of_nonneg_right hodd (mul_pos htw hN0).le
    nlinarith [h]
  have hsplitN : (N : ℝ) = (N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hgoal : A * (4 * L ^ 2) * (L ^ 2 / N) ≤ η * LeanLab.ChenExplicit.twinC := by
    have hx1 : c1 * L * (N : ℝ) ^ (3 / 5 : ℝ) * (4 * L ^ 2) * (L ^ 2 / N) =
        4 * c1 * L ^ 5 / (N : ℝ) ^ (2 / 5 : ℝ) := by
      have hLN : L ^ 2 / N = L ^ 2 / ((N : ℝ) ^ (3 / 5 : ℝ) * (N : ℝ) ^ (2 / 5 : ℝ)) := by
        rw [← hsplitN]
      have h35 : (0 : ℝ) < (N : ℝ) ^ (3 / 5 : ℝ) := Real.rpow_pos_of_pos hN0 _
      have h25 : (0 : ℝ) < (N : ℝ) ^ (2 / 5 : ℝ) := Real.rpow_pos_of_pos hN0 _
      rw [hLN]
      field_simp [h35.ne', h25.ne']
    have hx2 : (N : ℝ) ^ (11 / 12 : ℝ) * (4 * L ^ 2) * (L ^ 2 / N) =
        4 * L ^ 4 / (N : ℝ) ^ (1 / 12 : ℝ) := by
      have h1 : (N : ℝ) ^ (11 / 12 : ℝ) / N = 1 / (N : ℝ) ^ (1 / 12 : ℝ) := by
        have hsub := Real.rpow_sub hN0 (1 : ℝ) (1 / 12 : ℝ)
        rw [Real.rpow_one] at hsub
        have he : (1 : ℝ) - 1 / 12 = 11 / 12 := by norm_num
        rw [he] at hsub
        rw [hsub, div_div]
        field_simp [hN0.ne', (Real.rpow_pos_of_pos hN0 (1 / 12 : ℝ)).ne']
      calc (N : ℝ) ^ (11 / 12 : ℝ) * (4 * L ^ 2) * (L ^ 2 / N)
          = 4 * L ^ 4 * ((N : ℝ) ^ (11 / 12 : ℝ) / N) := by ring
        _ = 4 * L ^ 4 * (1 / (N : ℝ) ^ (1 / 12 : ℝ)) := by rw [h1]
        _ = 4 * L ^ 4 / (N : ℝ) ^ (1 / 12 : ℝ) := by ring
    have : A * (4 * L ^ 2) * (L ^ 2 / N) =
        4 * c1 * L ^ 5 / (N : ℝ) ^ (2 / 5 : ℝ) + 4 * L ^ 4 / (N : ℝ) ^ (1 / 12 : ℝ) := by
      rw [← hx1, ← hx2, hA]; ring
    rw [this]
    have e1 := hM1 N hM1'
    have e2 := hM2 N hM2'
    linarith
  have hfinal : A * (4 * L ^ 2) ≤ η * (LeanLab.ChenExplicit.twinC * N / L ^ 2) := by
    have hpos : 0 < L ^ 2 / N := by positivity
    have := (le_div_iff₀ hpos).mpr hgoal
    calc A * (4 * L ^ 2) ≤ η * LeanLab.ChenExplicit.twinC / (L ^ 2 / N) := this
      _ = η * (LeanLab.ChenExplicit.twinC * N / L ^ 2) := by field_simp
  calc _ ≤ A * (4 * L ^ 2) := hsum
    _ ≤ η * (LeanLab.ChenExplicit.twinC * N / L ^ 2) := hfinal
    _ ≤ η * Θ N := mul_le_mul_of_nonneg_left hΘ hη.le

/-- LEAF: the switch step. The sifted count on the low first prime range is
bounded by the switched prime count (prime `m` with `p1*p2*m <= N` and `N - p1*p2*m`
also prime), at the cost of an `eta * Theta N` error. One inequality. -/
theorem pair_low_switch_le :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)
          + η * Θ N := by
  intro η hη
  have hη2 : (0 : ℝ) < η / 2 := by linarith
  obtain ⟨N1, hN1⟩ := low_exc_sum_mx4n (η / 2) hη2
  have hΘ0 : ∀ N : ℕ, 0 ≤ Θ N := by
    intro N
    have hodd := oddFactor_one_le N
    have htw := LeanLab.ChenExplicit.twinC_pos
    unfold Θ CN
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ oddFactor N) htw.le)
        (Nat.cast_nonneg N))
      (pow_two_nonneg _)
  refine ⟨max 4 N1, fun N hEven hN => ?_⟩
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hN1' : N1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1R : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hper : ∀ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        (((Finset.range (N + 1)).filter
          (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ) +
        (2 + log N / log 2 + (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) := by
    intro q hq
    have hxf := Finset.mem_filter.mp hq
    unfold refinedPairs at hxf
    simp only [Wu08Sum.P2, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxf
    obtain ⟨⟨⟨hp1N, hp2N⟩, hp, hq', hcop1, hcop2, hC⟩, hfilter⟩ := hxf
    obtain ⟨hκ1, hσ1, hσ2, hsqrt⟩ := hC
    have hp12 : (N : ℝ) ^ (1 / 12 : ℝ) ≤ (q.1 : ℝ) := by
      have h := hκ1
      unfold Task275.kappa1 at h
      norm_num at h ⊢
      exact h
    have hqσ : (N : ℝ) ^ (41 / 125 : ℝ) ≤ (q.2 : ℝ) := by
      have h := hσ2
      unfold Task275.sigma1 at h
      norm_num at h ⊢
      exact h
    have hp0 : (0 : ℝ) < q.1 := by exact_mod_cast hp.pos
    have hq0 : (0 : ℝ) < q.2 := by exact_mod_cast hq'.pos
    have hz : (N : ℝ) < (q.1 : ℝ) * q.2 * (q.2 : ℝ) ^ 2 := by
      have hpow : (N : ℝ) ^ (1601 / 1500 : ℝ) =
          (N : ℝ) ^ (1 / 12 : ℝ) * (N : ℝ) ^ (123 / 125 : ℝ) := by
        rw [← Real.rpow_add hN0]; norm_num
      have hlt : (N : ℝ) < (N : ℝ) ^ (1601 / 1500 : ℝ) := by
        have h1 : (1 : ℝ) < 1601 / 1500 := by norm_num
        calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one N).symm
          _ < (N : ℝ) ^ (1601 / 1500 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hN1R h1
      have h123 : (N : ℝ) ^ (123 / 125 : ℝ) ≤ (q.2 : ℝ) ^ 3 := by
        have h := Real.rpow_natCast ((N : ℝ) ^ (41 / 125 : ℝ)) 3
        have he : ((N : ℝ) ^ (41 / 125 : ℝ)) ^ 3 = (N : ℝ) ^ (123 / 125 : ℝ) := by
          rw [← Real.rpow_natCast] at h ⊢
          rw [← Real.rpow_mul hN0.le]
          norm_num
        rw [← he]
        exact pow_le_pow_left₀ (Real.rpow_pos_of_pos hN0 _).le hqσ 3
      calc (N : ℝ) < (N : ℝ) ^ (1601 / 1500 : ℝ) := hlt
        _ = (N : ℝ) ^ (1 / 12 : ℝ) * (N : ℝ) ^ (123 / 125 : ℝ) := hpow
        _ ≤ (q.1 : ℝ) * (q.2 : ℝ) ^ 3 :=
            mul_le_mul hp12 h123 (Real.rpow_pos_of_pos hN0 _).le
              (le_of_lt hp0)
        _ = (q.1 : ℝ) * q.2 * (q.2 : ℝ) ^ 2 := by ring
    have h1 := sw_pair_le N q.1 q.2 (q.2 : ℝ) hp hq' hz (by positivity)
    have h2 := swe_pair_le N q.1 q.2 hp hq' (by omega)
    linarith
  have hsum1 : ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
    ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
      ((((Finset.range (N + 1)).filter
        (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ) +
      (2 + log N / log 2 + (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2)))) :=
    Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib] at hsum1
  have hExc := hN1 N hEven (le_trans (le_max_right _ _) hN)
  have hΘη : η / 2 * Θ N ≤ η * Θ N :=
    mul_le_mul_of_nonneg_right (by linarith) (hΘ0 N)
  calc ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ)
      ≤ (∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)) +
        ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (2 + log N / log 2 + (N : ℝ) / ((q.1 : ℝ) * (q.1 * q.2))) := hsum1
    _ ≤ (∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)) +
        η / 2 * Θ N := by linarith
    _ ≤ (∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ)) +
        η * Θ N := by linarith


/-- LEAF: the switched upper bound sieve estimate on the low first prime range.
The switched prime count is at most the improved-weight main term with the
constant `36/5` and the factor `1 / (1 - log p1/log N)`, plus an `eta * Theta N`
error. One inequality. -/
theorem pair_low_sieve_upper :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (((Finset.range (N + 1)).filter
            (fun m => m.Prime ∧ q.1 * q.2 * m ≤ N ∧ (N - q.1 * q.2 * m).Prime)).card : ℝ) ≤
        (36 / 5 : ℝ) * CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            (1 / (1 - log (q.1 : ℝ) / log N)) /
              (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  sorry

/-- LEAF: the weight algebra step. On the low first prime range the improved
weight `refinedWeight N p1` unfolds to `(36/5) / (1 - log p1/log N)`, so the
`36/5`-weighted main term with the plain `1 / (1 - log p1/log N)` factor equals
`CN N * N / log N` times the `refinedWeight`-weighted sum. One identity. -/
theorem pair_low_weight_sum_eq (N : ℕ) :
    (36 / 5 : ℝ) * CN N * N / log N *
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        (1 / (1 - log (q.1 : ℝ) / log N)) /
          (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))) =
    CN N * N / log N *
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 /
          (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))) := by
  have hsum : ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        refinedWeight N q.1 /
          (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))) =
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
        (36 / 5) * ((1 / (1 - log (q.1 : ℝ) / log N)) /
          (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))) := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hcond : (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ) := (Finset.mem_filter.mp hq).2
    show refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2))) = _
    simp only [refinedWeight, hcond, ite_true]
    ring
  rw [hsum, ← Finset.mul_sum]
  ring

/-! Assembly: statement identical to the split target, proved from the three
leaves above. No sorry here. -/
theorem pair_low_upper_split :
    ∀ η : ℝ, 0 < η → ∃ N0 : ℕ, ∀ N : ℕ, Even N → N0 ≤ N →
      ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
          (S (primeSequence N) (q.1 * q.2) (N * q.1) q.2 : ℝ) ≤
        CN N * N / log N *
          ∑ q ∈ (refinedPairs N).filter (fun q => (q.1 : ℝ) ≤ (N : ℝ) ^ (1 / 10 : ℝ)),
            refinedWeight N q.1 / (((q.1 : ℝ) * q.2) * log ((N : ℝ) / ((q.1 : ℝ) * q.2)))
          + η * Θ N := by
  intro η hη
  have hη2 : 0 < η / 2 := by linarith
  obtain ⟨N1, h1⟩ := pair_low_switch_le (η / 2) hη2
  obtain ⟨N2, h2⟩ := pair_low_sieve_upper (η / 2) hη2
  refine ⟨max N1 N2, fun N hE hN => ?_⟩
  have hN1 : N1 ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : N2 ≤ N := le_trans (le_max_right _ _) hN
  have hs := h1 N hE hN1
  have he := h2 N hE hN2
  have hid := pair_low_weight_sum_eq N
  linarith

end LeanLab.ChenDoubleSieve.Task349.SplitFinite
