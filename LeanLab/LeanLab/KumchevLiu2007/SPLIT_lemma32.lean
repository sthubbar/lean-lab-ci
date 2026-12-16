/-
Split of `Prep1122KLLemma31Cases.lemma32` into four leaves: the bilinear
reindexing identity, the square-spacing quadratic energy estimate, the
truncated divisor-power tail mass, and the unit-weight type II energy estimate.
The assembly has no sorry of its own.
-/
import LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases

namespace LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases

open Real Complex MeasureTheory LeanLab.KumchevLiu2007 Task556a Eq33RouteD
open scoped BigOperators Topology
attribute [local instance] Classical.propDecidable

/-- LEAF: the bilinear reindexing step n = m * k converting the double sum over
m in the dyadic block and k in the square window into the single sum over n in
the square window with the divisor convolution coefficient. -/
theorem leaf_reindex_double_single (x y α M t : ℝ) (hx : 0 < x) (hy : y ≤ x)
    (ht : x ≤ t) (ht2 : t ≤ 2 * x) (a b : ℕ → ℂ) :
    (∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter
        (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
      ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y),
      a m * b k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))) =
    ∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
        (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + y),
      (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M),
          a m * b (n / m)) *
        fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ)) := by
  sorry

/-- LEAF: the square-spacing quadratic energy estimate, bounding the time
integral of the squared short window sum by the squared window length over the
square-root gap times the squared mass of the coefficients. -/
theorem leaf_window_energy_le_mass (S : Finset ℕ) (x y : ℝ) (hx : 0 < x)
    (hy : Real.sqrt x ≤ y) (c : ℕ → ℂ) :
    (∫ t in x..2*x,
      ‖∑ m ∈ S.filter (fun m : ℕ => t < (m : ℝ)^2 ∧ (m : ℝ)^2 ≤ t + y), c m‖ ^ 2) ≤
      (2 * y ^ 2 / Real.sqrt x) * ∑ m ∈ S, ‖c m‖ ^ 2 := by
  sorry

/-- LEAF: the truncated divisor-power tail mass estimate, bounding the squared
mass of the difference between the full divisor-bounded product and its
logarithmically truncated version by a divisor moment over the square window. -/
theorem leaf_truncation_mass (x D c M : ℝ) (hx : 4 ≤ x) (hc : 0 ≤ c)
    (r : ℕ) (hr : 4*c+3 ≤ (r : ℝ)) (a b : ℕ → ℂ)
    (ha : ∀ n, n ≠ 0 → ‖a n‖ ≤ (n.divisors.card : ℝ) ^ c)
    (hb : ∀ n, n ≠ 0 → ‖b n‖ ≤ (n.divisors.card : ℝ) ^ c) :
    let L := Real.log x
    let T := L ^ D
    let S := Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)
    let R (n : ℕ) := n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2*M)
    let keep (w : ℕ → ℂ) (n : ℕ) := if (n.divisors.card : ℝ) ≤ T then w n else 0
    let E (n : ℕ) := ∑ m ∈ R n, (a m * b (n/m) - keep a m * keep b (n/m))
    (∑ n ∈ S, ‖E n‖ ^ 2) ≤
      2 * 2 ^ (2 ^ r - 1 : ℕ) * Real.sqrt x * L ^ ((2 ^ r - 1 : ℕ) : ℝ) / T := by
  sorry

/-- LEAF: the unit-weight type II energy estimate, the bilinear mean square for
coefficients bounded by the square of the divisor count in the single-sum
divisor-convolution form. -/
theorem leaf_unit_type_two_energy (A : ℝ) (hA : 0 < A) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x H : ℝ, x0 ≤ x →
        Real.sqrt x ≤ H → H ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ H / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ R : ℝ, Real.log x ^ B ≤ R → R ≤ H / Real.sqrt x / Real.log x ^ B →
        ∀ c d : ℕ → ℂ, (∀ m : ℕ, ‖c m‖ ≤ (m.divisors.card : ℝ) ^ 2) →
        (∀ k : ℕ, ‖d k‖ ≤ (k.divisors.card : ℝ) ^ 2) →
        (∫ t in x..2 * x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter
              (fun n : ℕ => t < (n : ℝ) ^ 2 ∧ (n : ℝ) ^ 2 ≤ t + H),
            (∑ m ∈ n.divisors.filter (fun m : ℕ => R ≤ (m : ℝ) ∧ (m : ℝ) < 2 * R),
                c m * d (n / m)) *
              fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * H ^ 2 / Real.log x ^ A := by
  sorry

/-- Assembly of the product-coordinate type II estimate from the unit-weight
leaf, the truncation mass leaf and the square-spacing energy leaf. -/
private theorem type_two_energy_aux (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 4 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x →
        Real.sqrt x ≤ y → y ≤ x → ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ,
        IsCoprime a (q : ℤ) → Real.log x ^ B ≤ (q : ℝ) →
        (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ M : ℝ, Real.log x ^ B ≤ M → M ≤ y / Real.sqrt x / Real.log x ^ B →
        ∀ u v : ℕ → ℂ, (∀ n, n ≠ 0 → ‖u n‖ ≤ (n.divisors.card : ℝ) ^ c) →
        (∀ n, n ≠ 0 → ‖v n‖ ≤ (n.divisors.card : ℝ) ^ c) →
        (∫ t in x..2*x,
          ‖∑ n ∈ (Finset.range (⌊Real.sqrt (3*x)⌋₊ + 1)).filter
              (fun n : ℕ => t < (n : ℝ)^2 ∧ (n : ℝ)^2 ≤ t+y),
            (∑ m ∈ n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2*M),
              u m * v (n/m)) *
            fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤
          C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨r, hr⟩ := exists_nat_gt (4*c+3)
  let j : ℕ := 2 ^ r - 1
  let D := A + (j : ℝ)
  let A' := A + 4*(D*c)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hA' : 0 < A' := by positivity
  obtain ⟨B0, hB0, h⟩ := leaf_unit_type_two_energy A' hA'
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, _, h⟩ := h B hB
  let C' := 4 * (2 : ℝ) ^ j
  refine ⟨2*(C+C'), max x0 4, by positivity, le_max_right _ _, ?_⟩
  intro x y hx hy hyU α q a hcop hqL hqU happ M hML hMU u v hu hv
  have hx4 : 4 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  let L := Real.log x
  let T := L ^ D
  let K := L ^ (D*c)
  let S := Finset.range (⌊Real.sqrt (3*x)⌋₊ + 1)
  let R (n : ℕ) := n.divisors.filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2*M)
  let keep (w : ℕ → ℂ) (n : ℕ) := if (n.divisors.card : ℝ) ≤ T then w n else 0
  let small (w : ℕ → ℂ) (n : ℕ) := if n = 0 then 0 else keep w n / (K : ℂ)
  let U (n : ℕ) := ∑ m ∈ R n, u m * v (n / m)
  let V (n : ℕ) := ∑ m ∈ R n, keep u m * keep v (n / m)
  let E (n : ℕ) := ∑ m ∈ R n, (u m * v (n / m) - keep u m * keep v (n / m))
  let W (n : ℕ) := ∑ m ∈ R n, small u m * small v (n / m)
  let phase (n : ℕ) := fourier ((n ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))
  let Q (w : ℕ → ℂ) := ∫ t in x..2*x, ‖∑ n ∈ S.filter
      (fun n : ℕ => t < (n : ℝ)^2 ∧ (n : ℝ)^2 ≤ t + y), w n * phase n‖ ^ 2
  have hL : 0 < L := Real.log_pos (by linarith)
  have hK : 0 < K := Real.rpow_pos_of_pos hL _
  have hT : 0 < T := Real.rpow_pos_of_pos hL _
  have hKL : T ^ c = K := (Real.rpow_mul hL.le _ _).symm
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hsmall (w : ℕ → ℂ) (hw : ∀ n, n ≠ 0 → ‖w n‖ ≤ (n.divisors.card : ℝ) ^ c) (n : ℕ) :
      ‖small w n‖ ≤ (n.divisors.card : ℝ) ^ 2 := by
    by_cases hn : n = 0
    · simp [small, hn]
    have hτ : (1 : ℝ) ≤ n.divisors.card := by
      exact_mod_cast (show 1 ≤ n.divisors.card from
        Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)
    by_cases hcut : (n.divisors.card : ℝ) ≤ T
    · have hcut' := (hw n hn).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hcut hc.le)
      rw [hKL] at hcut'
      simp only [small, keep, ite_eq_right hn, ite_eq_left hcut, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
      exact ((div_le_one hK).mpr hcut').trans (one_le_pow₀ hτ)
    · simp [small, keep, hn, hcut]
  have hkeep (w : ℕ → ℂ) (n : ℕ) (hn : n ≠ 0) : keep w n = (K : ℂ) * small w n := by
    dsimp [small]
    rw [ite_eq_right hn, mul_comm (K : ℂ), div_mul_cancel₀ _ hKc]
  have hV (n : ℕ) : V n = ((K ^ 2 : ℝ) : ℂ) * W n := by
    unfold V W
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 := (Nat.pos_of_mem_divisors (Finset.mem_filter.mp hm).1).ne'
    have hdv := Nat.mem_divisors.mp (Finset.mem_filter.mp hm).1
    have hn0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hdv.2) hdv.1)
      (Nat.pos_of_ne_zero hm0)).ne'
    rw [hkeep u m hm0, hkeep v (n/m) hn0, Complex.ofReal_pow]
    ring
  have hdiff (n : ℕ) : U n = V n + E n := by
    simp only [U, V, E, Finset.sum_sub_distrib]
    abel
  have hqW : Q W ≤ C * y ^ 2 / L ^ A' :=
    h x y ((le_max_left _ _).trans hx) hy hyU α q a hcop hqL hqU happ M hML hMU
      (small u) (small v) (hsmall u hu) (hsmall v hv)
  have hphase (n : ℕ) : ‖phase n‖ = 1 := by
    dsimp only [phase]
    rw [fourier_apply]
    exact Circle.norm_coe _
  have hQV : Q V = (K ^ 2) ^ 2 * Q W := by
    dsimp only [Q]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp_rw [hV, mul_assoc, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg K), mul_pow]
  have hscale : L ^ A' = L ^ A * (K ^ 2) ^ 2 := by
    dsimp only [A', K]
    rw [← pow_mul, ← Real.rpow_mul_natCast hL.le, Real.rpow_add hL]
    congr 2
    push_cast
    ring
  have hVbound : Q V ≤ C * y ^ 2 / L ^ A := by
    rw [hQV]
    refine (mul_le_mul_of_nonneg_left hqW (sq_nonneg _)).trans_eq ?_
    rw [hscale]
    field_simp [hK.ne']
  have hEbound : Q E ≤ C' * y ^ 2 / L ^ A := by
    have hmass := leaf_truncation_mass x D c M hx4 hc.le r hr.le u v hu hv
    change (∑ n ∈ S, ‖E n‖ ^ 2) ≤ 2*2^j*Real.sqrt x*L^(j : ℝ)/T at hmass
    dsimp only [Q]
    refine (leaf_window_energy_le_mass S x y hx0 hy (fun n => E n * phase n)).trans ?_
    simp_rw [norm_mul, hphase, mul_one]
    refine (mul_le_mul_of_nonneg_left hmass (by positivity)).trans_eq ?_
    dsimp only [C', T, D]
    rw [Real.rpow_add hL]
    field_simp [(Real.sqrt_pos.mpr hx0).ne',
      (Real.rpow_pos_of_pos hL (j : ℝ)).ne']
    ring
  have htri : Q U ≤ 2 * Q V + 2 * Q E := by
    dsimp only [Q]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
    · apply intervalIntegral.integral_mono_on (by linarith)
      · exact Eq33RouteD.short_sum_sq_intervalIntegrable S (fun n => U n * phase n) y x (2*x)
      · exact ((Eq33RouteD.short_sum_sq_intervalIntegrable S (fun n => V n * phase n) y x
          (2*x)).const_mul 2).add ((Eq33RouteD.short_sum_sq_intervalIntegrable S
          (fun n => E n * phase n) y x (2*x)).const_mul 2)
      · intro t _
        simp_rw [hdiff, add_mul, Finset.sum_add_distrib]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) _).trans ?_
        nlinarith [sq_nonneg
          (‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ)^2 ∧ (n : ℝ)^2 ≤ t+y), V n * phase n‖ -
           ‖∑ n ∈ S.filter (fun n : ℕ => t < (n : ℝ)^2 ∧ (n : ℝ)^2 ≤ t+y), E n * phase n‖)]
    · exact (Eq33RouteD.short_sum_sq_intervalIntegrable S (fun n => V n * phase n) y x (2*x)).const_mul _
    · exact (Eq33RouteD.short_sum_sq_intervalIntegrable S (fun n => E n * phase n) y x (2*x)).const_mul _
  change Q U ≤ _
  refine htri.trans ((add_le_add (mul_le_mul_of_nonneg_left hVbound (by norm_num))
    (mul_le_mul_of_nonneg_left hEbound (by norm_num))).trans_eq ?_)
  ring

/-- Assembly. The exact statement of `lemma32`, from the four leaves above,
with no sorry of its own. -/
theorem lemma32_split (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ B : ℝ, B0 ≤ B →
      ∃ C x0 : ℝ, 0 < C ∧ 2 ≤ x0 ∧ ∀ x y : ℝ, x0 ≤ x → Real.sqrt x ≤ y → y ≤ x →
        ∀ α : ℝ, ∀ q : ℕ, ∀ a : ℤ, IsCoprime a (q : ℤ) →
        Real.log x ^ B ≤ (q : ℝ) → (q : ℝ) ≤ y / Real.log x ^ B →
        |α - (a : ℝ) / (q : ℝ)| < 1 / (q : ℝ) ^ 2 →
        ∀ am bk : ℕ → ℂ, (∀ m : ℕ, m ≠ 0 → ‖am m‖ ≤ (m.divisors.card : ℝ) ^ c) →
        (∀ k : ℕ, k ≠ 0 → ‖bk k‖ ≤ (k.divisors.card : ℝ) ^ c) →
        ∀ M : ℝ, Real.log x ^ B ≤ M → M ≤ y / Real.sqrt x / Real.log x ^ B →
        (∫ t in x..2 * x, ‖∑ m ∈ (Finset.range (⌊2 * M⌋₊ + 1)).filter (fun m : ℕ => M ≤ (m : ℝ) ∧ (m : ℝ) < 2 * M), ∑ k ∈ (Finset.range (⌊Real.sqrt (3 * x)⌋₊ + 1)).filter (fun k : ℕ => t < ((m * k : ℕ) : ℝ) ^ 2 ∧ ((m * k : ℕ) : ℝ) ^ 2 ≤ t + y), am m * bk k * fourier (((m * k) ^ 2 : ℕ) : ℤ) (α : AddCircle (1 : ℝ))‖ ^ 2) ≤ C * y ^ 2 / Real.log x ^ A := by
  obtain ⟨B0, hB0, h⟩ := type_two_energy_aux A c hA hc
  refine ⟨B0, hB0, fun B hB => ?_⟩
  obtain ⟨C, x0, hC, hx0, h⟩ := h B hB
  refine ⟨C, x0, hC, by linarith, ?_⟩
  intro x y hx hyL hyU α q a hcop hqL hqU happ u v hu hv M hML hMU
  have hx4 : 4 ≤ x := hx0.trans hx
  have hxpos : 0 < x := by linarith
  refine le_of_eq_of_le ?_ (h x y hx hyL hyU α q a hcop hqL hqU happ M hML hMU u v hu hv)
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (by linarith)] at ht
  rw [leaf_reindex_double_single x y α M t hxpos hyU ht.1 ht.2 u v]

end LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases

#print axioms LeanLab.KumchevLiu2007.Prep1122KLLemma31Cases.lemma32_split
