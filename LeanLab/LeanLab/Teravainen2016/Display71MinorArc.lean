/-
Teräväinen, Lemma 8.2, page 32 and Section 10.4, pages 40 to 42.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.MajorArcSummation

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace LeanLab.Teravainen2016

/-- The minor arc denominator in display 7.3 stays away from integers
in the term with reciprocal logarithm on page 40. -/
theorem reciprocal_log_semilinear_minor_arc {Q W q L U : ℕ} {a : ℤ} {ξ : ℝ}
    (hW : 0 < W) (hq : 0 < q) (ha : IsCoprime a (q : ℤ))
    (hminor : (W : ℝ) < (q : ℝ) / (q.gcd (Q ^ 2) : ℕ))
    (hnear : |ξ - (Q : ℝ) * W * a / q| ≤ 1 / (2 * (q : ℝ)))
    (hStart : 2 ≤ Q * W * L) :
    ‖∑ n ∈ Ico L U, ((1 / Real.log (Q * W * n : ℕ) : ℝ) : ℂ) * eC (ξ * n)‖ ≤
      (q : ℝ) / Real.log (Q * W * L : ℕ) := by
  have hqReal : (0 : ℝ) < q := by exact_mod_cast hq
  have hgcd : 0 < q.gcd (Q ^ 2) := Nat.gcd_pos_of_pos_left _ hq
  have hqNotDvd : ¬ q ∣ Q * W := by
    intro hdvd
    have hprod : q ∣ Q ^ 2 * W := by
      convert dvd_mul_of_dvd_right hdvd Q using 1
      ring
    have h := Nat.le_of_dvd (Nat.mul_pos hgcd hW)
      (Nat.dvd_gcd_mul_iff_dvd_mul.mpr hprod)
    have hReal : (q : ℝ) ≤ ((q.gcd (Q ^ 2) : ℕ) : ℝ) * W := by exact_mod_cast h
    have hgcdReal : (0 : ℝ) < (q.gcd (Q ^ 2) : ℕ) := by exact_mod_cast hgcd
    exact (not_lt_of_ge ((div_le_iff₀ hgcdReal).mpr (by simpa only [mul_comm] using hReal))) hminor
  let r : ℤ := (Q * W : ℕ)
  let z := round ξ
  have hnum : r * a - z * q ≠ 0 := by
    intro hz
    have hdiv : (q : ℤ) ∣ r * a := ⟨z, by linarith only [hz]⟩
    exact hqNotDvd (Int.natCast_dvd_natCast.mp (ha.symm.dvd_of_dvd_mul_right hdiv))
  have hone : (1 : ℝ) ≤ |((r * a - z * q : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hnum
  have hrat :
      (Q : ℝ) * W * a / q - z = ((r * a - z * q : ℤ) : ℝ) / q := by
    dsimp [r]
    push_cast
    field_simp
  have hfar : (1 : ℝ) / q ≤ |(Q : ℝ) * W * a / q - z| := by
    rw [hrat, abs_div, abs_of_pos hqReal]
    exact div_le_div_of_nonneg_right hone hqReal.le
  have htri :
      |(Q : ℝ) * W * a / q - z| ≤ |ξ - z| + |ξ - (Q : ℝ) * W * a / q| := by
    rw [← abs_sub_comm ((Q : ℝ) * W * a / q) ξ]
    convert abs_add_le ((Q : ℝ) * W * a / q - ξ) (ξ - z) using 1 <;> ring_nf
  have hDist : 1 / (2 * (q : ℝ)) ≤ distInt ξ := by
    have h := hfar.trans htri
    change 1 / (2 * (q : ℝ)) ≤ |ξ - z|
    have hScale : (1 : ℝ) / q = 2 * (1 / (2 * (q : ℝ))) := by ring
    linarith only [h, hnear, hScale]
  have hDistPos := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * (q : ℝ))) hDist
  have hWeighted := reciprocal_log_additive_sum_le (K := Q * W) (b := 0) (L := L) (U := U)
    (by simpa only [Nat.add_zero] using hStart) ξ hDistPos
  simp only [Nat.add_zero] at hWeighted
  have hLog : 0 < Real.log (Q * W * L : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < Q * W * L by omega))
  refine hWeighted.trans ?_
  calc
    _ ≤ (1 / Real.log (Q * W * L : ℕ)) / (1 / (q : ℝ)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      calc
        (1 : ℝ) / q = 2 * (1 / (2 * (q : ℝ))) := by ring
        _ ≤ 2 * distInt ξ := mul_le_mul_of_nonneg_left hDist (by norm_num)
    _ = _ := by simp [div_eq_mul_inv, mul_comm]

/-- The lift from Q to QW loses at most W squared in the reduced
denominator used for the Type II sums on page 42. -/
theorem typeII_reduced_denominator_lower {q Q W : ℕ} (hq : 0 < q) (hW : 0 < W) :
    ((q : ℝ) / (q.gcd (Q ^ 2) : ℕ)) / (W : ℝ) ^ 2 ≤
      (q : ℝ) / (q.gcd ((Q * W) ^ 2) : ℕ) := by
  have hGcd {n : ℕ} : 0 < q.gcd n := Nat.gcd_pos_of_pos_left _ hq
  have hBound : q.gcd ((Q * W) ^ 2) ≤ q.gcd (Q ^ 2) * W ^ 2 := by
    rw [mul_pow]
    calc
      _ ≤ q.gcd (Q ^ 2) * q.gcd (W ^ 2) :=
        Nat.le_of_dvd (Nat.mul_pos hGcd hGcd) (Nat.gcd_mul_right_dvd_mul_gcd _ _ _)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.gcd_le_right q (pow_pos hW _))
  rw [div_div]
  apply div_le_div_of_nonneg_left (Nat.cast_nonneg q) (by exact_mod_cast hGcd)
  exact_mod_cast hBound

/-- The contribution of prime powers to the weighted von Mangoldt sum
in display 10.11 is bounded by the Chebyshev difference. -/
theorem norm_weighted_prime_power_error {T : ℕ} (hT : 1 ≤ T)
    (S : Finset ℕ) (hS : S ⊆ Ioc 0 T) (w : ℕ → ℂ) (hw : ∀ n ∈ S, ‖w n‖ ≤ 1) :
    ‖(∑ n ∈ S, (Λ n : ℂ) * w n) -
      (∑ n ∈ S.filter Nat.Prime, (Real.log (n : ℝ) : ℂ) * w n)‖ ≤
        2 * Real.sqrt T * Real.log T := by
  classical
  have hSplit :
      (∑ n ∈ S, (Λ n : ℂ) * w n) -
        (∑ n ∈ S.filter Nat.Prime, (Real.log (n : ℝ) : ℂ) * w n) =
      ∑ n ∈ S.filter (fun n => ¬ n.Prime), (Λ n : ℂ) * w n := by
    rw [sum_filter, sum_filter, ← sum_sub_distrib]
    refine sum_congr rfl (fun n _ => ?_)
    by_cases hp : n.Prime <;> simp [hp, ArithmeticFunction.vonMangoldt_apply_prime]
  rw [hSplit]
  calc
    _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Prime), ‖(Λ n : ℂ) * w n‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S.filter (fun n => ¬ n.Prime), Λ n := by
      refine sum_le_sum (fun n hn => ?_)
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (hw n (mem_filter.mp hn).1)
    _ ≤ ∑ n ∈ (Ioc 0 T).filter (fun n => ¬ n.Prime), Λ n :=
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hS)
        (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ = Chebyshev.psi (T : ℝ) - Chebyshev.theta (T : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    _ ≤ _ := Chebyshev.psi_sub_theta_le (by exact_mod_cast hT)

/-- Bounds for von Mangoldt sums on all interval prefixes give a bound
for the corresponding prime sum after removing the logarithm. -/
theorem norm_prime_sum_of_vonMangoldt_prefix {L U : ℕ} (hL : 2 ≤ L) (hLU : L ≤ U)
    (S : Finset ℕ) (w : ℕ → ℂ) (hw : ∀ n ∈ S, ‖w n‖ ≤ 1) (Δ : ℝ)
    (hPrefix : ∀ t : ℕ, L ≤ t → t ≤ U →
      ‖∑ n ∈ (Ico L t).filter (· ∈ S), (Λ n : ℂ) * w n‖ ≤ Δ) :
    ‖∑ n ∈ (Ico L U).filter (fun n => n ∈ S ∧ n.Prime), w n‖ ≤
      (Δ + 2 * Real.sqrt U * Real.log U) / Real.log L := by
  classical
  let N := U - L
  let g (j : ℕ) := 1 / Real.log (L + j : ℕ)
  let c (j : ℕ) := if L + j ∈ S ∧ (L + j).Prime then
    (Real.log (L + j : ℕ) : ℂ) * w (L + j) else 0
  let G (k : ℕ) := ∑ j ∈ range k, c j
  let B := Δ + 2 * Real.sqrt U * Real.log U
  have hLog (j : ℕ) : 0 < Real.log (L + j : ℕ) :=
    Real.log_pos (by exact_mod_cast (show 1 < L + j by omega))
  have hg0 (j : ℕ) : 0 ≤ g j := one_div_nonneg.mpr (hLog j).le
  have hgMono : Antitone g := by
    intro i j hij
    exact one_div_le_one_div_of_le (hLog i) (Real.log_le_log
      (by exact_mod_cast (show 0 < L + i by omega)) (by exact_mod_cast (Nat.add_le_add_left hij L)))
  have hSumPrefix (k : ℕ) (hk : k ≤ N) : ‖G k‖ ≤ B := by
    let T := (Ico L (L + k)).filter (· ∈ S)
    have hkU : L + k ≤ U := by dsimp [N] at hk; omega
    have hT : T ⊆ Ioc 0 U := by
      intro n hn
      obtain ⟨hnL, hnU⟩ := mem_Ico.mp (mem_filter.mp hn).1
      exact mem_Ioc.mpr ⟨by omega, (Nat.le_of_lt hnU).trans hkU⟩
    have hΨ := hPrefix (L + k) (Nat.le_add_right L k) hkU
    have hError := norm_weighted_prime_power_error (T := U) (by omega) T hT w
      (fun n hn => hw n (mem_filter.mp hn).2)
    have hEq : (∑ n ∈ T.filter Nat.Prime, (Real.log (n : ℝ) : ℂ) * w n) = G k := by
      dsimp only [T, G, c]
      rw [filter_filter, sum_filter, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [← hEq]
    exact (norm_le_norm_add_norm_sub (∑ n ∈ T, (Λ n : ℂ) * w n) _).trans (add_le_add hΨ hError)
  have hEq :
      (∑ n ∈ (Ico L U).filter (fun n => n ∈ S ∧ n.Prime), w n) =
        ∑ j ∈ range N, (g j : ℂ) * c j := by
    rw [sum_filter, sum_Ico_eq_sum_range]
    refine sum_congr rfl (fun j _ => ?_)
    dsimp only [c]
    split
    · have hgj : (g j : ℂ) * (Real.log (L + j : ℕ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul]
        dsimp only [g]
        rw [one_div, inv_mul_cancel₀ (hLog j).ne', Complex.ofReal_one]
      rw [← mul_assoc, hgj, one_mul]
    · simp
  have hParts := Finset.sum_range_by_parts (fun j => (g j : ℂ)) c N
  simp only [smul_eq_mul] at hParts
  rw [hEq, hParts]
  change ‖(g (N - 1) : ℂ) * G N -
    ∑ j ∈ range (N - 1), ((g (j + 1) : ℂ) - g j) * G (j + 1)‖ ≤ _
  calc
    _ ≤ ‖(g (N - 1) : ℂ) * G N‖ +
        ∑ j ∈ range (N - 1), ‖((g (j + 1) : ℂ) - g j) * G (j + 1)‖ :=
      (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ g (N - 1) * B + ∑ j ∈ range (N - 1), (g j - g (j + 1)) * B := by
      apply add_le_add
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hg0 _)]
        exact mul_le_mul_of_nonneg_left (hSumPrefix N le_rfl) (hg0 _)
      · refine sum_le_sum (fun j hj => ?_)
        have hjN : j + 1 ≤ N := by have := mem_range.mp hj; omega
        have hgj : g (j + 1) ≤ g j := hgMono (Nat.le_succ j)
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr hgj), neg_sub]
        exact mul_le_mul_of_nonneg_left (hSumPrefix _ hjN) (sub_nonneg.mpr hgj)
    _ = _ := by
      rw [← sum_mul]
      have htel : (∑ j ∈ range (N - 1), (g j - g (j + 1))) = g 0 - g (N - 1) := by
        simp_rw [← neg_sub (g (_ + 1)) (g _), sum_neg_distrib, range_eq_Ico,
          sum_Ico_sub g (Nat.zero_le _), neg_sub]
      rw [htel]
      dsimp only [g, B]
      rw [Nat.add_zero]
      ring

/-- Solubility of the simultaneous residue conditions after squaring the
Type II sum. The two inner variables are congruent modulo the common
modulus times the greatest common divisor of the two secondary moduli. -/
theorem typeII_pair_congruences {D r s c c' n₁ n₂ : ℤ}
    (hDr : IsCoprime D r) (hDs : IsCoprime D s)
    (hc : IsCoprime c D) (hcr : IsCoprime c' r) (hcs : IsCoprime c' s) :
    (∃ m : ℤ, m * n₁ ≡ c [ZMOD D] ∧ m * n₂ ≡ c [ZMOD D] ∧
      m * n₁ ≡ c' [ZMOD r] ∧ m * n₂ ≡ c' [ZMOD s]) ↔
    IsCoprime n₁ (D * r) ∧ IsCoprime n₂ (D * s) ∧
      n₁ ≡ n₂ [ZMOD D * (Int.gcd r s : ℤ)] := by
  have coprime_of_residue {a b d : ℤ} (h : a ≡ b [ZMOD d])
      (hb : IsCoprime b d) : IsCoprime a d := by
    obtain ⟨k, hk⟩ := h.symm.dvd
    rw [show a = b + k * d by linear_combination hk]
    exact hb.add_mul_right_left _
  have coprime_of_divisor {a d e : ℤ} (h : e ∣ d) (ha : IsCoprime a d) :
      IsCoprime a e := by
    obtain ⟨k, hk⟩ := h
    rw [hk] at ha
    exact ha.of_mul_right_left
  have cancel_product {a b m d : ℤ} (h : m * a ≡ m * b [ZMOD d])
      (hm : IsCoprime m d) : a ≡ b [ZMOD d] := by
    apply Int.modEq_of_dvd
    have hd := h.dvd
    rw [← mul_sub] at hd
    exact hm.symm.dvd_of_dvd_mul_left hd
  have choose_preimage {a b d : ℤ} (h : IsCoprime a d) :
      ∃ m, m * a ≡ b [ZMOD d] := by
    obtain ⟨u, v, huv⟩ := h
    exact ⟨b * u, Int.modEq_of_dvd ⟨b * v, by linear_combination -b * huv⟩⟩
  let g : ℤ := Int.gcd r s
  have hgR : g ∣ r := Int.gcd_dvd_left _ _
  have hgS : g ∣ s := Int.gcd_dvd_right _ _
  have hDg : IsCoprime D g := coprime_of_divisor hgR hDr
  constructor
  · rintro ⟨m, h₁D, h₂D, h₁r, h₂s⟩
    have h₁ := coprime_of_residue h₁D hc
    have h₂ := coprime_of_residue h₂D hc
    have h₁' := coprime_of_residue h₁r hcr
    have h₂' := coprime_of_residue h₂s hcs
    have hD := cancel_product (h₁D.trans h₂D.symm) h₁.of_mul_left_left
    have hG := cancel_product ((h₁r.of_dvd hgR).trans (h₂s.of_dvd hgS).symm)
      (coprime_of_divisor hgR h₁'.of_mul_left_left)
    exact ⟨h₁.of_mul_left_right.mul_right h₁'.of_mul_left_right,
      h₂.of_mul_left_right.mul_right h₂'.of_mul_left_right,
      Int.modEq_of_dvd (hDg.mul_dvd hD.dvd hG.dvd)⟩
  · rintro ⟨h₁, h₂, hz⟩
    change n₁ ≡ n₂ [ZMOD D * g] at hz
    have hD := Int.ModEq.of_mul_right g hz
    have hG := Int.ModEq.of_mul_left D hz
    obtain ⟨mD, hmD⟩ := choose_preimage h₁.of_mul_right_left (b := c)
    obtain ⟨mr, hmr⟩ := choose_preimage h₁.of_mul_right_right (b := c')
    obtain ⟨ms, hms⟩ := choose_preimage h₂.of_mul_right_right (b := c')
    have hcompat : mr ≡ ms [ZMOD g] := by
      have hh : n₁ * mr ≡ n₁ * ms [ZMOD g] := by
        simpa only [mul_comm n₁] using
          ((hmr.of_dvd hgR).trans (hms.of_dvd hgS).symm).trans (hG.symm.mul_left ms)
      exact cancel_product hh (coprime_of_divisor hgR h₁.of_mul_right_right)
    obtain ⟨k, hk⟩ := hcompat.dvd
    let mrs := mr + r * Int.gcdA r s * k
    have hmr' : mrs ≡ mr [ZMOD r] :=
      Int.modEq_of_dvd ⟨- Int.gcdA r s * k, by dsimp [mrs]; ring⟩
    have hms' : mrs ≡ ms [ZMOD s] := by
      refine Int.modEq_of_dvd ⟨Int.gcdB r s * k, ?_⟩
      have hgEq : g = r * Int.gcdA r s + s * Int.gcdB r s := Int.gcd_eq_gcd_ab _ _
      dsimp [mrs]
      linear_combination hk + k * hgEq
    obtain ⟨m, hm, hmrs⟩ := crt2 (hDr.mul_right hDs) mD mrs
    have hmr'' := (Int.ModEq.of_mul_right s hmrs).trans hmr'
    have hms'' := (Int.ModEq.of_mul_left r hmrs).trans hms'
    refine ⟨m, (hm.mul_right n₁).trans hmD, ?_,
      (hmr''.mul_right n₁).trans hmr, (hms''.mul_right n₂).trans hms⟩
    exact (hD.symm.mul_left m).trans ((hm.mul_right n₁).trans hmD)


/-- Once one solution of the Type II residue conditions is fixed, all
solutions form a single class modulo the common modulus times the least
common multiple of the secondary moduli. -/
theorem typeII_pair_solution_class {D r s c c' n₁ n₂ m₀ m : ℤ}
    (hDr : IsCoprime D r) (hDs : IsCoprime D s)
    (hc : IsCoprime c D) (hcr : IsCoprime c' r) (hcs : IsCoprime c' s)
    (hm₀ : m₀ * n₁ ≡ c [ZMOD D] ∧ m₀ * n₂ ≡ c [ZMOD D] ∧
      m₀ * n₁ ≡ c' [ZMOD r] ∧ m₀ * n₂ ≡ c' [ZMOD s]) :
    (m * n₁ ≡ c [ZMOD D] ∧ m * n₂ ≡ c [ZMOD D] ∧
      m * n₁ ≡ c' [ZMOD r] ∧ m * n₂ ≡ c' [ZMOD s]) ↔
      m ≡ m₀ [ZMOD D * (Int.lcm r s : ℤ)] := by
  obtain ⟨h₁, h₂, -⟩ := (typeII_pair_congruences hDr hDs hc hcr hcs).mp ⟨m₀, hm₀⟩
  have hlcm : (Int.lcm r s : ℤ) ∣ r * s :=
    Int.coe_lcm_dvd_iff.mpr ⟨dvd_mul_right _ _, dvd_mul_left _ _⟩
  have hD : IsCoprime D (Int.lcm r s : ℤ) := by
    obtain ⟨k, hk⟩ := hlcm
    have h := hDr.mul_right hDs
    rw [hk] at h
    exact h.of_mul_right_left
  have cancel {n t : ℤ} (hn : IsCoprime n t) (h : m * n ≡ m₀ * n [ZMOD t]) :
      m ≡ m₀ [ZMOD t] := by
    have hd := h.dvd
    rw [← sub_mul] at hd
    exact Int.modEq_of_dvd (hn.symm.dvd_of_dvd_mul_right hd)
  constructor
  · rintro ⟨hmD, -, hmr, hms⟩
    have hd := cancel h₁.of_mul_right_left (hmD.trans hm₀.1.symm)
    have hr := cancel h₁.of_mul_right_right (hmr.trans hm₀.2.2.1.symm)
    have hs := cancel h₂.of_mul_right_right (hms.trans hm₀.2.2.2.symm)
    have hl := Int.modEq_and_modEq_iff_modEq_lcm.mp ⟨hr, hs⟩
    exact Int.modEq_of_dvd (hD.mul_dvd hd.dvd hl.dvd)
  · intro h
    have ht := Int.ModEq.of_mul_right (Int.lcm r s) h
    obtain ⟨hr, hs⟩ := Int.modEq_and_modEq_iff_modEq_lcm.mpr (Int.ModEq.of_mul_left D h)
    exact ⟨(ht.mul_right n₁).trans hm₀.1, (ht.mul_right n₂).trans hm₀.2.1,
      (hr.mul_right n₁).trans hm₀.2.2.1, (hs.mul_right n₂).trans hm₀.2.2.2⟩

#print axioms typeII_pair_solution_class
#print axioms typeII_pair_congruences
#print axioms reciprocal_log_semilinear_minor_arc
#print axioms typeII_reduced_denominator_lower
#print axioms norm_weighted_prime_power_error
#print axioms norm_prime_sum_of_vonMangoldt_prefix

end LeanLab.Teravainen2016
