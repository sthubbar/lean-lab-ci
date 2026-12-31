/-
Teräväinen, arXiv:1611.08585v2, display 7.3, Lemma 9.1 and Section 10.5.
AI wrote the Lean code. Goldbach is open.
-/
import LeanLab.Teravainen2016.LinearMajorArcResidue
import LeanLab.Teravainen2016.P06Hypotheses
import LeanLab.Teravainen2016.LinearFactorization
import LeanLab.Teravainen2016.Display71MinorArc

open Finset
open scoped Classical

namespace LeanLab.Teravainen2016.P06

/-- Lemma 9.1 on the actual moduli in the linear prime leaf. -/
theorem linArcModuli_factorization {K : ℤ} {X d : ℕ} {θ ε D : ℝ}
    (hX : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1 / 30) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hD : (X : ℝ) ^ ((1 : ℝ) / 5) ≤ D)
    (hD' : D ≤ (X : ℝ) ^ ((1 - 4 * θ) / 2 - ε))
    (hd : d ∈ linArcModuli K X ((1 - 4 * θ) / 2 - ε)) :
    ∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ d = d₁ * d₂ ∧ d₁.Coprime d₂ ∧
      IsCoprime (d₁ : ℤ) K ∧ IsCoprime (d₂ : ℤ) K ∧
      (d₁ : ℝ) ≤ D ∧ (d₁ : ℝ) * (d₂ : ℝ) ^ 2 ≤ (X : ℝ) ^ (1 - 4 * θ - 2 * ε ^ 2) / D ∧
      ((X : ℝ) ^ ((1 : ℝ) / 10) ≤ (d₁ : ℝ) ∨ d₂ = 1) := by
  obtain ⟨_, ⟨_, ps, hprod, horder, hp, hprefix⟩, hK⟩ := mem_filter.mp hd
  have hpr (p : ℕ) (h : p ∈ ps) := (hp p h).1
  have hodd (k : ℕ) (hk : 2 * k < ps.length) :
      ((ps.take (2 * k)).prod : ℝ) * (ps[2 * k] : ℝ) ^ 3 ≤
        (X : ℝ) ^ ((1 - 4 * θ) / 2 - ε) := by
    have hindex : 2 * (k + 1) - 2 = 2 * k := by omega
    have h := hprefix (k + 1) (by omega) (by omega)
    rwa [hindex, List.getD_eq_getElem ps 1 hk] at h
  obtain ⟨d₁, d₂, h₁, h₂, hprod', h₁D, h₁₂D, hlarge⟩ :=
    upper_linear_factorization X θ ε D (by exact_mod_cast hX) hθ hθ' hε hε' hD hD'
      ps horder hpr hodd
  have hdprod := hprod.symm.trans hprod'
  have hsq : Squarefree d := by
    have hnodup : ps.Nodup := horder.imp (fun h => ne_of_gt h)
    have heq : (∏ p ∈ ps.toFinset, p) = d := by
      simpa using (List.prod_toFinset id hnodup).trans (by simpa using hprod)
    rw [← heq]
    refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
    · intro p hp' q hq' hpq
      exact Nat.coprime_iff_isRelPrime.mp
        ((Nat.coprime_primes (hpr p (List.mem_toFinset.mp hp')) (hpr q (List.mem_toFinset.mp hq'))).2 hpq)
    · exact fun p hp' => (hpr p (List.mem_toFinset.mp hp')).squarefree
  rw [hdprod, Nat.cast_mul] at hK
  exact ⟨d₁, d₂, h₁, h₂, hdprod, Nat.coprime_of_squarefree_mul (hdprod ▸ hsq),
    hK.of_mul_left_left, hK.of_mul_left_right, h₁D, h₁₂D, hlarge⟩

/-- Select the factors for the two linear Type II ranges of Section 10.5. -/
theorem linArcModuli_typeII_factors {K : ℤ} {X d : ℕ} {ε M : ℝ}
    (hX : 1 ≤ X) (hε : 0 < ε) (hε' : ε ≤ 1 / 100)
    (hMlo : (X : ℝ) ^ ((1 : ℝ) / 2) ≤ M) (hMhi : M ≤ (X : ℝ) ^ ((3 : ℝ) / 4))
    (hd : d ∈ linArcModuli K X (1 / 2 - 10 * ε)) :
    ∃ d₁ d₂ : ℕ, 0 < d₁ ∧ 0 < d₂ ∧ d = d₁ * d₂ ∧ d₁.Coprime d₂ ∧
      IsCoprime (d₁ : ℤ) K ∧ IsCoprime (d₂ : ℤ) K ∧
      (d₁ : ℝ) ≤ (X : ℝ) ^ (1 - ε ^ 2) / M ∧
      (d₁ : ℝ) * (d₂ : ℝ) ^ 2 ≤ M * (X : ℝ) ^ (-ε ^ 2) ∧
      ((X : ℝ) ^ ((1 : ℝ) / 10) ≤ (d₁ : ℝ) ∨ d₂ = 1) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx₀ := zero_lt_one.trans_le hx
  have hm : 0 < M := (Real.rpow_pos_of_pos hx₀ _).trans_le hMlo
  have heSq : ε ^ 2 ≤ ε := by nlinarith only [hε', hε, mul_nonneg hε.le (show 0 ≤ 1 - ε by linarith)]
  let D := (X : ℝ) ^ (1 - ε ^ 2) / M
  by_cases hD : D ≤ (X : ℝ) ^ (1 / 2 - 10 * ε)
  · have hl : (X : ℝ) ^ ((1 : ℝ) / 5) ≤ D := by
      apply (le_div_iff₀ hm).mpr
      calc
        _ ≤ (X : ℝ) ^ ((1 : ℝ) / 5) * (X : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hMhi (by positivity)
        _ = (X : ℝ) ^ ((1 : ℝ) / 5 + 3 / 4) := (Real.rpow_add hx₀ _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
    have hd' : d ∈ linArcModuli K X ((1 - 4 * (0 : ℝ)) / 2 - 10 * ε) := by
      simpa using hd
    obtain ⟨d₁, d₂, h₁, h₂, he, hp, h₁K, h₂K, h₁D, h₁₂D, hlarge⟩ :=
      linArcModuli_factorization hX (by norm_num : (0 : ℝ) ≤ 0) (by norm_num)
        (show 0 < 10 * ε by positivity) (show 10 * ε ≤ 1 by linarith)
        hl (by simpa using hD) hd'
    refine ⟨d₁, d₂, h₁, h₂, he, hp, h₁K, h₂K, h₁D, h₁₂D.trans ?_, hlarge⟩
    have hD₀ : 0 < D := by dsimp [D]; positivity
    rw [div_le_iff₀ hD₀]
    calc
      _ ≤ (X : ℝ) ^ ((1 - ε ^ 2) + (-ε ^ 2)) := by
        apply Real.rpow_le_rpow_of_exponent_le hx
        nlinarith only [sq_nonneg ε]
      _ = M * (X : ℝ) ^ (-ε ^ 2) * D := by
        rw [Real.rpow_add hx₀]
        dsimp [D]
        field_simp
  · obtain ⟨_, ⟨hdhi, ps, hprod, _, hprime, _⟩, hcop⟩ := mem_filter.mp hd
    have hd₀ : 0 < d := hprod ▸ List.prod_pos (fun p hp => (hprime p hp).1.pos)
    refine ⟨d, 1, hd₀, by omega, by simp, Nat.coprime_one_right _, hcop, isCoprime_one_left,
      hdhi.trans (le_of_not_ge hD), ?_, Or.inr rfl⟩
    simp only [Nat.cast_one, one_pow, mul_one]
    calc
      (d : ℝ) ≤ (X : ℝ) ^ (1 / 2 - 10 * ε) := hdhi
      _ ≤ (X : ℝ) ^ (1 / 2 - ε ^ 2) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ = (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ (-ε ^ 2) := by rw [← Real.rpow_add hx₀]; congr 1
      _ ≤ _ := mul_le_mul_of_nonneg_right hMlo (by positivity)

/-- Convert the adapted frequency to the scale and denominator in the linear Type II step. -/
theorem phaseLinMinor_adapted_approx {W : ℤ} {N Q X A B : ℕ} {α : ℝ}
    (hW : 0 < W) (hX : 0 < X) (hQX : Q * X ≤ N) (hN : 0 < N)
    (hfreq : FreqAdapted false α W N A B Q) :
    ∃ a : ℤ, ∃ q : ℕ, 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
      (q : ℝ) ≤ N / Real.log N ^ (100 * B) ∧
      |-(Q : ℝ) * α - ((Q : ℝ) * W) * a / q| ≤
        (W : ℝ) * Real.log N ^ (100 * B) / ((q : ℝ) * X) ∧
      Real.log N ^ A / (W : ℝ) ^ 2 ≤
        (q : ℝ) / (q.gcd ((Q * W.natAbs) ^ 2) : ℝ) := by
  obtain ⟨a, q, ε, he, hcop, hq, hqN, hε, hminor⟩ := hfreq
  simp only [Bool.false_eq_true, ite_false] at hminor
  have hWn : 0 < W.natAbs := Int.natAbs_pos.mpr hW.ne'
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hXR : (0 : ℝ) < X := by exact_mod_cast hX
  have hlog : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  refine ⟨-a, q, hq, (IsCoprime.neg_left_iff a (q : ℤ)).mpr hcop, hqN, ?_, ?_⟩
  · have hphase : -(Q : ℝ) * α - ((Q : ℝ) * W) * ((-a : ℤ) : ℝ) / q = -(Q : ℝ) * ε := by
      rw [he, Int.cast_neg]
      ring
    rw [hphase, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg Q)]
    have hε' : |ε| ≤ Real.log N ^ (100 * B) * (W : ℝ) / ((q : ℝ) * N) := by
      simpa only [Nat.cast_mul] using hε
    refine (mul_le_mul_of_nonneg_left hε' (Nat.cast_nonneg Q)).trans ?_
    have hQXR : (Q : ℝ) * (X : ℝ) ≤ N := by exact_mod_cast hQX
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hQXR (pow_nonneg hlog (100 * B))]
  · have hcast : (W.natAbs : ℝ) = W := by
      simpa only [Int.cast_natCast] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.natAbs_of_nonneg hW.le)
    rw [← hcast]
    exact (div_le_div_of_nonneg_right hminor (by positivity)).trans
      (typeII_reduced_denominator_lower hq hWn)


/-- Outside the tight rational-approximation range of Lemma 8.2,
the additive phase can be replaced by the rational phase with the error from page 42. -/
theorem typeII_rational_phase_or_perturbation {K X L : ℝ} (hK : 0 < K) (hX : 0 < X)
    (hL : 0 ≤ L) {q : ℕ} (hq : 0 < q) (a : ℤ) (ξ : ℝ)
    (hApprox : |ξ - (a : ℝ) / q| ≤ L / ((q : ℝ) * X)) :
    |ξ - (a : ℝ) / q| ≤ 1 / (K * (q : ℝ)) ^ 2 ∨
      ∀ z : ℝ, 0 ≤ z → z ≤ 3 * K * X →
        ‖eC (ξ * z) - eC ((a : ℝ) / q * z)‖ ≤ 6 * Real.pi * K ^ 3 * L ^ 2 / X := by
  by_cases htight : |ξ - (a : ℝ) / q| ≤ 1 / (K * (q : ℝ)) ^ 2
  · exact Or.inl htight
  refine Or.inr fun z hz hzu => ?_
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hbad := (div_lt_div_iff₀ (by positivity : 0 < (K * (q : ℝ)) ^ 2)
    (mul_pos hq' hX)).mp ((lt_of_not_ge htight).trans_le hApprox)
  have hscale : X ≤ K ^ 2 * (q : ℝ) * L := by
    apply le_of_mul_le_mul_right _ hq'
    nlinarith only [hbad]
  have hrecip : 1 / (q : ℝ) ≤ K ^ 2 * L / X := by
    apply (div_le_div_iff₀ hq' hX).mpr
    calc
      1 * X = X := one_mul _
      _ ≤ K ^ 2 * (q : ℝ) * L := hscale
      _ = _ := by ring
  let f := ξ - (a : ℝ) / q
  have hphase : eC (ξ * z) - eC ((a : ℝ) / q * z) =
      eC ((a : ℝ) / q * z) * (eC (f * z) - 1) := by
    rw [mul_sub, mul_one, ← efs_eC_add]
    congr 1
    apply congrArg eC
    dsimp only [f]
    ring
  have hexp : eC (f * z) =
      Complex.exp (Complex.I * (↑(2 * Real.pi * (f * z)) : ℂ)) := by
    unfold eC
    apply congrArg Complex.exp
    push_cast
    ring
  rw [hphase, norm_mul, eC_norm, one_mul, hexp]
  calc
    _ ≤ |2 * Real.pi * (f * z)| := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * (|f| * z) := by
      rw [abs_mul, abs_mul f, abs_of_nonneg hz, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    _ ≤ 2 * Real.pi * (L / ((q : ℝ) * X) * (3 * K * X)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hApprox hzu hz (by positivity)) (by positivity)
    _ = 6 * Real.pi * K * L * (1 / (q : ℝ)) := by field_simp; ring
    _ ≤ 6 * Real.pi * K * L * (K ^ 2 * L / X) :=
      mul_le_mul_of_nonneg_left hrecip (by positivity)
    _ = _ := by ring

/-- The adapted frequency supplies the same numerator and denominator in both alternatives. -/
theorem phaseLinMinor_typeII_approx {W : ℤ} {N Q X A B : ℕ} {α : ℝ}
    (hW : 0 < W) (hQ : 1 ≤ Q) (hX : 0 < X) (hQX : Q * X ≤ N) (hN : 0 < N)
    (hfreq : FreqAdapted false α W N A B Q) :
    let K : ℝ := (Q : ℝ) * W
    let L : ℝ := Real.log N ^ (100 * B)
    ∃ a : ℤ, ∃ q : ℕ, 1 ≤ q ∧ IsCoprime a (q : ℤ) ∧
      (q : ℝ) ≤ N / L ∧
      Real.log N ^ A / (W : ℝ) ^ 2 ≤ (q : ℝ) / (q.gcd ((Q * W.natAbs) ^ 2) : ℝ) ∧
      (|-(α / (W : ℝ)) - (a : ℝ) / q| ≤ 1 / (K * (q : ℝ)) ^ 2 ∨
        ∀ z : ℝ, 0 ≤ z → z ≤ 3 * K * X →
          ‖eC (-(α / (W : ℝ)) * z) - eC ((a : ℝ) / q * z)‖ ≤
            6 * Real.pi * K ^ 3 * L ^ 2 / X) := by
  intro K L
  obtain ⟨a, q, hq, hcop, hqN, hξ, hminor⟩ := phaseLinMinor_adapted_approx hW hX hQX hN hfreq
  have hWr : (0 : ℝ) < W := by exact_mod_cast hW
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQpos := zero_lt_one.trans_le hQr
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hK : 0 < K := mul_pos hQpos hWr
  have hL : 0 ≤ L := pow_nonneg (Real.log_nonneg (by exact_mod_cast hN)) _
  have hWK : (W : ℝ) ≤ K := by
    exact le_mul_of_one_le_left hWr.le hQr
  have heq : |-(α / (W : ℝ)) - (a : ℝ) / q| =
      |-(Q : ℝ) * α - K * a / q| / K := by
    calc
      _ = |(-(Q : ℝ) * α - K * a / q) / K| := by
        apply congrArg abs
        dsimp only [K]
        field_simp
      _ = _ := by rw [abs_div, abs_of_pos hK]
  refine ⟨a, q, hq, hcop, hqN, hminor, typeII_rational_phase_or_perturbation hK hXr hL hq a
    (-(α / (W : ℝ))) ?_⟩
  rw [heq]
  refine (div_le_div_of_nonneg_right hξ hK.le).trans ?_
  change (W : ℝ) * L / ((q : ℝ) * X) / K ≤ L / ((q : ℝ) * X)
  rw [div_div]
  calc
    _ ≤ K * L / ((q : ℝ) * X * K) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hWK hL) (by positivity)
    _ = _ := by field_simp


/-- The larger factor of a product in display 10.13 fits the Type II size range. -/
theorem linArcPrime_larger_factor_bounds {K X N k r σ : ℝ}
    (hK : 1 ≤ K) (hX : 1 ≤ X) (hr : 0 ≤ r) (hN : K * X ≤ N)
    (hkl : X ^ (1 / σ) ≤ k) (hku : k ≤ X ^ (1 - 1 / σ))
    (hprod₁ : N ≤ k * r) (hprod₂ : k * r ≤ 3 * K * X)
    (hScale : 3 ^ (4 : ℕ) * K ≤ X ^ (4 / σ - 1)) :
    N ^ ((1 : ℝ) / 2) ≤ max k r ∧ max k r ≤ N ^ ((3 : ℝ) / 4) := by
  have hXpos : 0 < X := zero_lt_one.trans_le hX
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  have hNpos : 0 < N := (mul_pos hKpos hXpos).trans_le hN
  have hkpos : 0 < k := (Real.rpow_pos_of_pos hXpos _).trans_le hkl
  have hmax : 0 ≤ max k r := hkpos.le.trans (le_max_left _ _)
  constructor
  · rw [← Real.sqrt_eq_rpow]
    have hsq : N ≤ (max k r) ^ 2 := hprod₁.trans <| by
      rw [pow_two]
      exact mul_le_mul (le_max_left _ _) (le_max_right _ _) hr hmax
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hmax)
  have hB : max k r ≤ 3 * K * X ^ (1 - 1 / σ) := by
    apply max_le
    · refine hku.trans ?_
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    · apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hXpos (1 / σ))
      calc
        _ ≤ k * r := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hkl hr
        _ ≤ 3 * K * X := hprod₂
        _ = _ := by
          rw [mul_assoc (3 * K) (X ^ (1 - 1 / σ)), ← Real.rpow_add hXpos, sub_add_cancel, Real.rpow_one]
  refine hB.trans (le_of_pow_le_pow_left₀ (by decide : (4 : ℕ) ≠ 0) (by positivity) ?_)
  have hp : (X ^ (1 - 1 / σ)) ^ (4 : ℕ) = X ^ (4 - 4 / σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    congr 1
    push_cast
    ring
  calc
    _ = (3 ^ (4 : ℕ) * K) * (K ^ 3 * X ^ (4 - 4 / σ)) := by
      rw [mul_pow, mul_pow, hp]
      ring
    _ ≤ X ^ (4 / σ - 1) * (K ^ 3 * X ^ (4 - 4 / σ)) :=
      mul_le_mul_of_nonneg_right hScale (by positivity)
    _ = (K * X) ^ 3 := by
      rw [mul_left_comm, ← Real.rpow_add hXpos,
        show 4 / σ - 1 + (4 - 4 / σ) = ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, mul_pow]
    _ ≤ N ^ 3 := pow_le_pow_left₀ (by positivity) hN _
    _ = _ := by
      rw [← Real.rpow_natCast (x := N ^ ((3 : ℝ) / 4)) (n := 4), ← Real.rpow_mul hNpos.le,
        show (3 : ℝ) / 4 * (4 : ℕ) = (3 : ℕ) by norm_num, Real.rpow_natCast]

/-- The exact shifted product window lies in the inclusive range of Lemma 8.2. -/
theorem linArcPrime_shifted_interval {K b z : ℤ} {X : ℕ}
    (hK : 0 < K) (hb : 1 ≤ b) (hX : 0 < X) :
    let L := K * (X : ℤ) + b - 1
    let U := K * (2 * (X : ℤ)) + b - 2
    1 ≤ L ∧ L ≤ U ∧ U ≤ 2 * L ∧
      (L ≤ z ∧ z < K * (2 * (X : ℤ)) + b - 1 ↔ L ≤ z ∧ z ≤ U) := by
  dsimp only
  have hp : 0 < K * (X : ℤ) := mul_pos hK (by exact_mod_cast hX)
  rw [show K * (2 * (X : ℤ)) = 2 * (K * (X : ℤ)) by ring]
  omega

/-- After dividing out the common factor, one residue works for every second sieve modulus. -/
theorem linArcPrime_fixed_second_residue (δ : ℤ) (S : Finset ℕ)
    (hpos : ∀ d ∈ S, 0 < d) (hcop : ∀ d ∈ S, IsCoprime δ (d : ℤ)) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ d ∈ S, IsCoprime c (d : ℤ) ∧ ∀ n : ℤ,
      (δ * n ≡ -1 [ZMOD (d : ℤ)]) ↔ n ≡ c [ZMOD (d : ℤ)] := by
  let P : ℤ := ∏ d ∈ S, (d : ℤ)
  have hP : 0 < P := prod_pos (fun d hd => by exact_mod_cast hpos d hd)
  obtain ⟨u, w, hw⟩ : IsCoprime δ P := IsCoprime.prod_right hcop
  let k : ℤ := (u.natAbs : ℤ) + 1
  let c := P * k - u
  have hcn : 0 < c := by
    have hk : 0 ≤ k := by positivity
    have hu : u ≤ (u.natAbs : ℤ) := Int.le_natAbs
    have ht := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ P by omega) hk
    dsimp only [c, k] at ⊢
    linarith only [ht, hu]
  have hPmod : δ * c ≡ -1 [ZMOD P] := by
    apply Int.modEq_of_dvd
    refine ⟨-(δ * k) - w, ?_⟩
    dsimp only [c]
    linear_combination hw
  refine ⟨c, hcn.ne', fun d hd => ?_⟩
  have hdP : (d : ℤ) ∣ P := dvd_prod_of_mem (fun d : ℕ => (d : ℤ)) hd
  have hmod := Int.ModEq.of_dvd hdP hPmod
  obtain ⟨r, hr⟩ := hmod.dvd
  refine ⟨⟨-δ, -r, by linear_combination hr⟩, fun n => ?_⟩
  have hcancel : (δ * n ≡ δ * c [ZMOD (d : ℤ)]) ↔ n ≡ c [ZMOD (d : ℤ)] := by
    rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, ← mul_sub, mul_comm δ]
    exact (hcop d hd).symm.dvd_mul_right_iff
  exact ⟨fun hn => hcancel.mp (hn.trans hmod.symm), fun hn => (hcancel.mpr hn).trans hmod⟩

/-- Write the product residue conditions in the form used by Lemma 8.2. -/
theorem linArcPrime_reduced_sieve_classes {K b : ℤ} (hK : 0 < K) (S : Finset ℕ)
    (hpos : ∀ d ∈ S, 0 < d) (hcop : ∀ d ∈ S, IsCoprime (d : ℤ) K) :
    let δ : ℤ := Int.gcd (b - 1) K
    ∃ c₂ : ℤ, c₂ ≠ 0 ∧ ∀ (d₁ d₂ : ℕ), d₂ ∈ S →
      IsCoprime (d₁ : ℤ) K → IsCoprime (d₁ : ℤ) (d₂ : ℤ) →
      ∃ c₁ : ℤ, IsCoprime c₁ ((K / δ) * (d₁ : ℤ)) ∧
        IsCoprime (d₂ : ℤ) (c₂ * (d₁ : ℤ) * (K / δ)) ∧ ∀ z : ℤ,
          (δ * z ≡ b - 1 [ZMOD K] ∧ δ * z ≡ -1 [ZMOD (d₁ : ℤ) * (d₂ : ℤ)]) ↔
          (z ≡ c₁ [ZMOD (K / δ) * (d₁ : ℤ)] ∧ z ≡ c₂ [ZMOD (d₂ : ℤ)]) := by
  let δ : ℤ := Int.gcd (b - 1) K
  have hδK : δ ∣ K := Int.gcd_dvd_right _ _
  have hquo : K / δ ∣ K := ⟨δ, (Int.ediv_mul_cancel hδK).symm⟩
  obtain ⟨c₂, hc₂, hc₂all⟩ := linArcPrime_fixed_second_residue δ S hpos
    (fun d hd => ((hcop d hd).of_isCoprime_of_dvd_right hδK).symm)
  refine ⟨c₂, hc₂, fun d₁ d₂ hd₂ h₁K h₁₂ => ?_⟩
  obtain ⟨c₁, hc₁, hclass₁⟩ := linear_major_arc_residue (b := b) hK h₁K.symm
  obtain ⟨h₂c, hclass₂⟩ := hc₂all d₂ hd₂
  refine ⟨c₁, hc₁, (h₂c.symm.mul_right h₁₂.symm).mul_right ((hcop d₂ hd₂).of_isCoprime_of_dvd_right hquo),
    fun z => ?_⟩
  constructor
  · rintro ⟨hzK, hzd⟩
    have hz₁ := Int.ModEq.of_mul_right (d₂ : ℤ) hzd
    have hz₂ := Int.ModEq.of_mul_left (d₁ : ℤ) hzd
    exact ⟨(hclass₁ z).mp ⟨hz₁, hzK⟩, (hclass₂ z).mp hz₂⟩
  · rintro ⟨hz₁, hz₂⟩
    obtain ⟨hd₁, hK'⟩ := (hclass₁ z).mpr hz₁
    have hd₂ := (hclass₂ z).mpr hz₂
    exact ⟨hK', Int.modEq_of_dvd (h₁₂.mul_dvd hd₁.dvd hd₂.dvd)⟩


/-- Dividing out the common affine factor preserves the lower bound on the Type II denominator. -/
theorem typeII_reduce_affine_phase {K δ q : ℕ} (hδ : 0 < δ) (hδK : δ ∣ K)
    (hK : 0 < K) (hq : 0 < q) (a : ℤ) (ξ : ℝ) (ha : IsCoprime a (q : ℤ))
    (hξ : |ξ - (a : ℝ) / q| ≤ 1 / ((q : ℝ) * K) ^ 2) :
    let v := K / δ
    let s := q.gcd δ
    let q' := q / s
    ∃ a' : ℤ, 1 ≤ q' ∧ q' ≤ q ∧ IsCoprime a' (q' : ℤ) ∧
      |(δ : ℝ) * ξ - (a' : ℝ) / q'| ≤ 1 / ((q' : ℝ) * v) ^ 2 ∧
      q / q.gcd (K ^ 2) ∣ q' / q'.gcd (v ^ 2) := by
  intro v s q'
  let e := δ / s
  have hs : 0 < s := Nat.gcd_pos_of_pos_left δ hq
  have hsq : s ∣ q := Nat.gcd_dvd_left _ _
  have hsδ : s ∣ δ := Nat.gcd_dvd_right _ _
  have hqS : s * q' = q := Nat.mul_div_cancel' hsq
  have hδS : s * e = δ := Nat.mul_div_cancel' hsδ
  have hδv : δ * v = K := Nat.mul_div_cancel' hδK
  have hq' : 0 < q' := Nat.div_pos (Nat.le_of_dvd hq hsq) hs
  have hv : 0 < v := Nat.div_pos (Nat.le_of_dvd hK hδK) hδ
  have hq'le : q' ≤ q := Nat.div_le_self _ _
  have hecop : e.Coprime q' := (Nat.coprime_div_gcd_div_gcd hs).symm
  have hq'dvd : (q' : ℤ) ∣ q := by exact_mod_cast Nat.div_dvd_of_dvd hsq
  have hecopZ : IsCoprime (e : ℤ) (q' : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact hecop
  refine ⟨(e : ℤ) * a, hq', hq'le,
    hecopZ.mul_left (ha.of_isCoprime_of_dvd_right hq'dvd), ?_, ?_⟩
  · have heq : (((e : ℤ) * a : ℤ) : ℝ) / q' = (δ : ℝ) * a / q := by
      rw [← hδS, ← hqS]
      push_cast
      have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
      have hqR : (q' : ℝ) ≠ 0 := by exact_mod_cast hq'.ne'
      field_simp
    rw [heq, show (δ : ℝ) * ξ - (δ : ℝ) * a / q = (δ : ℝ) * (ξ - (a : ℝ) / q) by ring,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg δ)]
    refine (mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg δ)).trans ?_
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hδvR : (δ : ℝ) * v = K := by exact_mod_cast hδv
    have hvK : (v : ℝ) ≤ K := by exact_mod_cast Nat.div_le_self K δ
    have hqpR : (q' : ℝ) ≤ q := by exact_mod_cast hq'le
    calc
      _ = (q' : ℝ) ^ 2 * ((δ : ℝ) * v) * v := by ring
      _ ≤ (q : ℝ) ^ 2 * (K : ℝ) * K := by rw [hδvR]; gcongr
      _ = _ := by ring
  · have hpow : s * v ^ 2 ∣ K ^ 2 := by
      rw [← hδv, mul_pow]
      exact Nat.mul_dvd_mul (hsδ.trans (dvd_pow_self δ (by decide))) (dvd_refl _)
    have hgD : q.gcd (s * v ^ 2) ∣ q.gcd (K ^ 2) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hpow)
    have hgd : q.gcd (s * v ^ 2) = s * q'.gcd (v ^ 2) := by
      conv_lhs => arg 1; rw [← hqS]
      rw [Nat.gcd_mul_left]
    have hdiv : q / q.gcd (s * v ^ 2) = q' / q'.gcd (v ^ 2) := by
      rw [hgd, ← hqS, Nat.mul_div_mul_left _ _ hs]
    rw [← hdiv]
    exact Nat.div_dvd_div_left (Nat.gcd_dvd_left _ _) hgD

end LeanLab.Teravainen2016.P06
